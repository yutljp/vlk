use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::smt::validate::{BITS, MEMORY, Script, modeled, registers_read};
use crate::smt::{Value, constant, low, memory_value_read};
use vlk_ir::ir::memory::FrameAddresses;
use vlk_ir::ir::{Expr, RegRef, Stmt};

/// The most stores at addresses not one term plus constants with its own that a load
/// compares its address with; past them it reads the memory they leave, which the solver
/// reads through. Each comparison is a term of every byte the load reads, and a long block
/// of stores would otherwise make queries of tens of megabytes.
const COMPARED: usize = 64;

#[derive(Clone)]
pub(super) struct Side {
    /// The prefix of the symbols for the registers' values on entry.
    pub(super) entry: &'static str,
    /// Registers the block's invariants make equal on the two sides on
    /// entry, which both sides read as one symbol.
    pub(super) shared: Rc<BTreeSet<u16>>,
    pub(super) registers: BTreeMap<u16, String>,
    pub(super) memory: String,
    pub(super) big_endian: bool,
    pub(super) defined: String,
    /// The changes of memory so far in the block, which both sides share.
    pub(super) layers: Rc<RefCell<Vec<Layer>>>,
    /// What the registers and memory hold of the frame, where the side's
    /// frame addresses are followed.
    pub(super) frame: Option<FrameAddresses>,
}

/// A change of memory from `inner` to `memory`, with what it may write.
pub(super) struct Layer {
    pub(super) memory: String,
    pub(super) inner: String,
    pub(super) writes: Option<Writes>,
    /// For a store, each byte's address, the byte, and when the binary has constant data,
    /// whether the address lies in it, where the store leaves memory as it was.
    pub(super) stored: Vec<(String, String, Option<String>)>,
}

/// What a change of memory may write, the offsets from where both sides' stack pointers
/// were on entry, which is one place. Only an address from a frame base plus a constant
/// has an offset; a pointer from elsewhere may reach the callers' frames, which a callee
/// may write.
pub(super) enum Writes {
    /// The bytes from the first offset to the second: a store through a frame base. In a
    /// frame only its bases reach, a store below the entry stack pointer writes no byte
    /// that an address outside the frame reaches.
    Frame(i64, i64),
    /// Every byte but those `kept` keeps past each side's `stack`, offset `origin` from
    /// the entry where known: a call, an atomic, a barrier, or a store through an
    /// address outside a frame only its bases reach.
    Keeps {
        /// The stack pointer and the pointer width: a 32-bit architecture may follow its
        /// stack pointer at 64 bits.
        sp: (u16, u8),
        stack: (String, String),
        origin: [Option<i64>; 2],
        kept: Kept,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Kept {
    /// At this many bytes or more past it: a call leaves the frame past
    /// the arguments it may write.
    Past(i64),
    /// Below it.
    Below,
}

impl Kept {
    fn holds(self, offset: i64) -> bool {
        match self {
            Kept::Past(bound) => offset >= bound,
            Kept::Below => offset < 0,
        }
    }

    fn term(self, at: &str, stack: &str) -> String {
        match self {
            Kept::Past(bound) => format!("(bvsge (bvsub {at} {stack}) {})", constant(bound as u64)),
            Kept::Below => format!("(bvslt (bvsub {at} {stack}) {})", constant(0)),
        }
    }
}

impl Side {
    pub(super) fn new(
        entry: &'static str,
        shared: &Rc<BTreeSet<u16>>,
        memory: &str,
        big_endian: bool,
        layers: &Rc<RefCell<Vec<Layer>>>,
    ) -> Self {
        Self {
            entry,
            shared: Rc::clone(shared),
            registers: BTreeMap::new(),
            memory: memory.to_owned(),
            big_endian,
            defined: "true".to_owned(),
            layers: Rc::clone(layers),
            frame: None,
        }
    }

    /// The value of `expr`, a load reading each byte from the memory before every change
    /// that keeps it.
    pub(super) fn value(&self, script: &Script, expr: &Expr, resolved: &[(&Expr, &str)]) -> Value {
        let layers = self.layers.borrow();
        let read = |addr: &Expr, byte: u8, at: &str| {
            self.held(script, &layers, &self.memory, addr, byte, at)
        };
        memory_value_read(expr, &self.registers, &read, self.big_endian, resolved)
    }

    /// The byte at `at`, `byte` past `addr`, in `memory`: past each store, the byte it wrote
    /// where it wrote at `at` and what memory held before it elsewhere, rather than an array
    /// the solver reads through. A store at the same term plus another constant is passed by,
    /// and one at the same term plus the same constant gives its byte.
    fn held(
        &self,
        script: &Script,
        layers: &[Layer],
        memory: &str,
        addr: &Expr,
        byte: u8,
        at: &str,
    ) -> String {
        let place = script.offset(at);
        let mut memory = memory;
        let mut end = layers.len();
        // The layers read past, outermost first, each the text before and after the byte
        // read below it.
        let mut around: Vec<(String, String)> = Vec::new();
        let mut compared = 0;
        let held = loop {
            let Some(position) = layers[..end]
                .iter()
                .rposition(|layer| layer.memory == memory)
            else {
                break format!("(select {memory} {at})");
            };
            let layer = &layers[position];
            let kept = match &layer.writes {
                Some(writes) => self.keeps(writes, addr, byte, at),
                None => "false".to_owned(),
            };
            (memory, end) = (&layer.inner, position);
            if kept == "true" {
                continue;
            }
            if layer.stored.is_empty() {
                let select = format!("(select {} {at})", layer.memory);
                if kept == "false" {
                    break select;
                }
                around.push((format!("(ite {kept} "), format!(" {select})")));
                continue;
            }
            if script.offset(&layer.stored[0].0).0 != place.0 {
                if compared == COMPARED {
                    break format!("(select {} {at})", layer.memory);
                }
                compared += 1;
            }
            let mut found = None;
            for (written, value, constant) in &layer.stored {
                let unwritten = match (kept.as_str(), constant) {
                    ("false", None) => None,
                    ("false", Some(within)) => Some(within.clone()),
                    (kept, None) => Some(kept.to_owned()),
                    (kept, Some(within)) => Some(format!("(or {kept} {within})")),
                };
                let (base, offset) = script.offset(written);
                if base != place.0 {
                    let written = match &unwritten {
                        None => format!("(= {at} {written})"),
                        Some(unwritten) => format!("(and (= {at} {written}) (not {unwritten}))"),
                    };
                    around.push((format!("(ite {written} {value} "), ")".to_owned()));
                } else if offset == place.1 {
                    found = Some((value, unwritten));
                }
            }
            match found {
                Some((value, None)) => break value.clone(),
                Some((value, Some(unwritten))) => {
                    around.push((format!("(ite {unwritten} "), format!(" {value})")));
                }
                None => {}
            }
        };
        let mut text = String::new();
        for (before, _) in &around {
            text.push_str(before);
        }
        text.push_str(&held);
        for (_, after) in around.iter().rev() {
            text.push_str(after);
        }
        text
    }

    /// Whether a change of memory that `writes` keeps the byte `byte` past `addr`, at `at`.
    fn keeps(&self, writes: &Writes, addr: &Expr, byte: u8, at: &str) -> String {
        let offset = self
            .frame
            .as_ref()
            .and_then(|frame| vlk_ir::ir::memory::frame_offset(addr, &frame.bases))
            .map(|offset| offset + i64::from(byte));
        let kept = match (writes, offset) {
            (Writes::Frame(start, end), Some(offset)) => offset < *start || offset >= *end,
            (Writes::Frame(_, end), None) => {
                *end <= 0 && self.frame.as_ref().is_some_and(|frame| frame.outside(addr))
            }
            (
                Writes::Keeps {
                    origin: [Some(old), Some(new)],
                    kept,
                    ..
                },
                Some(offset),
            ) => kept.holds(offset - old) && kept.holds(offset - new),
            (
                Writes::Keeps {
                    sp, stack, kept, ..
                },
                _,
            ) => {
                let through_frame = match vlk_ir::ir::memory::split_offset(addr).0 {
                    Expr::Reg { index, width } => {
                        (*index == sp.0 && *width >= sp.1)
                            || (*width == 64
                                && self
                                    .frame
                                    .as_ref()
                                    .is_some_and(|frame| frame.bases.contains_key(index)))
                    }
                    _ => false,
                };
                if !through_frame {
                    return "false".to_owned();
                }
                return format!(
                    "(and {} {})",
                    kept.term(at, &stack.0),
                    kept.term(at, &stack.1)
                );
            }
        };
        kept.to_string()
    }

    pub(super) fn term(&mut self, script: &mut Script, index: u16) -> String {
        if let Some(term) = self.registers.get(&index) {
            return term.clone();
        }
        let name = if self.shared.contains(&index) || super::poison::is(index) {
            format!("s{index}")
        } else {
            format!("{}{index}", self.entry)
        };
        script.declare(&name, BITS);
        self.registers.insert(index, name.clone());
        name
    }

    pub(super) fn read(&mut self, script: &mut Script, expr: &Expr) -> Value {
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        for index in read {
            self.term(script, index);
        }
        self.value(script, expr, &[])
    }

    pub(super) fn assume(&mut self, script: &mut Script, defined: &str) {
        if defined != "(and true )" && defined != "true" {
            self.defined = script.define("Bool", format!("(and {} {defined})", self.defined));
        }
    }

    pub(super) fn set(&mut self, dest: RegRef, term: &str) {
        self.registers
            .insert(dest.index, low(term, u32::from(dest.width)));
    }

    /// Assigns `value` to `dest`, its undefined values being `undefined` in
    /// order, as many as given, and any values after them.
    pub(super) fn assign(
        &mut self,
        script: &mut Script,
        dest: RegRef,
        value: &Expr,
        undefined: &[String],
    ) {
        let evaluated = self.evaluate(script, value, undefined);
        self.assume(script, &evaluated.defined);
        let term = script.define(BITS, evaluated.term);
        self.set(dest, &term);
        if let Some(frame) = &mut self.frame {
            frame.assign(dest, value);
        }
    }

    /// Follows the frame addresses past a statement other than an assignment.
    pub(super) fn follow_frame(&mut self, stmt: &Stmt, sp: u16) {
        if let Some(frame) = &mut self.frame
            && frame.step(stmt, sp).is_none()
        {
            self.frame = None;
        }
    }

    /// The value of `expr`, its undefined values being `undefined` in order,
    /// as many as given, and any values after them; its definedness that of
    /// every operation it applies, which this leaves to the caller to assume.
    pub(super) fn evaluate(
        &mut self,
        script: &mut Script,
        expr: &Expr,
        undefined: &[String],
    ) -> Value {
        let mut read = BTreeSet::new();
        registers_read(expr, &mut read);
        for index in read {
            self.term(script, index);
        }
        // Each undefined value is any value, independently unless given; an
        // operation the solver does not model is one function of its
        // arguments on both sides.
        let mut unmodeled = Vec::new();
        opaque(expr, &mut unmodeled);
        let mut operands: Vec<(&Expr, String)> = Vec::new();
        let mut defined = Vec::new();
        let mut given = undefined.iter();
        for node in unmodeled {
            let Expr::Apply { op, args } = node else {
                unreachable!("an unmodeled operation is an application");
            };
            let term = if *op == vlk_ir::ir::Operation::Undefined {
                given.next().cloned().unwrap_or_else(|| script.havoc(BITS))
            } else {
                let terms: Vec<String> = args
                    .iter()
                    .map(|arg| {
                        let resolved: Vec<(&Expr, &str)> = operands
                            .iter()
                            .map(|(node, term)| (*node, term.as_str()))
                            .collect();
                        let arg = self.value(script, arg, &resolved);
                        defined.push(arg.defined);
                        arg.term
                    })
                    .collect();
                script.function(*op, &terms)
            };
            operands.push((node, term));
        }
        let resolved: Vec<(&Expr, &str)> = operands
            .iter()
            .map(|(node, term)| (*node, term.as_str()))
            .collect();
        let value = self.value(script, expr, &resolved);
        defined.push(value.defined);
        Value {
            term: value.term,
            defined: format!("(and true {})", defined.join(" ")),
        }
    }

    /// Stores `value` at `addr` and adds the store to the layers.
    pub(super) fn store(&mut self, script: &mut Script, addr: &str, value: &str, width: u8) {
        let address = script.define(BITS, addr.to_owned());
        let stored = script.define(BITS, value.to_owned());
        let inner = self.memory.clone();
        let mut memory = self.memory.clone();
        let mut bytes = Vec::new();
        for byte in 0..width {
            let first = u32::from(byte) * 8;
            let place = if self.big_endian {
                width - 1 - byte
            } else {
                byte
            };
            let at = format!("(bvadd {address} {})", constant(u64::from(place)));
            let value = format!("((_ extract {} {first}) {stored})", first + 7);
            let within =
                crate::smt::within_constant_data(&at).map(|within| script.define("Bool", within));
            memory = match &within {
                Some(within) => {
                    let before = script.define(MEMORY, memory);
                    format!("(ite {within} {before} (store {before} {at} {value}))")
                }
                None => format!("(store {memory} {at} {value})"),
            };
            bytes.push((at, value, within));
        }
        self.memory = script.define(MEMORY, memory);
        self.layers.borrow_mut().push(Layer {
            memory: self.memory.clone(),
            inner,
            writes: None,
            stored: bytes,
        });
    }
}

pub(super) fn opaque<'a>(expr: &'a Expr, found: &mut Vec<&'a Expr>) {
    for child in vlk_ir::ir::visit::children(expr) {
        opaque(child, found);
    }
    if let Expr::Apply { op, .. } = expr
        && !modeled(*op)
    {
        found.push(expr);
    }
}

pub(super) fn undefined_count(expr: &Expr) -> usize {
    let mut found = Vec::new();
    opaque(expr, &mut found);
    found
        .iter()
        .filter(
            |node| matches!(node, Expr::Apply { op, .. } if *op == vlk_ir::ir::Operation::Undefined),
        )
        .count()
}
