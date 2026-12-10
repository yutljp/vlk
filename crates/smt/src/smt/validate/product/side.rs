use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::smt::validate::{BITS, MEMORY, Script, modeled, registers_read};
use crate::smt::{Value, constant, low, memory_value_resolved};
use vlk_ir::ir::memory::FrameBases;
use vlk_ir::ir::{Expr, RegRef, Stmt};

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
    pub(super) facts: Rc<Facts>,
    /// The registers holding a frame address, where the side's frame bases
    /// are followed.
    pub(super) frame: Option<FrameBases>,
}

#[derive(Default)]
pub(super) struct Facts {
    /// A Boolean of the script that holds of every fact so far.
    pub(super) known: RefCell<String>,
    pub(super) layers: RefCell<Vec<Layer>>,
}

/// Keeps the bytes of the memory before it that both sides' stack pointers place where
/// `kept` says. Only a load from the stack pointer or a frame base plus a constant reads
/// a kept byte, but for [`Kept::Outside`]: a pointer from elsewhere may reach the callers'
/// frames, which a callee may write.
pub(super) struct Layer {
    pub(super) memory: String,
    pub(super) inner: String,
    /// The stack pointer and the pointer width: a 32-bit architecture may follow its stack
    /// pointer at 64 bits.
    pub(super) sp: (u16, u8),
    pub(super) stack: (String, String),
    pub(super) kept: Kept,
}

#[derive(Clone)]
pub(super) enum Kept {
    /// At this many bytes or more past it: a call leaves the frame past
    /// the arguments it may write.
    Past(String),
    /// Below it: an atomic, a barrier, or a store through an address outside
    /// the frame writes no byte of a frame whose address the function hands
    /// out nowhere.
    Below,
    /// Every byte a load through an address outside the frame reads: a store
    /// into a frame whose address the function hands out nowhere writes none.
    Outside,
}

impl Side {
    pub(super) fn new(
        entry: &'static str,
        shared: &Rc<BTreeSet<u16>>,
        memory: &str,
        big_endian: bool,
        facts: &Rc<Facts>,
    ) -> Self {
        Self {
            entry,
            shared: Rc::clone(shared),
            registers: BTreeMap::new(),
            memory: memory.to_owned(),
            big_endian,
            defined: "true".to_owned(),
            facts: Rc::clone(facts),
            frame: None,
        }
    }

    pub(super) fn premise(&self) -> String {
        let known = self.facts.known.borrow();
        if known.is_empty() {
            self.defined.clone()
        } else {
            format!("(and {} {known})", self.defined)
        }
    }

    pub(super) fn layer_facts(&self, script: &mut Script, expr: &Expr) {
        if self.facts.layers.borrow().is_empty() {
            return;
        }
        let mut loads = Vec::new();
        collect_loads(expr, &mut loads);
        for (addr, width) in loads {
            if opaque_any(addr) {
                continue;
            }
            let base = vlk_ir::ir::memory::split_offset(addr).0;
            let address =
                memory_value_resolved(addr, &self.registers, &self.memory, self.big_endian, &[])
                    .term;
            let outside = self
                .frame
                .as_ref()
                .is_some_and(|bases| vlk_ir::ir::memory::outside_frame(addr, bases));
            let mut facts = Vec::new();
            for byte in 0..u64::from(width) {
                let at = format!("(bvadd {address} {})", constant(byte));
                for layer in self.facts.layers.borrow().iter() {
                    let through_frame = match base {
                        Expr::Reg { index, width } => {
                            (*index == layer.sp.0 && *width >= layer.sp.1)
                                || (*width == 64
                                    && self
                                        .frame
                                        .as_ref()
                                        .is_some_and(|bases| bases.contains_key(index)))
                        }
                        _ => false,
                    };
                    let kept = |stack: &str| match &layer.kept {
                        Kept::Past(bound) => format!("(bvsge (bvsub {at} {stack}) {bound})"),
                        Kept::Below => format!("(bvslt (bvsub {at} {stack}) {})", constant(0)),
                        Kept::Outside => "true".to_owned(),
                    };
                    let reads = match layer.kept {
                        Kept::Outside => outside,
                        Kept::Past(_) | Kept::Below => through_frame,
                    };
                    if !reads {
                        continue;
                    }
                    facts.push(format!(
                        "(=> (and {} {}) (= (select {} {at}) (select {} {at})))",
                        kept(&layer.stack.0),
                        kept(&layer.stack.1),
                        layer.memory,
                        layer.inner,
                    ));
                }
            }
            if facts.is_empty() {
                continue;
            }
            let mut known = self.facts.known.borrow_mut();
            let conjunction = format!("(and {} {})", known_or_true(&known), facts.join(" "));
            *known = script.define("Bool", conjunction);
        }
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
        self.layer_facts(script, expr);
        memory_value_resolved(expr, &self.registers, &self.memory, self.big_endian, &[])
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
        if let Some(bases) = &mut self.frame {
            vlk_ir::ir::memory::assign_frame_base(bases, dest, value);
        }
    }

    /// Follows the frame bases past a statement other than an assignment.
    pub(super) fn follow_frame(&mut self, stmt: &Stmt, sp: u16) {
        if let Some(bases) = &mut self.frame
            && vlk_ir::ir::memory::step_frame_bases(bases, stmt, sp).is_none()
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
        self.layer_facts(script, expr);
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
                        let arg = memory_value_resolved(
                            arg,
                            &self.registers,
                            &self.memory,
                            self.big_endian,
                            &resolved,
                        );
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
        let value = memory_value_resolved(
            expr,
            &self.registers,
            &self.memory,
            self.big_endian,
            &resolved,
        );
        defined.push(value.defined);
        Value {
            term: value.term,
            defined: format!("(and true {})", defined.join(" ")),
        }
    }

    pub(super) fn store(&mut self, script: &mut Script, addr: &str, value: &str, width: u8) {
        let address = script.define(BITS, addr.to_owned());
        let stored = script.define(BITS, value.to_owned());
        let mut memory = self.memory.clone();
        for byte in 0..width {
            let first = u32::from(byte) * 8;
            let place = if self.big_endian {
                width - 1 - byte
            } else {
                byte
            };
            let at = format!("(bvadd {address} {})", constant(u64::from(place)));
            let value = format!("((_ extract {} {first}) {stored})", first + 7);
            memory = match crate::smt::within_constant_data("at") {
                Some(within) => {
                    let before = script.define(MEMORY, memory);
                    format!("(let ((at {at})) (ite {within} {before} (store {before} at {value})))")
                }
                None => format!("(store {memory} {at} {value})"),
            };
        }
        self.memory = script.define(MEMORY, memory);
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

pub(super) fn collect_loads<'a>(expr: &'a Expr, found: &mut Vec<(&'a Expr, u8)>) {
    if let Expr::Load { addr, width, .. } = expr {
        found.push((addr, *width));
    }
    for child in vlk_ir::ir::visit::children(expr) {
        collect_loads(child, found);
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

pub(super) fn opaque_any(expr: &Expr) -> bool {
    let mut found = Vec::new();
    opaque(expr, &mut found);
    !found.is_empty()
}

pub(super) fn known_or_true(known: &str) -> &str {
    if known.is_empty() { "true" } else { known }
}
