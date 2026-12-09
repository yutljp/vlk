//! Lifting of 32-bit PowerPC. Each general register holds 32 bits,
//! zero-extended, except that r1 (sp), and r31 while it holds a frame
//! address, are followed at full width for the stack analysis. A float
//! register holds a double; a single is kept in it as the double of the
//! same value, as the hardware keeps it. Each condition register bit is a
//! slot of its own holding zero or one.

pub mod decode;
mod starts;
pub mod text;

pub(crate) use starts::{direct_transfers, function_starts};

use decode::{
    Arith, Barrier, ConditionLogic, FloatArith, FloatUnary, Instruction, Logic, Op, Rotate, Shift,
};

use super::calls::bare;
use super::constants::{Known, Rules};
use super::{Decoded, Machine};
use vlk_arch::arch::powerpc::{CA, CTR, F0, LR, R31, SO, SP, condition, slot};
use vlk_ir::ir::{BinOp, Block, Cond, Expr, MachineInstruction, Operation, RegRef, Stmt};
use vlk_types::types::{CallKind, Convention, Precision};

const WORD: u64 = 0xffff_ffff;
const SIGN: u64 = 0x8000_0000;
/// The temporaries whose values outlive the instruction that sets them.
pub(crate) const TEMPORARIES: std::ops::Range<u16> =
    vlk_ir::ir::TEMP_BASE + 0x80..vlk_ir::ir::TEMP_BASE + 0xc0;
const RESERVED: u16 = vlk_ir::ir::TEMP_BASE + 0x80;
const HELD: [u16; 2] = [vlk_ir::ir::TEMP_BASE + 0x81, vlk_ir::ir::TEMP_BASE + 0x82];
const FIELD: u16 = vlk_ir::ir::TEMP_BASE + 0x84;
/// The single each float register holds, where the block put one there.
const SINGLE: u16 = vlk_ir::ir::TEMP_BASE + 0xa0;

pub(super) struct Lifter<'a> {
    out: super::Emitter,
    image: &'a vlk_loader::loader::Image,
    /// Blocks a conditional return or trap branches to, past its
    /// instruction's address.
    extra: Vec<(Block, Option<super::flags::Flags>)>,
    /// The address of the `mfcr` just lifted, the register it wrote and
    /// the fields it copied.
    copied: Option<(u64, u8, u8)>,
    /// The singles the instruction being lifted left in their temporaries.
    kept: u32,
    /// The register an `mflr` copied the return address to, while it
    /// holds it.
    link: Option<u8>,
    /// The float registers whose single is in their `SINGLE` temporary.
    singles: u32,
}

/// The fields of the condition register an `mfcr` or `mfocrf` copies, one
/// bit each, cr0's the highest.
fn copied_fields(instruction: &Instruction) -> u8 {
    if instruction.word & (1 << 20) == 0 {
        0xff
    } else {
        instruction.field_mask()
    }
}

fn low(value: Expr) -> Expr {
    match value {
        Expr::Const(value) => Expr::constant(value & WORD),
        value => Expr::bin(BinOp::And, value, Expr::constant(WORD)),
    }
}

fn not(value: Expr) -> Expr {
    Expr::bin(BinOp::Xor, value, Expr::constant(1))
}

fn sign_extend(value: Expr, bytes: u8) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: bytes,
    }
}

/// `value` plus `offset`, a negative one read as a subtraction.
fn offset_by(value: Expr, offset: i64) -> Expr {
    match offset {
        0 => value,
        _ if offset < 0 => Expr::bin(BinOp::Sub, value, Expr::constant(offset.unsigned_abs())),
        _ => Expr::bin(BinOp::Add, value, Expr::constant(offset as u64)),
    }
}

/// The bits from `start` to `end` of a word, numbered from its most
/// significant bit, wrapping around when `start` is past `end`.
pub(crate) fn mask(start: u8, end: u8) -> u64 {
    let from = WORD >> (start & 31);
    let to = (WORD << (31 - (end & 31))) & WORD;
    if start <= end { from & to } else { from | to }
}

/// What a register keeps of `value`: its low 32 bits, or the whole of a
/// frame address that sp gives r31, or sp or r31 give sp.
fn narrowed(index: u16, value: Expr) -> Expr {
    let base = match &value {
        Expr::Reg { index, width: 64 } => Some(*index),
        Expr::Bin { lhs, .. } => match lhs.as_ref() {
            Expr::Reg { index, width: 64 } => Some(*index),
            _ => None,
        },
        _ => None,
    };
    let frame = match index {
        SP => matches!(base, Some(SP | R31)),
        R31 => base == Some(SP),
        _ => false,
    };
    if frame { value } else { low(value) }
}

fn precision(single: bool) -> Precision {
    if single {
        Precision::Single
    } else {
        Precision::Double
    }
}

fn apply(op: Operation, args: Vec<Expr>) -> Expr {
    Expr::Apply { op, args }
}

fn to_single(value: Expr) -> Expr {
    apply(
        Operation::FloatConvert {
            from: Precision::Double,
            to: Precision::Single,
        },
        vec![value],
    )
}

fn to_double(value: Expr) -> Expr {
    apply(
        Operation::FloatConvert {
            from: Precision::Single,
            to: Precision::Double,
        },
        vec![value],
    )
}

fn branch_target(instruction: &Instruction, pc: u64) -> Option<u64> {
    let target = instruction.target(pc, false)?;
    match instruction.op {
        Op::Branch if !instruction.record() => Some(target),
        Op::BranchConditional if !instruction.record() => Some(target),
        _ => None,
    }
}

impl<'a> Lifter<'a> {
    pub(super) fn new(image: &'a vlk_loader::loader::Image) -> Self {
        Self {
            out: super::Emitter::default(),
            image,
            extra: Vec::new(),
            copied: None,
            kept: 0,
            link: None,
            singles: 0,
        }
    }

    /// A register's value: 32 bits, but the whole of sp and r31.
    fn read(&self, register: u8) -> Expr {
        match slot(register) {
            index
                if vlk_arch::arch::frame_registers(vlk_base::target::Isa::PowerPc)
                    .contains(&index) =>
            {
                Expr::reg(index, 64)
            }
            index => Expr::reg(index, 32),
        }
    }

    /// A register's value as an operand of an operation that is not an
    /// addition: its 32 bits, sp and r31 included.
    fn operand(&self, register: u8) -> Expr {
        Expr::reg(slot(register), 32)
    }

    /// ra, or zero for r0, as an address base reads it.
    fn base(&self, register: u8) -> Option<Expr> {
        (register != 0).then(|| self.read(register))
    }

    fn assign(&mut self, index: u16, value: Expr) {
        self.out.stmts.push(Stmt::Assign {
            dest: RegRef { index, width: 64 },
            value,
            at: None,
        });
    }

    fn write(&mut self, register: u8, value: Expr) {
        let index = slot(register);
        self.assign(index, narrowed(index, value));
    }

    fn address(&self, base: u8, offset: i64) -> Expr {
        match self.base(base) {
            None => Expr::constant(offset as u64 & WORD),
            Some(value @ Expr::Reg { width: 64, .. }) => {
                Expr::bin(BinOp::Add, value, Expr::constant(offset as u64))
            }
            Some(value) => low(offset_by(value, offset)),
        }
    }

    fn indexed_address(&self, base: u8, index: u8) -> Expr {
        let index = self.read(index);
        match self.base(base) {
            None => index,
            Some(value @ Expr::Reg { width: 64, .. }) => {
                Expr::bin(BinOp::Add, value, sign_extend(index, 4))
            }
            Some(value) => low(Expr::bin(BinOp::Add, value, index)),
        }
    }

    fn bit(&self, bit: u8) -> Expr {
        Expr::reg(condition(bit), 64)
    }

    fn set_bit(&mut self, bit: u8, value: Expr) {
        self.assign(condition(bit), value);
    }

    /// Sets field `field` to the comparison of `a` and `b`, which `signed`
    /// compares as signed words.
    fn compare(&mut self, field: u8, a: Expr, b: Expr, signed: bool) {
        let (less, greater) = if signed {
            (Cond::Lt, Cond::Gt)
        } else {
            (Cond::Cc, Cond::Hi)
        };
        let first = field * 4;
        self.set_bit(first, Expr::truth(less, a.clone(), b.clone()));
        self.set_bit(first + 1, Expr::truth(greater, a.clone(), b.clone()));
        self.set_bit(first + 2, Expr::truth(Cond::Eq, a, b));
        self.set_bit(first + 3, Expr::reg(SO, 64));
    }

    /// cr0 from a recording instruction's result in `register`.
    fn record(&mut self, register: u8) {
        let value = self.operand(register);
        self.compare(0, value, Expr::constant(0), true);
    }

    fn float(register: u8) -> Expr {
        Expr::reg(F0 + u16::from(register & 31), 64)
    }

    fn write_float(&mut self, register: u8, value: Expr) {
        self.assign(F0 + u16::from(register & 31), value);
    }

    /// A float register read as a single.
    fn single(&self, register: u8) -> Expr {
        let register = register & 31;
        if self.singles >> register & 1 != 0 {
            Expr::reg(SINGLE + u16::from(register), 32)
        } else {
            to_single(Self::float(register))
        }
    }

    /// Writes the single `value` to a float register as its double, and
    /// keeps the single for the instructions after.
    fn write_single(&mut self, register: u8, value: Expr) -> u32 {
        let register = register & 31;
        let held = SINGLE + u16::from(register);
        self.assign(held, value);
        self.write_float(register, to_double(Expr::reg(held, 32)));
        1 << register
    }

    fn unsupported(&mut self, instruction: &Instruction, pc: u64, writes: Vec<u16>) {
        self.out.stmts.push(Stmt::Unsupported {
            at: None,
            text: format!("{} at 0x{pc:x}", text::text(instruction, pc, false)),
            writes: Some(writes),
        });
    }

    fn hold(&mut self, value: Expr) -> Expr {
        self.hold_in(0, value)
    }

    fn hold_in(&mut self, place: usize, value: Expr) -> Expr {
        self.assign(HELD[place], value);
        Expr::reg(HELD[place], 64)
    }

    fn call(&mut self, target: Option<u64>, through: Option<Expr>) {
        match (target, through) {
            (Some(target), _) => {
                self.out
                    .stmts
                    .push(bare(CallKind::Invoke, self.image, Some(target)));
            }
            (None, Some(through)) => {
                self.out.stmts.push(super::call_through_as(
                    CallKind::Invoke,
                    self.image,
                    through,
                    Convention::PowerPc,
                ));
            }
            (None, None) => {}
        }
    }

    /// Counts the count register down where BO asks it to, and gives the
    /// branch's condition: None when it always holds, else a value that is
    /// not zero when it holds.
    fn condition(&mut self, bo: u8, bi: u8) -> Option<(Cond, Expr, Expr)> {
        let counts = bo & 4 == 0;
        if counts {
            let value = low(Expr::bin(BinOp::Sub, Expr::reg(CTR, 32), Expr::constant(1)));
            self.assign(CTR, value);
        }
        let count = counts.then(|| {
            let cond = if bo & 2 == 0 { Cond::Ne } else { Cond::Eq };
            (cond, Expr::reg(CTR, 32), Expr::constant(0))
        });
        let bit = (bo & 0x10 == 0).then(|| {
            let cond = if bo & 8 != 0 { Cond::Ne } else { Cond::Eq };
            (cond, self.bit(bi), Expr::constant(0))
        });
        match (count, bit) {
            (None, None) => None,
            (Some(test), None) | (None, Some(test)) => Some(test),
            (Some((a, b, c)), Some((d, e, f))) => Some((
                Cond::Ne,
                Expr::bin(BinOp::And, Expr::truth(a, b, c), Expr::truth(d, e, f)),
                Expr::constant(0),
            )),
        }
    }

    /// Ends the block with a branch to the next instruction unless `test`
    /// holds; the block that follows, of its own past `pc`, holds `stmt`.
    fn branch_to(&mut self, pc: u64, test: (Cond, Expr, Expr), stmt: Stmt) {
        let (cond, lhs, rhs) = test;
        self.out.stmts.push(Stmt::Brif {
            cond: cond.invert(),
            lhs,
            rhs,
            target: pc.wrapping_add(4) & WORD,
            at: None,
        });
        self.extra.push((
            Block {
                start: pc + 1,
                stmts: vec![stmt],
            },
            None,
        ));
    }

    fn ret(&self) -> Stmt {
        Stmt::Ret {
            value: Expr::reg(vlk_arch::arch::RETURN, 64),
            at: None,
        }
    }

    /// The statements of a branch; whether it ends the block.
    fn branch(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let next = pc.wrapping_add(4) & WORD;
        let (bo, bi) = (instruction.rt(), instruction.ra());
        let link = instruction.record();
        match instruction.op {
            Op::Branch => {
                let Some(target) = self.relocated(pc).or(instruction.target(pc, false)) else {
                    return false;
                };
                if link {
                    self.assign(LR, Expr::constant(next));
                    self.call(Some(target), None);
                    return false;
                }
                self.out.stmts.push(Stmt::Br {
                    target: Some(target),
                    at: None,
                });
                true
            }
            Op::BranchConditional => {
                let Some(target) = instruction.target(pc, false) else {
                    return false;
                };
                if link {
                    if bo & 0x14 == 0x14 {
                        self.assign(LR, Expr::constant(next));
                        // A branch to the next instruction only reads its
                        // address.
                        if target != next {
                            self.call(Some(target), None);
                        }
                    } else {
                        self.unsupported(instruction, pc, vec![LR, CTR]);
                    }
                    return false;
                }
                match self.condition(bo, bi) {
                    None => self.out.stmts.push(Stmt::Br {
                        target: Some(target),
                        at: None,
                    }),
                    Some((cond, lhs, rhs)) => self.out.stmts.push(Stmt::Brif {
                        cond,
                        lhs,
                        rhs,
                        target,
                        at: None,
                    }),
                }
                true
            }
            Op::BranchToLink => {
                if link {
                    if bo & 0x14 != 0x14 {
                        self.unsupported(instruction, pc, vec![LR, CTR]);
                        return false;
                    }
                    let through = self.hold(Expr::reg(LR, 32));
                    self.assign(LR, Expr::constant(next));
                    self.call(None, Some(through));
                    return false;
                }
                match self.condition(bo, bi) {
                    None => {
                        let ret = self.ret();
                        self.out.stmts.push(ret);
                    }
                    Some(test) => {
                        let ret = self.ret();
                        self.branch_to(pc, test, ret);
                    }
                }
                true
            }
            _ => {
                // bcctr may not count the count register down.
                if bo & 4 == 0 {
                    self.unsupported(instruction, pc, vec![LR, CTR]);
                    return false;
                }
                if link {
                    if bo & 0x14 != 0x14 {
                        self.unsupported(instruction, pc, vec![LR]);
                        return false;
                    }
                    self.assign(LR, Expr::constant(next));
                    self.call(None, Some(Expr::reg(CTR, 32)));
                    return false;
                }
                let jump = Stmt::BrIndirect {
                    target: Expr::reg(CTR, 32),
                    at: None,
                };
                match self.condition(bo, bi) {
                    None => self.out.stmts.push(jump),
                    Some(test) => self.branch_to(pc, test, jump),
                }
                true
            }
        }
    }

    /// The target an object's relocation gives a branch at `pc`.
    fn relocated(&self, pc: u64) -> Option<u64> {
        if !self.image.relocatable {
            return None;
        }
        self.image.relocations.get(&pc).copied()
    }

    fn arith(&mut self, op: Arith, instruction: &Instruction) {
        let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let (a, b) = (self.operand(ra), self.operand(rb));
        let carry = Expr::reg(CA, 64);
        let complement = |value: Expr| Expr::bin(BinOp::Xor, value, Expr::constant(WORD));
        let ones = Expr::constant(WORD);
        // The two words added, a subtraction adding the complement, whose
        // signs tell an overflow; and the carry out, where the result is
        // also that sum's.
        let (value, operands, carried) = match op {
            Arith::Add => (
                Expr::bin(BinOp::Add, a.clone(), b.clone()),
                Some((a, b)),
                None,
            ),
            Arith::AddCarrying => {
                let carried = Expr::truth(Cond::Hi, a.clone(), complement(b.clone()));
                (
                    Expr::bin(BinOp::Add, a.clone(), b.clone()),
                    Some((a, b)),
                    Some(carried),
                )
            }
            Arith::AddExtended => {
                let total = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Add, a.clone(), b.clone()),
                    carry,
                );
                (total.clone(), Some((a, b)), Some(total))
            }
            Arith::AddToZero => {
                let total = Expr::bin(BinOp::Add, a.clone(), carry);
                (total.clone(), Some((a, Expr::constant(0))), Some(total))
            }
            Arith::AddToMinusOne => {
                let total = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Add, a.clone(), carry),
                    ones.clone(),
                );
                (total.clone(), Some((a, ones)), Some(total))
            }
            Arith::SubtractFrom => (
                Expr::bin(BinOp::Sub, b.clone(), a.clone()),
                Some((b, complement(a))),
                None,
            ),
            Arith::SubtractFromCarrying => {
                // No borrow: the minuend at least the subtrahend.
                let carried = Expr::truth(Cond::Cs, b.clone(), a.clone());
                (
                    Expr::bin(BinOp::Sub, b.clone(), a.clone()),
                    Some((b, complement(a))),
                    Some(carried),
                )
            }
            Arith::SubtractFromExtended => {
                let total = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Add, complement(a.clone()), b.clone()),
                    carry,
                );
                (total.clone(), Some((b, complement(a))), Some(total))
            }
            Arith::SubtractFromZero => {
                let total = Expr::bin(BinOp::Add, complement(a.clone()), carry);
                (
                    total.clone(),
                    Some((Expr::constant(0), complement(a))),
                    Some(total),
                )
            }
            Arith::SubtractFromMinusOne => {
                let total = Expr::bin(
                    BinOp::Add,
                    Expr::bin(BinOp::Add, complement(a.clone()), carry),
                    ones.clone(),
                );
                (total.clone(), Some((ones, complement(a))), Some(total))
            }
            Arith::Negate => (
                Expr::bin(BinOp::Sub, Expr::constant(0), a.clone()),
                Some((Expr::constant(0), complement(a))),
                None,
            ),
            Arith::MultiplyLow if instruction.overflow() => {
                // The product overflows where its signed 64 bits differ
                // from those of its low word.
                let product = Expr::bin(BinOp::Mul, sign_extend(a, 4), sign_extend(b, 4));
                let overflowed = Expr::truth(
                    Cond::Ne,
                    sign_extend(low(product.clone()), 4),
                    product.clone(),
                );
                self.finish(rt, product, None, Some(overflowed), instruction);
                return;
            }
            Arith::MultiplyLow => (Expr::bin(BinOp::Mul, a, b), None, None),
            Arith::MultiplyHigh => (
                Expr::bin(
                    BinOp::Shr,
                    Expr::bin(BinOp::Mul, sign_extend(a, 4), sign_extend(b, 4)),
                    Expr::constant(32),
                ),
                None,
                None,
            ),
            Arith::MultiplyHighUnsigned => (
                Expr::bin(BinOp::Shr, Expr::bin(BinOp::Mul, a, b), Expr::constant(32)),
                None,
                None,
            ),
            Arith::Divide | Arith::DivideUnsigned if instruction.overflow() => {
                self.unsupported(instruction, 0, vec![slot(rt), SO, condition(0)]);
                return;
            }
            Arith::Divide => (Expr::bin(BinOp::DivS, a, b), None, None),
            Arith::DivideUnsigned => (Expr::bin(BinOp::DivU, a, b), None, None),
            Arith::MultiplyLowDouble
            | Arith::MultiplyHighDouble
            | Arith::MultiplyHighDoubleUnsigned
            | Arith::DivideDouble
            | Arith::DivideDoubleUnsigned => {
                self.unsupported(instruction, 0, vec![slot(rt)]);
                return;
            }
        };
        let carried = carried.map(|carried| match carried {
            total @ Expr::Bin { op: BinOp::Add, .. } => {
                Expr::bin(BinOp::Shr, total, Expr::constant(32))
            }
            truth => truth,
        });
        let overflowed = operands.filter(|_| instruction.overflow()).map(|(x, y)| {
            // Signed overflow: the words added agree in sign and the sum
            // does not.
            let sum = low(value.clone());
            let flipped = Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Xor, x, sum.clone()),
                Expr::bin(BinOp::Xor, y, sum),
            );
            Expr::bin(BinOp::Shr, low(flipped), Expr::constant(31))
        });
        self.finish(rt, value, carried, overflowed, instruction);
    }

    /// Writes `value` to `rt`, then the carry and the overflow, both
    /// computed from the operands as they were, and cr0 for a recording
    /// form.
    fn finish(
        &mut self,
        rt: u8,
        value: Expr,
        carried: Option<Expr>,
        overflowed: Option<Expr>,
        instruction: &Instruction,
    ) {
        let carried = carried.map(|carried| self.hold_in(0, carried));
        let overflowed = overflowed.map(|overflowed| self.hold_in(1, overflowed));
        self.write(rt, value);
        if let Some(carried) = carried {
            self.assign(CA, carried);
        }
        if let Some(overflowed) = overflowed {
            self.assign(SO, Expr::bin(BinOp::Or, Expr::reg(SO, 64), overflowed));
        }
        if instruction.record() {
            self.record(rt);
        }
    }

    /// `rlwinm` of the word an `mfcr` just copied the fields `fields` of
    /// the condition register to: the bits it keeps, each read where it is.
    fn condition_bits(&mut self, instruction: &Instruction, fields: u8) {
        let (ra, sh) = (instruction.ra(), instruction.rb());
        let bits = mask(instruction.rc(), instruction.me());
        let value = (0..32u8)
            .filter(|bit| fields & (0x80 >> (bit / 4)) != 0)
            .filter_map(|bit| {
                let place = 31 - ((bit + 32 - sh) % 32);
                (bits >> place & 1 != 0).then(|| match place {
                    0 => self.bit(bit),
                    _ => Expr::bin(BinOp::Shl, self.bit(bit), Expr::constant(u64::from(place))),
                })
            })
            .reduce(|all, bit| Expr::bin(BinOp::Or, all, bit))
            .unwrap_or(Expr::constant(0));
        self.write(ra, value);
        if instruction.record() {
            self.record(ra);
        }
    }

    fn rotate(&mut self, rotate: Rotate, instruction: &Instruction) {
        let (rs, ra, sh, mb, me) = (
            instruction.rt(),
            instruction.ra(),
            instruction.rb(),
            instruction.rc(),
            instruction.me(),
        );
        let value = self.operand(rs);
        let bits = mask(mb, me);
        let rotated = match rotate {
            Rotate::WordMask => {
                let amount = Expr::bin(BinOp::And, self.operand(sh), Expr::constant(31));
                low(super::rotate(value, amount, 32, false))
            }
            _ => rotated_word(value, sh, bits),
        };
        let result = match rotate {
            Rotate::WordImmediateInsert => Expr::bin(
                BinOp::Or,
                masked(rotated, bits),
                Expr::bin(BinOp::And, self.operand(ra), Expr::constant(!bits & WORD)),
            ),
            _ => masked(rotated, bits),
        };
        self.write(ra, result);
        if instruction.record() {
            self.record(ra);
        }
    }

    fn shift(&mut self, shift: Shift, instruction: &Instruction) {
        let (rs, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let value = self.operand(rs);
        match shift {
            Shift::Left | Shift::Right => {
                let op = if shift == Shift::Left {
                    BinOp::Shl
                } else {
                    BinOp::Shr
                };
                let amount = Expr::bin(BinOp::And, self.operand(rb), Expr::constant(63));
                // A shift by 32 to 63 leaves nothing.
                let shifted = Expr::Select {
                    cond: Cond::Cs,
                    lhs: Box::new(amount.clone()),
                    rhs: Box::new(Expr::constant(32)),
                    then: Box::new(Expr::constant(0)),
                    els: Box::new(Expr::bin(op, value, amount)),
                };
                self.write(ra, shifted);
            }
            Shift::RightAlgebraic | Shift::RightAlgebraicImmediate => {
                let signed = sign_extend(value.clone(), 4);
                let (result, lost) = if shift == Shift::RightAlgebraicImmediate {
                    let amount = u64::from(rb);
                    (
                        Expr::bin(BinOp::Sar, signed, Expr::constant(amount)),
                        Expr::bin(BinOp::And, value.clone(), Expr::constant((1 << amount) - 1)),
                    )
                } else {
                    let amount = Expr::bin(BinOp::And, self.operand(rb), Expr::constant(63));
                    let held = self.hold(amount);
                    let amount = Expr::Select {
                        cond: Cond::Cs,
                        lhs: Box::new(held.clone()),
                        rhs: Box::new(Expr::constant(32)),
                        then: Box::new(Expr::constant(31)),
                        els: Box::new(held.clone()),
                    };
                    let below = Expr::bin(
                        BinOp::Sub,
                        Expr::bin(BinOp::Shl, Expr::constant(1), held),
                        Expr::constant(1),
                    );
                    (
                        Expr::bin(BinOp::Sar, signed, amount),
                        Expr::bin(BinOp::And, value.clone(), below),
                    )
                };
                // The carry: a negative value lost one bits.
                let carried = Expr::bin(
                    BinOp::And,
                    Expr::truth(
                        Cond::Ne,
                        Expr::bin(BinOp::And, value, Expr::constant(SIGN)),
                        Expr::constant(0),
                    ),
                    Expr::truth(Cond::Ne, lost, Expr::constant(0)),
                );
                let held = self.hold_in(1, carried);
                self.write(ra, result);
                self.assign(CA, held);
            }
            _ => return,
        }
        if instruction.record() {
            self.record(ra);
        }
    }

    fn load_store(&mut self, instruction: &Instruction, pc: u64) {
        let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let address = |lifter: &Self, indexed: bool| {
            if indexed {
                lifter.indexed_address(ra, rb)
            } else {
                lifter.address(ra, instruction.displacement())
            }
        };
        match instruction.op {
            Op::Load {
                bytes,
                signed,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                let value = Expr::Load {
                    addr: Box::new(addr.clone()),
                    width: bytes,
                    signed: signed && bytes < 4,
                };
                self.write(rt, value);
                if update {
                    self.write(ra, addr);
                }
            }
            Op::Store {
                bytes,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                // Opening a frame stores the caller's stack pointer at its
                // bottom, a link for walking the stack that C code does not
                // read: the frame is opened without it.
                let links = update && rt == 1 && ra == 1 && bytes == 4;
                if !links {
                    self.out.stmts.push(Stmt::Store {
                        addr: addr.clone(),
                        value: self.operand(rt),
                        width: bytes,
                        at: None,
                    });
                }
                if update {
                    self.write(ra, addr);
                }
            }
            Op::LoadReversed { bytes } => {
                let value = Expr::Load {
                    addr: Box::new(self.indexed_address(ra, rb)),
                    width: bytes,
                    signed: false,
                };
                self.write(rt, super::reverse_bytes(value, bytes * 8, bytes));
            }
            Op::StoreReversed { bytes } => {
                let value = super::reverse_bytes(self.operand(rt), bytes * 8, bytes);
                self.out.stmts.push(Stmt::Store {
                    addr: self.indexed_address(ra, rb),
                    value,
                    width: bytes,
                    at: None,
                });
            }
            Op::LoadMultiple | Op::StoreMultiple => {
                let offset = instruction.displacement();
                let load = instruction.op == Op::LoadMultiple;
                // The base is read before any register is loaded.
                let base = if load && ra >= rt {
                    let held = self.hold(self.address(ra, offset));
                    Some(held)
                } else {
                    None
                };
                for (position, register) in (rt..32).enumerate() {
                    let at = offset + 4 * position as i64;
                    let addr = match &base {
                        Some(base) => low(offset_by(base.clone(), at - offset)),
                        None => self.address(ra, at),
                    };
                    if load {
                        let value = Expr::Load {
                            addr: Box::new(addr),
                            width: 4,
                            signed: false,
                        };
                        self.write(register, value);
                    } else {
                        self.out.stmts.push(Stmt::Store {
                            addr,
                            value: self.operand(register),
                            width: 4,
                            at: None,
                        });
                    }
                }
            }
            Op::FloatLoad {
                double,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                let value = Expr::Load {
                    addr: Box::new(addr.clone()),
                    width: if double { 8 } else { 4 },
                    signed: false,
                };
                if double {
                    self.write_float(rt, value);
                } else {
                    let kept = self.write_single(rt, value);
                    self.kept |= kept;
                }
                if update {
                    self.write(ra, addr);
                }
            }
            Op::FloatStore {
                double,
                update,
                indexed,
            } => {
                let addr = address(self, indexed);
                let value = if double {
                    Self::float(rt)
                } else {
                    self.single(rt)
                };
                self.out.stmts.push(Stmt::Store {
                    addr: addr.clone(),
                    value,
                    width: if double { 8 } else { 4 },
                    at: None,
                });
                if update {
                    self.write(ra, addr);
                }
            }
            Op::StoreFloatWord => {
                self.out.stmts.push(Stmt::Store {
                    addr: self.indexed_address(ra, rb),
                    value: low(Self::float(rt)),
                    width: 4,
                    at: None,
                });
            }
            Op::LoadReserved { bytes } => {
                let output = RegRef {
                    index: RESERVED,
                    width: 64,
                };
                self.out.stmts.push(Stmt::Machine {
                    at: None,
                    instruction: MachineInstruction::ArmExclusive {
                        load: true,
                        width: bytes,
                        pair: false,
                        ordered: false,
                    },
                    inputs: vec![self.indexed_address(ra, rb)],
                    outputs: vec![output],
                });
                self.write(rt, Expr::reg(output.index, 64));
            }
            Op::StoreConditional { bytes } => {
                let output = RegRef {
                    index: RESERVED,
                    width: 64,
                };
                self.out.stmts.push(Stmt::Machine {
                    at: None,
                    instruction: MachineInstruction::ArmExclusive {
                        load: false,
                        width: bytes,
                        pair: false,
                        ordered: false,
                    },
                    inputs: vec![self.indexed_address(ra, rb), self.operand(rt)],
                    outputs: vec![output],
                });
                // The store succeeded where the status is zero.
                self.set_bit(0, Expr::constant(0));
                self.set_bit(1, Expr::constant(0));
                self.set_bit(
                    2,
                    Expr::truth(Cond::Eq, Expr::reg(output.index, 64), Expr::constant(0)),
                );
                self.set_bit(3, Expr::reg(SO, 64));
            }
            _ => self.unsupported(instruction, pc, Vec::new()),
        }
    }

    fn float_op(&mut self, instruction: &Instruction, pc: u64) {
        let (rt, ra, rb, rc) = (
            instruction.rt(),
            instruction.ra(),
            instruction.rb(),
            instruction.rc(),
        );
        match instruction.op {
            Op::Float { op, single } => {
                let p = precision(single);
                let operand = |register: u8| {
                    if single {
                        self.single(register)
                    } else {
                        Self::float(register)
                    }
                };
                let arithmetic = |operation, args| apply(operation, args);
                let value = match op {
                    FloatArith::Add => {
                        arithmetic(Operation::FloatAdd(p), vec![operand(ra), operand(rb)])
                    }
                    FloatArith::Subtract => {
                        arithmetic(Operation::FloatSub(p), vec![operand(ra), operand(rb)])
                    }
                    FloatArith::Multiply => {
                        arithmetic(Operation::FloatMul(p), vec![operand(ra), operand(rc)])
                    }
                    FloatArith::Divide => {
                        arithmetic(Operation::FloatDiv(p), vec![operand(ra), operand(rb)])
                    }
                    FloatArith::SquareRoot => {
                        arithmetic(Operation::FloatSqrt(p), vec![operand(rb)])
                    }
                    FloatArith::MultiplyAdd
                    | FloatArith::MultiplySubtract
                    | FloatArith::NegativeMultiplyAdd
                    | FloatArith::NegativeMultiplySubtract => {
                        let addend = match op {
                            FloatArith::MultiplyAdd | FloatArith::NegativeMultiplyAdd => {
                                operand(rb)
                            }
                            _ => apply(Operation::FloatNegate(p), vec![operand(rb)]),
                        };
                        let fused = apply(
                            Operation::FloatMulAdd(p),
                            vec![operand(ra), operand(rc), addend],
                        );
                        match op {
                            FloatArith::NegativeMultiplyAdd
                            | FloatArith::NegativeMultiplySubtract => {
                                apply(Operation::FloatNegate(p), vec![fused])
                            }
                            _ => fused,
                        }
                    }
                    FloatArith::Select => {
                        let positive = apply(
                            Operation::FloatLessEqual(Precision::Double),
                            vec![Expr::constant(0), Self::float(ra)],
                        );
                        Expr::Select {
                            cond: Cond::Ne,
                            lhs: Box::new(positive),
                            rhs: Box::new(Expr::constant(0)),
                            then: Box::new(Self::float(rc)),
                            els: Box::new(Self::float(rb)),
                        }
                    }
                    FloatArith::Reciprocal | FloatArith::ReciprocalSquareRoot => {
                        self.unsupported(instruction, pc, vec![F0 + u16::from(rt)]);
                        return;
                    }
                };
                if single {
                    let kept = self.write_single(rt, value);
                    self.kept |= kept;
                } else {
                    self.write_float(rt, value);
                }
            }
            Op::FloatUnary(op) => {
                let value = Self::float(rb);
                let p = Precision::Double;
                let value = match op {
                    FloatUnary::Move => value,
                    FloatUnary::Negate => apply(Operation::FloatNegate(p), vec![value]),
                    FloatUnary::Absolute => apply(Operation::FloatAbs(p), vec![value]),
                    FloatUnary::NegativeAbsolute => apply(
                        Operation::FloatNegate(p),
                        vec![apply(Operation::FloatAbs(p), vec![value])],
                    ),
                    FloatUnary::RoundToSingle => {
                        let value = self.single(rb);
                        let kept = self.write_single(rt, value);
                        self.kept |= kept;
                        return;
                    }
                };
                self.write_float(rt, value);
            }
            Op::FloatToInteger {
                double: false,
                toward_zero,
            } => {
                let source = Self::float(rb);
                let converted = apply(
                    Operation::FloatToInt {
                        signed: true,
                        bits: 32,
                        from: Precision::Double,
                        saturating: true,
                        rounding: if toward_zero {
                            vlk_ir::ir::Rounding::TowardZero
                        } else {
                            vlk_ir::ir::Rounding::NearestEven
                        },
                    },
                    vec![source.clone()],
                );
                // A NaN converts to the least word.
                let value = Expr::Select {
                    cond: Cond::Ne,
                    lhs: Box::new(apply(
                        Operation::FloatUnordered(Precision::Double),
                        vec![source.clone(), source],
                    )),
                    rhs: Box::new(Expr::constant(0)),
                    then: Box::new(Expr::constant(SIGN)),
                    els: Box::new(low(converted)),
                };
                self.write_float(rt, value);
            }
            Op::FloatCompare { .. } => {
                let (a, b) = (Self::float(ra), Self::float(rb));
                let p = Precision::Double;
                let field = instruction.field_written() * 4;
                let test =
                    |operation, x: &Expr, y: &Expr| apply(operation, vec![x.clone(), y.clone()]);
                self.set_bit(field, test(Operation::FloatLess(p), &a, &b));
                self.set_bit(field + 1, test(Operation::FloatLess(p), &b, &a));
                self.set_bit(field + 2, test(Operation::FloatEqual(p), &a, &b));
                self.set_bit(field + 3, test(Operation::FloatUnordered(p), &a, &b));
            }
            _ => {
                let writes = match instruction.op {
                    Op::MoveFromFloatStatus => vec![F0 + u16::from(rt)],
                    _ => Vec::new(),
                };
                self.unsupported(instruction, pc, writes);
                return;
            }
        }
        if instruction.record() {
            // A recording float instruction copies exception bits of the
            // status register into cr1, which is not followed.
            self.unsupported(instruction, pc, (4..8).map(condition).collect());
        }
    }

    fn condition_op(&mut self, instruction: &Instruction) {
        let (bt, ba, bb) = (instruction.rt(), instruction.ra(), instruction.rb());
        match instruction.op {
            Op::ConditionLogical(op) => {
                let (a, b) = (self.bit(ba), self.bit(bb));
                let value = match op {
                    ConditionLogic::And => Expr::bin(BinOp::And, a, b),
                    ConditionLogic::AndComplement => Expr::bin(BinOp::And, a, not(b)),
                    ConditionLogic::Or => Expr::bin(BinOp::Or, a, b),
                    ConditionLogic::OrComplement => Expr::bin(BinOp::Or, a, not(b)),
                    ConditionLogic::Xor if ba == bb => Expr::constant(0),
                    ConditionLogic::Xor => Expr::bin(BinOp::Xor, a, b),
                    ConditionLogic::Nand => not(Expr::bin(BinOp::And, a, b)),
                    ConditionLogic::Nor => not(Expr::bin(BinOp::Or, a, b)),
                    ConditionLogic::Equivalent if ba == bb => Expr::constant(1),
                    ConditionLogic::Equivalent => not(Expr::bin(BinOp::Xor, a, b)),
                };
                self.set_bit(bt, value);
            }
            Op::MoveConditionField => {
                let (to, from) = (
                    instruction.field_written() * 4,
                    instruction.field_read() * 4,
                );
                let values: Vec<Expr> = (0..4).map(|bit| self.bit(from + bit)).collect();
                let held: Vec<Expr> = values
                    .into_iter()
                    .enumerate()
                    .map(|(bit, value)| {
                        let index = FIELD + bit as u16;
                        self.assign(index, value);
                        Expr::reg(index, 64)
                    })
                    .collect();
                for (bit, value) in held.into_iter().enumerate() {
                    self.set_bit(to + bit as u8, value);
                }
            }
            Op::MoveFromCondition => {
                let fields = copied_fields(instruction);
                let value = (0..32u8)
                    .filter(|bit| fields & (0x80 >> (bit / 4)) != 0)
                    .map(|bit| {
                        Expr::bin(
                            BinOp::Shl,
                            self.bit(bit),
                            Expr::constant(u64::from(31 - bit)),
                        )
                    })
                    .reduce(|all, bit| Expr::bin(BinOp::Or, all, bit))
                    .unwrap_or(Expr::constant(0));
                self.write(bt, value);
            }
            Op::MoveToCondition => {
                let fields = instruction.field_mask();
                let value = self.operand(bt);
                for bit in (0..32u8).filter(|bit| fields & (0x80 >> (bit / 4)) != 0) {
                    let set = Expr::bin(
                        BinOp::And,
                        Expr::bin(
                            BinOp::Shr,
                            value.clone(),
                            Expr::constant(u64::from(31 - bit)),
                        ),
                        Expr::constant(1),
                    );
                    self.set_bit(bit, set);
                }
            }
            _ => {}
        }
    }

    fn instruction(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
        let simm = instruction.signed_immediate();
        let uimm = instruction.unsigned_immediate();
        match instruction.op {
            Op::AddImmediate { shifted } => {
                let amount = if shifted { simm << 16 } else { simm };
                let value = match self.base(ra) {
                    None => Expr::constant(amount as u64 & WORD),
                    Some(value @ Expr::Reg { width: 64, .. }) => {
                        Expr::bin(BinOp::Add, value, Expr::constant(amount as u64))
                    }
                    Some(value) => offset_by(value, amount),
                };
                self.write(rt, value);
            }
            Op::AddImmediateCarrying { record } => {
                let a = self.operand(ra);
                let carried =
                    Expr::truth(Cond::Hi, a.clone(), Expr::constant(!(simm as u64) & WORD));
                let held = self.hold(carried);
                self.write(rt, offset_by(a, simm));
                self.assign(CA, held);
                if record {
                    self.record(rt);
                }
            }
            Op::SubtractFromImmediate => {
                let a = self.operand(ra);
                let b = Expr::constant(simm as u64 & WORD);
                let carried = Expr::truth(Cond::Cs, b.clone(), a.clone());
                let held = self.hold(carried);
                self.write(rt, Expr::bin(BinOp::Sub, b, a));
                self.assign(CA, held);
            }
            Op::MultiplyImmediate => {
                let value = Expr::bin(BinOp::Mul, self.operand(ra), Expr::constant(simm as u64));
                self.write(rt, value);
            }
            Op::Compare { signed, immediate } => {
                if instruction.compares_doublewords() {
                    self.unsupported(instruction, pc, Vec::new());
                    return false;
                }
                let a = self.operand(ra);
                let b = match (immediate, signed) {
                    (false, _) => self.operand(rb),
                    (true, true) => Expr::constant(simm as u64 & WORD),
                    (true, false) => Expr::constant(uimm),
                };
                self.compare(instruction.field_written(), a, b, signed);
            }
            Op::Trap { immediate, double } => {
                if double {
                    self.unsupported(instruction, pc, Vec::new());
                    return false;
                }
                let a = self.operand(ra);
                let b = if immediate {
                    Expr::constant(simm as u64 & WORD)
                } else {
                    self.operand(rb)
                };
                let to = rt;
                if to & 0x1c == 0x1c || to & 0x03 == 0x03 || to == 31 {
                    // Always: less, greater and equal, or below and above.
                    self.out.stmts.push(Stmt::Trap { at: None });
                    return true;
                }
                let tests: Vec<Expr> = [
                    (0x10, Cond::Lt),
                    (0x08, Cond::Gt),
                    (0x04, Cond::Eq),
                    (0x02, Cond::Cc),
                    (0x01, Cond::Hi),
                ]
                .into_iter()
                .filter(|(bit, _)| to & bit != 0)
                .map(|(_, cond)| Expr::truth(cond, a.clone(), b.clone()))
                .collect();
                let Some(test) = tests
                    .into_iter()
                    .reduce(|all, test| Expr::bin(BinOp::Or, all, test))
                else {
                    return false;
                };
                self.branch_to(
                    pc,
                    (Cond::Ne, test, Expr::constant(0)),
                    Stmt::Trap { at: None },
                );
                return true;
            }
            Op::LogicalImmediate { op, shifted } => {
                let amount = if shifted { uimm << 16 } else { uimm };
                let value = self.operand(rt);
                let result = match op {
                    Logic::Or if amount == 0 => value,
                    Logic::Or => Expr::bin(BinOp::Or, value, Expr::constant(amount)),
                    Logic::Xor => Expr::bin(BinOp::Xor, value, Expr::constant(amount)),
                    _ => Expr::bin(BinOp::And, value, Expr::constant(amount)),
                };
                if op == Logic::Or && amount == 0 && ra == rt {
                    return false;
                }
                let result = match (op, self.read(rt)) {
                    (Logic::Or, frame @ Expr::Reg { width: 64, .. }) if amount == 0 => frame,
                    _ => result,
                };
                self.write(ra, result);
                if op == Logic::And {
                    self.record(ra);
                }
            }
            Op::Arith(op) => self.arith(op, instruction),
            Op::Logical(op) => {
                let (a, b) = (self.operand(rt), self.operand(rb));
                let ones = Expr::constant(WORD);
                let complement = |value: Expr| Expr::bin(BinOp::Xor, value, ones.clone());
                let value = match op {
                    // mr keeps a frame address whole.
                    Logic::Or if rt == rb => self.read(rt),
                    Logic::And => Expr::bin(BinOp::And, a, b),
                    Logic::AndComplement => Expr::bin(BinOp::And, a, complement(b)),
                    Logic::Or => Expr::bin(BinOp::Or, a, b),
                    Logic::OrComplement => Expr::bin(BinOp::Or, a, complement(b)),
                    Logic::Xor => Expr::bin(BinOp::Xor, a, b),
                    Logic::Nand => complement(Expr::bin(BinOp::And, a, b)),
                    Logic::Nor => complement(Expr::bin(BinOp::Or, a, b)),
                    Logic::Equivalent => complement(Expr::bin(BinOp::Xor, a, b)),
                };
                self.write(ra, value);
                if instruction.record() {
                    self.record(ra);
                }
            }
            Op::Shift(shift) => self.shift(shift, instruction),
            Op::Extend(bytes) => {
                let value = sign_extend(self.operand(rt), bytes);
                self.write(ra, value);
                if instruction.record() {
                    self.record(ra);
                }
            }
            Op::CountLeadingZeros { double: false } => {
                let value = apply(Operation::CountLeadingZeros(32), vec![self.operand(rt)]);
                self.write(ra, value);
                if instruction.record() {
                    self.record(ra);
                }
            }
            Op::Rotate(rotate) => self.rotate(rotate, instruction),
            Op::Load { .. }
            | Op::Store { .. }
            | Op::LoadReversed { .. }
            | Op::StoreReversed { .. }
            | Op::LoadMultiple
            | Op::StoreMultiple
            | Op::LoadReserved { .. }
            | Op::StoreConditional { .. }
            | Op::FloatLoad { .. }
            | Op::FloatStore { .. }
            | Op::StoreFloatWord => self.load_store(instruction, pc),
            Op::Branch | Op::BranchConditional | Op::BranchToLink | Op::BranchToCount => {
                return self.branch(instruction, pc);
            }
            Op::ConditionLogical(_)
            | Op::MoveConditionField
            | Op::MoveFromCondition
            | Op::MoveToCondition => self.condition_op(instruction),
            Op::MoveFromSpecial => match instruction.special() {
                decode::LR => self.write(rt, Expr::reg(LR, 32)),
                decode::CTR => self.write(rt, Expr::reg(CTR, 32)),
                _ => self.unsupported(instruction, pc, vec![slot(rt)]),
            },
            Op::MoveToSpecial => match instruction.special() {
                decode::LR => self.assign(LR, self.operand(rt)),
                decode::CTR => self.assign(CTR, self.operand(rt)),
                // The overflow bit and the byte count are not followed.
                decode::XER => {
                    let value = self.operand(rt);
                    let bit = |shift: u64| {
                        Expr::bin(
                            BinOp::And,
                            Expr::bin(BinOp::Shr, value.clone(), Expr::constant(shift)),
                            Expr::constant(1),
                        )
                    };
                    self.assign(CA, bit(29));
                    self.assign(SO, bit(31));
                }
                _ => self.unsupported(instruction, pc, vec![CA, SO]),
            },
            Op::SystemCall => {
                self.out.stmts.push(Stmt::Call {
                    kind: CallKind::Syscall,
                    target: None,
                    through: None,
                    convention: Convention::SyscallPowerPc,
                    args: None,
                    floats_named: true,
                    abi: None,
                    clobbers: None,
                    outputs: vlk_ir::ir::fallback_call_outputs(Convention::SyscallPowerPc, None),
                    via: None,
                    at: None,
                });
            }
            Op::Barrier(Barrier::Sync | Barrier::InstructionSync | Barrier::EnforceOrder)
            | Op::CacheHint => {}
            Op::Select => {
                let first = match self.base(ra) {
                    None => Expr::constant(0),
                    Some(_) => self.operand(ra),
                };
                let value = Expr::Select {
                    cond: Cond::Ne,
                    lhs: Box::new(self.bit(instruction.rc())),
                    rhs: Box::new(Expr::constant(0)),
                    then: Box::new(first),
                    els: Box::new(self.operand(rb)),
                };
                self.write(rt, value);
            }
            Op::Float { .. }
            | Op::FloatUnary(_)
            | Op::FloatToInteger { .. }
            | Op::IntegerToFloat
            | Op::FloatCompare { .. }
            | Op::MoveFromFloatStatus
            | Op::MoveToFloatStatus
            | Op::MoveToFloatStatusBit { .. }
            | Op::MoveToFloatStatusImmediate => self.float_op(instruction, pc),
            Op::CountLeadingZeros { double: true } => {
                self.unsupported(instruction, pc, vec![slot(ra)]);
            }
        }
        false
    }
}

/// `value` rotated left by `amount` within 32 bits, where only the bits of
/// `bits` are kept: a shift alone when they all come from one side.
fn rotated_word(value: Expr, amount: u8, bits: u64) -> Expr {
    let amount = u64::from(amount & 31);
    if amount == 0 {
        return value;
    }
    let shifted_in = (1u64 << amount) - 1;
    if bits & shifted_in == 0 {
        return Expr::bin(BinOp::Shl, value, Expr::constant(amount));
    }
    if bits & !shifted_in & WORD == 0 {
        return Expr::bin(BinOp::Shr, value, Expr::constant(32 - amount));
    }
    low(super::rotate(value, Expr::constant(amount), 32, false))
}

/// `value` with only `bits` kept, leaving out a mask the value already
/// fits.
fn masked(value: Expr, bits: u64) -> Expr {
    let fits = match &value {
        Expr::Bin {
            op: BinOp::Shr,
            rhs,
            ..
        } => matches!(rhs.as_ref(), Expr::Const(amount) if *amount < 32 && WORD >> amount == bits),
        Expr::Bin {
            op: BinOp::Shl,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Const(amount) if *amount < 32 && (WORD << amount) & WORD == bits)
        }
        _ => bits == WORD,
    };
    if fits {
        value
    } else {
        Expr::bin(BinOp::And, value, Expr::constant(bits))
    }
}

pub(super) fn decode(bytes: &[u8], addr: u64) -> (Vec<Decoded<Instruction>>, Option<String>) {
    let mut decoded = Vec::new();
    for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let pc = addr.wrapping_add(index as u64 * 4);
        let Some(instruction) = decode::decode(u32::from_be_bytes(*word), false) else {
            return (
                decoded,
                Some(format!("undecodable instruction at 0x{pc:x}")),
            );
        };
        decoded.push(Decoded {
            pc,
            next: pc.wrapping_add(4),
            instruction,
        });
    }
    (decoded, None)
}

impl Machine for Lifter<'_> {
    type Instruction = Instruction;

    fn out(&mut self) -> &mut super::Emitter {
        &mut self.out
    }

    fn branch_target(&self, instruction: &Instruction, pc: u64) -> Option<u64> {
        if instruction.op == Op::Branch
            && !instruction.record()
            && let Some(target) = self.relocated(pc)
        {
            return Some(target);
        }
        branch_target(instruction, pc)
    }

    fn step(&mut self, instruction: &Instruction, pc: u64) -> bool {
        let copied = self.copied.take().filter(|(at, register, _)| {
            at.wrapping_add(4) == pc
                && *register == instruction.rt()
                && matches!(self.out.stmts.last(),
                    Some(Stmt::Assign { dest, .. }) if dest.index == slot(*register))
        });
        if instruction.op == Op::Rotate(Rotate::WordImmediateMask)
            && let Some((_, _, fields)) = copied
        {
            self.condition_bits(instruction, fields);
            return false;
        }
        // The return address is saved in the caller's frame for the
        // unwinder; a return does not read it back from there.
        if matches!(
            instruction.op,
            Op::Store {
                bytes: 4,
                indexed: false,
                ..
            }
        ) && self.link == Some(instruction.rt())
            && instruction.ra() == 1
            && instruction.displacement() >= 0
        {
            return false;
        }
        let from = self.out.stmts.len();
        self.kept = 0;
        let ends = self.instruction(instruction, pc);
        for stmt in &self.out.stmts[from.min(self.out.stmts.len())..] {
            for written in vlk_ir::ir::visit::statement_writes(stmt) {
                if let Some(register) = written.checked_sub(F0).filter(|register| *register < 32) {
                    self.singles &= !(1 << register);
                }
            }
        }
        self.singles |= self.kept;
        if ends {
            self.singles = 0;
        }
        if instruction.op == Op::MoveFromCondition {
            self.copied = Some((pc, instruction.rt(), copied_fields(instruction)));
        }
        if let Some(link) = self.link
            && (ends
                || self.out.stmts[from.min(self.out.stmts.len())..]
                    .iter()
                    .any(|stmt| vlk_ir::ir::visit::statement_writes(stmt).contains(&slot(link))))
        {
            self.link = None;
        }
        if instruction.op == Op::MoveFromSpecial && instruction.special() == decode::LR {
            self.link = Some(instruction.rt());
        }
        ends
    }

    fn enter_block(&mut self) {
        self.singles = 0;
    }

    fn take_extra_blocks(&mut self) -> Vec<(Block, Option<super::flags::Flags>)> {
        std::mem::take(&mut self.extra)
    }

    fn rules(&self) -> Rules {
        Rules {
            at_entry: Known::default(),
            // r30 holds the table of addresses position-independent code
            // reads, once its entry code sets it.
            fixed: &[27],
            frame: &[SP, R31],
            saved: &[
                11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, R31,
            ],
            folds: true,
            calls_through_registers: false,
        }
    }
}

#[cfg(test)]
mod tests;
