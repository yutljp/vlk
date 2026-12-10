//! Integer instructions on the byte and halfword lanes of general registers,
//! saturation, and multiplies of halfwords.
//!
//! The four GE flags live in one slot as a mask, each byte all ones where
//! its flag is set, which is how SEL uses them. The sticky Q flag is not
//! kept: nothing lifted reads it.

use std::fmt;

use super::Lifter;
use super::simd::{Op, lanes};
use crate::lift::Write;
use crate::lift::lanes::{complement, lanewise, replicated};
use vlk_arch::arch::arm32::GE;
use vlk_ir::ir::{BinOp, Cond, Expr, LaneOp, RegRef, Stmt};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Arithmetic {
    /// Wrapping lanes that set the GE flags.
    Modular,
    Saturating,
    /// Half the exact sum or difference, rounded down.
    Halving,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Step {
    Add,
    Subtract,
}

/// The lanes of a parallel addition or subtraction: low and high halfword,
/// or the four bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::lift) enum Parallel {
    Add16,
    /// The low halfword takes a difference and the high one a sum, each
    /// with the other halfword of the second source.
    AddSubtractExchange,
    SubtractAddExchange,
    Subtract16,
    Add8,
    Subtract8,
}

#[derive(Clone, Copy)]
pub(in crate::lift) enum Instruction {
    Parallel {
        op: Parallel,
        arithmetic: Arithmetic,
        signed: bool,
        d: u8,
        n: u8,
        m: u8,
    },
    /// Each byte from the first source where its GE flag is set, and from
    /// the second where it is clear.
    Select { d: u8, n: u8, m: u8 },
    /// The shifted source held to `bits` bits, signed or unsigned.
    Saturate {
        signed: bool,
        bits: u8,
        d: u8,
        n: u8,
        arithmetic_shift: bool,
        amount: u8,
    },
    /// Each halfword held to `bits` bits.
    Saturate16 {
        signed: bool,
        bits: u8,
        d: u8,
        n: u8,
    },
    /// `m` plus or minus `n`, or twice `n`, saturated to 32 bits.
    SaturatingArithmetic {
        subtract: bool,
        double: bool,
        d: u8,
        m: u8,
        n: u8,
    },
    /// A halfword of `n` times a halfword of `m`, plus `a` when there is one.
    MultiplyHalves {
        d: u8,
        n: u8,
        m: u8,
        a: Option<u8>,
        n_top: bool,
        m_top: bool,
    },
    /// Bits 47 to 16 of `n` times a halfword of `m`, plus `a`.
    MultiplyWord {
        d: u8,
        n: u8,
        m: u8,
        a: Option<u8>,
        m_top: bool,
    },
    /// The product of halfwords added to the 64-bit `high:low`.
    MultiplyHalvesLong {
        low: u8,
        high: u8,
        n: u8,
        m: u8,
        n_top: bool,
        m_top: bool,
    },
}

pub(super) fn decode(word: u32, thumb: bool) -> Option<Instruction> {
    let instruction = if thumb {
        decode_thumb(word)
    } else if word >> 28 == 15 {
        None
    } else {
        decode_arm(word)
    }?;
    let registers = instruction.registers();
    let forbidden = |register: &u8| *register == 15 || (thumb && *register == 13);
    if registers.iter().any(forbidden) {
        return None;
    }
    if let Instruction::MultiplyHalvesLong { low, high, .. } = instruction
        && low == high
    {
        return None;
    }
    Some(instruction)
}

fn register(word: u32, shift: u32) -> u8 {
    ((word >> shift) & 15) as u8
}

fn parallel(op: u32) -> Option<Parallel> {
    Some(match op {
        0 => Parallel::Add16,
        1 => Parallel::AddSubtractExchange,
        2 => Parallel::SubtractAddExchange,
        3 => Parallel::Subtract16,
        4 => Parallel::Add8,
        7 => Parallel::Subtract8,
        _ => return None,
    })
}

/// The arithmetic and signedness of a parallel addition's prefix: S, Q,
/// SH, U, UQ or UH.
fn prefix(signed: bool, kind: u32) -> Option<(Arithmetic, bool)> {
    let arithmetic = match kind {
        0 => Arithmetic::Modular,
        1 => Arithmetic::Saturating,
        2 => Arithmetic::Halving,
        _ => return None,
    };
    Some((arithmetic, signed))
}

fn decode_arm(word: u32) -> Option<Instruction> {
    let (d, n, m) = (register(word, 12), register(word, 16), register(word, 0));
    if word & 0x0f80_0f10 == 0x0600_0f10 {
        let kind = (word >> 20) & 7;
        let (arithmetic, signed) = prefix(kind & 4 == 0, (kind & 3).checked_sub(1)?)?;
        return Some(Instruction::Parallel {
            op: parallel((word >> 5) & 7)?,
            arithmetic,
            signed,
            d,
            n,
            m,
        });
    }
    if word & 0x0ff0_0ff0 == 0x0680_0fb0 {
        return Some(Instruction::Select { d, n, m });
    }
    if word & 0x0fa0_0030 == 0x06a0_0010 {
        let signed = word & (1 << 22) == 0;
        let saturate = ((word >> 16) & 31) as u8;
        let amount = ((word >> 7) & 31) as u8;
        let arithmetic_shift = word & (1 << 6) != 0;
        return Some(Instruction::Saturate {
            signed,
            bits: saturate + u8::from(signed),
            d,
            n: m,
            arithmetic_shift,
            amount: if arithmetic_shift && amount == 0 {
                32
            } else {
                amount
            },
        });
    }
    if word & 0x0fb0_0ff0 == 0x06a0_0f30 {
        let signed = word & (1 << 22) == 0;
        return Some(Instruction::Saturate16 {
            signed,
            bits: ((word >> 16) & 15) as u8 + u8::from(signed),
            d,
            n: m,
        });
    }
    if word & 0x0f90_0ff0 == 0x0100_0050 {
        return Some(Instruction::SaturatingArithmetic {
            subtract: word & (1 << 21) != 0,
            double: word & (1 << 22) != 0,
            d,
            m,
            n,
        });
    }
    if word & 0x0f90_0090 == 0x0100_0080 {
        // Here the destination is in bits 19 to 16 and the addend in bits
        // 15 to 12, which a multiply without one leaves zero.
        let (d, a, m, n) = (
            register(word, 16),
            register(word, 12),
            register(word, 8),
            register(word, 0),
        );
        let (n_top, m_top) = (word & (1 << 5) != 0, word & (1 << 6) != 0);
        let without = |a: u8| (a == 0).then_some(None);
        return match (word >> 21) & 3 {
            0 => Some(Instruction::MultiplyHalves {
                d,
                n,
                m,
                a: Some(a),
                n_top,
                m_top,
            }),
            1 => Some(Instruction::MultiplyWord {
                d,
                n,
                m,
                a: if n_top { without(a)? } else { Some(a) },
                m_top,
            }),
            2 => Some(Instruction::MultiplyHalvesLong {
                low: a,
                high: d,
                n,
                m,
                n_top,
                m_top,
            }),
            _ => Some(Instruction::MultiplyHalves {
                d,
                n,
                m,
                a: without(a)?,
                n_top,
                m_top,
            }),
        };
    }
    None
}

fn decode_thumb(word: u32) -> Option<Instruction> {
    let (n, d, m) = (register(word, 16), register(word, 8), register(word, 0));
    if word & 0xff80_f080 == 0xfa80_f000 {
        let op = match (word >> 20) & 7 {
            1 => Parallel::Add16,
            2 => Parallel::AddSubtractExchange,
            6 => Parallel::SubtractAddExchange,
            5 => Parallel::Subtract16,
            0 => Parallel::Add8,
            4 => Parallel::Subtract8,
            _ => return None,
        };
        let (arithmetic, signed) = prefix(word & (1 << 6) == 0, (word >> 4) & 3)?;
        return Some(Instruction::Parallel {
            op,
            arithmetic,
            signed,
            d,
            n,
            m,
        });
    }
    if word & 0xfff0_f0f0 == 0xfaa0_f080 {
        return Some(Instruction::Select { d, n, m });
    }
    if word & 0xff50_8020 == 0xf300_0000 {
        let signed = word & (1 << 23) == 0;
        let arithmetic_shift = word & (1 << 21) != 0;
        let amount = (((word >> 12) & 7) << 2 | ((word >> 6) & 3)) as u8;
        let saturate = (word & 31) as u8;
        if arithmetic_shift && amount == 0 {
            if word & 0x30 != 0 {
                return None;
            }
            return Some(Instruction::Saturate16 {
                signed,
                bits: saturate + u8::from(signed),
                d,
                n,
            });
        }
        return Some(Instruction::Saturate {
            signed,
            bits: saturate + u8::from(signed),
            d,
            n,
            arithmetic_shift,
            amount,
        });
    }
    if word & 0xfff0_f0c0 == 0xfa80_f080 {
        return Some(Instruction::SaturatingArithmetic {
            subtract: word & (1 << 5) != 0,
            double: word & (1 << 4) != 0,
            d,
            m,
            n,
        });
    }
    let a = register(word, 12);
    let addend = (a != 15).then_some(a);
    let (n_top, m_top) = (word & (1 << 5) != 0, word & (1 << 4) != 0);
    if word & 0xfff0_00c0 == 0xfb10_0000 {
        return Some(Instruction::MultiplyHalves {
            d,
            n,
            m,
            a: addend,
            n_top,
            m_top,
        });
    }
    if word & 0xfff0_00e0 == 0xfb30_0000 {
        return Some(Instruction::MultiplyWord {
            d,
            n,
            m,
            a: addend,
            m_top,
        });
    }
    if word & 0xfff0_00c0 == 0xfbc0_0080 {
        return Some(Instruction::MultiplyHalvesLong {
            low: a,
            high: d,
            n,
            m,
            n_top,
            m_top,
        });
    }
    None
}

fn read(register: u8) -> Expr {
    Expr::reg(u16::from(register), 32)
}

fn signed_word(value: Expr) -> Expr {
    Expr::SignExtend {
        value: Box::new(value),
        width: 4,
    }
}

fn halfword(register: u8, top: bool) -> Expr {
    let value = if top {
        Expr::bin(BinOp::Shr, read(register), Expr::constant(16))
    } else {
        read(register)
    };
    Expr::SignExtend {
        value: Box::new(value),
        width: 2,
    }
}

fn select(cond: Cond, lhs: Expr, rhs: Expr, then: Expr, els: Expr) -> Expr {
    Expr::Select {
        cond,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        then: Box::new(then),
        els: Box::new(els),
    }
}

/// A 64-bit signed value held between `low` and `high`.
fn clamp(value: Expr, low: i64, high: i64) -> Expr {
    let (low, high) = (Expr::constant(low as u64), Expr::constant(high as u64));
    select(
        Cond::Gt,
        value.clone(),
        high.clone(),
        high,
        select(Cond::Lt, value.clone(), low.clone(), low, value),
    )
}

/// The range of a `bits`-bit integer.
fn range(signed: bool, bits: u8) -> (i64, i64) {
    if signed {
        (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
    } else {
        (0, (1i64 << bits) - 1)
    }
}

fn low_halfword(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::constant(0xffff))
}

fn high_halfword(value: Expr) -> Expr {
    Expr::bin(BinOp::And, value, Expr::constant(0xffff_0000))
}

/// The lane mask where the exact sum or difference of `bits`-bit lanes sets
/// its GE flag: no less than zero when signed, no carry out of an unsigned
/// sum, no borrow from an unsigned difference.
fn greater_equal(step: Step, signed: bool, bits: u8, a: Expr, b: Expr) -> Expr {
    match (step, signed) {
        (Step::Subtract, true) => lanewise(LaneOp::GreaterEqualSigned, bits, a, b),
        (Step::Subtract, false) => lanewise(LaneOp::GreaterEqualUnsigned, bits, a, b),
        // a + b is at least zero exactly when half of it is.
        (Step::Add, true) => lanewise(
            LaneOp::GreaterEqualSigned,
            bits,
            lanes(
                Op::Halving {
                    subtract: false,
                    round: false,
                    signed: true,
                },
                bits,
                a,
                b,
                Expr::constant(0),
            ),
            Expr::constant(0),
        ),
        // a + b carries exactly when a is above the complement of b.
        (Step::Add, false) => lanewise(LaneOp::GreaterUnsigned, bits, a, complement(b)),
    }
}

fn parallel_lanes(arithmetic: Arithmetic, signed: bool, step: Step) -> Op {
    match (arithmetic, step, signed) {
        (Arithmetic::Modular, Step::Add, _) => Op::Lane(LaneOp::Add),
        (Arithmetic::Modular, Step::Subtract, _) => Op::Lane(LaneOp::Sub),
        (Arithmetic::Saturating, Step::Add, true) => Op::Lane(LaneOp::AddSaturatingSigned),
        (Arithmetic::Saturating, Step::Add, false) => Op::Lane(LaneOp::AddSaturatingUnsigned),
        (Arithmetic::Saturating, Step::Subtract, true) => Op::Lane(LaneOp::SubSaturatingSigned),
        (Arithmetic::Saturating, Step::Subtract, false) => Op::Lane(LaneOp::SubSaturatingUnsigned),
        (Arithmetic::Halving, step, signed) => Op::Halving {
            subtract: step == Step::Subtract,
            round: false,
            signed,
        },
    }
}

fn set_ge(lifter: &mut Lifter<'_>, mask: Expr) {
    let value = Expr::bin(BinOp::And, mask, Expr::constant(0xffff_ffff));
    lifter.out.preserve(Write::Register(GE, Some(&value)));
    lifter.out.stmts.push(Stmt::Assign {
        dest: RegRef {
            index: GE,
            width: 64,
        },
        value,
        at: None,
    });
}

impl Instruction {
    fn registers(&self) -> Vec<u8> {
        match *self {
            Self::Parallel { d, n, m, .. } | Self::Select { d, n, m } => vec![d, n, m],
            Self::Saturate { d, n, .. } | Self::Saturate16 { d, n, .. } => vec![d, n],
            Self::SaturatingArithmetic { d, m, n, .. } => vec![d, m, n],
            Self::MultiplyHalves { d, n, m, a, .. } | Self::MultiplyWord { d, n, m, a, .. } => {
                [d, n, m].into_iter().chain(a).collect()
            }
            Self::MultiplyHalvesLong {
                low, high, n, m, ..
            } => vec![low, high, n, m],
        }
    }

    pub(super) fn execute(self, lifter: &mut Lifter<'_>) {
        match self {
            Self::Parallel {
                op,
                arithmetic,
                signed,
                d,
                n,
                m,
            } => {
                let bits = if matches!(op, Parallel::Add8 | Parallel::Subtract8) {
                    8
                } else {
                    16
                };
                let a = read(n);
                let exchanged = matches!(
                    op,
                    Parallel::AddSubtractExchange | Parallel::SubtractAddExchange
                );
                let b = if exchanged {
                    super::super::rotate(read(m), Expr::constant(16), 32, true)
                } else {
                    read(m)
                };
                let compute = |step: Step| {
                    lanes(
                        parallel_lanes(arithmetic, signed, step),
                        bits,
                        a.clone(),
                        b.clone(),
                        Expr::constant(0),
                    )
                };
                let flags = |step: Step| greater_equal(step, signed, bits, a.clone(), b.clone());
                // The low halfword's operation, and the high one's.
                let (low, high) = match op {
                    Parallel::Add16 | Parallel::Add8 => (Step::Add, Step::Add),
                    Parallel::Subtract16 | Parallel::Subtract8 => (Step::Subtract, Step::Subtract),
                    Parallel::AddSubtractExchange => (Step::Subtract, Step::Add),
                    Parallel::SubtractAddExchange => (Step::Add, Step::Subtract),
                };
                let combine = |f: &dyn Fn(Step) -> Expr| {
                    if low == high {
                        f(low)
                    } else {
                        Expr::bin(BinOp::Or, low_halfword(f(low)), high_halfword(f(high)))
                    }
                };
                if arithmetic == Arithmetic::Modular {
                    set_ge(lifter, combine(&flags));
                }
                lifter.assign(d, combine(&compute));
            }
            Self::Select { d, n, m } => {
                let mask = Expr::reg(GE, 32);
                lifter.assign(
                    d,
                    Expr::bin(
                        BinOp::Or,
                        Expr::bin(BinOp::And, read(n), mask.clone()),
                        Expr::bin(BinOp::And, read(m), complement(mask)),
                    ),
                );
            }
            Self::Saturate {
                signed,
                bits,
                d,
                n,
                arithmetic_shift,
                amount,
            } => {
                // The shift is of the 32-bit register, whose result counts
                // as signed.
                let amount = Expr::constant(amount.into());
                let value = match (arithmetic_shift, amount) {
                    (_, Expr::Const(0)) => signed_word(read(n)),
                    (true, amount) => Expr::bin(BinOp::Sar, signed_word(read(n)), amount),
                    (false, amount) => signed_word(Expr::bin(BinOp::Shl, read(n), amount)),
                };
                let (low, high) = range(signed, bits);
                lifter.assign(d, clamp(value, low, high));
            }
            Self::Saturate16 { signed, bits, d, n } => {
                let (low, high) = range(signed, bits);
                let bound = |value: i64| Expr::constant(replicated(value as u64 & 0xffff, 16));
                let value = lanewise(LaneOp::MaxSigned, 16, read(n), bound(low));
                lifter.assign(d, lanewise(LaneOp::MinSigned, 16, value, bound(high)));
            }
            Self::SaturatingArithmetic {
                subtract,
                double,
                d,
                m,
                n,
            } => {
                let (low, high) = range(true, 32);
                let mut operand = signed_word(read(n));
                if double {
                    operand = clamp(Expr::bin(BinOp::Add, operand.clone(), operand), low, high);
                }
                let op = if subtract { BinOp::Sub } else { BinOp::Add };
                let value = Expr::bin(op, signed_word(read(m)), operand);
                lifter.assign(d, clamp(value, low, high));
            }
            Self::MultiplyHalves {
                d,
                n,
                m,
                a,
                n_top,
                m_top,
            } => {
                let mut value = Expr::bin(BinOp::Mul, halfword(n, n_top), halfword(m, m_top));
                if let Some(a) = a {
                    value = Expr::bin(BinOp::Add, value, read(a));
                }
                lifter.assign(d, value);
            }
            Self::MultiplyWord { d, n, m, a, m_top } => {
                let product = Expr::bin(BinOp::Mul, signed_word(read(n)), halfword(m, m_top));
                let mut value = Expr::bin(BinOp::Sar, product, Expr::constant(16));
                if let Some(a) = a {
                    value = Expr::bin(BinOp::Add, value, read(a));
                }
                lifter.assign(d, value);
            }
            Self::MultiplyHalvesLong {
                low,
                high,
                n,
                m,
                n_top,
                m_top,
            } => {
                let product = Expr::bin(BinOp::Mul, halfword(n, n_top), halfword(m, m_top));
                let value = Expr::bin(
                    BinOp::Add,
                    super::super::pairs32::join(read(low), read(high)),
                    product,
                );
                lifter.assign_temp(value);
                let total = Expr::reg(vlk_ir::ir::EXCHANGE, 64);
                lifter.assign(low, total.clone());
                lifter.assign(high, Expr::bin(BinOp::Shr, total, Expr::constant(32)));
            }
        }
    }
}

impl fmt::Display for Instruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let half = |top: bool| if top { 't' } else { 'b' };
        match *self {
            Self::Parallel {
                op,
                arithmetic,
                signed,
                d,
                n,
                m,
            } => {
                let prefix = match (arithmetic, signed) {
                    (Arithmetic::Modular, true) => "s",
                    (Arithmetic::Saturating, true) => "q",
                    (Arithmetic::Halving, true) => "sh",
                    (Arithmetic::Modular, false) => "u",
                    (Arithmetic::Saturating, false) => "uq",
                    (Arithmetic::Halving, false) => "uh",
                };
                let name = match op {
                    Parallel::Add16 => "add16",
                    Parallel::AddSubtractExchange => "asx",
                    Parallel::SubtractAddExchange => "sax",
                    Parallel::Subtract16 => "sub16",
                    Parallel::Add8 => "add8",
                    Parallel::Subtract8 => "sub8",
                };
                write!(f, "{prefix}{name} r{d}, r{n}, r{m}")
            }
            Self::Select { d, n, m } => write!(f, "sel r{d}, r{n}, r{m}"),
            Self::Saturate {
                signed,
                bits,
                d,
                n,
                arithmetic_shift,
                amount,
            } => {
                let name = if signed { "ssat" } else { "usat" };
                let shift = if arithmetic_shift { "asr" } else { "lsl" };
                write!(f, "{name} r{d}, #{bits}, r{n}, {shift} #{amount}")
            }
            Self::Saturate16 { signed, bits, d, n } => {
                let name = if signed { "ssat16" } else { "usat16" };
                write!(f, "{name} r{d}, #{bits}, r{n}")
            }
            Self::SaturatingArithmetic {
                subtract,
                double,
                d,
                m,
                n,
            } => write!(
                f,
                "q{}{} r{d}, r{m}, r{n}",
                if double { "d" } else { "" },
                if subtract { "sub" } else { "add" }
            ),
            Self::MultiplyHalves {
                d,
                n,
                m,
                a,
                n_top,
                m_top,
            } => match a {
                Some(a) => write!(
                    f,
                    "smla{}{} r{d}, r{n}, r{m}, r{a}",
                    half(n_top),
                    half(m_top)
                ),
                None => write!(f, "smul{}{} r{d}, r{n}, r{m}", half(n_top), half(m_top)),
            },
            Self::MultiplyWord { d, n, m, a, m_top } => match a {
                Some(a) => write!(f, "smlaw{} r{d}, r{n}, r{m}, r{a}", half(m_top)),
                None => write!(f, "smulw{} r{d}, r{n}, r{m}", half(m_top)),
            },
            Self::MultiplyHalvesLong {
                low,
                high,
                n,
                m,
                n_top,
                m_top,
            } => write!(
                f,
                "smlal{}{} r{low}, r{high}, r{n}, r{m}",
                half(n_top),
                half(m_top)
            ),
        }
    }
}

#[cfg(test)]
mod smt_tests;
#[cfg(test)]
mod tests;
