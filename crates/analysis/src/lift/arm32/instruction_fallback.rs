use std::fmt;

use yaxpeax_arm::armv7::ConditionCode;

use super::{Lifter, float, media, simd};
use vlk_ir::ir::{BinOp, Expr};
use vlk_loader::loader::ArmMode;

#[derive(Clone, Copy)]
pub enum Instruction {
    Float(float::Instruction),
    Simd(simd::Instruction),
    Media(media::Instruction),
    /// The high word of a signed 64-bit product, rounded when `round`.
    HighMultiply {
        destination: u8,
        left: u8,
        right: u8,
        round: bool,
    },
    Extend {
        destination: u8,
        addend: Option<u8>,
        source: u8,
        rotation: u8,
        width: u8,
        signed: bool,
    },
    Divide {
        destination: u8,
        left: u8,
        right: u8,
        signed: bool,
    },
    Bitfield {
        destination: u8,
        source: u8,
        start: u8,
        width: u8,
    },
    Reverse {
        destination: u8,
        source: u8,
    },
}

pub(super) fn condition(code: u8) -> ConditionCode {
    use ConditionCode::*;
    [EQ, NE, HS, LO, MI, PL, VS, VC, HI, LS, GE, LT, GT, LE, AL][usize::from(code.min(14))]
}

pub(super) fn decode(bytes: &[u8], mode: ArmMode) -> Option<Instruction> {
    let [a, b, c, d, ..] = bytes else {
        return None;
    };
    let word = match mode {
        ArmMode::Arm => u32::from_le_bytes([*a, *b, *c, *d]),
        ArmMode::Thumb => {
            u32::from(u16::from_le_bytes([*a, *b])) << 16 | u32::from(u16::from_le_bytes([*c, *d]))
        }
        ArmMode::Data => return None,
    };
    let thumb = mode == ArmMode::Thumb;
    if let Some(instruction) = simd::decode(word, thumb) {
        return Some(Instruction::Simd(instruction));
    }
    if let Some(instruction) = float::decode(word, thumb) {
        return Some(Instruction::Float(instruction));
    }
    if let Some(instruction) = media::decode(word, thumb) {
        return Some(Instruction::Media(instruction));
    }
    let register_number = |shift: u32| ((word >> shift) & 15) as u8;
    if mode == ArmMode::Arm && word >> 28 < 15 {
        if word & 0x0f80_03f0 == 0x0680_0070 {
            let signed = word & (1 << 22) == 0;
            let width = match (word >> 20) & 3 {
                2 => 1,
                3 => 2,
                _ => return None,
            };
            if register_number(12) == 15 || register_number(0) == 15 {
                return None;
            }
            return Some(Instruction::Extend {
                destination: register_number(12),
                addend: (register_number(16) != 15).then_some(register_number(16)),
                source: register_number(0),
                rotation: ((word >> 10) & 3) as u8 * 8,
                width,
                signed,
            });
        }
        if word & 0x0fd0_f0f0 == 0x0710_f010 {
            if register_number(16) == 15 || register_number(0) == 15 || register_number(8) == 15 {
                return None;
            }
            return Some(Instruction::Divide {
                destination: register_number(16),
                left: register_number(0),
                right: register_number(8),
                signed: word & (1 << 21) == 0,
            });
        }
        if word & 0x0ff0_f0d0 == 0x0750_f010 {
            if register_number(16) == 15 || register_number(0) == 15 || register_number(8) == 15 {
                return None;
            }
            return Some(Instruction::HighMultiply {
                destination: register_number(16),
                left: register_number(0),
                right: register_number(8),
                round: word & (1 << 5) != 0,
            });
        }
        if word & 0x0fff_0ff0 == 0x06bf_0f30
            && register_number(12) != 15
            && register_number(0) != 15
        {
            return Some(Instruction::Reverse {
                destination: register_number(12),
                source: register_number(0),
            });
        }
        if word & 0x0fe0_0070 == 0x07e0_0050 {
            let start = ((word >> 7) & 31) as u8;
            let width = ((word >> 16) & 31) as u8 + 1;
            if register_number(12) == 15
                || register_number(0) == 15
                || u16::from(start) + u16::from(width) > 32
            {
                return None;
            }
            return Some(Instruction::Bitfield {
                destination: register_number(12),
                source: register_number(0),
                start,
                width,
            });
        }
    }
    if mode == ArmMode::Thumb && word & 0xffa0_f0c0 == 0xfa00_f080 {
        let destination = register_number(8);
        let source = register_number(0);
        let base = register_number(16);
        if [destination, source]
            .iter()
            .any(|register| matches!(register, 13 | 15))
            || base == 13
        {
            return None;
        }
        return Some(Instruction::Extend {
            destination,
            addend: (base != 15).then_some(base),
            source,
            rotation: ((word >> 4) & 3) as u8 * 8,
            width: if word & (1 << 22) != 0 { 1 } else { 2 },
            signed: word & (1 << 20) == 0,
        });
    }
    None
}

impl Instruction {
    pub(super) fn execute(self, lifter: &mut Lifter<'_>, pc: u64, thumb: bool) {
        match self {
            Self::Float(instruction) => instruction.execute(lifter, pc, thumb),
            Self::Simd(instruction) => instruction.execute(lifter, pc, thumb),
            Self::Media(instruction) => instruction.execute(lifter),
            Self::Extend {
                destination,
                addend,
                source,
                rotation,
                width,
                signed,
            } => {
                let mut value =
                    super::extend(Expr::reg(u16::from(source), 32), width, signed, rotation);
                if let Some(addend) = addend {
                    value = Expr::bin(BinOp::Add, Expr::reg(u16::from(addend), 32), value);
                }
                lifter.assign(destination, value);
            }
            Self::HighMultiply {
                destination,
                left,
                right,
                round,
            } => {
                let word = |register| Expr::SignExtend {
                    value: Box::new(Expr::reg(u16::from(register), 32)),
                    width: 4,
                };
                let mut product = Expr::bin(BinOp::Mul, word(left), word(right));
                if round {
                    product = Expr::bin(BinOp::Add, product, Expr::constant(0x8000_0000));
                }
                lifter.assign(
                    destination,
                    Expr::bin(BinOp::Shr, product, Expr::constant(32)),
                );
            }
            Self::Divide {
                destination,
                left,
                right,
                signed,
            } => {
                let value = super::divide(
                    Expr::reg(u16::from(left), 32),
                    Expr::reg(u16::from(right), 32),
                    signed,
                );
                lifter.assign(destination, value);
            }
            Self::Bitfield {
                destination,
                source,
                start,
                width,
            } => {
                lifter.assign(
                    destination,
                    super::bitfield(
                        Expr::reg(u16::from(source), 32),
                        u64::from(start),
                        u64::from(width),
                    ),
                );
            }
            Self::Reverse {
                destination,
                source,
            } => {
                let value = super::super::reverse_bytes(Expr::reg(u16::from(source), 32), 32, 4);
                lifter.assign(destination, value);
            }
        }
    }
}

impl fmt::Display for Instruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Float(instruction) => instruction.fmt(f),
            Self::Simd(instruction) => instruction.fmt(f),
            Self::Media(instruction) => instruction.fmt(f),
            Self::Extend {
                destination,
                addend,
                source,
                rotation,
                width,
                signed,
            } => {
                if let Err(error) = write!(
                    f,
                    "{}xt{}{} r{destination}, ",
                    if *signed { "s" } else { "u" },
                    if addend.is_some() { "a" } else { "" },
                    if *width == 1 { "b" } else { "h" }
                ) {
                    return Err(error);
                }
                if let Some(addend) = addend
                    && let Err(error) = write!(f, "r{addend}, ")
                {
                    return Err(error);
                }
                write!(f, "r{source}, ror #{rotation}")
            }
            Self::HighMultiply {
                destination,
                left,
                right,
                round,
            } => write!(
                f,
                "smmul{} r{destination}, r{left}, r{right}",
                if *round { "r" } else { "" }
            ),
            Self::Divide {
                destination,
                left,
                right,
                signed,
            } => write!(
                f,
                "{}div r{destination}, r{left}, r{right}",
                if *signed { "s" } else { "u" }
            ),
            Self::Bitfield {
                destination,
                source,
                start,
                width,
            } => write!(f, "ubfx r{destination}, r{source}, #{start}, #{width}"),
            Self::Reverse {
                destination,
                source,
            } => write!(f, "rev r{destination}, r{source}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_and_truncated_encodings_are_not_accepted() {
        for bytes in [&[][..], &[0x70, 0, 0xaf][..]] {
            assert!(decode(bytes, ArmMode::Arm).is_none());
            assert!(decode(bytes, ArmMode::Thumb).is_none());
        }
        for word in [
            0xf6af_0070u32,
            0xe6af_f070,
            0xe6af_007f,
            0xe710_ff10,
            0xe7ff_0fd0,
            0xee10_fa10,
        ] {
            assert!(
                decode(&word.to_le_bytes(), ArmMode::Arm).is_none(),
                "{word:08x}"
            );
        }
        assert!(decode(&[0x30, 0xfe, 0x00, 0x0a], ArmMode::Thumb).is_none());
        for bytes in [
            [0x51, 0xfa, 0x82, 0xfd],
            [0x51, 0xfa, 0x8f, 0xf0],
            [0x5d, 0xfa, 0x82, 0xf0],
            [0x51, 0xfa, 0xc2, 0xf0],
        ] {
            assert!(decode(&bytes, ArmMode::Thumb).is_none(), "{bytes:x?}");
        }
    }
    #[test]
    fn vmrs_requires_a_comparison_since_the_last_call() {
        use rustc_hash::FxHashSet;
        use vlk_base::target::Isa;
        use vlk_loader::loader::Image;

        for (words, supported) in [
            (vec![0xeef1_fa10, 0xe12f_ff1e], false),
            (vec![0xeeb4_0b41, 0xeef1_fa10, 0xe12f_ff1e], true),
            (
                vec![0xeeb4_0b41, 0xeb00_0100, 0xeef1_fa10, 0xe12f_ff1e],
                false,
            ),
        ] {
            let code: Vec<u8> = words
                .iter()
                .flat_map(|word: &u32| word.to_le_bytes())
                .collect();
            let size = code.len() as u64;
            let program = vlk_program::program::Program::new(Image::from_code(Isa::Arm32, 0, code));
            let blocks = super::super::lift(
                &program,
                0,
                program.image.read_vaddr(0, size).unwrap(),
                &FxHashSet::default(),
                &|_| Default::default(),
            )
            .unwrap();
            let unsupported = blocks
                .iter()
                .flat_map(|block| &block.stmts)
                .any(|stmt| matches!(stmt, vlk_ir::ir::Stmt::Unsupported { .. }));
            assert_eq!(!unsupported, supported, "{blocks:?}");
        }
    }
}
