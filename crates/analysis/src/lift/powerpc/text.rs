//! Listing text for PowerPC instructions, with the simplified mnemonics the
//! toolchain's disassembler prints. Registers are written by number.

use super::decode::{
    Arith, Barrier, ConditionLogic, FloatArith, FloatUnary, Instruction, Logic, Op, Rotate, Shift,
    decode,
};

fn branch_suffix(instruction: &Instruction) -> &'static str {
    match (instruction.record(), instruction.absolute()) {
        (false, false) => "",
        (true, false) => "l",
        (false, true) => "a",
        (true, true) => "la",
    }
}

/// The simplified mnemonic of a conditional branch's BO field, and whether
/// it names the condition bit.
fn condition_mnemonic(bo: u8, bi: u8) -> Option<(&'static str, &'static str, bool)> {
    Some(match bo {
        0 => ("bdnzf", "", true),
        2 => ("bdzf", "", true),
        4 => ("bf", "", true),
        6 => ("bf", "-", true),
        7 => ("bf", "+", true),
        8 => ("bdnzt", "", true),
        10 => ("bdzt", "", true),
        12 => ("bt", "", true),
        14 => ("bt", "-", true),
        15 => ("bt", "+", true),
        16 if bi == 0 => ("bdnz", "", false),
        18 if bi == 0 => ("bdz", "", false),
        24 if bi == 0 => ("bdnz", "-", false),
        25 if bi == 0 => ("bdnz", "+", false),
        26 if bi == 0 => ("bdz", "-", false),
        27 if bi == 0 => ("bdz", "+", false),
        _ => return None,
    })
}

fn logic_name(op: Logic) -> &'static str {
    match op {
        Logic::And => "and",
        Logic::AndComplement => "andc",
        Logic::Or => "or",
        Logic::OrComplement => "orc",
        Logic::Xor => "xor",
        Logic::Nand => "nand",
        Logic::Nor => "nor",
        Logic::Equivalent => "eqv",
    }
}

fn arith_name(op: Arith) -> &'static str {
    match op {
        Arith::Add => "add",
        Arith::AddCarrying => "addc",
        Arith::AddExtended => "adde",
        Arith::AddToZero => "addze",
        Arith::AddToMinusOne => "addme",
        Arith::SubtractFrom => "subf",
        Arith::SubtractFromCarrying => "subfc",
        Arith::SubtractFromExtended => "subfe",
        Arith::SubtractFromZero => "subfze",
        Arith::SubtractFromMinusOne => "subfme",
        Arith::Negate => "neg",
        Arith::MultiplyLow => "mullw",
        Arith::MultiplyHigh => "mulhw",
        Arith::MultiplyHighUnsigned => "mulhwu",
        Arith::Divide => "divw",
        Arith::DivideUnsigned => "divwu",
        Arith::MultiplyLowDouble => "mulld",
        Arith::MultiplyHighDouble => "mulhd",
        Arith::MultiplyHighDoubleUnsigned => "mulhdu",
        Arith::DivideDouble => "divd",
        Arith::DivideDoubleUnsigned => "divdu",
    }
}

fn trap_condition(to: u8) -> Option<&'static str> {
    Some(match to {
        16 => "lt",
        4 => "eq",
        8 => "gt",
        24 => "ne",
        2 => "llt",
        1 => "lgt",
        31 => "u",
        _ => return None,
    })
}

fn float_name(op: FloatArith) -> &'static str {
    match op {
        FloatArith::Add => "fadd",
        FloatArith::Subtract => "fsub",
        FloatArith::Multiply => "fmul",
        FloatArith::Divide => "fdiv",
        FloatArith::SquareRoot => "fsqrt",
        FloatArith::MultiplyAdd => "fmadd",
        FloatArith::MultiplySubtract => "fmsub",
        FloatArith::NegativeMultiplyAdd => "fnmadd",
        FloatArith::NegativeMultiplySubtract => "fnmsub",
        FloatArith::Select => "fsel",
        FloatArith::Reciprocal => "fre",
        FloatArith::ReciprocalSquareRoot => "frsqrte",
    }
}

/// The listing text of the instruction at `pc`; `wide` for 64-bit code,
/// whose branch targets are not cut to 32 bits.
#[must_use]
pub fn text(instruction: &Instruction, pc: u64, wide: bool) -> String {
    let word = instruction.word;
    let (rt, ra, rb, rc) = (
        instruction.rt(),
        instruction.ra(),
        instruction.rb(),
        instruction.rc(),
    );
    let dot = if instruction.record() { "." } else { "" };
    let simm = instruction.signed_immediate();
    let uimm = instruction.unsigned_immediate();
    let target = || {
        instruction
            .target(pc, wide)
            .map_or_else(String::new, |target| format!("0x{target:x}"))
    };
    match instruction.op {
        Op::AddImmediate { shifted } => match (shifted, ra) {
            (false, 0) => format!("li {rt}, {simm}"),
            (true, 0) => format!("lis {rt}, {simm}"),
            (false, _) => format!("addi {rt}, {ra}, {simm}"),
            (true, _) => format!("addis {rt}, {ra}, {simm}"),
        },
        Op::AddImmediateCarrying { record } => {
            format!("addic{} {rt}, {ra}, {simm}", if record { "." } else { "" })
        }
        Op::SubtractFromImmediate => format!("subfic {rt}, {ra}, {simm}"),
        Op::MultiplyImmediate => format!("mulli {rt}, {ra}, {simm}"),
        Op::Compare { signed, immediate } => {
            let size = if instruction.compares_doublewords() {
                "d"
            } else {
                "w"
            };
            let logical = if signed { "" } else { "l" };
            let field = match instruction.field_written() {
                0 => String::new(),
                field => format!("{field}, "),
            };
            if immediate {
                let value = if signed {
                    simm.to_string()
                } else {
                    uimm.to_string()
                };
                format!("cmp{logical}{size}i {field}{ra}, {value}")
            } else {
                format!("cmp{logical}{size} {field}{ra}, {rb}")
            }
        }
        Op::Trap { immediate, double } => {
            let size = if double { "d" } else { "w" };
            match (immediate, trap_condition(rt)) {
                (false, _) if rt == 31 && ra == 0 && rb == 0 && !double => "trap".to_owned(),
                (true, Some(condition)) => format!("t{size}{condition}i {ra}, {simm}"),
                (true, None) => format!("t{size}i {rt}, {ra}, {simm}"),
                (false, Some(condition)) => format!("t{size}{condition} {ra}, {rb}"),
                (false, None) => format!("t{size} {rt}, {ra}, {rb}"),
            }
        }
        Op::LogicalImmediate { op, shifted } => {
            if word == 0x6000_0000 {
                return "nop".to_owned();
            }
            if word == 0x6800_0000 {
                return "xnop".to_owned();
            }
            let name = match (op, shifted) {
                (Logic::Or, false) => "ori",
                (Logic::Or, true) => "oris",
                (Logic::Xor, false) => "xori",
                (Logic::Xor, true) => "xoris",
                (_, false) => "andi.",
                (_, true) => "andis.",
            };
            format!("{name} {ra}, {rt}, {uimm}")
        }
        Op::Arith(op) => {
            let o = if instruction.overflow() { "o" } else { "" };
            match op {
                Arith::SubtractFrom | Arith::SubtractFromCarrying if o.is_empty() => {
                    let name = if op == Arith::SubtractFrom {
                        "sub"
                    } else {
                        "subc"
                    };
                    format!("{name}{dot} {rt}, {rb}, {ra}")
                }
                Arith::AddToZero
                | Arith::AddToMinusOne
                | Arith::SubtractFromZero
                | Arith::SubtractFromMinusOne
                | Arith::Negate => format!("{}{o}{dot} {rt}, {ra}", arith_name(op)),
                _ => format!("{}{o}{dot} {rt}, {ra}, {rb}", arith_name(op)),
            }
        }
        Op::Logical(op) => match op {
            Logic::Or if rt == rb => format!("mr{dot} {ra}, {rt}"),
            Logic::Nor if rt == rb => format!("not{dot} {ra}, {rt}"),
            _ => format!("{}{dot} {ra}, {rt}, {rb}", logic_name(op)),
        },
        Op::Shift(shift) => {
            let name = match shift {
                Shift::Left => "slw",
                Shift::Right => "srw",
                Shift::RightAlgebraic => "sraw",
                Shift::RightAlgebraicImmediate => "srawi",
                Shift::LeftDouble => "sld",
                Shift::RightDouble => "srd",
                Shift::RightAlgebraicDouble => "srad",
                Shift::RightAlgebraicDoubleImmediate => {
                    return format!("sradi{dot} {ra}, {rt}, {}", instruction.shift6());
                }
            };
            format!("{name}{dot} {ra}, {rt}, {rb}")
        }
        Op::Extend(bytes) => {
            let name = match bytes {
                1 => "extsb",
                2 => "extsh",
                _ => "extsw",
            };
            format!("{name}{dot} {ra}, {rt}")
        }
        Op::CountLeadingZeros { double } => {
            let name = if double { "cntlzd" } else { "cntlzw" };
            format!("{name}{dot} {ra}, {rt}")
        }
        Op::Rotate(rotate) => rotate_text(instruction, rotate),
        Op::Load { bytes, signed, .. } => {
            let name = match (bytes, signed) {
                (1, _) => "lbz",
                (2, false) => "lhz",
                (2, true) => "lha",
                (4, false) => "lwz",
                (4, true) => "lwa",
                _ => "ld",
            };
            memory_text(instruction, name)
        }
        Op::Store { bytes, .. } => {
            let name = match bytes {
                1 => "stb",
                2 => "sth",
                4 => "stw",
                _ => "std",
            };
            memory_text(instruction, name)
        }
        Op::LoadReversed { bytes } => {
            format!(
                "{} {rt}, {ra}, {rb}",
                if bytes == 2 { "lhbrx" } else { "lwbrx" }
            )
        }
        Op::StoreReversed { bytes } => format!(
            "{} {rt}, {ra}, {rb}",
            if bytes == 2 { "sthbrx" } else { "stwbrx" }
        ),
        Op::LoadMultiple => memory_text(instruction, "lmw"),
        Op::StoreMultiple => memory_text(instruction, "stmw"),
        Op::LoadReserved { bytes } => {
            let name = if bytes == 4 { "lwarx" } else { "ldarx" };
            if instruction.record() {
                format!("{name} {rt}, {ra}, {rb}, 1")
            } else {
                format!("{name} {rt}, {ra}, {rb}")
            }
        }
        Op::StoreConditional { bytes } => {
            let name = if bytes == 4 { "stwcx." } else { "stdcx." };
            format!("{name} {rt}, {ra}, {rb}")
        }
        Op::FloatLoad { double, .. } => {
            memory_text(instruction, if double { "lfd" } else { "lfs" })
        }
        Op::FloatStore { double, .. } => {
            memory_text(instruction, if double { "stfd" } else { "stfs" })
        }
        Op::StoreFloatWord => format!("stfiwx {rt}, {ra}, {rb}"),
        Op::Branch => {
            let name = if instruction.record() { "bl" } else { "b" };
            let absolute = if instruction.absolute() { "a" } else { "" };
            format!("{name}{absolute} {}", target())
        }
        Op::BranchConditional => {
            let suffix = branch_suffix(instruction);
            match condition_mnemonic(rt, ra) {
                Some((name, hint, true)) => format!("{name}{suffix}{hint} {ra}, {}", target()),
                Some((name, hint, false)) => format!("{name}{suffix}{hint} {}", target()),
                None => format!("bc{suffix} {rt}, {ra}, {}", target()),
            }
        }
        Op::BranchToLink | Op::BranchToCount => {
            let link = instruction.op == Op::BranchToLink;
            let hint = (word >> 11) & 3;
            let l = if instruction.record() { "l" } else { "" };
            let simplified = match (link, rt) {
                _ if ra != 0 || hint != 0 => None,
                (true, 16) => Some("bdnzlr"),
                (true, 18) => Some("bdzlr"),
                (true, 20) => Some("blr"),
                (true, 24) => Some("bdnzlr-"),
                (true, 25) => Some("bdnzlr+"),
                (true, 26) => Some("bdzlr-"),
                (true, 27) => Some("bdzlr+"),
                (false, 20) => Some("bctr"),
                _ => None,
            };
            match simplified {
                Some(name) => match name.find(['-', '+']) {
                    Some(at) => format!("{}{l}{}", &name[..at], &name[at..]),
                    None => format!("{name}{l}"),
                },
                None => {
                    let name = if link { "bclr" } else { "bcctr" };
                    if hint == 0 {
                        format!("{name}{l} {rt}, {ra}")
                    } else {
                        format!("{name}{l} {rt}, {ra}, {hint}")
                    }
                }
            }
        }
        Op::ConditionLogical(op) => {
            let name = match op {
                ConditionLogic::Nor if ra == rb => return format!("crnot {rt}, {ra}"),
                ConditionLogic::Or if ra == rb => return format!("crmove {rt}, {ra}"),
                ConditionLogic::Xor if rt == ra && ra == rb => return format!("crclr {rt}"),
                ConditionLogic::Equivalent if rt == ra && ra == rb => {
                    return format!("crset {rt}");
                }
                ConditionLogic::And => "crand",
                ConditionLogic::AndComplement => "crandc",
                ConditionLogic::Or => "cror",
                ConditionLogic::OrComplement => "crorc",
                ConditionLogic::Xor => "crxor",
                ConditionLogic::Nand => "crnand",
                ConditionLogic::Nor => "crnor",
                ConditionLogic::Equivalent => "creqv",
            };
            format!("{name} {rt}, {ra}, {rb}")
        }
        Op::MoveConditionField => format!(
            "mcrf {}, {}",
            instruction.field_written(),
            instruction.field_read()
        ),
        Op::MoveFromCondition => {
            if word & (1 << 20) == 0 {
                format!("mfcr {rt}")
            } else {
                format!("mfocrf {rt}, {}", instruction.field_mask())
            }
        }
        Op::MoveToCondition => {
            let mask = instruction.field_mask();
            match (word & (1 << 20) != 0, mask) {
                (true, _) => format!("mtocrf {mask}, {rt}"),
                (false, 0xff) => format!("mtcr {rt}"),
                (false, _) => format!("mtcrf {mask}, {rt}"),
            }
        }
        Op::MoveFromSpecial => match instruction.special() {
            1 => format!("mfxer {rt}"),
            8 => format!("mflr {rt}"),
            _ => format!("mfctr {rt}"),
        },
        Op::MoveToSpecial => match instruction.special() {
            1 => format!("mtxer {rt}"),
            8 => format!("mtlr {rt}"),
            _ => format!("mtctr {rt}"),
        },
        Op::SystemCall => "sc".to_owned(),
        Op::Barrier(Barrier::Sync) => match (word >> 21) & 3 {
            0 => "sync".to_owned(),
            1 => "lwsync".to_owned(),
            2 => "ptesync".to_owned(),
            level => format!("sync {level}"),
        },
        Op::Barrier(Barrier::InstructionSync) => "isync".to_owned(),
        Op::Barrier(Barrier::EnforceOrder) => "eieio".to_owned(),
        Op::CacheHint => {
            let name = match (word >> 1) & 1023 {
                54 => "dcbst",
                86 => "dcbf",
                246 => "dcbtst",
                278 => "dcbt",
                _ => "icbi",
            };
            format!("{name} {ra}, {rb}")
        }
        Op::Select => match rc {
            0 => format!("isellt {rt}, {ra}, {rb}"),
            1 => format!("iselgt {rt}, {ra}, {rb}"),
            2 => format!("iseleq {rt}, {ra}, {rb}"),
            _ => format!("isel {rt}, {ra}, {rb}, {rc}"),
        },
        Op::Float { op, single } => {
            let name = float_name(op);
            let s = if single { "s" } else { "" };
            match op {
                FloatArith::SquareRoot
                | FloatArith::Reciprocal
                | FloatArith::ReciprocalSquareRoot => {
                    format!("{name}{s}{dot} {rt}, {rb}")
                }
                FloatArith::Multiply => format!("{name}{s}{dot} {rt}, {ra}, {rc}"),
                FloatArith::Add | FloatArith::Subtract | FloatArith::Divide => {
                    format!("{name}{s}{dot} {rt}, {ra}, {rb}")
                }
                _ => format!("{name}{s}{dot} {rt}, {ra}, {rc}, {rb}"),
            }
        }
        Op::FloatUnary(op) => {
            let name = match op {
                FloatUnary::Move => "fmr",
                FloatUnary::Negate => "fneg",
                FloatUnary::Absolute => "fabs",
                FloatUnary::NegativeAbsolute => "fnabs",
                FloatUnary::RoundToSingle => "frsp",
            };
            format!("{name}{dot} {rt}, {rb}")
        }
        Op::FloatToInteger {
            double,
            toward_zero,
        } => {
            let name = match (double, toward_zero) {
                (false, false) => "fctiw",
                (false, true) => "fctiwz",
                (true, false) => "fctid",
                (true, true) => "fctidz",
            };
            format!("{name}{dot} {rt}, {rb}")
        }
        Op::IntegerToFloat => format!("fcfid{dot} {rt}, {rb}"),
        Op::FloatCompare { ordered } => format!(
            "{} {}, {ra}, {rb}",
            if ordered { "fcmpo" } else { "fcmpu" },
            instruction.field_written()
        ),
        Op::MoveFromFloatStatus => format!("mffs{dot} {rt}"),
        Op::MoveToFloatStatus => format!("mtfsf{dot} {}, {rb}", (word >> 17) & 255),
        Op::MoveToFloatStatusBit { set } => {
            format!("mtfsb{}{dot} {rt}", if set { 1 } else { 0 })
        }
        Op::MoveToFloatStatusImmediate => format!(
            "mtfsfi{dot} {}, {}",
            instruction.field_written(),
            (word >> 12) & 15
        ),
    }
}

fn memory_text(instruction: &Instruction, name: &str) -> String {
    let (update, indexed) = match instruction.op {
        Op::Load {
            update, indexed, ..
        }
        | Op::Store {
            update, indexed, ..
        }
        | Op::FloatLoad {
            update, indexed, ..
        }
        | Op::FloatStore {
            update, indexed, ..
        } => (update, indexed),
        _ => (false, false),
    };
    let (rt, ra, rb) = (instruction.rt(), instruction.ra(), instruction.rb());
    let u = if update { "u" } else { "" };
    if indexed {
        format!("{name}{u}x {rt}, {ra}, {rb}")
    } else {
        format!("{name}{u} {rt}, {}({ra})", instruction.displacement())
    }
}

fn rotate_text(instruction: &Instruction, rotate: Rotate) -> String {
    let (rs, ra, sh, mb, me) = (
        instruction.rt(),
        instruction.ra(),
        instruction.rb(),
        instruction.rc(),
        instruction.me(),
    );
    let dot = if instruction.record() { "." } else { "" };
    match rotate {
        Rotate::WordImmediateMask => {
            if !instruction.record() {
                if mb == 0 && me == 31 - sh {
                    return format!("slwi {ra}, {rs}, {sh}");
                }
                if sh != 0 && mb == 32 - sh && me == 31 {
                    return format!("srwi {ra}, {rs}, {mb}");
                }
            }
            if mb == 0 && me == 31 {
                format!("rotlwi{dot} {ra}, {rs}, {sh}")
            } else if sh == 0 && me == 31 {
                format!("clrlwi{dot} {ra}, {rs}, {mb}")
            } else {
                format!("rlwinm{dot} {ra}, {rs}, {sh}, {mb}, {me}")
            }
        }
        Rotate::WordMask if mb == 0 && me == 31 => format!("rotlw{dot} {ra}, {rs}, {sh}"),
        Rotate::WordMask => format!("rlwnm{dot} {ra}, {rs}, {sh}, {mb}, {me}"),
        Rotate::WordImmediateInsert => format!("rlwimi{dot} {ra}, {rs}, {sh}, {mb}, {me}"),
        Rotate::DoubleClearLeft
        | Rotate::DoubleClearRight
        | Rotate::DoubleClear
        | Rotate::DoubleInsert => {
            let name = match rotate {
                Rotate::DoubleClearLeft => "rldicl",
                Rotate::DoubleClearRight => "rldicr",
                Rotate::DoubleClear => "rldic",
                _ => "rldimi",
            };
            format!(
                "{name}{dot} {ra}, {rs}, {}, {}",
                instruction.shift6(),
                instruction.mask6()
            )
        }
        Rotate::DoubleRegisterClearLeft | Rotate::DoubleRegisterClearRight => {
            let name = if rotate == Rotate::DoubleRegisterClearLeft {
                "rldcl"
            } else {
                "rldcr"
            };
            format!("{name}{dot} {ra}, {rs}, {sh}, {}", instruction.mask6())
        }
    }
}

/// The text of the instruction in `word`, or None when it does not decode.
#[must_use]
pub fn word_text(word: u32, pc: u64, wide: bool) -> Option<String> {
    decode(word, wide).map(|instruction| text(&instruction, pc, wide))
}
