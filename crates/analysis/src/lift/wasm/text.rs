//! The text of an instruction, as the text format writes it.

use super::decode::{BlockType, Op};
use vlk_loader::loader::wasm::ValType;

/// The names of the opcodes 0x45 to 0xc4.
const NUMERIC: [&str; 128] = [
    "i32.eqz",
    "i32.eq",
    "i32.ne",
    "i32.lt_s",
    "i32.lt_u",
    "i32.gt_s",
    "i32.gt_u",
    "i32.le_s",
    "i32.le_u",
    "i32.ge_s",
    "i32.ge_u",
    "i64.eqz",
    "i64.eq",
    "i64.ne",
    "i64.lt_s",
    "i64.lt_u",
    "i64.gt_s",
    "i64.gt_u",
    "i64.le_s",
    "i64.le_u",
    "i64.ge_s",
    "i64.ge_u",
    "f32.eq",
    "f32.ne",
    "f32.lt",
    "f32.gt",
    "f32.le",
    "f32.ge",
    "f64.eq",
    "f64.ne",
    "f64.lt",
    "f64.gt",
    "f64.le",
    "f64.ge",
    "i32.clz",
    "i32.ctz",
    "i32.popcnt",
    "i32.add",
    "i32.sub",
    "i32.mul",
    "i32.div_s",
    "i32.div_u",
    "i32.rem_s",
    "i32.rem_u",
    "i32.and",
    "i32.or",
    "i32.xor",
    "i32.shl",
    "i32.shr_s",
    "i32.shr_u",
    "i32.rotl",
    "i32.rotr",
    "i64.clz",
    "i64.ctz",
    "i64.popcnt",
    "i64.add",
    "i64.sub",
    "i64.mul",
    "i64.div_s",
    "i64.div_u",
    "i64.rem_s",
    "i64.rem_u",
    "i64.and",
    "i64.or",
    "i64.xor",
    "i64.shl",
    "i64.shr_s",
    "i64.shr_u",
    "i64.rotl",
    "i64.rotr",
    "f32.abs",
    "f32.neg",
    "f32.ceil",
    "f32.floor",
    "f32.trunc",
    "f32.nearest",
    "f32.sqrt",
    "f32.add",
    "f32.sub",
    "f32.mul",
    "f32.div",
    "f32.min",
    "f32.max",
    "f32.copysign",
    "f64.abs",
    "f64.neg",
    "f64.ceil",
    "f64.floor",
    "f64.trunc",
    "f64.nearest",
    "f64.sqrt",
    "f64.add",
    "f64.sub",
    "f64.mul",
    "f64.div",
    "f64.min",
    "f64.max",
    "f64.copysign",
    "i32.wrap_i64",
    "i32.trunc_f32_s",
    "i32.trunc_f32_u",
    "i32.trunc_f64_s",
    "i32.trunc_f64_u",
    "i64.extend_i32_s",
    "i64.extend_i32_u",
    "i64.trunc_f32_s",
    "i64.trunc_f32_u",
    "i64.trunc_f64_s",
    "i64.trunc_f64_u",
    "f32.convert_i32_s",
    "f32.convert_i32_u",
    "f32.convert_i64_s",
    "f32.convert_i64_u",
    "f32.demote_f64",
    "f64.convert_i32_s",
    "f64.convert_i32_u",
    "f64.convert_i64_s",
    "f64.convert_i64_u",
    "f64.promote_f32",
    "i32.reinterpret_f32",
    "i64.reinterpret_f64",
    "f32.reinterpret_i32",
    "f64.reinterpret_i64",
    "i32.extend8_s",
    "i32.extend16_s",
    "i64.extend8_s",
    "i64.extend16_s",
    "i64.extend32_s",
];

const LOADS: [&str; 14] = [
    "i32.load",
    "i64.load",
    "f32.load",
    "f64.load",
    "i32.load8_s",
    "i32.load8_u",
    "i32.load16_s",
    "i32.load16_u",
    "i64.load8_s",
    "i64.load8_u",
    "i64.load16_s",
    "i64.load16_u",
    "i64.load32_s",
    "i64.load32_u",
];

const STORES: [&str; 9] = [
    "i32.store",
    "i64.store",
    "f32.store",
    "f64.store",
    "i32.store8",
    "i32.store16",
    "i64.store8",
    "i64.store16",
    "i64.store32",
];

const PREFIXED: [&str; 18] = [
    "i32.trunc_sat_f32_s",
    "i32.trunc_sat_f32_u",
    "i32.trunc_sat_f64_s",
    "i32.trunc_sat_f64_u",
    "i64.trunc_sat_f32_s",
    "i64.trunc_sat_f32_u",
    "i64.trunc_sat_f64_s",
    "i64.trunc_sat_f64_u",
    "memory.init",
    "data.drop",
    "memory.copy",
    "memory.fill",
    "table.init",
    "elem.drop",
    "table.copy",
    "table.grow",
    "table.size",
    "table.fill",
];

/// A float as its exact hexadecimal form, `0x1.8p1` for 3.
fn hex_float(bits: u64, fraction_bits: u32, exponent_bits: u32) -> String {
    let sign = if bits >> (fraction_bits + exponent_bits) & 1 == 1 {
        "-"
    } else {
        ""
    };
    let fraction = bits & ((1 << fraction_bits) - 1);
    let biased = (bits >> fraction_bits) & ((1 << exponent_bits) - 1);
    let bias = (1i64 << (exponent_bits - 1)) - 1;
    if biased == (1 << exponent_bits) - 1 {
        return if fraction == 0 {
            format!("{sign}inf")
        } else {
            format!("{sign}nan:0x{fraction:x}")
        };
    }
    let (lead, exponent) = match (biased, fraction) {
        (0, 0) => (0, 0),
        (0, _) => (0, 1 - bias),
        _ => (1, biased as i64 - bias),
    };
    // The fraction in whole hexadecimal digits, without the trailing zeros.
    let padded = fraction << ((4 - fraction_bits % 4) % 4);
    let digits = format!(
        "{padded:0width$x}",
        width = fraction_bits.div_ceil(4) as usize
    );
    let digits = digits.trim_end_matches('0');
    let point = if digits.is_empty() { "" } else { "." };
    format!("{sign}0x{lead}{point}{digits}p{exponent}")
}

fn value_type(ty: ValType) -> &'static str {
    match ty {
        ValType::I32 => "i32",
        ValType::I64 => "i64",
        ValType::F32 => "f32",
        ValType::F64 => "f64",
        ValType::V128 => "v128",
        ValType::Ref => "ref",
    }
}

fn block(name: &str, ty: BlockType) -> String {
    match ty {
        BlockType::Empty => name.to_owned(),
        BlockType::Value(ty) => format!("{name} {}", value_type(ty)),
        BlockType::Type(index) => format!("{name} (type {index})"),
    }
}

/// The text of `op`; an access to memory shows its offset when it has one.
#[must_use]
pub fn text(op: &Op) -> String {
    match op {
        Op::Entry { locals, params } => {
            let declared: Vec<&str> = locals[*params..].iter().map(|ty| value_type(*ty)).collect();
            if declared.is_empty() {
                String::new()
            } else {
                format!(".local {}", declared.join(", "))
            }
        }
        Op::Unreachable => "unreachable".to_owned(),
        Op::Nop => "nop".to_owned(),
        Op::Block(ty) => block("block", *ty),
        Op::Loop(ty) => block("loop", *ty),
        Op::If(ty) => block("if", *ty),
        Op::Else => "else".to_owned(),
        Op::End => "end".to_owned(),
        Op::Br(depth) => format!("br {depth}"),
        Op::BrIf(depth) => format!("br_if {depth}"),
        Op::BrTable(cases, default) => {
            let cases: Vec<String> = cases.iter().map(u32::to_string).collect();
            format!("br_table {{{}, {default}}}", cases.join(", "))
        }
        Op::Return => "return".to_owned(),
        Op::Call(function) => format!("call {function}"),
        Op::CallIndirect(ty, table) => format!("call_indirect {table} (type {ty})"),
        Op::ReturnCall(function) => format!("return_call {function}"),
        Op::ReturnCallIndirect(ty, table) => format!("return_call_indirect {table} (type {ty})"),
        Op::Drop => "drop".to_owned(),
        Op::Select => "select".to_owned(),
        Op::LocalGet(local) => format!("local.get {local}"),
        Op::LocalSet(local) => format!("local.set {local}"),
        Op::LocalTee(local) => format!("local.tee {local}"),
        Op::GlobalGet(global) => format!("global.get {global}"),
        Op::GlobalSet(global) => format!("global.set {global}"),
        Op::Load(opcode, memory) | Op::Store(opcode, memory) => {
            let name = if matches!(op, Op::Load(..)) {
                LOADS[usize::from(opcode - 0x28)]
            } else {
                STORES[usize::from(opcode - 0x36)]
            };
            format!("{name} {}", memory.offset)
        }
        Op::MemorySize => "memory.size 0".to_owned(),
        Op::MemoryGrow => "memory.grow 0".to_owned(),
        Op::I32Const(value) => format!("i32.const {value}"),
        Op::I64Const(value) => format!("i64.const {value}"),
        Op::F32Const(bits) => format!("f32.const {}", hex_float(u64::from(*bits), 23, 8)),
        Op::F64Const(bits) => format!("f64.const {}", hex_float(*bits, 52, 11)),
        Op::Numeric(opcode) => NUMERIC[usize::from(opcode - 0x45)].to_owned(),
        Op::Prefixed(sub, immediates) => {
            let name = PREFIXED[*sub as usize];
            let immediates: Vec<String> = immediates.iter().map(u32::to_string).collect();
            if immediates.is_empty() {
                name.to_owned()
            } else {
                format!("{name} {}", immediates.join(", "))
            }
        }
        Op::RefNull => "ref.null".to_owned(),
        Op::RefIsNull => "ref.is_null".to_owned(),
        Op::RefFunc(function) => format!("ref.func {function}"),
    }
}

#[cfg(test)]
mod tests {
    use super::hex_float;

    #[test]
    fn floats_are_written_exactly_in_hexadecimal() {
        let double = |value: f64| hex_float(value.to_bits(), 52, 11);
        let single = |value: f32| hex_float(u64::from(value.to_bits()), 23, 8);
        assert_eq!(double(0.0), "0x0p0");
        assert_eq!(double(2.0), "0x1p1");
        assert_eq!(double(3.0), "0x1.8p1");
        assert_eq!(double(-0.1), "-0x1.999999999999ap-4");
        assert_eq!(double(f64::from_bits(1)), "0x0.0000000000001p-1022");
        assert_eq!(double(f64::INFINITY), "inf");
        assert_eq!(single(1.5), "0x1.8p0");
        assert_eq!(single(0.1), "0x1.99999ap-4");
        assert_eq!(single(-f32::INFINITY), "-inf");
    }
}
