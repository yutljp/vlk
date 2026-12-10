//! The lifted integer lane, saturating and halfword multiply instructions
//! against the manual's pseudocode, written lane by lane in exact
//! arithmetic on 64-bit vectors.

use std::collections::BTreeMap;

use super::super::Lifter;
use super::decode;
use vlk_arch::arch::arm32::GE;
use vlk_base::target::Isa;
use vlk_ir::ir::Stmt;
use vlk_loader::loader::Image;
use vlk_smt::smt::{self, Proofs};

/// The registers after the instruction, each as a term over r0 to r15 and
/// the GE mask in r16.
fn lifted(word: u32) -> BTreeMap<u16, String> {
    let image = Image::from_code(Isa::Arm32, 0, vec![0; 4]);
    let mut lifter = Lifter {
        image: &image,
        out: crate::lift::Emitter::pending(None),
        float_comparison: false,
    };
    decode(word, false)
        .unwrap_or_else(|| panic!("{word:#010x} decodes"))
        .execute(&mut lifter);
    let mut registers = BTreeMap::new();
    for statement in &lifter.out.stmts {
        let Stmt::Assign { dest, value, .. } = statement else {
            panic!("{statement:?}");
        };
        let term = smt::value(value, &registers).term;
        registers.insert(dest.index, smt::low(&term, u32::from(dest.width)));
    }
    registers.retain(|index, _| *index <= GE);
    registers
}

fn core(register: u8) -> String {
    smt::low(&format!("r{register}"), 32)
}

/// Lane `index` of `bits` bits of a 32-bit register, extended to 64 bits.
fn lane(register: u8, index: u32, bits: u32, signed: bool) -> String {
    let extract = format!(
        "((_ extract {} {}) r{register})",
        index * bits + bits - 1,
        index * bits
    );
    let extend = if signed { "sign" } else { "zero" };
    format!("((_ {extend}_extend {}) {extract})", 64 - bits)
}

fn constant(value: i64) -> String {
    smt::constant(value as u64)
}

/// `value`, a 64-bit signed integer, held between `low` and `high`.
fn clamp(value: &str, low: i64, high: i64) -> String {
    format!(
        "(ite (bvsgt {value} {high}) {high} (ite (bvslt {value} {low}) {low} {value}))",
        high = constant(high),
        low = constant(low)
    )
}

fn range(signed: bool, bits: u32) -> (i64, i64) {
    if signed {
        (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
    } else {
        (0, (1i64 << bits) - 1)
    }
}

/// Lanes of `bits` bits, lowest first, as one 32-bit value.
fn joined(lanes: &[String], bits: u32) -> String {
    lanes
        .iter()
        .enumerate()
        .fold(smt::constant(0), |value, (index, lane)| {
            format!(
                "(bvor {value} (bvshl {} {}))",
                smt::low(lane, bits),
                smt::constant(u64::from(index as u32 * bits))
            )
        })
}

#[test]
fn parallel_additions_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    // Bits 22 to 20: S, Q, SH, U, UQ, UH. Bits 7 to 5: ADD16, ASX, SAX,
    // SUB16, ADD8, SUB8.
    for prefix in [1u32, 2, 3, 5, 6, 7] {
        for op in [0u32, 1, 2, 3, 4, 7] {
            let word = 0xe600_0f10 | prefix << 20 | 1 << 16 | 3 << 12 | op << 5 | 2;
            let signed = prefix < 4;
            let bits = if op >= 4 { 8 } else { 16 };
            let mut values = Vec::new();
            let mut flags = Vec::new();
            let mut other = Vec::new();
            for index in 0..32 / bits {
                // ASX subtracts in the low halfword and adds in the high
                // one, with the other halfword of r2; SAX the reverse.
                let (subtract, other_index) = match op {
                    1 => (index == 0, 1 - index),
                    2 => (index == 1, 1 - index),
                    3 | 7 => (true, index),
                    _ => (false, index),
                };
                let exact = format!(
                    "({} {} {})",
                    if subtract { "bvsub" } else { "bvadd" },
                    lane(1, index, bits, signed),
                    lane(2, other_index, bits, signed)
                );
                let (low, high) = range(signed, bits);
                values.push(match prefix & 3 {
                    1 => exact.clone(),
                    2 => clamp(&exact, low, high),
                    _ => format!("(bvashr {exact} {})", smt::constant(1)),
                });
                let set = if signed || subtract {
                    format!("(bvsge {exact} {})", constant(0))
                } else {
                    format!("(bvsge {exact} {})", constant(1 << bits))
                };
                let flag = |set: &str| {
                    format!(
                        "(ite {set} {} {})",
                        smt::constant((1 << bits) - 1),
                        smt::constant(0)
                    )
                };
                flags.push(flag(&set));
                let swapped = format!(
                    "({} {} {})",
                    if subtract { "bvsub" } else { "bvadd" },
                    lane(1, index, bits, !signed),
                    lane(2, other_index, bits, !signed)
                );
                other.push(flag(&if !signed || subtract {
                    format!("(bvsge {swapped} {})", constant(0))
                } else {
                    format!("(bvsge {swapped} {})", constant(1 << bits))
                }));
            }
            let registers = lifted(word);
            let name = super::decode(word, false).unwrap().to_string();
            proofs.predicate(name.clone(), &joined(&values, bits), &registers[&3]);
            match registers.get(&GE) {
                Some(mask) if prefix & 3 == 1 => {
                    proofs.predicate(format!("{name} GE"), &joined(&flags, bits), mask);
                    // The flags of the other signedness differ somewhere.
                    proofs.counterexample(format!("{name} GE"), &joined(&other, bits), mask);
                }
                None if prefix & 3 != 1 => {}
                _ => panic!("{name}: the GE flags are set only by S and U"),
            }
        }
    }
    proofs.check();
}

#[test]
fn select_takes_bytes_by_the_ge_flags() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let lanes: Vec<String> = (0..4)
        .map(|index| {
            let flag = format!("((_ extract {0} {0}) r16)", 8 * index);
            format!(
                "(ite (= {flag} #b1) {} {})",
                lane(1, index, 8, false),
                lane(2, index, 8, false)
            )
        })
        .collect();
    // A mask whose bytes are each all ones or all zeros, as the GE flags
    // are held.
    let mask = (0..4)
        .map(|index| {
            let byte = format!("((_ extract {} {}) r16)", 8 * index + 7, 8 * index);
            format!("(or (= {byte} #x00) (= {byte} #xff))")
        })
        .collect::<Vec<_>>()
        .join(" ");
    let registers = lifted(0xe681_3fb2);
    proofs.predicate(
        "sel",
        &format!("(ite (and {mask}) {} {})", joined(&lanes, 8), registers[&3]),
        &registers[&3],
    );
    proofs.check();
}

#[test]
fn saturation_follows_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for signed in [true, false] {
        for field in [0u32, 1, 7, 14, 15, 16, 30, 31] {
            let bits = field + u32::from(signed);
            let (low, high) = range(signed, bits);
            for (arithmetic, amount) in [
                (false, 0u32),
                (false, 1),
                (false, 17),
                (false, 31),
                (true, 1),
                (true, 16),
                (true, 0),
            ] {
                let word = 0xe6a0_3010
                    | u32::from(!signed) << 22
                    | field << 16
                    | amount << 7
                    | u32::from(arithmetic) << 6
                    | 1;
                // ASR with an amount of zero shifts by 32.
                let shifted = match (arithmetic, amount) {
                    (false, amount) => format!(
                        "((_ sign_extend 32) (bvshl ((_ extract 31 0) r1) (_ bv{amount} 32)))"
                    ),
                    (true, amount) => format!(
                        "(bvashr ((_ sign_extend 32) ((_ extract 31 0) r1)) {})",
                        smt::constant(u64::from(if amount == 0 { 32 } else { amount }))
                    ),
                };
                let expected = smt::low(&clamp(&shifted, low, high), 32);
                let name = decode(word, false).unwrap().to_string();
                proofs.predicate(name, &expected, &lifted(word)[&3]);
            }
            if field < 16 {
                let bits = (field & 15) + u32::from(signed);
                let (low, high) = range(signed, bits);
                let word = 0xe6a0_3f31 | u32::from(!signed) << 22 | (field & 15) << 16;
                let lanes: Vec<String> = (0..2)
                    .map(|index| clamp(&lane(1, index, 16, true), low, high))
                    .collect();
                let name = decode(word, false).unwrap().to_string();
                proofs.predicate(name, &joined(&lanes, 16), &lifted(word)[&3]);
            }
        }
    }
    proofs.check();
}

#[test]
fn saturating_arithmetic_follows_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    let (low, high) = range(true, 32);
    for op in 0..4u32 {
        let word = 0xe100_3050 | op << 21 | 2 << 16 | 1;
        let mut operand = lane(2, 0, 32, true);
        if op >= 2 {
            operand = clamp(&format!("(bvadd {operand} {operand})"), low, high);
        }
        let exact = format!(
            "({} {} {operand})",
            if op & 1 == 1 { "bvsub" } else { "bvadd" },
            lane(1, 0, 32, true)
        );
        let name = decode(word, false).unwrap().to_string();
        proofs.predicate(
            name,
            &smt::low(&clamp(&exact, low, high), 32),
            &lifted(word)[&3],
        );
    }
    proofs.check();
}

#[test]
fn halfword_multiplies_follow_the_manual() {
    if !Proofs::available() {
        return;
    }
    let mut proofs = Proofs::default();
    for n_top in [false, true] {
        for m_top in [false, true] {
            let halves = u32::from(n_top) << 5 | u32::from(m_top) << 6;
            let product = format!(
                "(bvmul {} {})",
                lane(1, u32::from(n_top), 16, true),
                lane(2, u32::from(m_top), 16, true)
            );
            // SMLA<x><y> r3, r1, r2, r4 and SMUL<x><y> r3, r1, r2.
            for (word, addend) in [
                (0xe103_4281 | halves, Some(4)),
                (0xe163_0281 | halves, None),
            ] {
                let expected = match addend {
                    Some(a) => format!("(bvadd {product} {})", core(a)),
                    None => product.clone(),
                };
                let name = decode(word, false).unwrap().to_string();
                proofs.predicate(name, &smt::low(&expected, 32), &lifted(word)[&3]);
            }
            // SMLAL<x><y> r4, r3, r1, r2: r3:r4 plus the product.
            let word = 0xe143_4281 | halves;
            let total =
                format!("(bvadd (concat ((_ extract 31 0) r3) ((_ extract 31 0) r4)) {product})");
            let registers = lifted(word);
            let name = decode(word, false).unwrap().to_string();
            proofs.predicate(format!("{name} low"), &smt::low(&total, 32), &registers[&4]);
            proofs.predicate(
                format!("{name} high"),
                &smt::low(&format!("(bvlshr {total} {})", smt::constant(32)), 32),
                &registers[&3],
            );
        }
        // SMLAW<y> r3, r1, r2, r4 and SMULW<y> r3, r1, r2: bits 47 to 16 of
        // r1 times a halfword of r2, plus r4 shifted to bit 16.
        let m_top = n_top;
        let product = format!(
            "(bvmul {} {})",
            lane(1, 0, 32, true),
            lane(2, u32::from(m_top), 16, true)
        );
        for (word, addend) in [
            (0xe123_4281 | u32::from(m_top) << 6, true),
            (0xe123_02a1 | u32::from(m_top) << 6, false),
        ] {
            let total = if addend {
                format!(
                    "(bvadd {product} (bvshl {} {}))",
                    lane(4, 0, 32, true),
                    smt::constant(16)
                )
            } else {
                product.clone()
            };
            let expected = format!("((_ zero_extend 32) ((_ extract 47 16) {total}))");
            let name = decode(word, false).unwrap().to_string();
            proofs.predicate(name, &expected, &lifted(word)[&3]);
        }
    }
    proofs.check();
}
