use rustc_hash::FxHashSet;

use super::{decode, function_starts, mask, text};
use vlk_base::target::Isa;
use vlk_eval::eval;
use vlk_ir::ir::{FunctionIr, Stmt};
use vlk_loader::loader::Image;

const RETURN: u32 = 0x4e80_0020;

fn code(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_be_bytes()).collect()
}

fn lifted(words: &[u32]) -> FunctionIr {
    let bytes = code(words);
    let size = bytes.len() as u64;
    let program = vlk_program::program::Program::new(Image::from_code(Isa::PowerPc, 0x1000, bytes));
    let mut ir = FunctionIr::single_block(Isa::PowerPc, Vec::new());
    ir.big_endian = true;
    ir.blocks = crate::lift::lift(&program, 0x1000, size, &FxHashSet::default()).unwrap();
    ir
}

/// What the code returns given r3 and r4.
fn run(ir: &FunctionIr, r3: u32, r4: u32) -> u64 {
    let registers = [
        (0, u64::from(r3)),
        (1, u64::from(r4)),
        (vlk_arch::arch::powerpc::SP, 0x7f00_0000),
    ];
    let setup = eval::Setup {
        seed: 0,
        convention: eval::Convention {
            arguments: &[],
            clobbered: &[],
        },
        registers: &registers,
        memory: &[],
        step_limit: 100,
    };
    match eval::run(ir, &setup) {
        eval::Outcome::Return { value, .. } => value,
        outcome => panic!("{outcome:?}\n{}", ir.render()),
    }
}

#[test]
fn instructions_decode_to_their_usual_text() {
    for (word, expected) in [
        (0x7c63_2214u32, "add 3, 3, 4"),
        (0x9421_fff0, "stwu 1, -16(1)"),
        (0x7c08_02a6, "mflr 0"),
        (0x9001_0014, "stw 0, 20(1)"),
        (0x4e80_0020, "blr"),
        (0x4d80_0020, "bclr 12, 0"),
        (0x4e80_0420, "bctr"),
        (0x4800_0011, "bl 0x1010"),
        (0x4182_0008, "bt 2, 0x1008"),
        (0x4200_fff8, "bdnz 0xff8"),
        (0x5463_103a, "slwi 3, 3, 2"),
        (0x7c83_2378, "mr 3, 4"),
        (0x3860_ffff, "li 3, -1"),
        (0x3c60_1234, "lis 3, 4660"),
        (0x7c03_2000, "cmpw 3, 4"),
        (0x7c63_21d6, "mullw 3, 3, 4"),
        (0xfc21_102a, "fadd 1, 1, 2"),
        (0x4400_0002, "sc"),
    ] {
        let instruction = decode::decode(word, false).unwrap();
        assert_eq!(
            text::text(&instruction, 0x1000, false),
            expected,
            "{word:#x}"
        );
    }
    assert_eq!(decode::decode(0, false), None);
}

#[test]
fn update_forms_that_name_their_base_as_target_or_zero_do_not_decode() {
    // lwzu 3, 4(4) and lwzu 3, 4(0) against lwzu 3, 4(3).
    assert!(decode::decode(0x8464_0004, false).is_some());
    assert_eq!(decode::decode(0x8463_0004, false), None);
    assert_eq!(decode::decode(0x8460_0004, false), None);
    // stwu 3, 4(0)
    assert_eq!(decode::decode(0x9460_0004, false), None);
    // lmw 3, 0(4), which would load its own base.
    assert_eq!(decode::decode(0xb864_0000, false), None);
    assert!(decode::decode(0xbbc1_0000, false).is_some());
}

#[test]
fn masks_wrap_round_the_word() {
    assert_eq!(mask(0, 31), 0xffff_ffff);
    assert_eq!(mask(0, 0), 0x8000_0000);
    assert_eq!(mask(31, 31), 1);
    assert_eq!(mask(24, 7), 0xff00_00ff);
}

#[test]
fn a_conditional_return_returns_only_when_its_bit_is_set() {
    // cmpw 3, 4; mr 3, 4; bltlr; li 3, 9; blr
    let ir = lifted(&[0x7c03_2000, 0x7c83_2378, 0x4d80_0020, 0x3860_0009, RETURN]);
    assert_eq!(run(&ir, 1, 5), 5);
    assert_eq!(run(&ir, 5, 1), 9);
    assert_eq!(run(&ir, 0xffff_ffff, 0), 0);
}

#[test]
fn a_condition_bit_moved_out_of_the_condition_register_is_that_bit() {
    // cmpw 3, 4; mfcr 3; rlwinm 3, 3, 1, 31, 31: the bit of 3 < 4.
    let ir = lifted(&[0x7c03_2000, 0x7c60_0026, 0x5463_0ffe, RETURN]);
    assert_eq!(run(&ir, 1, 2), 1);
    assert_eq!(run(&ir, 2, 1), 0);
    assert_eq!(run(&ir, 0x8000_0000, 0), 1);
    // The whole register, cleared first, gives the four bits of cr0 at
    // the top: li 5, 0; mtcrf 255, 5; mtxer 5; cmpw 3, 4; mfcr 3.
    let ir = lifted(&[
        0x38a0_0000,
        0x7caf_f120,
        0x7ca1_03a6,
        0x7c03_2000,
        0x7c60_0026,
        RETURN,
    ]);
    assert_eq!(run(&ir, 1, 2), 0x8000_0000);
    assert_eq!(run(&ir, 2, 1), 0x4000_0000);
    assert_eq!(run(&ir, 2, 2), 0x2000_0000);
}

#[test]
fn a_carry_goes_from_one_addition_to_the_next() {
    // addc 3, 3, 4; li 5, 0; adde 3, 5, 5: the carry out of r3 + r4.
    let ir = lifted(&[0x7c63_2014, 0x38a0_0000, 0x7c65_2914, RETURN]);
    assert_eq!(run(&ir, 0xffff_ffff, 1), 1);
    assert_eq!(run(&ir, 0xffff_fffe, 1), 0);
}

#[test]
fn the_frame_link_and_the_saved_return_address_are_not_stores() {
    // mflr 0; stwu 1, -16(1); stw 0, 20(1); addi 1, 1, 16; mtlr 0; blr
    let ir = lifted(&[
        0x7c08_02a6,
        0x9421_fff0,
        0x9001_0014,
        0x3821_0010,
        0x7c08_03a6,
        RETURN,
    ]);
    let stores = ir
        .blocks
        .iter()
        .flat_map(|block| &block.stmts)
        .filter(|stmt| matches!(stmt, Stmt::Store { .. }))
        .count();
    assert_eq!(stores, 0, "{}", ir.render());
}

#[test]
fn a_single_rounded_once_is_read_back_as_that_single() {
    // fadds 1, 1, 2; fmuls 1, 1, 1; blr: the second reads the first's
    // single, not the single of its double.
    let ir = lifted(&[0xec21_102a, 0xec21_0072, RETURN]);
    let rendered = ir.render();
    assert_eq!(rendered.matches("f.dtof.s(f1)").count(), 1, "{rendered}");
}

#[test]
fn functions_start_after_returns_and_at_frames_opened_after_calls() {
    // f: blr; g: stwu 1, -16(1); addi 1, 1, 16; blr
    let starts = function_starts(&code(&[RETURN, 0x9421_fff0, 0x3821_0010, RETURN]), 0x1000);
    assert!(starts.contains(&0x1004), "{starts:x?}");
    // A conditional return does not end a function.
    let starts = function_starts(&code(&[0x4d80_0020, 0x3860_0001, RETURN]), 0x1000);
    assert!(!starts.contains(&0x1004), "{starts:x?}");
}
