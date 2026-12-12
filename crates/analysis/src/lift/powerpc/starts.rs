use super::decode::{self, Instruction, Op};

/// How code is laid out: whether it is 64-bit, and whether its words are
/// most significant byte first.
#[derive(Clone, Copy)]
pub struct Variant {
    pub wide: bool,
    pub big: bool,
}

impl Variant {
    #[must_use]
    pub fn of(image: &vlk_loader::loader::Image) -> Self {
        Self {
            wide: image.isa == vlk_base::target::Isa::PowerPc64,
            big: image.byte_order() == Some(object::Endianness::Big),
        }
    }
}

fn instructions(bytes: &[u8], variant: Variant) -> Vec<Option<Instruction>> {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| decode::decode(super::word(*word, variant.big), variant.wide))
        .collect()
}

/// Where a call to `target` enters its function: at the setup of the TOC
/// pointer that a 64-bit function's local entry follows, when `bytes` hold
/// it.
fn entered(instructions: &[Option<Instruction>], base: u64, target: u64) -> u64 {
    let at = |address: u64| {
        address
            .checked_sub(base)
            .and_then(|offset| instructions.get(usize::try_from(offset / 4).ok()?))
            .and_then(|instruction| instruction.as_ref())
            .map(|instruction| instruction.word & 0xffff_0000)
    };
    let Some(start) = target.checked_sub(8) else {
        return target;
    };
    let sets_up =
        matches!(at(start), Some(0x3c4c_0000 | 0x3c40_0000)) && at(start + 4) == Some(0x3842_0000);
    if sets_up { start } else { target }
}

/// Every direct call and jump in `bytes`, as its address and its target.
pub(crate) fn direct_transfers(bytes: &[u8], base: u64, variant: Variant) -> Vec<(u64, u64)> {
    let instructions = instructions(bytes, variant);
    let mut out = Vec::new();
    for (index, instruction) in instructions.iter().enumerate() {
        let pc = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = instruction else {
            continue;
        };
        if instruction.op == Op::Branch
            && let Some(target) = instruction.target(pc, variant.wide)
        {
            out.push((pc, entered(&instructions, base, target)));
        }
    }
    out
}

/// Whether the instruction is `stwu r1, -n(r1)`, or in 64-bit code `stdu`,
/// which opens a frame.
fn opens_frame(instruction: &Instruction, variant: Variant) -> bool {
    matches!(
        instruction.op,
        Op::Store {
            bytes,
            update: true,
            indexed: false
        } if bytes == if variant.wide { 8 } else { 4 }
    ) && instruction.rt() == 1
        && instruction.ra() == 1
        && instruction.displacement() < 0
}

/// Function starts in code without symbols: call targets, and the first instruction
/// after a return, jump or data unless a branch of the same function goes to it.
/// A jump from another function is a tail call, so its target starts one too.
pub(crate) fn function_starts(bytes: &[u8], base: u64, variant: Variant) -> Vec<u64> {
    let instructions = instructions(bytes, variant);
    let inside = |address: u64| address >= base && address - base < bytes.len() as u64;
    let mut jumps: rustc_hash::FxHashMap<u64, Vec<u64>> = rustc_hash::FxHashMap::default();
    let mut starts = std::collections::BTreeSet::new();
    // A conditional branch stays in its function, so nothing between it
    // and where it goes starts another.
    let mut spans: Vec<(u64, u64)> = Vec::new();
    for (index, instruction) in instructions.iter().enumerate() {
        let pc = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = instruction else {
            continue;
        };
        let Some(target) = instruction.target(pc, variant.wide) else {
            continue;
        };
        let target = if instruction.op == Op::Branch {
            entered(&instructions, base, target)
        } else {
            target
        };
        match instruction.op {
            Op::Branch if instruction.record() => {
                if inside(target) {
                    starts.insert(target);
                }
            }
            Op::Branch => jumps.entry(target).or_default().push(pc),
            Op::BranchConditional if target != pc.wrapping_add(4) => {
                spans.push((pc.min(target), pc.max(target)));
            }
            _ => {}
        }
    }
    spans.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (low, high) in spans {
        match merged.last_mut() {
            Some(last) if low <= last.1 => last.1 = last.1.max(high),
            _ => merged.push((low, high)),
        }
    }
    let spanned = |address: u64| {
        let after = merged.partition_point(|(low, _)| *low < address);
        after > 0 && address <= merged[after - 1].1
    };
    let mut candidates = Vec::new();
    let mut closed = false;
    let mut after_call = false;
    for (index, instruction) in instructions.iter().enumerate() {
        let pc = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = instruction else {
            closed = true;
            after_call = false;
            continue;
        };
        // nop, the padding between functions.
        if instruction.word == 0x6000_0000 {
            continue;
        }
        // A frame is not opened right after a call that returns: the
        // caller's frame is still open there. So that call does not
        // return, and a function starts.
        let opens = opens_frame(instruction, variant) || instruction.word == 0x7c08_02a6;
        if (closed || (opens && after_call)) && !spanned(pc) {
            candidates.push(pc);
        }
        // A jump through ctr may choose a switch case, which follows it.
        closed = match instruction.op {
            Op::Branch => !instruction.record(),
            Op::BranchToLink => instruction.rt() & 0x14 == 0x14 && !instruction.record(),
            Op::Trap { .. } => instruction.rt() == 31,
            Op::Illegal => true,
            _ => false,
        };
        after_call = instruction.record()
            && matches!(
                instruction.op,
                Op::Branch | Op::BranchToLink | Op::BranchToCount
            );
    }
    loop {
        let function = |address: u64| starts.range(..=address).next_back().copied();
        let found: Vec<u64> = candidates
            .iter()
            .copied()
            .filter(|candidate| !starts.contains(candidate))
            .filter(|candidate| {
                let own = function(candidate.saturating_sub(1));
                !jumps
                    .get(candidate)
                    .is_some_and(|sources| sources.iter().any(|source| function(*source) == own))
            })
            .collect();
        if found.is_empty() {
            break;
        }
        starts.extend(found);
    }
    starts.into_iter().collect()
}
