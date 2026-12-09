use super::decode::{self, Instruction, Op};

fn instructions(bytes: &[u8]) -> Vec<Option<Instruction>> {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| decode::decode(u32::from_be_bytes(*word), false))
        .collect()
}

/// Every direct call and jump in `bytes`, as its address and its target.
pub(crate) fn direct_transfers(bytes: &[u8], base: u64) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for (index, instruction) in instructions(bytes).iter().enumerate() {
        let pc = base.wrapping_add(index as u64 * 4);
        let Some(instruction) = instruction else {
            continue;
        };
        if instruction.op == Op::Branch
            && let Some(target) = instruction.target(pc, false)
        {
            out.push((pc, target));
        }
    }
    out
}

/// Whether the instruction is `stwu r1, -n(r1)`, which opens a frame.
fn opens_frame(instruction: &Instruction) -> bool {
    matches!(
        instruction.op,
        Op::Store {
            bytes: 4,
            update: true,
            indexed: false
        }
    ) && instruction.rt() == 1
        && instruction.ra() == 1
        && instruction.displacement() < 0
}

/// Function starts in code without symbols: call targets, and the first instruction
/// after a return, jump or data unless a branch of the same function goes to it.
/// A jump from another function is a tail call, so its target starts one too.
pub(crate) fn function_starts(bytes: &[u8], base: u64) -> Vec<u64> {
    let instructions = instructions(bytes);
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
        let Some(target) = instruction.target(pc, false) else {
            continue;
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
        let opens = opens_frame(instruction) || instruction.word == 0x7c08_02a6;
        if (closed || (opens && after_call)) && !spanned(pc) {
            candidates.push(pc);
        }
        // A jump through ctr may choose a switch case, which follows it.
        closed = match instruction.op {
            Op::Branch => !instruction.record(),
            Op::BranchToLink => instruction.rt() & 0x14 == 0x14 && !instruction.record(),
            Op::Trap { .. } => instruction.rt() == 31,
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
