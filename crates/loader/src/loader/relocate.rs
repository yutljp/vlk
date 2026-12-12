use rustc_hash::FxHashMap;
use std::borrow::Cow;

use object::read::{File as ObjFile, Object, ObjectSection, ObjectSymbol, ObjectSymbolTable};
use object::{RelocationFlags, RelocationKind, RelocationTarget, SectionIndex, SectionKind};

/// Base addresses for the sections of an ELF or COFF relocatable object,
/// whose sections all start at zero: the allocated sections follow one another
/// in file order, each at its alignment. Other files keep their addresses.
pub(super) fn layout(file: &ObjFile) -> FxHashMap<SectionIndex, u64> {
    let mut bases = FxHashMap::default();
    let relocatable = file.kind() == object::ObjectKind::Relocatable
        && matches!(
            file.format(),
            object::BinaryFormat::Elf | object::BinaryFormat::Coff
        );
    if !relocatable {
        return bases;
    }
    // MIPS and PowerPC code reaches what it names through a table of
    // addresses, which it loads: those are told from small constants, and
    // from the address nothing is at, when the object does not start at zero.
    let mut cursor: u64 = if matches!(
        file.architecture(),
        object::Architecture::Mips
            | object::Architecture::Mips64
            | object::Architecture::PowerPc
            | object::Architecture::PowerPc64
    ) {
        0x1_0000
    } else {
        0
    };
    for section in file.sections() {
        if !allocated(&section) {
            continue;
        }
        // Sizes no address space holds leave the sections after unplaced.
        let align = section.align().max(1);
        let Some(base) = cursor.div_ceil(align).checked_mul(align) else {
            break;
        };
        let Some(end) = base.checked_add(section.size()) else {
            break;
        };
        bases.insert(section.index(), base);
        cursor = end;
    }
    bases
}

/// Whether the section occupies memory: an ELF section says so with its
/// flags, which also covers kinds such as unwind tables.
pub(super) fn allocated<'data>(section: &impl ObjectSection<'data>) -> bool {
    if let object::SectionFlags::Elf { sh_flags, .. } = section.flags() {
        return sh_flags.contains(object::elf::SHF_ALLOC);
    }
    matches!(
        section.kind(),
        SectionKind::Text
            | SectionKind::Data
            | SectionKind::ReadOnlyData
            | SectionKind::ReadOnlyDataWithRel
            | SectionKind::ReadOnlyString
            | SectionKind::UninitializedData
            | SectionKind::Tls
            | SectionKind::UninitializedTls
    )
}

pub(super) fn symbol_address<'data>(
    symbol: &impl ObjectSymbol<'data>,
    bases: &FxHashMap<SectionIndex, u64>,
) -> u64 {
    let base = symbol
        .section_index()
        .and_then(|index| bases.get(&index))
        .copied()
        .unwrap_or(0);
    base.wrapping_add(symbol.address())
}

/// Where each RISC-V instruction that holds the high part of a pc-relative
/// address points, by the instruction's address. A relocation for the low
/// part names that instruction, not the target.
fn riscv_high_parts(file: &ObjFile, bases: &FxHashMap<SectionIndex, u64>) -> FxHashMap<u64, u64> {
    let mut high_parts = FxHashMap::default();
    for section in file.sections() {
        let Some(base) = bases.get(&section.index()) else {
            continue;
        };
        for (offset, relocation) in section.relocations() {
            if !matches!(
                relocation.flags(),
                RelocationFlags::Elf {
                    r_type: object::elf::R_RISCV_PCREL_HI20
                }
            ) {
                continue;
            }
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            if symbol.is_undefined() {
                continue;
            }
            let value = symbol_address(&symbol, bases).wrapping_add_signed(relocation.addend());
            high_parts.insert(base.wrapping_add(offset), value);
        }
    }
    high_parts
}

/// A relocation against an undefined symbol, or of a kind this does not model, leaves
/// its place as the object has it.
pub(super) fn apply(
    file: &ObjFile,
    bases: &FxHashMap<SectionIndex, u64>,
    bytes: &mut Cow<'_, [u8]>,
) {
    // Debug information is not loaded: it and the offsets into it start at
    // zero.
    let debug = |index: SectionIndex| {
        !bases.is_empty()
            && file
                .section_by_index(index)
                .and_then(|section| section.name())
                .is_ok_and(|name| name.starts_with(".debug"))
    };
    let riscv = matches!(
        file.architecture(),
        object::Architecture::Riscv32 | object::Architecture::Riscv64
    );
    let high_parts = if riscv {
        riscv_high_parts(file, bases)
    } else {
        FxHashMap::default()
    };
    let toc = toc_base(file, bases);
    for section in file.sections() {
        let base = match bases.get(&section.index()) {
            Some(base) => *base,
            None if debug(section.index()) => 0,
            None => continue,
        };
        let Some((file_offset, _)) = section.file_range() else {
            continue;
        };
        for (offset, relocation) in section.relocations() {
            let target = match relocation.target() {
                RelocationTarget::Symbol(index) => match file.symbol_by_index(index) {
                    Ok(symbol) if !symbol.is_undefined() => symbol_address(&symbol, bases)
                        .wrapping_add(local_entry(&symbol, &relocation)),
                    Ok(symbol)
                        if symbol.name() == Ok(".TOC.")
                            && let Some(toc) = toc =>
                    {
                        toc
                    }
                    _ => continue,
                },
                RelocationTarget::Section(index) => match bases.get(&index) {
                    Some(base) => *base,
                    None if debug(index) => 0,
                    None => continue,
                },
                _ => continue,
            };
            let Some(place) = usize::try_from(file_offset.saturating_add(offset)).ok() else {
                continue;
            };
            let pc = base.wrapping_add(offset);
            if riscv {
                if let RelocationFlags::Elf { r_type } = relocation.flags() {
                    let value = target.wrapping_add_signed(relocation.addend());
                    patch_riscv(bytes.to_mut(), place, pc, value, r_type, &high_parts);
                }
                continue;
            }
            if file.architecture() == object::Architecture::PowerPc {
                if let RelocationFlags::Elf { r_type } = relocation.flags() {
                    let value = target.wrapping_add_signed(relocation.addend());
                    patch_powerpc(bytes.to_mut(), place, pc, value, r_type);
                }
                continue;
            }
            if file.architecture() == object::Architecture::PowerPc64 {
                if let RelocationFlags::Elf { r_type } = relocation.flags() {
                    let value = target.wrapping_add_signed(relocation.addend());
                    let fields = Fields {
                        place,
                        pc,
                        big: !file.is_little_endian(),
                    };
                    patch_powerpc64(bytes.to_mut(), fields, value, toc.unwrap_or(0), r_type);
                }
                continue;
            }
            // The patch reads and writes its field least significant byte
            // first: a big-endian file's field is turned round for it.
            let field = usize::from(relocation.size() / 8);
            let turn = |bytes: &mut [u8]| {
                if !file.is_little_endian()
                    && let Some(field) = place
                        .checked_add(field)
                        .and_then(|end| bytes.get_mut(place..end))
                {
                    field.reverse();
                }
            };
            turn(bytes.to_mut());
            patch(bytes.to_mut(), place, pc, target, &relocation);
            turn(bytes.to_mut());
        }
    }
}

pub(super) fn end_of_sections(
    file: &ObjFile,
    bases: &FxHashMap<SectionIndex, u64>,
    alignment: u64,
) -> Option<u64> {
    file.sections()
        .filter_map(|section| {
            bases
                .get(&section.index())
                .and_then(|base| base.checked_add(section.size()))
        })
        .max()
        .and_then(|end| end.checked_next_multiple_of(alignment))
}

/// What relocating a MIPS object adds to it: the global offset table a
/// linker would build, through which position-independent code reaches
/// what it names.
pub(super) struct MipsTable {
    pub address: u64,
    pub bytes: Vec<u8>,
    /// What gp holds: 0x7ff0 past the table's start, as a linker sets it.
    pub global_pointer: u64,
    pub imports: Vec<(u64, String)>,
    /// The direct calls and jumps to symbols the object does not define:
    /// where each is, and the entry that stands for its symbol.
    pub outside_calls: Vec<(u64, u64)>,
}

/// The addends are in the instructions; the high half of an address takes the low
/// half's addend with it, from the relocation that follows.
pub(super) fn apply_mips(
    file: &ObjFile,
    bases: &FxHashMap<SectionIndex, u64>,
    bytes: &mut Cow<'_, [u8]>,
) -> Option<MipsTable> {
    use object::elf::{
        R_MIPS_26, R_MIPS_CALL16, R_MIPS_GOT16, R_MIPS_GPREL16, R_MIPS_GPREL32, R_MIPS_HI16,
        R_MIPS_LO16, R_MIPS_PC16,
    };
    if file.architecture() == object::Architecture::Mips64 && !bases.is_empty() {
        return mips64::apply(file, bases, bytes);
    }
    if file.architecture() != object::Architecture::Mips || bases.is_empty() {
        return None;
    }
    let Some(address) = end_of_sections(file, bases, 16) else {
        return None;
    };
    let Some(global_pointer) = address.checked_add(0x7ff0) else {
        return None;
    };
    let mut entries: Vec<u64> = Vec::new();
    let mut pages: FxHashMap<u64, usize> = FxHashMap::default();
    let mut symbols: FxHashMap<object::SymbolIndex, usize> = FxHashMap::default();
    let mut imports = Vec::new();
    let mut outside_calls = Vec::new();
    let displacement = |index: usize| (index as i64 * 4 - 0x7ff0) as u32 & 0xffff;
    let with_low = |word: u32, low: u32| word & 0xffff_0000 | low & 0xffff;
    let big = !file.is_little_endian();
    let read = |bytes: &[u8], place: usize| {
        read_u32(bytes, place).map(|word| if big { word.swap_bytes() } else { word })
    };
    let write = |bytes: &mut [u8], place: usize, word: u32| {
        write_u32(bytes, place, if big { word.swap_bytes() } else { word });
    };
    for section in file.sections() {
        let Some(base) = bases.get(&section.index()).copied() else {
            continue;
        };
        let Some((file_offset, _)) = section.file_range() else {
            continue;
        };
        // The high halves that wait for the low half's addend: where each
        // is, its address, whether it is an entry of the table, and what
        // it refers to.
        let mut waiting: Vec<(usize, u64, bool, Option<u64>, bool)> = Vec::new();
        for (offset, relocation) in section.relocations() {
            let RelocationFlags::Elf { r_type } = relocation.flags() else {
                continue;
            };
            let RelocationTarget::Symbol(index) = relocation.target() else {
                continue;
            };
            let Ok(symbol) = file.symbol_by_index(index) else {
                continue;
            };
            let Some(place) = usize::try_from(file_offset.saturating_add(offset)).ok() else {
                continue;
            };
            let Some(word) = read(bytes, place) else {
                continue;
            };
            let pc = base.wrapping_add(offset);
            let displaced = symbol.name() == Ok("_gp_disp");
            let defined = (!symbol.is_undefined()).then(|| symbol_address(&symbol, bases));
            match r_type {
                R_MIPS_HI16 if displaced || defined.is_some() => {
                    waiting.push((place, pc, false, defined, displaced));
                }
                // A local symbol's entry holds the high half of its
                // address, and a low half follows.
                R_MIPS_GOT16 if symbol.is_local() && defined.is_some() => {
                    waiting.push((place, pc, true, defined, false));
                }
                R_MIPS_LO16 if displaced || defined.is_some() => {
                    let low = i64::from(word as u16 as i16);
                    for (place, high_pc, entry, target, displaced) in waiting.drain(..) {
                        let Some(high) = read(bytes, place) else {
                            continue;
                        };
                        let addend = (i64::from(high & 0xffff) << 16).wrapping_add(low);
                        let value = if displaced {
                            global_pointer
                                .wrapping_sub(high_pc)
                                .wrapping_add_signed(addend)
                        } else {
                            target.unwrap_or(0).wrapping_add_signed(addend)
                        };
                        let page = value.wrapping_add(0x8000) & !0xffff;
                        let field = if entry {
                            let index = *pages.entry(page).or_insert_with(|| {
                                entries.push(page);
                                entries.len() - 1
                            });
                            displacement(index)
                        } else {
                            (page >> 16) as u32
                        };
                        write(bytes.to_mut(), place, with_low(high, field));
                    }
                    let value = if displaced {
                        global_pointer
                            .wrapping_sub(pc)
                            .wrapping_add(4)
                            .wrapping_add_signed(low)
                    } else {
                        defined.unwrap_or(0).wrapping_add_signed(low)
                    };
                    write(bytes.to_mut(), place, with_low(word, value as u32));
                }
                // The entry of a symbol other modules may define holds
                // its address, or stands for an import.
                R_MIPS_GOT16 | R_MIPS_CALL16 => {
                    let index = *symbols.entry(index).or_insert_with(|| {
                        entries.push(defined.unwrap_or(0));
                        let slot = address + (entries.len() as u64 - 1) * 4;
                        if defined.is_none()
                            && let Ok(name) = symbol.name()
                        {
                            imports.push((slot, name.to_owned()));
                        }
                        entries.len() - 1
                    });
                    write(bytes.to_mut(), place, with_low(word, displacement(index)));
                }
                R_MIPS_26 => {
                    if let Some(target) = defined {
                        let value = target.wrapping_add(u64::from(word & 0x03ff_ffff) << 2);
                        let field = (value >> 2) as u32 & 0x03ff_ffff;
                        write(bytes.to_mut(), place, word & 0xfc00_0000 | field);
                    } else if let Ok(name) = symbol.name() {
                        // The instruction cannot hold a symbol another
                        // module defines: an entry stands for it.
                        let index = *symbols.entry(index).or_insert_with(|| {
                            entries.push(0);
                            let slot = address + (entries.len() as u64 - 1) * 4;
                            imports.push((slot, name.to_owned()));
                            entries.len() - 1
                        });
                        outside_calls.push((pc, address + index as u64 * 4));
                    }
                }
                R_MIPS_PC16 => {
                    if let Some(target) = defined {
                        let addend = i64::from(word as u16 as i16) << 2;
                        let value = target.wrapping_add_signed(addend).wrapping_sub(pc);
                        write(bytes.to_mut(), place, with_low(word, (value >> 2) as u32));
                    }
                }
                R_MIPS_GPREL16 => {
                    if let Some(target) = defined {
                        let value = target
                            .wrapping_add_signed(i64::from(word as u16 as i16))
                            .wrapping_sub(global_pointer);
                        write(bytes.to_mut(), place, with_low(word, value as u32));
                    }
                }
                R_MIPS_GPREL32 => {
                    if let Some(target) = defined {
                        let value = target
                            .wrapping_add(u64::from(word))
                            .wrapping_sub(global_pointer);
                        write(bytes.to_mut(), place, value as u32);
                    }
                }
                _ => {}
            }
        }
    }
    Some(MipsTable {
        address,
        bytes: entries
            .iter()
            .flat_map(|entry| {
                if big {
                    (*entry as u32).to_be_bytes()
                } else {
                    (*entry as u32).to_le_bytes()
                }
            })
            .collect(),
        global_pointer,
        imports,
        outside_calls,
    })
}

/// Fills the pointers a dynamic loader would, at a load address of zero: a
/// relative relocation's addend, and the address of a symbol the image
/// defines itself. Pointers to symbols of other modules stay as they are.
pub(super) fn apply_dynamic(file: &ObjFile, bytes: &mut Cow<'_, [u8]>) {
    let Some(relocations) = file.dynamic_relocations() else {
        return;
    };
    // Dynamic relocations number the dynamic symbols, not the full table's.
    let Some(symbols) = file.dynamic_symbol_table() else {
        return;
    };
    let file_offset = |address: u64| {
        file.sections().find_map(|section| {
            let Some((offset, size)) = section.file_range() else {
                return None;
            };
            if address < section.address() || address - section.address() >= size {
                return None;
            }
            offset.checked_add(address - section.address())
        })
    };
    // The ELF types by machine: relative, then those holding a symbol's
    // address (absolute, GOT entry, PLT slot).
    let (relative, absolute): (u32, &[u32]) = match file.architecture() {
        object::Architecture::I386 => (8, &[1, 6, 7]),
        object::Architecture::X86_64 => (8, &[1, 6, 7]),
        object::Architecture::Aarch64 => (1027, &[257, 1025, 1026]),
        object::Architecture::Arm => (23, &[21]),
        object::Architecture::Riscv32 => (3, &[1, 5]),
        object::Architecture::Riscv64 => (3, &[2, 5]),
        object::Architecture::PowerPc => (22, &[1, 20, 21]),
        object::Architecture::PowerPc64 => (22, &[38, 20, 21]),
        _ => return,
    };
    let word = if file.is_64() { 8 } else { 4 };
    let big = !file.is_little_endian();
    for (address, relocation) in relocations {
        let RelocationFlags::Elf { r_type } = relocation.flags() else {
            continue;
        };
        let r_type = r_type.0;
        let Some(place) = file_offset(address).and_then(|offset| usize::try_from(offset).ok())
        else {
            continue;
        };
        let implicit = if relocation.has_implicit_addend() {
            if word == 4 {
                read_u32(bytes, place).map(|value| u64::from(turned(value, big)))
            } else {
                read_u64(bytes, place)
            }
        } else {
            Some(0)
        };
        let Some(implicit) = implicit else { continue };
        let addend = if file.architecture() == object::Architecture::I386 && matches!(r_type, 6 | 7)
        {
            0
        } else {
            (relocation.addend() as u64).wrapping_add(implicit)
        };
        let value = match relocation.target() {
            _ if r_type == relative => addend,
            _ if !absolute.contains(&r_type) => continue,
            RelocationTarget::Symbol(index) => match symbols.symbol_by_index(index) {
                Ok(symbol) if !symbol.is_undefined() && symbol.address() != 0 => {
                    symbol.address().wrapping_add(addend)
                }
                _ => continue,
            },
            _ => continue,
        };
        if word == 4 {
            let value = turned(value as u32, big);
            if read_u32(bytes, place) != Some(value) {
                write_u32(bytes.to_mut(), place, value);
            }
        } else {
            if read_u64(bytes, place) != Some(value) {
                write_u64(bytes.to_mut(), place, value);
            }
        }
    }
}

fn patch(bytes: &mut [u8], place: usize, pc: u64, symbol: u64, relocation: &object::Relocation) {
    let implicit = if relocation.has_implicit_addend() {
        match relocation.size() {
            32 => read_u32(bytes, place).map(|value| i64::from(value as i32)),
            64 => read_u64(bytes, place).map(|value| value as i64),
            _ => None,
        }
        .unwrap_or(0)
    } else {
        0
    };
    let value = symbol.wrapping_add_signed(relocation.addend().wrapping_add(implicit));
    let relative = value.wrapping_sub(pc);
    if let RelocationFlags::Elf { r_type } = relocation.flags()
        && let Some(()) = patch_aarch64(bytes, place, pc, value, r_type)
    {
        return;
    }
    match (relocation.kind(), relocation.encoding(), relocation.size()) {
        (RelocationKind::Absolute, object::RelocationEncoding::Generic, 64) => {
            write_u64(bytes, place, value)
        }
        (
            RelocationKind::Absolute,
            object::RelocationEncoding::Generic | object::RelocationEncoding::X86Signed,
            32,
        ) => write_u32(bytes, place, value as u32),
        (
            RelocationKind::Relative | RelocationKind::PltRelative,
            object::RelocationEncoding::Generic | object::RelocationEncoding::X86Branch,
            32,
        ) => write_u32(bytes, place, relative as u32),
        (RelocationKind::Relative, object::RelocationEncoding::Generic, 64) => {
            write_u64(bytes, place, relative)
        }
        _ => {}
    }
}

fn patch_aarch64(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    value: u64,
    r_type: object::elf::RelocationType,
) -> Option<()> {
    use object::elf;
    let Some(instruction) = read_u32(bytes, place) else {
        return None;
    };
    let low12 = (value & 0xfff) as u32;
    let patched = match r_type {
        elf::R_AARCH64_ADR_PREL_PG_HI21 | elf::R_AARCH64_ADR_PREL_PG_HI21_NC => {
            let pages = ((value & !0xfff).wrapping_sub(pc & !0xfff) as i64 >> 12) as u32;
            instruction & !((0x3 << 29) | (0x7ffff << 5))
                | ((pages & 0x3) << 29)
                | (((pages >> 2) & 0x7ffff) << 5)
        }
        elf::R_AARCH64_ADD_ABS_LO12_NC | elf::R_AARCH64_LDST8_ABS_LO12_NC => {
            instruction & !(0xfff << 10) | (low12 << 10)
        }
        elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26 => {
            let words = (value.wrapping_sub(pc) as i64 >> 2) as u32;
            instruction & !0x3ff_ffff | (words & 0x3ff_ffff)
        }
        _ => {
            let shifts = [
                (elf::R_AARCH64_LDST16_ABS_LO12_NC, 1),
                (elf::R_AARCH64_LDST32_ABS_LO12_NC, 2),
                (elf::R_AARCH64_LDST64_ABS_LO12_NC, 3),
                (elf::R_AARCH64_LDST128_ABS_LO12_NC, 4),
            ];
            let Some((_, shift)) = shifts.iter().find(|(kind, _)| *kind == r_type) else {
                return None;
            };
            instruction & !(0xfff << 10) | ((low12 >> shift) << 10)
        }
    };
    write_u32(bytes, place, patched);
    Some(())
}

/// The RISC-V relocations, including the sums and differences debug information is
/// written with. One of a kind this does not model leaves its place as it is.
fn patch_riscv(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    value: u64,
    r_type: object::elf::RelocationType,
    high_parts: &FxHashMap<u64, u64>,
) {
    use object::elf;
    let relative = value.wrapping_sub(pc);
    let upper = |instruction: u32, value: u64| {
        instruction & 0xfff | (value.wrapping_add(0x800) as u32 & 0xffff_f000)
    };
    let immediate =
        |instruction: u32, value: u64| instruction & 0x000f_ffff | (value as u32 & 0xfff) << 20;
    let store = |instruction: u32, value: u64| {
        let value = value as u32;
        instruction & 0x01ff_f07f | (value >> 5 & 0x7f) << 25 | (value & 0x1f) << 7
    };
    let word = |bytes: &mut [u8], patched: &dyn Fn(u32) -> u32| {
        if let Some(instruction) = read_u32(bytes, place) {
            write_u32(bytes, place, patched(instruction));
        }
    };
    let half = |bytes: &mut [u8], patched: &dyn Fn(u16) -> u16| {
        if let Some(slice) = bytes.get_mut(place..place.saturating_add(2))
            && let Ok(pair) = <[u8; 2]>::try_from(&*slice)
        {
            slice.copy_from_slice(&patched(u16::from_le_bytes(pair)).to_le_bytes());
        }
    };
    let stored = |bytes: &mut [u8], size: usize, change: &dyn Fn(u64) -> u64| {
        let Some(slice) = bytes.get_mut(place..place.saturating_add(size)) else {
            return;
        };
        let mut held = [0u8; 8];
        held[..size].copy_from_slice(slice);
        let changed = change(u64::from_le_bytes(held)).to_le_bytes();
        slice.copy_from_slice(&changed[..size]);
    };
    let bit = |value: u64, from: u32, to: u32| ((value >> from & 1) as u32) << to;
    let bits = |value: u64, from: u32, width: u32, to: u32| {
        ((value >> from) as u32 & ((1 << width) - 1)) << to
    };
    match r_type {
        elf::R_RISCV_BRANCH => word(bytes, &|instruction| {
            instruction & 0x01ff_f07f
                | bit(relative, 12, 31)
                | bits(relative, 5, 6, 25)
                | bits(relative, 1, 4, 8)
                | bit(relative, 11, 7)
        }),
        elf::R_RISCV_JAL => word(bytes, &|instruction| {
            instruction & 0xfff
                | bit(relative, 20, 31)
                | bits(relative, 1, 10, 21)
                | bit(relative, 11, 20)
                | bits(relative, 12, 8, 12)
        }),
        elf::R_RISCV_CALL | elf::R_RISCV_CALL_PLT => {
            word(bytes, &|instruction| upper(instruction, relative));
            if let Some(next) = read_u32(bytes, place.saturating_add(4)) {
                write_u32(bytes, place.saturating_add(4), immediate(next, relative));
            }
        }
        elf::R_RISCV_PCREL_HI20 => word(bytes, &|instruction| upper(instruction, relative)),
        elf::R_RISCV_PCREL_LO12_I | elf::R_RISCV_PCREL_LO12_S => {
            // `value` is the address of the instruction with the high part.
            let Some(target) = high_parts.get(&value) else {
                return;
            };
            let low = target.wrapping_sub(value);
            if r_type == elf::R_RISCV_PCREL_LO12_I {
                word(bytes, &|instruction| immediate(instruction, low));
            } else {
                word(bytes, &|instruction| store(instruction, low));
            }
        }
        elf::R_RISCV_HI20 => word(bytes, &|instruction| upper(instruction, value)),
        elf::R_RISCV_LO12_I => word(bytes, &|instruction| immediate(instruction, value)),
        elf::R_RISCV_LO12_S => word(bytes, &|instruction| store(instruction, value)),
        elf::R_RISCV_RVC_BRANCH => half(bytes, &|instruction| {
            let field = bit(relative, 8, 12)
                | bits(relative, 3, 2, 10)
                | bits(relative, 6, 2, 5)
                | bits(relative, 1, 2, 3)
                | bit(relative, 5, 2);
            instruction & 0xe383 | field as u16
        }),
        elf::R_RISCV_RVC_JUMP => half(bytes, &|instruction| {
            let field = bit(relative, 11, 12)
                | bit(relative, 4, 11)
                | bits(relative, 8, 2, 9)
                | bit(relative, 10, 8)
                | bit(relative, 6, 7)
                | bit(relative, 7, 6)
                | bits(relative, 1, 3, 3)
                | bit(relative, 5, 2);
            instruction & 0xe003 | field as u16
        }),
        elf::R_RISCV_64 => stored(bytes, 8, &|_| value),
        elf::R_RISCV_32 | elf::R_RISCV_SET32 => stored(bytes, 4, &|_| value),
        elf::R_RISCV_32_PCREL => stored(bytes, 4, &|_| relative),
        elf::R_RISCV_SET16 => stored(bytes, 2, &|_| value),
        elf::R_RISCV_SET8 => stored(bytes, 1, &|_| value),
        elf::R_RISCV_SET6 => stored(bytes, 1, &|held| held & 0xc0 | value & 0x3f),
        elf::R_RISCV_SUB6 => stored(bytes, 1, &|held| {
            held & 0xc0 | (held & 0x3f).wrapping_sub(value) & 0x3f
        }),
        elf::R_RISCV_ADD8 => stored(bytes, 1, &|held| held.wrapping_add(value)),
        elf::R_RISCV_ADD16 => stored(bytes, 2, &|held| held.wrapping_add(value)),
        elf::R_RISCV_ADD32 => stored(bytes, 4, &|held| held.wrapping_add(value)),
        elf::R_RISCV_ADD64 => stored(bytes, 8, &|held| held.wrapping_add(value)),
        elf::R_RISCV_SUB8 => stored(bytes, 1, &|held| held.wrapping_sub(value)),
        elf::R_RISCV_SUB16 => stored(bytes, 2, &|held| held.wrapping_sub(value)),
        elf::R_RISCV_SUB32 => stored(bytes, 4, &|held| held.wrapping_sub(value)),
        elf::R_RISCV_SUB64 => stored(bytes, 8, &|held| held.wrapping_sub(value)),
        _ => {}
    }
}

fn turned(value: u32, big: bool) -> u32 {
    if big { value.swap_bytes() } else { value }
}

/// Patches a big-endian 32-bit PowerPC field: a word, a half of an address,
/// or a branch's displacement.
fn patch_powerpc(
    bytes: &mut [u8],
    place: usize,
    pc: u64,
    value: u64,
    r_type: object::elf::RelocationType,
) {
    use object::elf;
    let Some(word) = read_u32(bytes, place).map(u32::swap_bytes) else {
        return;
    };
    let relative = value.wrapping_sub(pc) as u32;
    let half = |field: u32| word & 0xffff_0000 | field & 0xffff;
    let patched = match r_type {
        elf::R_PPC_ADDR32 => value as u32,
        elf::R_PPC_REL32 => relative,
        elf::R_PPC_ADDR16_LO => half(value as u32),
        elf::R_PPC_ADDR16_HI => half((value >> 16) as u32),
        elf::R_PPC_ADDR16_HA => half((value.wrapping_add(0x8000) >> 16) as u32),
        elf::R_PPC_REL24 | elf::R_PPC_PLTREL24 | elf::R_PPC_LOCAL24PC => {
            word & !0x03ff_fffc | relative & 0x03ff_fffc
        }
        elf::R_PPC_REL14 => word & !0xfffc | relative & 0xfffc,
        _ => return,
    };
    write_u32(bytes, place, patched.swap_bytes());
}

/// The TOC pointer a linker gives a 64-bit PowerPC object it links: 0x8000
/// past the start of its `.got`, or else of its `.toc`, or else of where
/// its sections are laid out.
pub(super) fn toc_base(file: &ObjFile, bases: &FxHashMap<SectionIndex, u64>) -> Option<u64> {
    if file.architecture() != object::Architecture::PowerPc64 || bases.is_empty() {
        return None;
    }
    let placed = |name: &str| {
        file.section_by_name(name)
            .and_then(|section| bases.get(&section.index()).copied())
    };
    let start = placed(".got")
        .or_else(|| placed(".toc"))
        .or_else(|| bases.values().min().copied())?;
    start.checked_add(0x8000)
}

/// How far past a function's address a branch and link to it lands: the
/// local entry of a 64-bit PowerPC function, which its symbol gives, skips
/// the code that sets up the TOC pointer.
fn local_entry<'data>(symbol: &impl ObjectSymbol<'data>, relocation: &object::Relocation) -> u64 {
    let object::SymbolFlags::Elf { st_other, .. } = symbol.flags() else {
        return 0;
    };
    if relocation.flags()
        != (RelocationFlags::Elf {
            r_type: object::elf::R_PPC64_REL24,
        })
    {
        return 0;
    }
    match st_other.ppc64_local() {
        local @ 2..=6 => 1 << local,
        _ => 0,
    }
}

/// Where a relocated field lies: its place in the bytes, its address and
/// the byte order of its instruction or data.
#[derive(Clone, Copy)]
struct Fields {
    place: usize,
    pc: u64,
    big: bool,
}

fn patch_powerpc64(
    bytes: &mut [u8],
    fields: Fields,
    value: u64,
    toc: u64,
    r_type: object::elf::RelocationType,
) {
    use object::elf;
    let Fields { place, pc, big } = fields;
    let turn32 = |word: u32| if big { word.swap_bytes() } else { word };
    let relative = value.wrapping_sub(pc);
    let doubleword = match r_type {
        elf::R_PPC64_ADDR64 => Some(value),
        elf::R_PPC64_REL64 => Some(relative),
        _ => None,
    };
    if let Some(doubleword) = doubleword {
        write_u64(
            bytes,
            place,
            if big {
                doubleword.swap_bytes()
            } else {
                doubleword
            },
        );
        return;
    }
    let Some(word) = read_u32(bytes, place).map(turn32) else {
        return;
    };
    let from_toc = value.wrapping_sub(toc);
    let half = |field: u64| word & 0xffff_0000 | field as u32 & 0xffff;
    let ds = |field: u64| word & 0xffff_0003 | field as u32 & 0xfffc;
    let high = |field: u64| field >> 16;
    let adjusted = |field: u64| field.wrapping_add(0x8000) >> 16;
    let patched = match r_type {
        elf::R_PPC64_ADDR32 => value as u32,
        elf::R_PPC64_REL32 => relative as u32,
        elf::R_PPC64_REL24 => word & !0x03ff_fffc | relative as u32 & 0x03ff_fffc,
        elf::R_PPC64_REL14 => word & !0xfffc | relative as u32 & 0xfffc,
        elf::R_PPC64_ADDR16_LO => half(value),
        elf::R_PPC64_ADDR16_LO_DS => ds(value),
        elf::R_PPC64_ADDR16_HI => half(high(value)),
        elf::R_PPC64_ADDR16_HA => half(adjusted(value)),
        elf::R_PPC64_REL16_LO => half(relative),
        elf::R_PPC64_REL16_HI => half(high(relative)),
        elf::R_PPC64_REL16_HA => half(adjusted(relative)),
        elf::R_PPC64_TOC16 | elf::R_PPC64_TOC16_LO => half(from_toc),
        elf::R_PPC64_TOC16_DS | elf::R_PPC64_TOC16_LO_DS => ds(from_toc),
        elf::R_PPC64_TOC16_HI => half(high(from_toc)),
        elf::R_PPC64_TOC16_HA => half(adjusted(from_toc)),
        _ => return,
    };
    write_u32(bytes, place, turn32(patched));
}

fn read_u32(bytes: &[u8], place: usize) -> Option<u32> {
    let Some(end) = place.checked_add(4) else {
        return None;
    };
    let Some(field) = bytes.get(place..end) else {
        return None;
    };
    let Some(value) = field.try_into().ok() else {
        return None;
    };
    Some(u32::from_le_bytes(value))
}

fn read_u64(bytes: &[u8], place: usize) -> Option<u64> {
    let Some(end) = place.checked_add(8) else {
        return None;
    };
    let Some(field) = bytes.get(place..end) else {
        return None;
    };
    let Some(value) = field.try_into().ok() else {
        return None;
    };
    Some(u64::from_le_bytes(value))
}

fn write_u32(bytes: &mut [u8], place: usize, value: u32) {
    if let Some(field) = place
        .checked_add(4)
        .and_then(|end| bytes.get_mut(place..end))
    {
        field.copy_from_slice(&value.to_le_bytes());
    }
}

fn write_u64(bytes: &mut [u8], place: usize, value: u64) {
    if let Some(field) = place
        .checked_add(8)
        .and_then(|end| bytes.get_mut(place..end))
    {
        field.copy_from_slice(&value.to_le_bytes());
    }
}

mod mips64;

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod proofs {
    #[kani::proof]
    #[kani::unwind(20)]
    fn relocation_words() {
        let mut bytes: [u8; 16] = kani::any();
        let original = bytes;
        let len: usize = kani::any();
        kani::assume(len <= bytes.len());
        let place: usize = kani::any();
        let value: u64 = kani::any();
        super::write_u64(&mut bytes[..len], place, value);
        if place <= len && len - place >= 8 {
            assert_eq!(super::read_u64(&bytes[..len], place), Some(value));
            for index in 0..bytes.len() {
                if index < place || index >= place + 8 {
                    assert_eq!(bytes[index], original[index]);
                }
            }
        } else {
            assert_eq!(super::read_u64(&bytes[..len], place), None);
            assert_eq!(bytes, original);
        }
        let value: u32 = kani::any();
        let original = bytes;
        super::write_u32(&mut bytes[..len], place, value);
        if place <= len && len - place >= 4 {
            assert_eq!(super::read_u32(&bytes[..len], place), Some(value));
            for index in 0..bytes.len() {
                if index < place || index >= place + 4 {
                    assert_eq!(bytes[index], original[index]);
                }
            }
        } else {
            assert_eq!(super::read_u32(&bytes[..len], place), None);
            assert_eq!(bytes, original);
        }
        kani::cover!(
            len == 16 && place == 12,
            "the last complete 32-bit word is written"
        );
        kani::cover!(
            place == usize::MAX,
            "an overflowing write offset is rejected"
        );
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn aarch64_relocation() {
        let instruction: u32 = kani::any();
        let pc: u64 = kani::any();
        let value: u64 = kani::any();
        let kind: u32 = kani::any();
        let mut bytes = instruction.to_le_bytes();
        let _ = super::patch_aarch64(&mut bytes, 0, pc, value, object::elf::RelocationType(kind));
        if kind == object::elf::R_AARCH64_CALL26.0 {
            let patched = u32::from_le_bytes(bytes);
            assert_eq!(patched & !0x03ff_ffff, instruction & !0x03ff_ffff);
            assert_eq!(
                patched & 0x03ff_ffff,
                (value.wrapping_sub(pc) >> 2) as u32 & 0x03ff_ffff
            );
            kani::cover!(value < pc, "a backward call is encoded");
            kani::cover!(
                value.wrapping_sub(pc) & 3 != 0,
                "an unaligned call target is checked"
            );
        }
    }
}
