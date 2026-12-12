use vlk_base::target::Isa;
use vlk_types::types::Convention;

#[derive(Clone, Copy)]
pub(super) enum Operation {
    Read,
    Write,
    Exit,
    Protect,
}

pub(super) fn operation(convention: Convention, number: u64) -> Option<Operation> {
    use Operation::*;
    match (convention, number) {
        (Convention::SyscallX86, 0)
        | (Convention::SyscallI386, 3)
        | (Convention::SyscallArm | Convention::SyscallRiscv, 63)
        | (Convention::SyscallMips, 4003)
        | (Convention::SyscallMips64, 5000)
        | (Convention::SyscallPowerPc | Convention::SyscallPowerPc64, 3) => Some(Read),
        (Convention::SyscallX86, 1)
        | (Convention::SyscallI386, 4)
        | (Convention::SyscallArm | Convention::SyscallRiscv, 64)
        | (Convention::SyscallMips, 4004)
        | (Convention::SyscallMips64, 5001)
        | (Convention::SyscallPowerPc | Convention::SyscallPowerPc64, 4) => Some(Write),
        (Convention::SyscallX86, 60 | 231)
        | (Convention::SyscallI386, 1 | 252)
        | (Convention::SyscallArm | Convention::SyscallRiscv, 93 | 94)
        | (Convention::SyscallMips, 4001 | 4246)
        | (Convention::SyscallMips64, 5058 | 5205)
        | (Convention::SyscallPowerPc | Convention::SyscallPowerPc64, 1 | 234) => Some(Exit),
        (Convention::SyscallX86, 10)
        | (Convention::SyscallI386, 125)
        | (Convention::SyscallArm | Convention::SyscallRiscv, 226)
        | (Convention::SyscallMips, 4125)
        | (Convention::SyscallMips64, 5010)
        | (Convention::SyscallPowerPc | Convention::SyscallPowerPc64, 125) => Some(Protect),
        _ => None,
    }
}

/// Linux numbers of the system calls that the `syscall` library function is
/// modelled for.
#[derive(Clone, Copy)]
pub(super) struct LibraryCallNumbers {
    pub(super) ptrace: u64,
    pub(super) getppid: u64,
    pub(super) prctl: u64,
    pub(super) mprotect: u64,
}

/// Returns the numbers used on `isa`, or `None` where the `syscall` library
/// function is not modelled.
pub(super) fn library_call_numbers(isa: Isa) -> Option<LibraryCallNumbers> {
    let (ptrace, getppid, prctl, mprotect) = match isa {
        Isa::X86_64 => (101, 110, 157, 10),
        Isa::I386 => (26, 64, 172, 125),
        Isa::AArch64 => (117, 173, 167, 226),
        Isa::PowerPc | Isa::PowerPc64 => (26, 64, 171, 125),
        Isa::Arm32
        | Isa::RiscV32
        | Isa::RiscV64
        | Isa::Mips32
        | Isa::Mips64
        | Isa::Wasm32
        | Isa::Unsupported => {
            return None;
        }
    };
    Some(LibraryCallNumbers {
        ptrace,
        getppid,
        prctl,
        mprotect,
    })
}
