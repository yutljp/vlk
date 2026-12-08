#!/bin/sh
set -eu
mkdir -p tests/data/source_functions target
for arch in x86_64 aarch64; do
    for level in 0 2; do
        object="target/source_functions.$arch.O$level.o"
        clang --target="$arch-linux-gnu" -O"$level" -fno-inline -fno-stack-protector \
            -fPIC -c tests/cases/source_functions/functions.c -o "$object"
        case "$arch" in
            x86_64) emulation=elf_x86_64 ;;
            aarch64) emulation=aarch64elf ;;
        esac
        ld.lld -m "$emulation" -shared \
            -o "tests/data/source_functions/$arch.O$level.so" "$object"
    done
done
clang --version | head -1 > tests/data/source_functions/clang.txt
