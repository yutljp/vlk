#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
# -mmadd4 names the upstream default, which Debian's clang turns off.
FLAGS="-march=mips64r2 -mabi=64 -mhard-float -mmadd4"
build() {
    target=$1 emulation=$2 out=$3
    mkdir -p "$out"
    for source in "$ROOT"/tests/cases/c/*.c; do
        name=$(basename "$source" .c)
        case "$name" in pe64 | shared_pointers | crt_windows | type_library*) continue ;; esac
        for optimization in O0 O2; do
            base="$out/$name.$optimization"
            clang "--target=$target" $FLAGS "-$optimization" -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
            ld.lld -m "$emulation" --entry=0 --unresolved-symbols=ignore-all -o "$base.elf" "$base.o"
            rm "$base.o"
        done
        llvm-strip --strip-debug "$out/$name.O2.elf" -o "$out/$name.O2.nodebug.elf"
    done
    for name in calls memory; do
        clang "--target=$target" $FLAGS -O2 -fno-inline "-ffile-prefix-map=$ROOT=." -c "$ROOT/tests/cases/c/$name.c" -o "$out/$name.O2.o"
    done
    clang "--target=$target" $FLAGS -O2 -fPIC -fno-inline -c "$ROOT/tests/cases/riscv64/imports.c" -o "$out/imports.o"
    ld.lld -m "$emulation" -shared -o "$out/imports.O2.stripped.so" "$out/imports.o"
    llvm-strip --strip-all "$out/imports.O2.stripped.so"
    rm "$out/imports.o"
    if grep -rl "$ROOT" "$out"; then
        echo "a local path is left in the fixtures" >&2
        exit 1
    fi
}
build mips64el-linux-gnuabi64 elf64ltsmip "$ROOT/tests/fixtures/mips64"
# The same with the most significant byte of a word first.
build mips64-linux-gnuabi64 elf64btsmip "$ROOT/tests/fixtures/mips64be"
clang --version | head -1 > "$ROOT/tests/fixtures/mips64/toolchain.txt"
ld.lld --version | head -1 >> "$ROOT/tests/fixtures/mips64/toolchain.txt"
