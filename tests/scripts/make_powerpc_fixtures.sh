#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
OUT="$ROOT/tests/fixtures/powerpc"
TARGET="--target=powerpc-linux-gnu -mhard-float"
mkdir -p "$OUT"
for source in "$ROOT"/tests/cases/c/*.c; do
    name=$(basename "$source" .c)
    case "$name" in pe64 | shared_pointers | crt_windows | type_library*) continue ;; esac
    for optimization in O0 O2; do
        base="$OUT/$name.$optimization"
        clang $TARGET "-$optimization" -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
        ld.lld -m elf32ppc --entry=0 --unresolved-symbols=ignore-all -o "$base.elf" "$base.o"
        rm "$base.o"
    done
    llvm-strip --strip-debug "$OUT/$name.O2.elf" -o "$OUT/$name.O2.nodebug.elf"
done
for name in calls memory; do
    clang $TARGET -O2 -fno-inline "-ffile-prefix-map=$ROOT=." -c "$ROOT/tests/cases/c/$name.c" -o "$OUT/$name.O2.o"
done
clang $TARGET -O2 -fPIC -fno-inline -c "$ROOT/tests/cases/riscv64/imports.c" -o "$OUT/imports.o"
ld.lld -m elf32ppc -shared -o "$OUT/imports.O2.stripped.so" "$OUT/imports.o"
llvm-strip --strip-all "$OUT/imports.O2.stripped.so"
rm "$OUT/imports.o"
if grep -rl "$ROOT" "$OUT"; then
    echo "a local path is left in the fixtures" >&2
    exit 1
fi
clang --version | head -1 > "$OUT/toolchain.txt"
ld.lld --version | head -1 >> "$OUT/toolchain.txt"
