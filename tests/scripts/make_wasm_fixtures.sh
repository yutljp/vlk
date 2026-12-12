#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
OUT="$ROOT/tests/fixtures/wasm"
LINK="--no-entry --export-all --allow-undefined"
mkdir -p "$OUT"
for source in "$ROOT"/tests/cases/c/*.c; do
    name=$(basename "$source" .c)
    case "$name" in pe64 | shared_pointers | crt_windows | type_library*) continue ;; esac
    for optimization in O0 O2; do
        base="$OUT/$name.$optimization"
        clang --target=wasm32 "-$optimization" -g -fno-inline "-ffile-prefix-map=$ROOT=." -c "$source" -o "$base.o"
        wasm-ld $LINK -o "$base.wasm" "$base.o"
        rm "$base.o"
    done
    clang --target=wasm32 -O2 -fno-inline -c "$source" -o "$OUT/$name.o"
    wasm-ld $LINK --strip-all -o "$OUT/$name.O2.stripped.wasm" "$OUT/$name.o"
    rm "$OUT/$name.o"
done
if grep -rl "$ROOT" "$OUT"; then
    echo "a local path is left in the fixtures" >&2
    exit 1
fi
clang --version | head -1 > "$OUT/toolchain.txt"
wasm-ld --version | head -1 >> "$OUT/toolchain.txt"
