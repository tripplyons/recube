#!/bin/sh
# Build the guest benchmark DOLs. Usage: bench/build.sh [SCALE] [outdir]
set -e
cd "$(dirname "$0")"
SCALE=${1:-1}
OUT=${2:-.}
CC=/opt/homebrew/opt/llvm/bin/clang
FLAGS="--target=powerpc-unknown-eabi -mcpu=750 -O2 -ffreestanding -fno-builtin -nostdlib -msoft-float -fno-pic -DSCALE=$SCALE"
mkdir -p "$OUT" obj
for p in crc sort matmul mixed; do
  $CC $FLAGS -fuse-ld=lld -Wl,-T,src/link.ld -Wl,--no-dynamic-linker -static src/crt0.S src/lib.c src/$p.c -o obj/$p.elf
  python3 -I ../tools/elf2dol.py obj/$p.elf "$OUT/$p.dol"
done
