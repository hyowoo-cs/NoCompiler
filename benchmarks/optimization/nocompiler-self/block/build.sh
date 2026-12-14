#!/usr/bin/env bash
# The constructor test of instDecidableEqTm.decEq as two functions at its address 0x4a7d8: blk_l the
# original's bytes [0x4a7d8, 0x4a978), blk_r the candidate's [0x4a7d8, 0x4a818) (from the patched library).
set -euo pipefail
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for f in blk_l blk_r; do
    clang --target=aarch64-unknown-elf -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -Ttext=0x4a7d8 "$scratch/$f.o" -o "$f.elf"
done
sha256sum blk_l.elf blk_r.elf > SHA256SUMS
