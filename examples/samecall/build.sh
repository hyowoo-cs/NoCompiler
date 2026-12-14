#!/usr/bin/env bash
# Builds the same-callee examples: f calls g (unchanged, at 0x10030) between two additions; r regroups
# f's additions, w changes one. Linked at 0x10000 (ET_EXEC): f's call returns to 0x10018.
set -euo pipefail
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for f in l r w; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -Ttext=0x10000 "$scratch/$f.o" -o "$f.elf"
done
sha256sum l.elf r.elf w.elf > SHA256SUMS
