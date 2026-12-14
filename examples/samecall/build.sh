#!/usr/bin/env bash
# Builds the same-callee examples: f calls g (unchanged, at 0x10030) between two additions; r regroups
# f's additions, w changes one. Linked at 0x10000 (ET_EXEC): f's call returns to 0x10018.
# rec_*: f(n) = n + f(n - 1) (f(0) = 0) calling itself through the stub fs (`b f`, a PLT entry's
# stand-in); rec_r computes from x19, rec_w doubles n.
set -euo pipefail
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for f in l r w rec_l rec_r rec_w; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -Ttext=0x10000 "$scratch/$f.o" -o "$f.elf"
done
sha256sum l.elf r.elf w.elf rec_l.elf rec_r.elf rec_w.elf > SHA256SUMS
