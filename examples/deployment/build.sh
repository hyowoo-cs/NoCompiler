#!/usr/bin/env bash
# Linked ELF pairs for `nocompiler equiv prove` at level 2 (crates/nocompiler-rel/src/deploy.rs):
# RV64 ET_EXEC (add3_*.s here; the Linux loader model applies) and dynamically linked AArch64 PIEs
# (ET_DYN + PT_INTERP + PT_DYNAMIC: the relocation assumption stays a hypothesis), from the typed
# examples in examples/equivalence. Symbols are kept (FILE.elf:FUNCTION); the *-stripped.elf copy needs
# FILE.elf:START:END. The rv64-inplace_* files (inplace_*.s) are in-place replacements for
# `equiv prove --in-place`: add3 in a 16-byte slot, followed by unchanged code and data; _rodata, _code
# and _entry change the data, the other code, or the entry outside the slot; a64-inplace_* (a64_inplace_*.s) are the AArch64 ET_EXEC versions, a64-inplace_*.so the ET_DYN ones; thumb-inplace_* (thumb_inplace_*.s) the Thumb-2 ET_EXEC (ELF32) ones; a64-placed_l.so (a64_placed_l.s) is the original of the out-of-place
# example, its candidate a64_placed_cand.s. Hashes in
# SHA256SUMS.
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for f in add3_l add3_r add3_wrong add3_shift; do
    clang --target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64 -mno-relax \
        -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/$f.o" -o "rv64-$f.elf"
done
for f in inplace_l inplace_r inplace_rodata inplace_code; do
    clang --target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64 -mno-relax \
        -c "$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/$f.o" -o "rv64-$f.elf"
done
ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e twice "$scratch/inplace_r.o" \
    -o rv64-inplace_entry.elf
for f in inplace_l inplace_r inplace_rodata; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "a64_$f.s" -o "$scratch/a64_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/a64_$f.o" -o "a64-$f.elf"
done
# Thumb-2 (ARMv7E-M, ELF32 EM_ARM) ET_EXEC firmware versions: `--in-place` compares the file images
for f in inplace_l inplace_r inplace_rodata; do
    clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "thumb_$f.s" -o "$scratch/thumb_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/thumb_$f.o" -o "thumb-$f.elf"
done
# the same as shared objects (ET_DYN): `--in-place` compares the file images
for f in inplace_l inplace_r inplace_rodata; do
    ld.lld --build-id=none -z max-page-size=4096 -shared "$scratch/a64_$f.o" -o "a64-$f.so"
done
# several functions in place (`equiv prove ORIG PATCHED --function add3,dbl --in-place`): add3 and
# dbl replaced, mid between them unchanged (_r) or changed (_mid); ET_EXEC and ET_DYN
for f in inplace2_l inplace2_r inplace2_mid; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "a64_$f.s" -o "$scratch/a64_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e add3 "$scratch/a64_$f.o" -o "a64-$f.elf"
    ld.lld --build-id=none -z max-page-size=4096 -shared "$scratch/a64_$f.o" -o "a64-$f.so"
done
# out of place (`equiv prove ORIG.so:add3 CAND.s --patched OUT.so`): add3 in an 8-byte slot, 64
# zero bytes of unused text, a build-id note (PT_NOTE) for a new segment
clang --target=aarch64-unknown-elf -march=armv8.2-a -c a64_placed_l.s -o "$scratch/a64_placed_l.o"
ld.lld --build-id=sha1 -z max-page-size=4096 -shared "$scratch/a64_placed_l.o" -o a64-placed_l.so
# a switch through a jump table (br xN) against a table-free candidate, and a wrong candidate
for f in switch_l switch_r switch_wrong; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "a64_$f.s" -o "$scratch/a64_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld -e f "$scratch/a64_$f.o" -o "a64-$f.elf"
done
# a region out of place (`equiv prove ORIG.so:START:END CAND.s --patched OUT.so --new-segment`): the
# candidate's exit is an address of the original's code (`b orig_0x12a0`, a64_region.rel `exit`)
clang --target=aarch64-unknown-elf -march=armv8.2-a -c a64_region_l.s -o "$scratch/a64_region_l.o"
ld.lld --build-id=sha1 -z max-page-size=4096 -shared "$scratch/a64_region_l.o" -o a64-region_l.so
# the L4 example (lean/Tests/Rel/L4Main.lean): tests/regression/equivalence/replace_main_{l,r}.s at the L3 addresses
for f in l r; do
    clang --target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64 -mno-relax \
        -c "../../tests/regression/equivalence/replace_main_$f.s" -o "$scratch/main_$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout-main.ld -e main "$scratch/main_$f.o" \
        -o "rv64-main_$f.elf"
done
# The AArch64 L4 pair checks a typed replacement from separately loaded Linux ELFs.
for f in l r; do
    clang --target=aarch64-linux-gnu -c "../equivalence/a64/replace_main_$f.s" -o "$scratch/a64_main_$f.o"
    ld.lld -m aarch64elf -z max-page-size=4096 --no-relax -T layout-main-a64.ld -e main \
        "$scratch/a64_main_$f.o" -o "a64-main_$f.elf"
done
for f in sum sum_idx sum_wrong; do
    clang --target=aarch64-unknown-elf -march=armv8.2-a -c "../equivalence/a64/$f.s" -o "$scratch/$f.o"
    ld.lld --build-id=none -z max-page-size=4096 -pie --hash-style=gnu \
        --dynamic-linker /lib/ld-linux-aarch64.so.1 -e sum "$scratch/$f.o" -o "a64-pie-$f.elf"
done
ld.lld --build-id=none -z max-page-size=4096 -pie --hash-style=gnu \
    --dynamic-linker /lib/ld-linux-aarch64.so.1 -e sum --strip-all "$scratch/sum_idx.o" \
    -o a64-pie-sum_idx-stripped.elf
sha256sum -- *.elf *.so > SHA256SUMS
