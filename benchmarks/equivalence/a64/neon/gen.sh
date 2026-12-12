#!/usr/bin/env bash
# Regenerates the clang AArch64 assembly of benchmarks/equivalence/a64/neon (tests: crates/nocompiler-rel/tests/a64.sh):
# neon.c at -O2 (NEON), -O2 with general registers only (scalar) and -O2 -march=armv8.2-a+dotprod
# (SDOT/UDOT); fp.c at -O0, -O2, -O2 -mcpu=cortex-a53 with -ffp-contract=off, and -O2 with
# -ffp-contract=fast (fmadd); fp_swap.s is fp_O2.s with axpy3's fadd operands swapped;
# mulelem.c with general registers only (against the hand-written by-element mulelem_lane.s), and
# mulelem_wrong.s, mulelem_lane.s with swmix16 unsigned and mix2 reading the wrong element.
set -eu
cd "$(dirname "$0")"
F=(--target=aarch64-unknown-elf -fomit-frame-pointer -fno-asynchronous-unwind-tables)
clang "${F[@]}" -O2 -S neon.c -o neon_O2.s
clang "${F[@]}" -O2 -mgeneral-regs-only -S neon.c -o neon_scalar.s
clang "${F[@]}" -O2 -march=armv8.2-a+dotprod -S neon.c -o neon_dot.s
clang "${F[@]}" -ffp-contract=off -O0 -S fp.c -o fp_O0.s
clang "${F[@]}" -ffp-contract=off -O2 -S fp.c -o fp_O2.s
clang "${F[@]}" -ffp-contract=off -O2 -mcpu=cortex-a53 -S fp.c -o fp_a53.s
clang "${F[@]}" -ffp-contract=fast -O2 -S fp.c -o fp_contract.s
sed '/^axpy3:/,/ret/s/fadd\td0, d0, d1/fadd\td0, d1, d0/' fp_O2.s > fp_swap.s
clang "${F[@]}" -O2 -mgeneral-regs-only -S mulelem.c -o mulelem_scalar.s
sed -e '/^swmix16:/,/ret/s/smlal/umlal/' -e '/^mix2:/,/ret/s/v3\.h\[1\]/v3.h[2]/' mulelem_lane.s > mulelem_wrong.s
