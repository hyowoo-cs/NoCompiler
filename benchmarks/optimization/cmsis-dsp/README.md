# CMSIS-DSP Q15 on Cortex-M7

`build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT_DIR` compiles `arm_fir_q15`,
`arm_biquad_cascade_df1_q15` and `arm_dot_prod_q15` into one static test image.
The baseline uses CMSIS-DSP `9f64ba31591e527c505951943b4b95b0eb2f834b`, CMSIS_5
`a65b7c9a3e6502127fdb80eb288d8cbdf251a6f4` (`CMSIS/Core/Include`), clang 23.1.6,
`-O3`, DSP and `ARM_MATH_LOOPUNROLL`. Baseline SHA-256 is
`9eeb18fa3692ea1aa611d04ea6e90dba538c2fb3c5196f60b085530d3305b8d2`.

## arm_dot_prod_q15

The [candidate](candidates/dot_prod_q15.s) reuses the two load registers after the first
`smlald` to free the input pointers for direct increments. It keeps the loads and
64-bit accumulations in order. The loop body goes from 11 to 9 instructions and 7.00 to
6.00 estimated cycles per four samples (llvm-mca Cortex-M7, 1,000 iterations, branch excluded).

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/cmsis-dsp-m7.elf OUT/dot.elf \
  arm_dot_prod_q15=candidates/dot_prod_q15.s
nocompiler equiv prove OUT/cmsis-dsp-m7.elf:arm_dot_prod_q15 OUT/dot.elf:arm_dot_prod_q15 \
  --in-place --cert certs/dot_prod_q15.rel
```

`test/diff_dot_q15.c` passed 4,000 cases under `qemu-arm`, including zero length, scalar
remainders, both halfword alignments and full-scale negative inputs. Build the candidate
with `clang --target=thumbv7em-none-eabihf -mcpu=cortex-m7 -c` and link against the baseline
`OUT/obj/arm_dot_prod_q15.o` with `clang --target=armv7a-linux-gnueabihf -mthumb
-ffreestanding -fomit-frame-pointer -nostdlib -static -fuse-ld=lld`.

The Rust checker reports a decode failure at `smlald` (0x800088c). Lean verification is pending.

## FIR and biquad loop schedules

The [FIR candidates](candidates) reschedule packed loads and 64-bit multiply-accumulates
in two loops. The estimated Cortex-M7 cycle counts per eight taps go from 9.02 to 8.02
and 11.00 to 9.02. The [biquad candidate](candidates/schedule_8000718.s)
starts the second sample's feedforward product before saturating the first sample and
brings forward the next pair's input rotation. Its estimate goes from 28.02 to 26.02
cycles per two samples. Estimates use llvm-mca over 100 iterations and exclude branches.

`test/diff_filters_q15.c` passed 4,000 QEMU cases per function, comparing firmware bytes
with their patched copies and checking both output and filter state.

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/cmsis-dsp-m7.elf OUT/candidates.elf \
  arm_fir_q15+0x2a8:48=candidates/schedule_80002b0.s \
  arm_fir_q15+0x3c8:46=candidates/schedule_80003d0.s \
  arm_biquad_cascade_df1_q15+0x68:94=candidates/schedule_8000718.s \
  arm_dot_prod_q15=candidates/dot_prod_q15.s
```

Candidate image SHA-256 `b1c661050b8db8f0d0b574b93d16173f10b2ad5eeb0cb1edb6ad76031aa89f05`.
Equivalence proofs for the filter schedules are pending.
