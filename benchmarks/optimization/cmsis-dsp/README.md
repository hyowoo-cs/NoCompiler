# CMSIS-DSP Q15 on Cortex-M7

`build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT_DIR` compiles `arm_fir_q15`,
`arm_biquad_cascade_df1_q15` and `arm_dot_prod_q15` into one static test image.
The baseline uses CMSIS-DSP `9f64ba31591e527c505951943b4b95b0eb2f834b`, CMSIS_5
`a65b7c9a3e6502127fdb80eb288d8cbdf251a6f4` (`CMSIS/Core/Include`), clang 23.1.6,
`-O3`, DSP and `ARM_MATH_LOOPUNROLL`. Baseline SHA-256 is
`9eeb18fa3692ea1aa611d04ea6e90dba538c2fb3c5196f60b085530d3305b8d2`.

## arm_dot_prod_q15 (proved)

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
remainders, both halfword alignments and full-scale negative inputs.

```sh
python3 ../cmsis-nn/cortex-m/scripts/diff_inplace.py OUT/cmsis-dsp-m7.elf OUT/dot.elf   test/diff_dot_q15.c arm_dot_prod_q15=dot
```

Lean returned `proved` (L2, exit 0, 119 s). `RelCheck.deployed_equiv` and
`RelCheck.in_place` bind the original and the patched images over
[0x8000878, 0x80008e4). The proof assumes a private 16-byte stack frame and link-time
loading. It uses 0 lines of hand-written Lean and the standard and native-decide axioms.
The Rust checker reports a decode failure at `smlald` (0x800088c).

Patched SHA-256 `1eeb2efd15a2d3c26a58481fdb8c67eadf43813bd25b0a7b8047558e434cc244`.

## FIR and biquad loop schedules

The [FIR candidates](candidates) reschedule packed loads and 64-bit multiply-accumulates
in two loops. The estimated Cortex-M7 cycle counts per eight taps go from 9.02 to 8.02
and 11.00 to 9.02. The [biquad candidate](candidates/schedule_8000718.s)
starts the second sample's feedforward product before saturating the first sample and
brings forward the next pair's input rotation. Its estimate goes from 28.02 to 26.02
cycles per two samples. Estimates use llvm-mca over 100 iterations and exclude branches.

`test/diff_filters_q15.c` passed 4,000 QEMU cases per function, comparing firmware bytes
with their patched copies and checking both output and filter state. Run them with the same driver, passing
`test/diff_filters_q15.c arm_fir_q15=fir arm_biquad_cascade_df1_q15=biquad`.

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/cmsis-dsp-m7.elf OUT/candidates.elf \
  arm_fir_q15+0x2a8:48=candidates/schedule_80002b0.s \
  arm_fir_q15+0x3c8:46=candidates/schedule_80003d0.s \
  arm_biquad_cascade_df1_q15+0x68:94=candidates/schedule_8000718.s \
  arm_dot_prod_q15=candidates/dot_prod_q15.s
```

Candidate image SHA-256 `b1c661050b8db8f0d0b574b93d16173f10b2ad5eeb0cb1edb6ad76031aa89f05`.
Equivalence proofs for the filter schedules are pending.

## Q15 matrix multiply and convolution

Run `build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT_DIR matrix-convolution` to
produce `OUT/dsp.elf`, SHA-256
`9a531471e793dcbe59eed3fe0342413f01a360e73990de635b021accb535da80`.
This image also links the matrix transpose called by `arm_mat_mult_q15`.

| Hot loop | Candidate | Cortex-M7 cycles per four products |
| --- | --- | --- |
| `arm_mat_mult_q15` | [Shared second-pair index](candidates/mat_mult_q15_loop.s) | 6.00 → 5.00 |
| `arm_conv_q15` | [Advance the input pointers directly](candidates/conv_q15_loop.s) | 7.00 → 6.00 |

The llvm-mca estimates exclude the back edge. The QEMU harness
`test/diff_mat_conv_q15.c` compared 4,000 cases for each kernel, including
transpose scratch, odd matrix dimensions and short convolution tails.

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/dsp.elf OUT/dsp-candidate.elf \
  arm_mat_mult_q15+0x98:34=candidates/mat_mult_q15_loop.s \
  arm_conv_q15+0x180:34=candidates/conv_q15_loop.s
python3 ../cmsis-nn/cortex-m/scripts/diff_inplace.py OUT/dsp.elf OUT/dsp-candidate.elf \
  test/diff_mat_conv_q15.c arm_mat_mult_q15=mat arm_conv_q15=conv
```

The equivalence proofs are pending.

## Q15 vector multiplication and power on Cortex-M7

Build `basic.elf` with `build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT basic`.
The multiplication loop fuses arithmetic shifts into `ssat`. The power
loop uses a post-indexed load to increment the input pointer. LLVM-MCA
estimates 23.00 → 17.00 and 6.00 → 5.00 cycles per four input elements,
respectively, excluding branches.

```sh
patch=../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/basic.elf OUT/basic-candidate.elf \
  arm_mult_q15+8:94=candidates/mult_q15_fused.s \
  arm_power_q15+0x10:26=candidates/power_q15_schedule.s
python3 "$diff" OUT/basic.elf OUT/basic-candidate.elf test/diff_basic.c \
  arm_mult_q15=mult arm_power_q15=power
```

All 4,000 QEMU cases matched per function, including zero lengths,
halfword-aligned buffers, and operands equal to `INT16_MIN`. The patched
SHA-256 is `7305ea6b3e16b5f7f4e15a645799f61dec47dde2f7e82212d824f84008578536`.
Proofs pending.

## Additional fixed-point filters

Build with `build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT more-filters`.
The patched loop schedules move independent loads and products earlier.
Cortex-M7 llvm-mca estimates the following cycles per iteration, excluding
the closing branch.

| Function | Original → candidate |
| --- | --- |
| `arm_correlate_q15` | 25.02 → 23.02 |
| `arm_fir_decimate_q15` | 13.02 → 11.01 |
| `arm_biquad_cascade_df1_q31` | 41.02 → 40.01 |

```sh
patch=../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/more-filters.elf OUT/more-filters-candidate.elf \
  arm_correlate_q15+0x210:104=candidates/correlate_q15_schedule.s \
  arm_fir_decimate_q15+0x148:58=candidates/fir_decimate_q15_schedule.s \
  arm_biquad_cascade_df1_q31+0x98:196=candidates/biquad_cascade_df1_q31_schedule.s
python3 "$diff" OUT/more-filters.elf OUT/more-filters-candidate.elf test/diff_more_filters.c \
  arm_correlate_q15=corr arm_fir_decimate_q15=dec arm_biquad_cascade_df1_q31=bq
```

The QEMU run matched all 4,000 cases per function, including filter state.
The patched SHA-256 is
`4750d738a3099966aea4c964e08148b3b7ce0db42b921a93a8bd9eebc964a09d`.
Proofs pending. The initial scheduling search measured no cycle improvement
in the selected `arm_fir_interpolate_q15` or `arm_fir_q31` loops.
