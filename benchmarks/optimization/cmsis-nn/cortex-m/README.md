# CMSIS-NN on Cortex-M7 (Thumb-2, in place) — work in progress

- Image: `build.sh ~/work/tflm/cmsis-nn OUT` — CMSIS-NN v8.0.0 (13c97dbb), the 114 integer sources,
  clang 23.1.6 `--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mfloat-abi=hard -mfpu=fpv5-d16 -O3`
  (ARM_MATH_DSP), one static ET_EXEC (`support/m7.ld`, flash 0x08000000). sha256
  `53068bf825de510009576cb1869c2272daf5df4165a80395fcabe3bcf9032df5`.
- Candidates are written in place (`scripts/patch_inplace.py`) and proved with
  `nocompiler equiv prove ORIG.elf:F PATCHED.elf:F --in-place --cert certs/F.rel`.
- Status: `arm_q7_to_q15_with_offset` candidate (9 instead of 11 instructions per 4 bytes, same
  pipeline) with a hand certificate (`certs/q7_to_q15.rel`); the Thumb checker's Stage 1 does not
  finish within 15 min on it yet. Needs the checker changes on `rel/thumb-dsp-pack`.

## arm_nn_mat_mult_kernel_s8_s16 (candidate, not yet proved)

`candidates/mat_mult_kernel_s8_s16.s`: the original reassembled byte for byte (1222 bytes), with
the byte rotations folded into `sxtb16 …, ror #8` and the 2x2 SMLAD loop rescheduled (independent
loads and ALU ops in the SMLAD gaps); 1210 bytes in place.

| loop | instructions / iteration | llvm-mca Cortex-M7 cycles / iteration |
|---|---|---|
| 2x2 (4 SMLAD x 2) | 24 → 22 | 17 → 15 |
| 1x2 (2 SMLAD x 2) | 13 → 12 | 12 → 12 |

The rotation fold alone does not change mca's cycles (the M7 dual-issues the `ror`); the schedule
does. Differential test: `test/diff_mat_mult.c` (freestanding, qemu-arm) runs the original and the
candidate on 4000 random shapes and inputs (odd channel counts, bias or none, padded columns) and
compares every output byte and the returned pointer: equal; a variant with one `ror #8` dropped
differs. Build: assemble both as thumbv7em objects (symbols `mm_o`, `mm_c`), link with
`clang --target=armv7a-linux-gnueabihf -mthumb -ffreestanding -nostdlib -static -fuse-ld=lld`.
