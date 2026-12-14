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
