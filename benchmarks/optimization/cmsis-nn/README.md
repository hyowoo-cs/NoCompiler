# CMSIS-NN (and TFLite Micro's CMSIS-NN kernels) on AArch64: hot kernels, faster rewrites, equivalence proofs

CMSIS-NN v8.0.0 (`13c97dbb6f781d4aab38ed34e6e441f42b79aff4`) built as an AArch64 shared library by
`scripts/build.sh`: zig 0.16.0's clang, `aarch64-linux-gnu`, `-O3 -fPIC`, NEON baseline, no `-mcpu`, the
pure-C path (no DSP/MVE on AArch64), F16/F32 off. `libcmsis-nn.so` sha256
`84245fe0c2675e73cc19e3e936c842c37cffe65143b320b17d8db3f0c4ab2d41`.
The Cortex-M (Thumb-2) side is in `cortex-m/` (another agent's work).

TFLite Micro (`dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1`) is built with `OPTIMIZED_KERNEL_DIR=cmsis_nn` by
`../tflm/scripts/build.sh`; its `person_detection_test` and `micro_speech_test` are linked against
`libtflm.so` and this `libcmsis-nn.so`, so the tests run the library that is patched here.

Cycle numbers are **llvm-mca estimates** (LLVM 23, `-mcpu=cortex-a78ae`), not measurements. Instruction
counts are **measured** under qemu-aarch64 (`../tflm/scripts/qprof.py`: every translated block's length
times its executions, from qemu's `-d in_asm,exec,nochain`; no TCG plugins needed).

## Profile (where the time goes)

qemu instruction counts, whole test (two inferences for person detection, six audio cases for micro_speech):

| Function | person_detection (29.09M) | micro_speech (22.19M) |
| --- | --- | --- |
| `arm_nn_mat_mult_nt_t_s8` (1x1 conv) | 53.8% | |
| `arm_depthwise_conv_3x3_s8` | 33.7% | |
| `arm_depthwise_conv_s8` | 6.5% | 18.7% |
| TFLM kiss_fft `kf_work` (fixed16) | | 36.4% |
| TFLM `Sqrt32`, `MaxAbs16`, `FilterbankAccumulateChannels` | | 4.9%, 3.4%, 3.0% |

clang auto-vectorizes most of CMSIS-NN's pure-C loops on AArch64 (`smull`/`saddw` dot products, a NEON
requantization); what is left is in how it builds vectors.

## Recipe

| Step | Command |
| --- | --- |
| build both libraries and the two tests (into `~/work/tflm/out`) | `../tflm/scripts/build.sh` |
| profile | `../tflm/scripts/qprof.py --lib libtflm.so --lib libcmsis-nn.so --env LD_LIBRARY_PATH=. [--blocks F] -- ./person_detection_test` |
| patch a candidate into a copy | `scripts/patch.py IN.so OUT.so VA SIZE CAND.s` |
| live registers at an address | `scripts/live.py LIB START SIZE ADDR…` |
| identity certificate (cuts at the loop heads, live registers and vector halves equal) | `scripts/idcert.py LIB START SIZE --skip LO:HI …` |
| differential test | `harness/dwdiff.c` (dlopen both libraries; random shapes, offsets, multipliers, shifts) |
