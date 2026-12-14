# TensorFlow Lite Micro on AArch64

TFLM `dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1`, built by `scripts/build.sh` with
`OPTIMIZED_KERNEL_DIR=cmsis_nn` against CMSIS-NN v8.0.0 (`../cmsis-nn/scripts/build.sh`), zig's clang,
`aarch64-linux-gnu`, `-O3`, `BUILD_TYPE=release_with_logs`. The TFLM objects without CMSIS-NN's go into
`libtflm.so` (sha256 `c1827378b8f59151f1a83f6ad163bd86ba3bd2630693bbf391ae893f583d74ee`), and
`person_detection_test` and `micro_speech_test` link against `libtflm.so` and `libcmsis-nn.so`. Patching either
library changes what the tests run. Both tests pass under `qemu-aarch64-static`.

`measure.py` is the older RV64 showcase (`examples/rel/tflm`).

## Where the time goes

Measured qemu instruction counts (`scripts/qprof.py`):

- person_detection (29.09M instructions in all): 94% is in CMSIS-NN (`arm_nn_mat_mult_nt_t_s8` 53.8%,
  `arm_depthwise_conv_3x3_s8` 33.7%, `arm_depthwise_conv_s8` 6.5%). The patches and proofs are in
  `../cmsis-nn`.
- micro_speech (22.19M): the audio front end in `libtflm.so` and `arm_depthwise_conv_s8` (18.7%).
  - `kf_work` (kiss_fft fixed16, 36.4%) recurses, and the checker does not handle calls yet.
  - `Sqrt32` (4.9%) calls `MostSignificantBit32` through the PLT.
  - `MaxAbs16` (3.4%) wraps at −32768 (`abs` of int16), so it cannot be vectorized without a precondition
    on its input.
  - `FilterbankAccumulateChannels` (3.0%) and the window are already tight scalar code at `-O3`.
