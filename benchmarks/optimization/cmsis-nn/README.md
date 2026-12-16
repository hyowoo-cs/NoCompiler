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

## Patches

| Function | Change | qemu insns (person_detection) | llvm-mca a78ae (per inner iteration) | Differential | Proof |
| --- | --- | --- | --- | --- | --- |
| `arm_depthwise_conv_3x3_s8` | the three taps of a kernel row: `ldr s` of 4 input and 4 kernel bytes, `saddw` of the input offset, `sshll` + `mla` (16 → 7 insns per tap; the zero-padding test hoisted to one `tbnz`) | 9.81M → 5.87M (−40%); whole test 29.09M → 25.16M | 48.1 → 9.1 cycles, 59 → 26 insns (RThroughput 30 → 9) | `harness/dwdiff.c`: 5,283 random cases, 0 differ | blocked (below; `certs/dw3x3_taps.rel`) |
| `arm_nn_mat_mult_nt_t_s8` | 16-column loop: the 8 products of a 2×2 block folded pairwise (`sadalp`) into the 4 accumulators the preheader seeds, instead of `saddw`/`saddw2` into 16 (31 → 24 insns per iteration). The other 12 keep their start values, so the unchanged epilogue's add tree and `addv` give the same sums | 15.65M → 14.24M (−9%) | 12.1 → 8.1 cycles (RThroughput 12 → 8) | `harness/mmdiff.c`: 6,000 random cases, 0 differ | blocked (below; `certs/matmul_nt_t_sadalp.rel`: lane sums equal at the loop head) |

Both patched libraries pass person_detection_test (scores unchanged) and micro_speech_test. Each harness was also
run against a deliberately broken patch, and it flagged it (149 of 500 and 193 of 262 cases differ).

Patched libraries (from `scripts/patch.py`, in place): `libcmsis-nn.dw3x3.so`
`dc6f60bd739554006ffdbbd016c95fd93a03641647587e4f8fd0fba763ff60d4`, `libcmsis-nn.mm.so`
`bcbcdc09514257a29667e5b09a5979358645ef5fad662a444da7d8ed22166eb0`.

## Proof status: blocked on frame separation

Neither in-place proof is done yet. The certificates are identity certificates from `scripts/idcert.py`:

- a cut at every loop head, binding the live general registers and the live vector halves;
- the return address saved at `sp − 88` / `sp − 96` as a frame slot;
- for mat_mult, the 16 accumulators bound separately on each side, with one fact per 2×2 group that their
  32-bit lane sums are equal.

Both functions save `x30` in the prologue. Between the loop cuts and the `ret`, they store output bytes
through pointers derived from the arguments (`strb w14, [x3]`). The checker (Lean and its Rust port) treats a
jump as a return only when its target is the entry `x30`. So the reload of `x30` must pass those stores, which
needs the output pointer separated from the callee's fresh frame. That holds under the AArch64 ABI, but the
checker has no way to state it short of per-cut bounds invariants on the output pointer.

The fix proposed is a precondition that the callee's frame `[sp₀ − F, sp₀)` is its own. The Rust exploration
port can assume it (`REL_FRAME_PRIVATE=F`) to check the rest of a certificate, but there is no Lean
counterpart yet.

## Four-channel path in arm_depthwise_conv_s8

The most-executed block starts at 0x1b5fc (54,340 executions in the TFLM person
test and 248,160 in the speech test). The
[candidate](candidates/depthwise_conv_s8_smlal.s) uses a signed halfword
multiply-accumulate by element and a decrementing loop counter. The input-offset
contract in CMSIS-NN is −127 to 128, so the adjusted signed input byte fits in
a signed halfword.

```sh
python3 scripts/patch.py libcmsis-nn.so libcmsis-nn.smlal.so \
  0x1b5f8 56 candidates/depthwise_conv_s8_smlal.s
```

The inner loop goes from 12 to 10 instructions. Cortex-A78AE llvm-mca estimates
3.01 cycles per iteration for both. The differential harness ran 5,234 cases
with depth multipliers 1, 4 and 8 under QEMU. The person and speech tests
also matched. The in-place proof is pending.

The AArch64 depthwise and matrix patches were combined in one experimental
image with SHA-256
`ce341fbf912e5b7180c4a47fc05f3141cbde5837884f7b29c537ed86c6ca5dcd`.
The person detection and micro speech test executables produced identical
output to the baseline. On this x86-64 host with QEMU user mode, elapsed
time including process startup and test setup was 74.47 → 57.81 ms for
person detection and 69.47 → 65.16 ms for micro speech (median of 12 runs
per image, alternating run order, one warm-up per image). These are test
executable timings under emulation. Proofs for the AArch64 combined image
are pending.
