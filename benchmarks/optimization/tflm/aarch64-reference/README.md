# TFLM integer reference kernels on AArch64

`build.sh TFLM_DIR OUT` wraps the upstream inline reference functions at
TFLM commit `dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1`. The baseline was
built with AArch64 GCC 15.2.1 at `-O3 -mcpu=cortex-a78`. Its SHA-256 is
`a57a2091259d5333413f8d9a803cd2f1f690c2ce432e8e8f47e213f447c32c9d`.

| Function | Change | Cortex-A78 cycles per block, original → candidate |
| --- | --- | --- |
| `ConvPerChannel` | Signed byte dot product plus offset times sum of weights | 10.02 → 9.01 per 16 input channels |
| `DepthwiseConvPerChannel` | Keep index components in registers across the inner loop | 10.01 → 9.02 per in-bounds filter position and output channel |
| `AddElementwise` | Use saturating rounded high multiply and keep quantization parameters in registers | 34.02 → 28.03 per element on the common nonzero right-shift path |

The llvm-mca estimates exclude branches. The convolution requires
FEAT_DotProd. The add kernel uses the TFLM int8 parameter contract with
input and output shifts in `[-31, 0]`, and the quantization parameters in
separate storage from the output. It implements the double-rounding build.

```sh
python3 ../../cmsis-nn/scripts/patch.py OUT/reference.so OUT/reference-candidate.so \
  0x103a0 476 candidates/add_rdm.s \
  0x107d0 84 candidates/conv_dot.s \
  0x10e30 72 candidates/depthwise_index.s
aarch64-none-elf-g++ -O2 -DNDEBUG -ffreestanding '-DTFLITE_ABORT=__builtin_trap()' \
  -fno-exceptions -I TFLM_DIR -c test_reference.cc -o OUT/test.o
python3 ../../cmsis-nn/cortex-m/scripts/diff_inplace.py \
  OUT/reference.so OUT/reference-candidate.so OUT/test.o \
  baseline_add=add baseline_conv=conv baseline_depthwise=depthwise --arch aarch64
```

All 4,000 QEMU cases matched for each function. The convolution tests
include original vector and scalar paths, varying channel counts, dilation,
padding, bias and batch size. The patched SHA-256 is
`3fbb30f2fcebfec6d5c395afd5a61688216d20a6946291f9ccc457bacc80c74e`.
The dot-product and rounded-multiply candidates remain under proof.

## DepthwiseConvPerChannel index block (proved)

The [proved alternative](candidates/depthwise_keep_spill.s) keeps the stack
store and uses the register value directly in the index calculation.
LLVM-MCA estimates 10.01 → 9.02 Cortex-A78 cycles per block including the
candidate's branch to the shared continuation. All 4,000 QEMU comparisons
matched. The region `[0x10e30, 0x10e78)` was proved at L2 with exit 0
in 14.29 seconds, with no hand-written Lean lines. The patched library
SHA-256 is `45ebb5f64270e47ea8ffd61315761d51754e1b439d5cadd957a368560b78b206`.

```sh
python3 ../../cmsis-nn/scripts/patch.py OUT/reference.so OUT/depthwise-spill.so \
  0x10e30 72 candidates/depthwise_keep_spill.s
r=0x10e30:0x10e78
nocompiler equiv prove "OUT/reference.so:$r" "OUT/depthwise-spill.so:$r" \
  --in-place --cert certs/depthwise_keep_spill.rel
```

## AddElementwise requantization schedule (proved)

The schedule moves the multiply and shift preparation ahead of the
dependent comparisons. LLVM-MCA estimates 14.00 → 11.01 Cortex-A78
cycles for this block. L2 proved `[0x10424, 0x10478)` in 9.37 seconds,
exit 0, with no hand-written Lean. The 4,000 add QEMU comparisons matched.
The isolated SHA-256 is
`5e8b7db2aae77a157cc4f3de8dc910a673924a17ba9e7759f4e6d29c31d5bb4f`.

## Combined AArch64 reference library (proved)

The combined library covers the add schedule and the depthwise index block.
L2 reported `proved`, exit 0, in 24.85 seconds. All three reference kernel
harnesses matched in QEMU. The patched SHA-256 is
`7a57757ca7960cb7f7b686c875b913efa571b7530d1431f9d40590cbadadd5e7`.

```sh
python3 ../../cmsis-nn/scripts/patch.py OUT/reference.so OUT/reference-proved.so \
  0x10424 84 candidates/add_requant_schedule.s \
  0x10e30 72 candidates/depthwise_keep_spill.s
a=0x10424:0x10478
b=0x10e30:0x10e78
nocompiler equiv prove OUT/reference.so OUT/reference-proved.so --in-place \
  --function "$a,$b" --cert "$a=certs/add_requant_schedule.rel,$b=certs/depthwise_keep_spill.rel"
```

## Vector Add function equivalence

The Linux/AArch64 vector variant of `add_rdm.s` uses the two-lane
SQRDMULH encoding. [Replay the function check and native benchmark](../../native/arrays.md#function-equivalence-and-trust-boundary)
with `native/arrays.sh tflm SOURCE WORK --rdm`. The script checks the
reference and candidate images and produces `WORK/Lifted.lean` containing
`Tflm.Add.baseline_add`. The proof combines symbolic execution and Z3
checks from entry to return with a Lean proof for the lifted functions
over byte memory. The linked contract describes the trusted translation,
the private stack frame, the parameter separation and the FPSR limitation.
