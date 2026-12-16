# TFLM signal kernels on Cortex-M7

`build.sh TFLM_DIR OUT_DIR` builds the two upstream kernels at
`dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1` into a freestanding test ELF with clang
23.1.6 and `-O3`. Baseline SHA-256
`1e635a4fa7163c09dba13214826dfe5b890c428438496d652ccce08a2a5a4164`.

| Operator | Candidate | Cortex-M7 cycles per four samples |
| --- | --- | --- |
| `SpectrumToEnergy` | [Packed square sums](candidates/spectrum_to_energy_loop.s). Load three complex inputs as words and use `smuad`. Keep the fourth input split around the original pair-store. | 17.00 → 13.00 |
| `ApplyWindow` | [Halfword multiplies](candidates/apply_window_loop.s). Load unsigned halfwords and let `smulbb` sign-extend both operands. | 30.00 → 29.00 |

The estimates use llvm-mca over 1,000 iterations and exclude branches. The packed loads
require 4-byte alignment or normal memory with word unaligned access enabled.
`test_signal.c` passed 4,000 QEMU cases per operator, including negative spectrum
indices, clipping bounds, full-scale Q15 inputs and all shifts from 0 to 31.

```sh
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/signal.elf OUT/signal-candidate.elf \
  _ZN6tflite11tflm_signal16SpectrumToEnergyEPK7ComplexIsEiiiPj+0xb4:138=candidates/spectrum_to_energy_loop.s \
  _ZN11tflm_signal11ApplyWindowEPKsS1_iiPs+0x38:104=candidates/apply_window_loop.s
```

Run the differential test with `../../cmsis-nn/cortex-m/scripts/diff_inplace.py`,
passing both images and `test_signal.c`, followed by the mangled symbols above
with `=energy` and `=window` as the aliases.

Proof status: the [window certificate](certs/apply_window.rel) binds the loop's live
registers and the saved return address. The Rust checker reports a decode failure
on the original `ssat` at 0x80001b4. The spectrum function still needs a proof that
covers its clearing calls and the packed-versus-halfword loads.

The fixed16 `kf_work` radix-2 loop was also checked for a packed complex multiply.
Replacing the separate products with `smusd` and `smuadx` cut the estimated
resource bound from 42.5 to 39.5 cycles per two butterflies. The estimated
cycle count stayed at 57.0, so the signal image uses the original butterfly.

## Sqrt32

`build.sh TFLM_DIR OUT_DIR sqrt` builds the upstream `Sqrt32` together with
`MostSignificantBit32`. The eight-byte [replacement](candidates/sqrt32_clz.s)
computes the same leading-zero count directly after the zero-input return.
It removes a call from each nonzero input and keeps the compiler's radix-4
iteration layout and rounding.

```sh
f=_ZN6tflite11tflm_signal6Sqrt32Ej
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/sqrt.elf OUT/sqrt-candidate.elf \
  "$f+6:8=candidates/sqrt32_clz.s"
python3 ../../cmsis-nn/cortex-m/scripts/diff_inplace.py OUT/sqrt.elf OUT/sqrt-candidate.elf \
  test_sqrt32.c "$f=sqrt"
```

All 393,212 QEMU cases matched, including both sides of the rounding boundary
for every positive 16-bit unsigned root and the maximum 32-bit input. The
[certificate](certs/sqrt32.rel) is for the original and patched ELF. Proof pending.

## Fixed-point FFT butterflies

`build_fft.sh KISS_FFT_DIR OUT` builds the KissFFT 131.2.0 sources from TFLM's
dependency download as fixed16. The fixture exposes the local `kf_work` symbol
so the patch and QEMU harness use the compiler's actual inlined butterflies.
The baseline SHA-256 is
`0d6689ef9f9a1ef1e1a18466f70b9d8571fe7d1765019327340b1ae113e5e81a`.

```sh
patch=../../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/fft.elf OUT/fft-radix4.elf \
  kf_work+0x204:40=candidates/kf_bfly4_schedule_204.s \
  kf_work+0x26e:78=candidates/kf_bfly4_schedule_26e.s
python3 "$diff" OUT/fft.elf OUT/fft-radix4.elf test_fft.c kf_work=fft
```

The radix-4 patches reorder independent instructions in two straight-line
fragments. Cortex-M7 llvm-mca estimates 9.01 → 6.02 and 17.02 → 16.02 cycles
respectively for those fragments. The packed radix-2 trial can be replayed
with `kf_work+0xce2:94=candidates/kf_bfly2_fixed16.s`. Its single-butterfly
path executes 28 → 25 instructions and llvm-mca estimates 19.00 → 20.00 cycles.
QEMU matched the original on all 4,000 cases for each patched image across
FFT sizes 2 through 256, forward and inverse transforms, and input strides.
Proofs of the butterfly regions are pending.

## MaxAbs16 and FftAutoScale

`build.sh TFLM_DIR OUT maxabs` builds both functions with their original
dependency. In `MaxAbs16`, the packed path processes naturally aligned
halfword pairs using `ssub16`/`sel`. Unaligned buffers use the scalar path.
An `INT16_MIN` value switches to the original signed 16-bit comparison and
narrowing behavior from that pair onward. For aligned input without
`INT16_MIN`, llvm-mca estimates 21.00 cycles per four samples in the original
and 10.00 cycles per pair in the replacement. The estimates exclude
branches and model the original IT-controlled instructions as executing.
`FftAutoScale` replaces the call to `MostSignificantBit32` with inline `clz`
and retains the original scale for zero and full-scale input.

```sh
max=_ZN6tflite11tflm_signal8MaxAbs16EPKsi
scale=_ZN6tflite11tflm_signal12FftAutoScaleEPKsiPs
patch=../../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/maxabs.elf OUT/maxabs-candidate.elf \
  "$max=candidates/max_abs16.s" "$scale+0x10:14=candidates/fft_auto_scale_clz.s"
python3 "$diff" OUT/maxabs.elf OUT/maxabs-candidate.elf test_scale.c "$max=maxabs" "$scale=scale"
```

All 4,000 QEMU comparisons matched per function. The patched SHA-256 is
`9f4c9f2dc04147035e9464ed9b9db91d37128f6116434935c0170bf9caaa9790`.
Proofs pending.
