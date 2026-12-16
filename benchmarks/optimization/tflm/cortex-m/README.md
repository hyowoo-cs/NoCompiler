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
for every positive Q15-width root and the maximum 32-bit input. The
[certificate](certs/sqrt32.rel) is for the original and patched ELF. Proof pending.
