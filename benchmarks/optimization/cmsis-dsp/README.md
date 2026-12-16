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
The FIR and biquad loop regions were proved together in an image with only
these three loop patches. Its SHA-256 is
`bc3a83f60743c53616a1e70df38fe8bade5d8fdce6ba2914e774661c63ff39cc`.
Run the preceding patch command without the dot patch, then prove the
result using these regions.

```sh
a=0x80002b0:0x80002e0
b=0x80003d0:0x80003fe
c=0x8000718:0x8000776
nocompiler equiv prove OUT/cmsis-dsp-m7.elf OUT/candidates.elf --function "$a,$b,$c" \
  --in-place --cert "$a=certs/fir_q15_loop_2b0.rel,$b=certs/fir_q15_loop_3d0.rel,$c=certs/biquad_df1_q15_loop.rel"
```

The final L2 result was `proved`, exit 0, in 139.53 seconds.
`RelCheck.deployed_equiv` proves each region at its fall-through and
`RelCheck.in_place` verifies the file images outside their union.
The certificates use zero hand-written Lean. The original whole-function
FIR and biquad attempts timed out.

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

The two hot regions were proved together in the image above, SHA-256
`2c4cf990ba839f8aa5ad5b444791f7d4b531c61b6f2bc9b235ae4d5e88b70ee3`.

```sh
a=0x80000a0:0x80000c2
b=0x80006f8:0x800071a
nocompiler equiv prove OUT/dsp.elf OUT/dsp-candidate.elf --function "$a,$b" \
  --in-place --cert "$a=certs/mat_mult_q15_loop.rel,$b=certs/conv_q15_loop.rel"
```

The final L2 result was `proved`, exit 0, in 10.65 seconds for the stated
regions, with `RelCheck.deployed_equiv` and `RelCheck.in_place` and zero
hand-written Lean lines.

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
The broader multiplication-loop trial is pending. The narrower
[saturation patch](candidates/mult_q15_saturation.s) combines three explicit
right shifts with their signed saturations. Cortex-M7 LLVM-MCA estimates
10.00 → 4.00 cycles for this block including the early branch to the common
packing code. All 4,000 QEMU comparisons matched. The region
`[0x800003a, 0x8000050)` was proved at L2 in 16.45 seconds, exit 0.
The certificate compares matching entry states and uses zero hand-written Lean lines.
The candidate SHA-256 is
`7ac246e4af5a2b2c93d6e95a2ed7a73d88475f8157eae3d4d116000b6895f6b1`.

```sh
python3 "$patch" OUT/basic.elf OUT/mult-saturation.elf \
  arm_mult_q15+0x32:22=candidates/mult_q15_saturation.s
r=0x800003a:0x8000050
nocompiler equiv prove "OUT/basic.elf:$r" "OUT/mult-saturation.elf:$r" --in-place \
  --cert certs/mult_q15_saturation.rel
```

The same 22-byte region at function offset `0x32` also has a direct
relocatable-object proof. The command writes a reusable patched archive.

```sh
nocompiler equiv prove libcmsis-dsp.a:arm_mult_q15.o:arm_mult_q15 \
  candidates/mult_q15_saturation.s --in-place --object-offset 50 --object-size 22 \
  --patched libcmsis-dsp-mult.a
```

### arm_power_q15 (proved)

Patch only the power function when reproducing the single-function deployment
proof.

```sh
python3 "$patch" OUT/basic.elf OUT/power.elf arm_power_q15+0x10:26=candidates/power_q15_schedule.s
nocompiler equiv prove OUT/basic.elf:arm_power_q15 OUT/power.elf:arm_power_q15 \
  --in-place --cert certs/power_q15.rel
```

The final L2 result was `proved`, exit 0, in 52.80 seconds, with
`RelCheck.deployed_equiv` and `RelCheck.in_place`. The two images have
identical bytes and permissions outside `[0x80000b8, 0x8000120)` and
identical ELF and program headers. The result pointer addresses eight
non-wrapping bytes disjoint from the private eight-byte frame. The proof
uses zero hand-written Lean lines. The instruction edit distance is 7.
Patched SHA-256
`e2ecfe6c18c4304998f30f806117f38d176542be28b9c6b42906afd0565f2be5`.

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
  arm_fir_q31+0x2b8:138=candidates/fir_q31_pointer_walk.s \
  arm_fir_interpolate_q15+0x170:180=candidates/fir_interpolate_q15_reload.s \
  arm_biquad_cascade_df1_q31+0x98:196=candidates/biquad_cascade_df1_q31_schedule.s
python3 "$diff" OUT/more-filters.elf OUT/more-filters-candidate.elf test/diff_more_filters.c \
  arm_correlate_q15=corr arm_fir_decimate_q15=dec arm_biquad_cascade_df1_q31=bq \
  arm_fir_q31=fir arm_fir_interpolate_q15=interp
```

The QEMU run matched all 4,000 cases per function, including filter state.
The Q31 FIR pointer-walk trial measured 27.00 → 28.00 cycles and the Q15
interpolator reload trial measured 41.00 → 41.00. The patched SHA-256 is
`227e1837f23fcbf7e324b7af84fd02989cade1ae0c73650e9381f8a641b06b24`.
For the three faster schedules alone, omit the FIR pointer-walk and interpolator
patch specifications. Their combined L2 proof took 393.60 seconds with exit 0
and covered the three loop regions below. The patched SHA-256 is
`4750d738a3099966aea4c964e08148b3b7ce0db42b921a93a8bd9eebc964a09d`.
The certificates compare matching entry states and use zero hand-written Lean lines.

```sh
corr=0x8000218:0x8000280
dec=0x80008c8:0x8000902
biquad=0x8001ac0:0x8001b84
nocompiler equiv prove OUT/more-filters.elf OUT/schedules.elf --in-place \
  --function "$corr,$dec,$biquad" \
  --cert "$corr=certs/correlate_q15_loop.rel,$dec=certs/fir_decimate_q15_loop.rel,$biquad=certs/biquad_df1_q31_loop.rel"
```

## Q15 transforms and RMS

Build with `build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT transforms` or
`build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT rms`.

- `arm_cfft_q15` reaches the same replacement in its forward and inverse
  radix-4-by-2 helpers. The scaling pass doubles 16 halfwords with
  `sadd16`. The Cortex-M7 estimate is 42.00 → 20.00 cycles per loop
  iteration. The replacement uses word loads and stores.
- `arm_rfft_q15` reuses packed operands in its forward split
  kernel. The estimated instruction block remains approximately 10 cycles.
- `arm_rms_q15` uses a post-indexed load in its sum-of-squares loop.
  The estimate is 6.00 → 5.00 cycles per four samples. The freestanding
  fixture supplies the EABI signed quotient and remainder routine. The
  measurement excludes the division and square root.

```sh
patch=../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/transforms.elf OUT/transforms-candidate.elf \
  arm_cfft_radix4by2_q15+0x80:170=candidates/cfft_q15_scale.s \
  arm_cfft_radix4by2_inverse_q15+0x80:170=candidates/cfft_q15_scale.s \
  arm_rfft_q15+0xc0:52=candidates/rfft_q15_split.s
python3 "$diff" OUT/transforms.elf OUT/transforms-candidate.elf test/diff_transforms.c \
  arm_cfft_q15=cfft arm_rfft_q15=rfft
python3 "$patch" OUT/rms.elf OUT/rms-candidate.elf arm_rms_q15+0x18:24=candidates/rms_q15_schedule.s
python3 "$diff" OUT/rms.elf OUT/rms-candidate.elf test/diff_rms.c arm_rms_q15=rms --shared-rodata
```

All 4,000 QEMU comparisons matched per function, including forward and
inverse transforms for five sizes and halfword-aligned buffers. The test
does not request FFT output bit reversal. Patched SHA-256 values are
`2e38dcc2761a3298e75cf4fd63be78e5875892933ac3afa6a023fc190587b532`
for transforms and `5c46448914ba4608e10024d276d951a3e4badad2bea36bc9840835c7eed8827a`
for RMS. The RMS loop region was proved at L2 in 10.08 seconds with
exit 0. The certificate compares matching entry states and uses zero
hand-written Lean lines. The packed complex transform scale proof is pending.

```sh
r=0x8000020:0x8000038
nocompiler equiv prove "OUT/rms.elf:$r" "OUT/rms-candidate.elf:$r" \
  --in-place --cert certs/rms_q15_loop.rel
```

### Complex FFT halfword scaling schedule (proved)

The forward and inverse helpers schedule independent halfword operations
between dependent loads, shifts and stores. The Cortex-M7 estimate is
42.00 → 39.00 cycles per loop body. L2 proved the two regions in 25.13
seconds, exit 0, with zero hand-written Lean lines. The forward and inverse
QEMU comparisons matched. The standalone image SHA-256 is
`a675dd25d6c8a884ca7a147c41face9b6acbf427fad3a0ed072803beee2d1bcd`.

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/transforms.elf OUT/cfft-schedule.elf \
  arm_cfft_radix4by2_inverse_q15+0x80:168=candidates/cfft_q15_scale_schedule.s \
  arm_cfft_radix4by2_q15+0x80:168=candidates/cfft_q15_scale_schedule.s
a=0x8000148:0x80001f0
b=0x8000308:0x80003b0
sed 's/0x80001f0/0x80003b0/' certs/cfft_q15_scale_schedule.rel > OUT/cfft_forward.rel
nocompiler equiv prove OUT/transforms.elf OUT/cfft-schedule.elf --in-place \
  --function "$a,$b" --cert "$a=certs/cfft_q15_scale_schedule.rel,$b=OUT/cfft_forward.rel"
```

### Q15 interpolation reload (proved)

The narrow patch replaces a reload with a NOP after the same value has
already been stored to the private stack slot. The block retains its
instruction count and issues one fewer load. L2 proved
`[0x8000d30, 0x8000d40)` in 4.47 seconds, exit 0, assuming a non-wrapping
stack access and a 32-bit source register. The interpolation QEMU test
matched all 4,000 cases. The standalone SHA-256 is
`2b53298a28bb1c60aa8963cfebd84446b66a3480d46ba11ec325192188b647f4`.

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/more-filters.elf OUT/fir-interp.elf \
  arm_fir_interpolate_q15+0x17e:2=candidates/fir_interp_skip_reload.s
r=0x8000d30:0x8000d40
nocompiler equiv prove "OUT/more-filters.elf:$r" "OUT/fir-interp.elf:$r" \
  --in-place --cert certs/fir_interpolate_q15_reload.rel
```

### Forward real FFT split loop (proved)

The split loop proof starts at the reverse-counter initialization and
covers the stores and backedge. Its invariant relates the forward and
reverse indices to the half-length. The certificate uses zero hand-written
Lean lines. The multiply block's Cortex-M7 estimate is about 10 cycles
before and after. The isolated SHA-256 is
`07f44995e19f9cedc564a4dfb27873d3a2ee434b5c6d3f3cabd866fa7903c381`.
L2 reported `proved`, exit 0, in 5.36 seconds. The transform QEMU harness matched.

```sh
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/transforms.elf OUT/rfft-split.elf \
  arm_rfft_q15+0xc0:52=candidates/rfft_q15_split.s
r=0x80004e4:0x800055a
nocompiler equiv prove "OUT/transforms.elf:$r" "OUT/rfft-split.elf:$r" \
  --in-place --cert certs/rfft_q15_split.rel
```

## Combined Q15 firmware (proved)

Build with `build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT filters-power`.

```sh
dot=arm_dot_prod_q15
power=arm_power_q15
python3 ../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/filters-power.elf OUT/filters-power-candidate.elf \
  "$dot=candidates/dot_prod_q15.s" "$power+0x10:26=candidates/power_q15_schedule.s"
nocompiler equiv prove OUT/filters-power.elf OUT/filters-power-candidate.elf --function "$dot,$power" \
  --in-place --cert "$dot=certs/dot_prod_q15.rel,$power=certs/power_q15_filters_power.rel"
```

The combined final L2 result was `proved`, exit 0, in 120.24 seconds.
`RelCheck.deployed_equiv` binds both function proofs to the image.
`RelCheck.in_place` certifies unchanged bytes and permissions outside
`[0x8000878, 0x80008e4)` and `[0x80008e8, 0x8000950)`, with the same
entry and program headers. The dot product requires a private 16-byte
frame. The power result occupies eight non-wrapping bytes disjoint from
its private eight-byte frame. Both certificates use zero hand-written Lean.
The patched SHA-256 is
`d28a2e4e1bd891c346f05ecf93208c2d45f0ca568e9fbdfbef2f9e6388e23d6a`.

`test/measure_sensor_q15.sh OUT/filters-power.elf OUT/filters-power-candidate.elf`
replays a periodic sensor input with a 16-tap smoothing FIR, correlation
and signal power. All aggregate results matched. On this x86-64 host,
QEMU user-mode timing was 20.85 → 25.22 ns per input sample (12 paired
runs, alternating order, 256,000 samples per run). This measures
emulator wall time. The Cortex-M7 loop estimates above come from LLVM-MCA.

### Combined firmware with the five loop regions

Build with `build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT all-proved` and run
`./prove_all.sh OUT`. This patches and checks the two functions above
together with the two FIR loops and the biquad, matrix and convolution
regions. The final L2 result was `proved`, exit 0, in 243.51 seconds.
The patched SHA-256 is
`c719fb496069407de62039bda54d3fcd5094ae17b0444aef4465e809503dd6fe`.
All integrated QEMU comparisons matched. The sensor replay measured
20.84 → 22.08 ns per input sample under the same emulation setup.

### Combined firmware with all proved DSP schedules

```sh
./build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT all-schedules
./prove_all.sh OUT --expanded
./test/measure_sensor_q15.sh OUT/all-schedules.elf OUT/all-schedules-candidate.elf
```

This image includes the two whole-function replacements and nine loop
regions, adding correlation, decimation, Q31 biquad and RMS to the previous
union. The final L2 result was `proved`, exit 0, in 815.32 seconds.
The original and patched image SHA-256 values are
`c251b5169312bb9c89c35e5fb701575fe9a15247c591f7589312afd3d0ea1230` and
`c16a288fca90c4826264d12669af2e3f87af1580d0c22734fb1c3ff57912c91b`.
The integrated QEMU comparisons matched, including filter state and RMS.
The sensor replay produced identical aggregates and measured
20.86 → 20.86 ns per input sample in QEMU (12 paired runs of 256,000 samples).

To include the Q15 multiply saturation fragment as well, build the
`all-schedules-mult` fixture and replay both switches.

```sh
./build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT all-schedules-mult
REL_STAGE1_NOCHECK=1 ./prove_all.sh OUT --expanded --mult
```

The twelve-region L2 result was `proved`, exit 0, after 455.87 seconds.
All integrated QEMU harnesses matched. The sensor replay measured
20.95 → 21.45 ns per sample in QEMU with identical output aggregates.
The original and patched SHA-256 values are
`4c33a368799b3cfc751544ffeb059888ad062638bd1dc706c171d8acdf3c234c` and
`9a724a5a54ad75d6cdbdf8c313a2e425f1e7dc90c43b3dc0050b4d87f2e43661`.

To add the real FFT split loop, build and replay the thirteen-region
fixture. L2 reported `proved`, exit 0, in 513.61 seconds. All integrated
QEMU comparisons matched. The sensor replay measured 20.87 → 21.38 ns per
sample in QEMU. The original and patched SHA-256 values are
`47447d579f83fdc7d66b84109be97bff209a377ef3f75f399780669ebb22da1a` and
`37f1044fe39942f2dba1c3df48eb03a2feb2f9b0aa092815582dd1f33422e568`.

```sh
./build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT all-schedules-rfft
REL_STAGE1_NOCHECK=1 ./prove_all.sh OUT --expanded --mult --rfft
```

The fourteen-region fixture includes the interpolation reload removal.
L2 reported `proved`, exit 0, in 499.28 seconds. The QEMU harnesses matched,
including a sensor replay that measured 20.87 → 22.32 ns per sample.
The patched SHA-256 is
`a04f4cd202b65ec9e5677ba4abfe3c6c45b04cb15979fe78aff66c076306294f`.

```sh
./build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT all-schedules-interp
REL_STAGE1_NOCHECK=1 ./prove_all.sh OUT --expanded --mult --rfft --interp
```

The sixteen-region fixture adds both complex FFT scaling blocks.
L2 reported `proved`, exit 0, in 481.06 seconds. All integrated QEMU
comparisons matched. The sensor replay measured 21.20 → 22.07 ns per
sample under QEMU. The patched SHA-256 is
`4a909e421686268e73d85351e3a18ba4a54ee9b81f4741fd2e1ae19f448e40f5`.

```sh
./build.sh CMSIS_DSP_DIR CMSIS_CORE_INCLUDE OUT all-schedules-interp
REL_STAGE1_NOCHECK=1 ./prove_all.sh OUT --expanded --mult --rfft --interp --cfft
```
