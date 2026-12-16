# CMSIS-NN on Cortex-M7 (Thumb-2, in place) — work in progress

- Image: `build.sh ~/work/tflm/cmsis-nn OUT` — CMSIS-NN v8.0.0 (13c97dbb), the 114 integer sources,
  clang 23.1.6 `--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mfloat-abi=hard -mfpu=fpv5-d16 -O3`
  (ARM_MATH_DSP), one static ET_EXEC (`support/m7.ld`, flash 0x08000000). sha256
  `53068bf825de510009576cb1869c2272daf5df4165a80395fcabe3bcf9032df5`.
- Candidates are written in place (`scripts/patch_inplace.py`) and proved with
  `nocompiler equiv prove ORIG.elf:F PATCHED.elf:F --in-place --cert certs/F.rel`.
- Status (2026-12-14 23:06):
  - `arm_q7_to_q15_with_offset`: proved (L2, in place): `status: proved`, exit code 0, theorem
    `RelCheck.deployed_equiv` (both ELF files parse, their code images are bound to the files'
    executable bytes, and the two functions are equivalent) and `RelCheck.in_place` (outside
    [0x801a410, 0x801a4ae) the two images have the same bytes, permissions and headers). Axioms:
    `propext`, `Classical.choice`, `Quot.sound` and `native_decide` (rel_ok, parsedL/R,
    boundL/R). Assumptions: frame 20 (a store through a base other than sp misses the function's
    own 20-byte frame) and the binding hypotheses (each file's executable bytes in memory at their
    link-time addresses). Stage 1 441 s, Stage 2 437 s, binding 435 s, total 1313 s.
    Checker: nocompiler `k/q7-good` at 4d8b837a (9bc0deb7, the checker before #281, with the
    `elf_file` 64 KB literal (52985e57) and the binding-module change (4d8b837a: Deployed.lean
    through `lake lean`, the compiled checker, as Stage 2) cherry-picked; both also on
    `rel/thumb-elf-literal`, merged as #287).
    On main: `#281` (the shared frame of AArch64 and Thumb) puts each store's frame fact on every
    path and the decider encodes it as a case split; for this certificate every refutation became
    2.5x slower for the same queries (Stage 1 entry segment: 4618 decisions, 13.6k refutations,
    37 s before, 92 s after; Stage 1 did not finish in 1500 s). With `rel/decide-frame-atoms`
    (32ed8aad: a frame fact only in the refutations of goals that name all its atoms, the
    relevant literals without disjunctive ones first) on main: proved, `status: proved`, exit
    code 0, Stage 1 589 s, Stage 2 578 s, total 1749 s (the branch at 32ed8aad, its own binary).
  - `arm_nn_mat_mult_kernel_s8_s16`: stopped (not proved). The Rust port of the checker accepts
    `certs/mat_mult_kernel_s8_s16.rel` (10 cuts, all segments). In Lean the entry, row-loop, 2x2
    and 1x2 loop segments passed; the gaps found:
    - the requantisation segments store the output bytes through pointers reloaded from stack
      spills (`[sp, #44]`, `[sp, #36]`). With the spills as slot variables (`slot … (sp - 44) 4 = out`)
      the Rust port accepts, but Lean's entry segment fails "left memory" at the cuts it reaches
      (0x8010888, then 0x8010934): the slot addresses were first not normalised alike
      (`sp - 44` vs `sp + 0xffffffd4`, fixed by the normaliser rule `lowC`), then the slots still did
      not match the path's memory at cuts where the slot is not written on that path. Rust and Lean
      differ here; the cause was not isolated.
    - the last certificate moves the three requantisation cuts between each pointer's reload and
      the store through it (no slot variables, the address a register variable as in q7); the Rust
      port accepts it; the Lean run was stopped before a result.
    - the carry of `lsls` at a cut is havoc (cut 0x801058a moved to 0x80105aa).
    - On `bench/hotpaths`, the same certificate elapsed 840 s in Stage 1 (final JSON
      `not-established`, exit 1). It stopped at cut `0x80105f6`, the first output store,
      with five undecided goals in the next requantisation. A certificate that splits
      the stores from the requantisation comparisons passes the Rust checker.

## Combined Cortex-M7 firmware (proved)

The two conversion patches can ship together. The proved ELF has SHA-256
`0bfc1fc30478246877b90422afdf6d373d8f1a26c3c22e7dd944285ae6ddc304`.
The final L2 result was `proved`, exit 0, after 1,305.94 seconds.
`RelCheck.deployed_equiv` binds each equivalent function to its image's
executable bytes at the link-time addresses. `RelCheck.in_place` establishes
equality of bytes and permissions outside the union of
`[0x801a410, 0x801a4ae)` and `[0x801a800, 0x801a878)`, with identical entry
points and program headers. The hypotheses include the binding of executable
bytes and a private stack frame of 20 and 16 bytes, respectively. The
certificates require zero hand-written Lean lines.

### Combined firmware for the S8 and S4 kernels

```sh
REL_STAGE1_NOCHECK=1 ./scripts/prove_combined.sh OUT/cmsis-nn-m7.elf OUT/cmsis-nn-expanded.elf
```

The combined image patches the entire S8 conversion, one S8 matrix loop
and two inner loops in each of the S8 and S4 vector-matrix kernels.
The final L2 result was `proved`, exit 0, in 383.38 seconds. Lean checked
the deployed relation across all six regions and image equality outside the
union. The S8 conversion requires the documented private stack frame.
The four kernel harnesses matched on 4,000 QEMU cases each against this
exact image. The patched SHA-256 is
`d30c6cc90a70b1c68331581aea40c9bc17fa9db4d1a41a2418411f6f802445af`.

Add `--row-offset` after the two ELF paths to include the row-offset matrix
loop below. The seven-region L2 result was `proved`, exit 0, in 293.89 seconds.
All five kernel harnesses matched this exact image in QEMU. The patched
SHA-256 is
`1de1cb008b1bc1343f525ce118cd7597ebc5bae514c6bb123dc5d5ddc6e16615`.

To add average pooling and the optimized depthwise convolution, build
the baseline with freestanding runtime copies and enable the two schedules.

```sh
RT_FREESTANDING=1 ./build.sh CMSIS_NN_DIR OUT_RT
REL_STAGE1_NOCHECK=1 ./scripts/prove_combined.sh OUT_RT/cmsis-nn-m7.elf \
  OUT_RT/cmsis-nn-pool-depthwise.elf --row-offset --pool-depthwise
```

The ten-region L2 run proved this firmware with exit 0 in 311.28 seconds.
All seven affected kernel harnesses matched in QEMU. The original and patched
SHA-256 values are
`262ae400cfdeafa1eaba4eb500baf08507189f341b3d772ace4b32a872f6dfbc` and
`a7ead7c7b10a00e185178ce0ed511fd55f5cd429d2445fa8b6ccc818948a034e`.

Add `--elementwise-mul` to include the packed S8 multiply offset below.
The eleven-region L2 result was `proved`, exit 0, in 369.33 seconds.
The integrated QEMU comparisons matched. The patched SHA-256 is
`9b72d4d08cd104895fdafe36c9dae30ce210f3a65db399d3c897d51ce5a558fc`.

The twelve-region image adds the S8 elementwise add using the same
freestanding baseline. Its L2 result was `proved`, exit 0, in 545.16 seconds,
and all nine affected kernel comparisons matched in QEMU.

```sh
REL_STAGE1_NOCHECK=1 ./scripts/prove_combined.sh OUT_RT/cmsis-nn-m7.elf \
  OUT_RT/cmsis-nn-lanes.elf --row-offset --pool-depthwise --elementwise-mul --elementwise-add
```

The patched SHA-256 is
`f0b74988f54b7c920f0825594799cf8dedbb256928462db925f55d4aecdaaebd`.

The thirteen-region image adds the softmax maximum schedule via
`--softmax`. L2 reported `proved`, exit 0, in 506.97 seconds.
The patched SHA-256 is
`d8118fdc409d32af4857125d5c6cef8cf7d474a83ea8d8fa3dd6d60bc7032081`.

Adding `--matrix-s4` includes the S4 weight unpack schedule. The
fourteen-region L2 result was `proved`, exit 0, in 511.58 seconds.
The eleven kernel comparisons matched in QEMU. The patched SHA-256 is
`df0da887ab75416ecf803906cc0e045f7404ed7e4a49da54eac8be96f42582a3`.

```sh
REL_STAGE1_NOCHECK=1 ./scripts/prove_combined.sh OUT_RT/cmsis-nn-m7.elf \
  OUT_RT/cmsis-nn-matrix-s4.elf --row-offset --pool-depthwise --elementwise-mul \
  --elementwise-add --softmax --matrix-s4
```

## arm_q7_to_q15_with_offset (proved)

`candidates/q7_to_q15.s`: clang's software-pipelined loop with the byte rotation folded into
`sxtab16 …, ror #8` and the counter one lower (`subs`/`bne` instead of `subs`, `cmp #1`, `bhi`);
prologue, frame and tail unchanged. In place: 158 → 144 bytes (rest `udf`).

| loop (4 bytes / iteration) | instructions | llvm-mca Cortex-M7 cycles (body, branch excluded) |
|---|---|---|
| original → candidate | 11 → 9 | 9 → 8 |

Differential test: `test/diff_q7.c` (freestanding, qemu-arm) runs the original's bytes (symbol
`q7_o`) and the candidate (`q7_c`) on 4000 random lengths 0–511, offsets and source alignments and
compares every output halfword (with guards): equal; the candidate with one `ror #8` dropped
differs. Build as for mat_mult below.

- Images: original sha256 `53068bf825de510009576cb1869c2272daf5df4165a80395fcabe3bcf9032df5`,
  patched (`patch_inplace.py`) sha256 `f4847bbe77ec7e7f105faea71d95b16120a7ab78e7805b355da0278b9685a74b`.
- Proof: `nocompiler equiv prove ORIG.elf:arm_q7_to_q15_with_offset Q7.elf:arm_q7_to_q15_with_offset
  --in-place --cert certs/q7_to_q15.rel` (branch `rel/thumb-dsp-mul`: `sxtab16 … ror` normaliser
  rule `hiStrip`). Certificate: frame 20, one loop cut with the stacked lr as a slot and the entry
  sp's bounds as facts.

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

### arm_nn_mat_mult_kernel_s8_s16 2×2 loop (proved)

The isolated loop uses the 17 → 15 cycle schedule and restores the rotated
scratch value on loop exit. All 4,000 whole-function QEMU comparisons
matched for this image. The final L2 result for
`[0x8010770, 0x80107ce)` was `proved`, exit 0, in 8.80 seconds.
`RelCheck.deployed_equiv` establishes the loop's exit register and memory
relation, and `RelCheck.in_place` establishes the unchanged bytes and
permissions outside the loop. The certificate uses zero hand-written Lean
lines. The instruction edit distance is 14. The proof covers the loop
region.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/mm-2x2.elf \
  arm_nn_mat_mult_kernel_s8_s16+0x238:94=candidates/mat_mult_kernel_s8_s16_2x2.s
nocompiler equiv prove OUT/cmsis-nn-m7.elf OUT/mm-2x2.elf --function 0x8010770:0x80107ce \
  --in-place --cert certs/mat_mult_kernel_s8_s16_2x2.rel
python3 scripts/diff_inplace.py OUT/cmsis-nn-m7.elf OUT/mm-2x2.elf test/diff_mat_mult.c \
  arm_nn_mat_mult_kernel_s8_s16=mm
```

Patched SHA-256
`84cd4ee6460ab063b426a9b43892036da123e21448fe4b3c5207f8c52f1dd02f`.

## arm_depthwise_conv_3x3_s8 (exploration; no worthwhile candidate yet)

clang already folds the byte rotations here (`sxtab16 …, ror #8`). The loops reload loop-invariant
stack values (the packed input offset `[sp, #288]` up to 5 times per iteration of the interior
three-tap loop at 0x8004538), but every register is live there. `candidates/depthwise_conv_3x3_s8.s`
(the original reassembled byte for byte, 3140 bytes, plus one change) hoists the offset into r10
in the one-tap loop at 0x8004630, where r10 is free: 19 → 18 instructions, mca 16 → 15 cycles per
iteration. That loop only runs for inputs one column wide (left tap padded and right tap past the
edge), so the gain is negligible. `test/diff_dw3x3.c` (qemu-arm, 3000 random shapes including width
and height 1, with and without bias): equal; two broken variants of the loop differ (shapes of
width 3 and more never reach it). Worth doing: a re-allocation of the three-tap loop's registers.

## arm_s8_to_s16_unordered_with_offset (proved)

This conversion prepares the im2col buffer for `arm_convolve_s8` and `arm_convolve_1x1_s8_fast`.
The [candidate](candidates/s8_to_s16_unordered_with_offset.s) folds the rotation into `sxtab16`
and branches on the decrement's zero flag. The in-place replacement is 108 of 120 bytes.

Cortex-M7 llvm-mca estimates 8 → 6 cycles per four samples over 1,000 iterations, with the
branch excluded. `test/diff_q7.c` compared 4,000 lengths, offsets and input alignments under
`qemu-arm`. The [driver](scripts/diff_inplace.py) uses the linked bytes from both images. Every
output and guard matched. The [certificate](certs/s8_to_s16_unordered_with_offset.rel) uses a private
16-byte stack frame and cuts at the packed loop and scalar tail. Rust accepted the
certificate. Lean returned `proved` (L2, exit 0, 383 s) on `bench/hotpaths`.
`RelCheck.deployed_equiv` binds the equivalence to both images, and `RelCheck.in_place`
covers the bytes outside [0x801a800, 0x801a878). The assumptions are the private 16-byte
frame and link-time loading of the two images. The proof uses the standard axioms
and native-decide axioms for the checker and ELF binding. Hand-written Lean: 0 lines.

```sh
f=arm_s8_to_s16_unordered_with_offset
python3 scripts/patch_inplace.py ORIG.elf S8.elf "$f=candidates/s8_to_s16_unordered_with_offset.s"
nocompiler equiv prove "ORIG.elf:$f" "S8.elf:$f" --in-place --cert certs/s8_to_s16_unordered_with_offset.rel
```

Patched SHA-256 `332fea67b9f291461c8b99dae15d8c2f85aaf65f9a2f8e9773703bdc38e54db3`.

## arm_nn_vec_mat_mult_t_s8

The two paired-row loops in the fully connected kernel use the same DSP instructions with
earlier independent loads and better spacing between dependent accumulations. Cortex-M7
llvm-mca estimates 14 → 10 and 13 → 11 cycles per four columns (branch excluded).
`test/diff_vec_mat_mult.c` passed 4,000 QEMU cases against the extracted firmware bytes,
including odd row counts, column tails, output strides and both RHS offset paths.

```sh
python3 scripts/patch_inplace.py ORIG.elf VEC.elf \
  arm_nn_vec_mat_mult_t_s8+0x188:56=candidates/vec_mat_mult_t_s8_8019470.s \
  arm_nn_vec_mat_mult_t_s8+0x488:56=candidates/vec_mat_mult_t_s8_8019770.s
```

Run the differential harness against the linked images with
`python3 scripts/diff_inplace.py ORIG.elf VEC.elf test/diff_vec_mat_mult.c arm_nn_vec_mat_mult_t_s8=vec`.
The full-function proof is pending.

## arm_max_pool_s8

The [activation clamp](candidates/max_pool_s8_clamp.s) handles eight signed
bytes with four `ssub8`/`sel` pairs after the max pooling reduction. It uses
signed 8-bit activation bounds and the same word accesses as the original.
Cortex-M7 llvm-mca estimates 57.00 → 12.00 cycles per eight bytes in the
clamp loop, excluding branches and treating the original IT-controlled
instructions as executing. The estimate excludes the pooling reduction.

Build with `RT_FREESTANDING=1 ./build.sh CMSIS_NN_DIR OUT` so the fixture's EABI
copies use their byte loops. The baseline SHA-256 is
`262ae400cfdeafa1eaba4eb500baf08507189f341b3d772ace4b32a872f6dfbc`.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/pool-candidate.elf \
  arm_max_pool_s8+0xa98:274=candidates/max_pool_s8_clamp.s
python3 scripts/diff_inplace.py OUT/cmsis-nn-m7.elf OUT/pool-candidate.elf \
  test/diff_max_pool.c arm_max_pool_s8=pool
```

All 4,000 QEMU comparisons matched across batched and single-image inputs,
padding, strides, narrow and wide channels, and randomized activation bounds.
The patched SHA-256 is
`ea783d8220750cb519c627d62aecbe250835142cdf132f2bf16df414b432a53b`.
Proof pending.

## arm_elementwise_add_s8 and arm_elementwise_mul_s8

The [add](candidates/elementwise_add_s8_unpack.s) and
[multiply](candidates/elementwise_mul_s8_unpack.s) patches combine rotation,
byte extension and offset addition using `sxtab16`. LLVM-MCA estimates
13.00 → 10.00 and 8.00 → 4.00 cycles per four elements for the respective
patched blocks, excluding the branch back into each original loop.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/elementwise.elf \
  arm_elementwise_add_s8+0xba:70=candidates/elementwise_add_s8_unpack.s \
  arm_elementwise_mul_s8+0x72:44=candidates/elementwise_mul_s8_unpack.s
python3 scripts/diff_inplace.py OUT/cmsis-nn-m7.elf OUT/elementwise.elf \
  test/diff_elementwise.c arm_elementwise_add_s8=add arm_elementwise_mul_s8=mul
```

All 4,000 QEMU comparisons matched per operator across randomized
quantization parameters, activation bounds, lengths and buffer alignments.
The patched SHA-256 is
`4019a889458866780ee7e03e741cc03506d0fcd91bca73c97af9bb2605c1f393`.
The initial wider add schedule remains pending. The [proved add variant](candidates/elementwise_add_s8_lanes.s)
keeps the rotate separate before its common shift sequence and merges the
other lane extensions and additions. LLVM-MCA estimates 13.00 → 12.00 cycles
per four elements counting the new branch to the common continuation.
All 4,000 QEMU comparisons matched. The region `[0x800936a, 0x80093b0)`
was proved at L2 in 129.22 seconds, exit 0. The patched SHA-256 is
`f4f420efa72961f2f0c90dc1ce3cb807ddf135df4093356097a6d1439c22d30d`.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/add.elf \
  arm_elementwise_add_s8+0xba:70=candidates/elementwise_add_s8_lanes.s
r=0x800936a:0x80093b0
REL_STAGE1_NOCHECK=1 nocompiler equiv prove "OUT/cmsis-nn-m7.elf:$r" "OUT/add.elf:$r" \
  --in-place --cert certs/elementwise_add_s8_lanes.rel --lemmas certs/elementwise_add_s8_lanes.lem
```

The [multiply variant](candidates/elementwise_mul_s8_lanes.s)
retains the original scratch values on exit and has an L2 proof of
`[0x800a50a, 0x800a536)` with exit 0 in 20.67 seconds. It estimates
8.00 → 7.00 cycles per four elements counting the new branch to the common
product code. All 4,000 QEMU comparisons matched.
The patched SHA-256 is
`255516ed91f4d2542c5e91aed1ddc375d9ee96e3456b0c10f8fd43e7e835810d`.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/mul.elf \
  arm_elementwise_mul_s8+0x72:44=candidates/elementwise_mul_s8_lanes.s
r=0x800a50a:0x800a536
nocompiler equiv prove "OUT/cmsis-nn-m7.elf:$r" "OUT/mul.elf:$r" --in-place \
  --cert certs/elementwise_mul_s8_lanes.rel --lemmas certs/elementwise_mul_s8_lanes.lem
```

## S4 and row-offset matrix kernels

The S4 matrix kernel unpacks signed nibbles with `sbfx` and packs adjacent
weights into MAC operands. The row-offset S8 kernel folds rotation into
`sxtb16`. The S4 vector kernel reschedules the two inner loops. Cortex-M7
llvm-mca estimates 22.00 → 15.00 cycles for the S4 matrix unpack block,
19.00 → 18.00 for the row-offset loop, and 26.02 → 24.02 and 26.02 → 24.01
for the vector loops. Branches are excluded from the estimates.

```sh
row=arm_nn_mat_mult_kernel_row_offset_s8_s16
s4=arm_nn_mat_mult_kernel_s4_s16
vec=arm_nn_vec_mat_mult_t_s4
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/mat-kernels.elf \
  "$row+0x220:88=candidates/mat_mult_row_offset_unpack.s" \
  "$s4+0x332:100=candidates/mat_mult_kernel_s4_s16_unpack.s" \
  "$vec+0x178:112=candidates/vec_mat_mult_t_s4_0.s" \
  "$vec+0x340:112=candidates/vec_mat_mult_t_s4_1.s"
python3 scripts/diff_inplace.py OUT/cmsis-nn-m7.elf OUT/mat-kernels.elf \
  test/diff_mat_kernels.c "$row=row" "$s4=s4" "$vec=vec"
```

All 4,000 comparisons matched per function, including odd channel counts,
bias and no bias, and varied strides and column tails. Patched SHA-256
`c4e148d59b15ce363178e1a0b2bf6a47b60d09d48994b06abb6365947587c173`.

### S4 matrix unpack schedule (proved)

The patch places the independent load between the two sign-extension
chains and keeps the same packed weights and scratch registers. LLVM-MCA
estimates 10.00 → 9.00 Cortex-M7 cycles. The L2 proof for
`[0x800ff52, 0x800ff86)` completed in 4.69 seconds, exit 0, with zero
hand-written Lean. The QEMU matrix harness matched all 4,000 S4 cases.
Isolated patched SHA-256
`cfd66fdf4ec4af1faa35d630d9cb86ac39e80e92a81c7dc4bd4756fbe3e1504f`.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/s4-schedule.elf \
  arm_nn_mat_mult_kernel_s4_s16+0x332:52=candidates/mat_mult_kernel_s4_s16_schedule.s
r=0x800ff52:0x800ff86
nocompiler equiv prove "OUT/cmsis-nn-m7.elf:$r" "OUT/s4-schedule.elf:$r" \
  --in-place --cert certs/mat_mult_kernel_s4_s16_schedule.rel
```

### Row-offset S8 matrix loop (proved)

The [row-offset loop patch](candidates/mat_mult_row_offset_loop.s) folds the
rotations into `sxtb16` and restores the rotated scratch value on the exit
path. The Cortex-M7 estimate drops from 19.00 to 17.00 cycles per iteration
before the branch. The instruction edit distance is 12 across the patch
region. All 4,000 QEMU comparisons matched. The region
`[0x800ecf8, 0x800ed50)` was proved at L2 with exit 0 in 5.38 seconds.
It compares matching entry states and uses no hand-written Lean lines.
The patched SHA-256 is
`8c6e7e539bd12f77aafface34cb70c03529bd1e6c9454e2359b526a6714d7f10`.

```sh
f=arm_nn_mat_mult_kernel_row_offset_s8_s16
r=0x800ecf8:0x800ed50
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/row-offset.elf \
  "$f+0x220:88=candidates/mat_mult_row_offset_loop.s"
nocompiler equiv prove "OUT/cmsis-nn-m7.elf:$r" "OUT/row-offset.elf:$r" \
  --in-place --cert certs/mat_mult_row_offset_loop.rel
```

### S4 vector inner loops (proved)

Patch only the two S4 vector regions in the command above to produce
`OUT/vec-s4.elf`. Both regions were proved together at L2 in 22.61 seconds
with exit 0. The proof compares matching entry states, uses zero
hand-written Lean lines and confirms equality outside their union.
The patched SHA-256 is
`94eb816393b21bc21a3922a8b9a353a05db64f45c62a4b309cac0c3d4420e59d`.

```sh
a=0x8018e48:0x8018eb8
b=0x8019010:0x8019080
nocompiler equiv prove OUT/cmsis-nn-m7.elf OUT/vec-s4.elf --in-place \
  --function "$a,$b" --cert "$a=certs/vec_mat_mult_t_s4_8e48.rel,$b=certs/vec_mat_mult_t_s4_9010.rel"
```

## Softmax, average pooling and optimized depthwise convolution

The softmax row-maximum pass reduces four signed bytes per iteration
using `ssub8`/`sel`. It uses ordinary memory with unaligned word loads
enabled. Cortex-M7 llvm-mca estimates 11.00 → 5.00 cycles per four bytes
excluding branches, setup and the horizontal reduction. The average pool
and depthwise patches reorder independent operations, with estimates of
21.01 → 19.01 for buffer accumulation and 29.02 → 27.02 for the depthwise
MAC loop. All 4,000 comparisons matched per function.

```sh
soft=arm_nn_softmax_common_s8
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/softmax.elf \
  "$soft+0x74:4=candidates/softmax_s8_max_short.s" "$soft+0x88:112=candidates/softmax_s8_max.s"
python3 scripts/diff_inplace.py OUT/cmsis-nn-m7.elf OUT/softmax.elf test/diff_softmax.c "$soft=soft"

RT_FREESTANDING=1 ./build.sh CMSIS_NN_DIR OUT_RT
python3 scripts/patch_inplace.py OUT_RT/cmsis-nn-m7.elf OUT_RT/pool-dw.elf \
  arm_avgpool_s8+0x218:74=candidates/avgpool_schedule.s \
  arm_depthwise_conv_s8_opt+0x498:128=candidates/depthwise_opt_schedule.s
python3 scripts/diff_inplace.py OUT_RT/cmsis-nn-m7.elf OUT_RT/pool-dw.elf test/diff_pool_dw.c \
  arm_avgpool_s8=avg arm_depthwise_conv_s8_opt=dw
```

Patched SHA-256 values are
`6ddc91ab12931fbfb26b640f60d4e931b9c2c3a88855f0ee6737738af776e054`
for softmax and
`8e802b9dd456372f6e54eadf2bc161a2212f278447144e9e5e69917daea4815a`
for pooling and depthwise. The two average-pool scheduling fragments and the
depthwise MAC block were proved together at L2 in 16.01 seconds, exit 0.
The regions compare matching entry states and use no hand-written Lean.
The packed softmax candidate remains under proof.

```sh
a=0x8000766:0x8000770
b=0x80007a4:0x80007aa
c=0x8008b40:0x8008bc0
nocompiler equiv prove OUT_RT/cmsis-nn-m7.elf OUT_RT/pool-dw.elf --in-place \
  --function "$a,$b,$c" \
  --cert "$a=certs/avgpool_schedule_head.rel,$b=certs/avgpool_schedule_tail.rel,$c=certs/depthwise_opt_schedule.rel"
```

### Softmax scalar maximum schedule (proved)

The signed-byte loads execute before the scalar maximum comparisons.
The Cortex-M7 estimate is 11.00 → 9.00 cycles per four elements, excluding
the branch and treating the IT-controlled moves as executing. The region
`[0x80158a0, 0x80158d2)` was proved at L2 in 4.97 seconds, exit 0. All
4,000 QEMU comparisons matched. The patched SHA-256 is
`319c8233eb123fef063e67c25b3b30a899ddf61e092ad538bb415264a92ad8cf`.

```sh
python3 scripts/patch_inplace.py OUT/cmsis-nn-m7.elf OUT/softmax-schedule.elf \
  arm_nn_softmax_common_s8+0x90:50=candidates/softmax_s8_scalar_schedule.s
r=0x80158a0:0x80158d2
nocompiler equiv prove "OUT/cmsis-nn-m7.elf:$r" "OUT/softmax-schedule.elf:$r" \
  --in-place --cert certs/softmax_s8_scalar_schedule.rel
```

### arm_nn_vec_mat_mult_t_s8 paired loops (proved)

The [first](certs/vec_mat_mult_t_s8_9470.rel) and
[second](certs/vec_mat_mult_t_s8_9770.rel) loop bodies share one proved
firmware. The final L2 result was `proved`, exit 0, in 12.67 seconds.
The certificates compare registers and memory at the respective
fall-throughs. Both versions retain the same comparison immediately
responsible for the unchanged back edge. No hand-written Lean is used.

```sh
a=0x8019470:0x80194a8
b=0x8019770:0x80197a8
nocompiler equiv prove OUT/cmsis-nn-m7.elf OUT/vec.elf --function "$a,$b" \
  --in-place --cert "$a=certs/vec_mat_mult_t_s8_9470.rel,$b=certs/vec_mat_mult_t_s8_9770.rel"
```

`RelCheck.in_place` certifies the image outside the two regions. The
proved image SHA-256 is
`b4ea70318d3f0ee0627e807883b4ac32ea96f8939aa13a1ccefc91402c401975`.
