# CMSIS-DSP f32 (AArch64 clang) — approximate equivalence, 90 pairs

Each candidate against the portable reference (ref: -O2, no vectorization, no contraction): 10
functions × 9 variants, N = 1000, elements in [-1, 1]; observed error under qemu, 2000 random
trials. Regenerate: build.sh, run.py, table.py (REL_TIMEOUT 300 s for dot_prod..rms, 120 s for the
map functions, unroll and neon rerun at 120 s; after a timeout no other lane hint is tried).

Proved (48): ref and fma for all 10 functions but mean/rms, i.e. dot_prod, power (bound 0.12 at
N = 1000; observed 1.1e-5 / 9.2e-5 for fma) and the six map functions (scale, offset, add, mult,
negate, abs: bound ~0, the same operations), 3-6 s each; since P2a the unroll variant
(ARM_MATH_LOOPUNROLL: counter `n >> 2`, four elements per iteration, remainder loop `n & 3`) of
the same 8 functions, with the trip count a multiple of 4 (`--fp-trip-multiple 4 --fp-unroll 4`;
with a typed signature `where 4 | n` it is entailed, examples/equivalence/a64/fp_typed_u_*.s),
5-7 s each; the neon variant (ARM_MATH_NEON: a `.4s` loop counting `n >> 2`, a straight-line
remainder skipped when 4 | n, `--fp-trip-multiple 4 --fp-lanes 1:4`) of add, mult, abs (vector
`fabs`: `cov_vFp1`; bound ~0, 4-5 s) and dot_prod, power (four partial sums added after the loop
with `ext #8`/`faddp`/`faddp`: bound 0.12 as the scalar loop's; observed 4.2e-5 / 6.1e-4); and,
with no trip multiple, clang's vector loop with a scalar remainder entered also from the start
(n small, or overlapping arrays): vec2/vec2fast/vec4fast of scale, add, mult, negate, abs (bound
~0, or 1.2e-7 / 2.4e-7 for mult/add vec2fast and vec4fast, whose fadd/fmul swap operands; 17-300
s, most of it the map bound search) and vec2fast/vec4fast of dot_prod and power (the lanes merged
once by `faddp` before the remainder: bound 0.24 / 0.48, against 0.12 for the scalar loop; 15-27
s). All needed 32-bit trip counters (`uint32_t blockSize`, `subs w2`): before `loopFacts` every
pair was rejected at stage 1.

Not proved, by cause (from the code and the checker's explanation):
- offset vec2/vec2fast/vec4fast: the scalar input is broadcast into a vector register
  (`dup v1.2s, v0.s[0]`) before the loop and the cut does not bind that register (scale passes:
  it uses the by-element `fmul ..., v0.s[0]`).
- dot_prod/power vec2: the accumulator is initialised from a `.rodata` constant pool (`(+0, -0)`
  loaded; memory outside the arguments is not modeled).
- dot_prod/power o3fast: two `.4s` accumulators (8 elements per iteration): after the merge v1
  keeps its partial sums, while every lane but the first must be +0 at the remainder's cut (one
  lane set for all cuts). o3: 8 elements per iteration with a scalar accumulator (an unrolled
  loop counting elements): no cut pair.
- o3 / o3fast on the map functions, and neon on scale, offset, negate (clang turned the
  intrinsics loop into the o3 shape): 8 elements per iteration, the pointers kept 16 bytes ahead
  (`x15 = x0 + 16`, `ldp q0, q1, [x15, #-16]`), so the pointer step fails (checked on add/o3,
  225 s; the others time out at 120 s). rms/neon: two accumulators.
- mean, rms: `ucvtf` of the trip count before the division (int-to-float not in the analysis);
  rms also an FCMP branch to a call of `sqrtf` (errno path) and a stack frame; rms/unroll two
  accumulators.

| function | candidate | verdict | lanes | bound | proof s | observed abs | observed rel | cause |
|---|---|---|---|---|---|---|---|---|
| dot_prod | ref | accept |  | 0.12 | 3 | 0 | 0 |  |
| dot_prod | fma | accept |  | 0.12 | 3.5 | 1.1e-05 | 0.0002 |  |
| dot_prod | unroll | accept |  | 0.12 | 4.9 | 0 | 0 |  |
| dot_prod | o3 | cert-error |  |  |  | 0 | 0 | 8 elements per iteration, scalar accumulator (no cut pair) |
| dot_prod | o3fast | cert-error |  |  |  | 4.2e-05 | 0.00033 | two .4s accumulators (v1 not +0 at the remainder's cut) |
| dot_prod | neon | accept |  | 0.12 | 3.9 | 4.2e-05 | 0.00051 |  |
| dot_prod | vec2 | cert-error |  |  |  | 4.6e-05 | 0.00035 | accumulator initialised from a .rodata constant pool |
| dot_prod | vec2fast | accept | 1:2 | 0.24 | 17 | 4.2e-05 | 0.00035 |  |
| dot_prod | vec4fast | accept | 1:4 | 0.48 | 27 | 3.8e-05 | 0.00099 |  |
| power | ref | accept |  | 0.12 | 2.9 | 0 | 0 |  |
| power | fma | accept |  | 0.12 | 2.8 | 9.2e-05 | 2.7e-07 |  |
| power | unroll | accept |  | 0.12 | 4.9 | 0 | 0 |  |
| power | o3 | cert-error |  |  |  | 0 | 0 | 8 elements per iteration, scalar accumulator (no cut pair) |
| power | o3fast | cert-error |  |  |  | 0.00058 | 1.7e-06 | two .4s accumulators (v1 not +0 at the remainder's cut) |
| power | neon | accept |  | 0.12 | 3.1 | 0.00061 | 1.8e-06 |  |
| power | vec2 | cert-error |  |  |  | 0.00064 | 2e-06 | accumulator initialised from a .rodata constant pool |
| power | vec2fast | accept | 1:2 | 0.24 | 16 | 0.00064 | 2e-06 |  |
| power | vec4fast | accept | 1:4 | 0.48 | 25 | 0.00061 | 1.8e-06 |  |
| mean | ref | cert-error |  |  |  | 0 | 0 | rejected at stage 1 |
| mean | fma | cert-error |  |  |  | 0 | 0 | rejected at stage 1 |
| mean | unroll | cert-error |  |  |  | 0 | 0 | rejected at stage 1 |
| mean | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| mean | o3fast | cert-error |  |  |  | 8.9e-08 | 0.00058 | loop shapes do not match (no cut pair) |
| mean | neon | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mean | vec2 | cert-error |  |  |  | 7.8e-08 | 0.0013 | loop shapes do not match (no cut pair) |
| mean | vec2fast | cert-error |  |  |  | 7.8e-08 | 0.0013 | loop shapes do not match (no cut pair) |
| mean | vec4fast | cert-error |  |  |  | 6.3e-08 | 0.0012 | loop shapes do not match (no cut pair) |
| rms | ref | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| rms | fma | cert-error |  |  |  | 6e-08 | 1.1e-07 | loop shapes do not match (no cut pair) |
| rms | unroll | cert-error |  |  |  | 0 | 0 | two accumulators (unrolled reduction) |
| rms | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| rms | o3fast | cert-error |  |  |  | 4.8e-07 | 8.4e-07 | loop shapes do not match (no cut pair) |
| rms | neon | cert-error |  |  |  | 5.4e-07 | 9.1e-07 | two accumulators (unrolled reduction) |
| rms | vec2 | cert-error |  |  |  | 6e-07 | 1e-06 | loop shapes do not match (no cut pair) |
| rms | vec2fast | cert-error |  |  |  | 5.4e-07 | 9.5e-07 | loop shapes do not match (no cut pair) |
| rms | vec4fast | cert-error |  |  |  | 5.4e-07 | 9.1e-07 | loop shapes do not match (no cut pair) |
| scale | ref | accept |  | 6.8e-49 | 4.4 | 0 | 0 |  |
| scale | fma | accept |  | 6.8e-49 | 5.7 | 0 | 0 |  |
| scale | unroll | accept |  | 6.8e-49 | 5.3 | 0 | 0 |  |
| scale | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| scale | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| scale | neon | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| scale | vec2 | accept | 1:2 | 6.8e-49 | 17 | 0 | 0 |  |
| scale | vec2fast | accept | 1:2 | 6.8e-49 | 17 | 0 | 0 |  |
| scale | vec4fast | accept | 1:4 | 6.8e-49 | 38 | 0 | 0 |  |
| offset | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | unroll | accept |  | 6.8e-49 | 5.5 | 0 | 0 |  |
| offset | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | neon | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | vec2 | reject |  |  |  | 0 | 0 | scalar input broadcast by dup, not bound at the cut |
| offset | vec2fast | reject |  |  |  | 0 | 0 | scalar input broadcast by dup, not bound at the cut |
| offset | vec4fast | reject |  |  |  | 0 | 0 | scalar input broadcast by dup, not bound at the cut |
| add | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| add | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| add | unroll | accept |  | 6.8e-49 | 6.7 | 0 | 0 |  |
| add | o3 | reject |  |  |  | 0 | 0 | 8 elements per iteration, pointers 16 bytes ahead (pointer step) |
| add | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| add | neon | accept | 1:4 | 6.8e-49 | 4.8 | 0 | 0 |  |
| add | vec2 | accept | 1:2 | 6.8e-49 | 36 | 0 | 0 |  |
| add | vec2fast | accept | 1:2 | 2.4e-07 | 1.3e+02 | 0 | 0 |  |
| add | vec4fast | accept | 1:4 | 2.4e-07 | 3.1e+02 | 0 | 0 |  |
| mult | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | unroll | accept |  | 6.8e-49 | 6.8 | 0 | 0 |  |
| mult | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | neon | accept | 1:4 | 6.8e-49 | 4.8 | 0 | 0 |  |
| mult | vec2 | accept | 1:2 | 6.8e-49 | 35 | 0 | 0 |  |
| mult | vec2fast | accept | 1:2 | 1.2e-07 | 1.3e+02 | 0 | 0 |  |
| mult | vec4fast | accept | 1:4 | 1.2e-07 | 3e+02 | 0 | 0 |  |
| negate | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| negate | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| negate | unroll | accept |  | 6.8e-49 | 5.4 | 0 | 0 |  |
| negate | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | neon | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | vec2 | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| negate | vec2fast | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| negate | vec4fast | accept | 1:4 | 6.8e-49 | 54 | 0 | 0 |  |
| abs | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| abs | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| abs | unroll | accept |  | 6.8e-49 | 5.7 | 0 | 0 |  |
| abs | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | neon | accept | 1:4 | 6.8e-49 | 3.8 | 0 | 0 |  |
| abs | vec2 | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| abs | vec2fast | accept | 1:2 | 6.8e-49 | 25 | 0 | 0 |  |
| abs | vec4fast | accept | 1:4 | 6.8e-49 | 53 | 0 | 0 |  |

- proved: 48
- timeout (REL_TIMEOUT): 15
- loop shapes do not match (no cut pair): 12
- rejected at stage 1: 3
- scalar input broadcast by dup, not bound at the cut: 3
- 8 elements per iteration, scalar accumulator (no cut pair): 2
- two .4s accumulators (v1 not +0 at the remainder's cut): 2
- accumulator initialised from a .rodata constant pool: 2
- two accumulators (unrolled reduction): 2
- 8 elements per iteration, pointers 16 bytes ahead (pointer step): 1
