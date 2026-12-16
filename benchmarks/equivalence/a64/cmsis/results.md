# CMSIS-DSP f32 (AArch64 clang) — approximate equivalence, 90 pairs

Each candidate against the portable reference (ref: -O2, no vectorization, no contraction): 10
functions × 9 variants, N = 1000, elements in [-1, 1]; observed error under qemu, 2000 random
trials. Regenerate: build.sh, run.py, table.py (REL_TIMEOUT 300 s for dot_prod..rms, 120 s for the
map functions, unroll and neon rerun at 120 s; after a timeout no other lane hint is tried).

Proved (29): ref and fma for all 10 functions but mean/rms, i.e. dot_prod, power (bound 0.12 at
N = 1000; observed 1.1e-5 / 9.2e-5 for fma) and the six map functions (scale, offset, add, mult,
negate, abs: bound ~0, the same operations), 3-6 s each; since P2a the unroll variant
(ARM_MATH_LOOPUNROLL: counter `n >> 2`, four elements per iteration, remainder loop `n & 3`) of
the same 8 functions, with the trip count a multiple of 4 (`--fp-trip-multiple 4 --fp-unroll 4`;
with a typed signature `where 4 | n` it is entailed, examples/equivalence/a64/fp_typed_u_*.s),
5-7 s each; and the neon variant (ARM_MATH_NEON: a `.4s` loop counting `n >> 2`, a straight-line
remainder skipped when 4 | n, `--fp-trip-multiple 4 --fp-lanes 1:4`) of add, mult, abs (vector
`fabs`, now in the symbolic step: `cov_vFp1`; bound ~0, 4-5 s) and dot_prod, power (four partial
sums added after the loop with `ext #8`/`faddp`/`faddp`, the `ext` now keeping whole lanes:
bound 0.12 as the scalar loop's; observed 4.2e-5 / 6.1e-4). All needed 32-bit trip counters
(`uint32_t blockSize`, `subs w2`): before `loopFacts` every pair was rejected at stage 1.

Not proved, by cause (from the code):
- neon on scale, offset, negate: clang turned the intrinsics loop into the o3 shape below (eight
  elements per iteration behind an alias check); rms/neon: two accumulators.
- o3 / vec2 / vec2fast / vec4fast on the map functions: a runtime alias check (`x1 - x0 < 16`)
  and `n = 1` enter the scalar remainder loop before the vector loop. Stage 1 explored that loop
  uncut to the fuel (the timeouts); since P2b it takes the two cuts at once (add/vec2: 33 s) but
  is still rejected, also after rewriting add/vec2's counters to 64 bits (so not the counter
  width; the second entry's cut is not yet checked through). o3 does 8 elements per iteration
  and vec4fast 4: the remainder is supported for 2 only.
- o3 / vec* on the reductions: a vector accumulator with a scalar remainder (only map loops with
  u = 2 have remainders), the accumulator initialised from a constant pool, the lanes added
  (`faddp`) between the loops.
- mean, rms: `ucvtf` of the trip count before the division (int-to-float not in the analysis);
  rms also an FCMP branch to a call of `sqrtf` (errno path) and a stack frame; rms/unroll two
  accumulators.

| function | candidate | verdict | lanes | bound | proof s | observed abs | observed rel | cause |
|---|---|---|---|---|---|---|---|---|
| dot_prod | ref | accept |  | 0.12 | 3 | 0 | 0 |  |
| dot_prod | fma | accept |  | 0.12 | 3.5 | 1.1e-05 | 0.0002 |  |
| dot_prod | unroll | accept |  | 0.12 | 4.9 | 0 | 0 |  |
| dot_prod | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| dot_prod | o3fast | cert-error |  |  |  | 4.2e-05 | 0.00033 | loop shapes do not match (no cut pair) |
| dot_prod | neon | accept |  | 0.12 | 3.9 | 4.2e-05 | 0.00051 |  |
| dot_prod | vec2 | cert-error |  |  |  | 4.6e-05 | 0.00035 | reduction with a vector loop and a scalar remainder |
| dot_prod | vec2fast | cert-error |  |  |  | 4.2e-05 | 0.00035 | reduction with a vector loop and a scalar remainder |
| dot_prod | vec4fast | cert-error |  |  |  | 3.8e-05 | 0.00099 | loop shapes do not match (no cut pair) |
| power | ref | accept |  | 0.12 | 2.9 | 0 | 0 |  |
| power | fma | accept |  | 0.12 | 2.8 | 9.2e-05 | 2.7e-07 |  |
| power | unroll | accept |  | 0.12 | 4.9 | 0 | 0 |  |
| power | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| power | o3fast | cert-error |  |  |  | 0.00058 | 1.7e-06 | loop shapes do not match (no cut pair) |
| power | neon | accept |  | 0.12 | 3.1 | 0.00061 | 1.8e-06 |  |
| power | vec2 | cert-error |  |  |  | 0.00064 | 2e-06 | reduction with a vector loop and a scalar remainder |
| power | vec2fast | cert-error |  |  |  | 0.00064 | 2e-06 | reduction with a vector loop and a scalar remainder |
| power | vec4fast | cert-error |  |  |  | 0.00061 | 1.8e-06 | loop shapes do not match (no cut pair) |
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
| scale | vec2 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| scale | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| scale | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | unroll | accept |  | 6.8e-49 | 5.5 | 0 | 0 |  |
| offset | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | neon | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | vec2 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| offset | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| add | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| add | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| add | unroll | accept |  | 6.8e-49 | 6.7 | 0 | 0 |  |
| add | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| add | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| add | neon | accept | 1:4 | 6.8e-49 | 4.8 | 0 | 0 |  |
| add | vec2 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| add | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| add | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | unroll | accept |  | 6.8e-49 | 6.8 | 0 | 0 |  |
| mult | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | neon | accept | 1:4 | 6.8e-49 | 4.8 | 0 | 0 |  |
| mult | vec2 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| mult | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| negate | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| negate | unroll | accept |  | 6.8e-49 | 5.4 | 0 | 0 |  |
| negate | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | neon | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | vec2 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| negate | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| abs | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| abs | unroll | accept |  | 6.8e-49 | 5.7 | 0 | 0 |  |
| abs | o3 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | o3fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | neon | accept | 1:4 | 6.8e-49 | 3.8 | 0 | 0 |  |
| abs | vec2 | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |
| abs | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (REL_TIMEOUT) |

- timeout (REL_TIMEOUT): 34
- proved: 29
- loop shapes do not match (no cut pair): 18
- reduction with a vector loop and a scalar remainder: 4
- rejected at stage 1: 3
- two accumulators (unrolled reduction): 2
