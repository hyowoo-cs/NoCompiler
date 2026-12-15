# CMSIS-DSP f32 (AArch64 clang) — approximate equivalence, 90 pairs

Each candidate against the portable reference (ref: -O2, no vectorization, no contraction), N = 1000, elements in [-1, 1]; observed error: qemu, 2000 random trials. Regenerate: build.sh, run.py, table.py.

Causes seen: 32-bit trip counters (fixed: loopFacts); unroll = quotient counter n>>2 with separate remainder n&3; o3/vec* = runtime alias check giving two entries into the scalar loop, 8 elements per iteration (o3), vector reduction + scalar remainder (only map remainders, u = 2, are supported), accumulator from a constant pool; neon = .4s with a straight-line remainder; mean/rms = ucvtf of the trip count (not in the analysis), rms also FCMP branch + call to sqrtf.

| function | candidate | verdict | lanes | bound | proof s | observed abs | observed rel | cause |
|---|---|---|---|---|---|---|---|---|
| dot_prod | ref | accept |  | 0.12 | 3 | 0 | 0 |  |
| dot_prod | fma | accept |  | 0.12 | 3.5 | 1.1e-05 | 0.0002 |  |
| dot_prod | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| dot_prod | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| dot_prod | o3fast | cert-error |  |  |  | 4.2e-05 | 0.00033 | loop shapes do not match (no cut pair) |
| dot_prod | neon | cert-error |  |  |  | 4.2e-05 | 0.00051 | loop shapes do not match (no cut pair) |
| dot_prod | vec2 | cert-error |  |  |  | 4.6e-05 | 0.00035 | reduction with a vector loop and a scalar remainder |
| dot_prod | vec2fast | cert-error |  |  |  | 4.2e-05 | 0.00035 | reduction with a vector loop and a scalar remainder |
| dot_prod | vec4fast | cert-error |  |  |  | 3.8e-05 | 0.00099 | loop shapes do not match (no cut pair) |
| power | ref | accept |  | 0.12 | 2.9 | 0 | 0 |  |
| power | fma | accept |  | 0.12 | 2.8 | 9.2e-05 | 2.7e-07 |  |
| power | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| power | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| power | o3fast | cert-error |  |  |  | 0.00058 | 1.7e-06 | loop shapes do not match (no cut pair) |
| power | neon | cert-error |  |  |  | 0.00061 | 1.8e-06 | loop shapes do not match (no cut pair) |
| power | vec2 | cert-error |  |  |  | 0.00064 | 2e-06 | reduction with a vector loop and a scalar remainder |
| power | vec2fast | cert-error |  |  |  | 0.00064 | 2e-06 | reduction with a vector loop and a scalar remainder |
| power | vec4fast | cert-error |  |  |  | 0.00061 | 1.8e-06 | loop shapes do not match (no cut pair) |
| mean | ref | cert-error |  |  |  | 0 | 0 | rejected at stage 1 |
| mean | fma | cert-error |  |  |  | 0 | 0 | rejected at stage 1 |
| mean | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| mean | o3 | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| mean | o3fast | cert-error |  |  |  | 8.9e-08 | 0.00058 | loop shapes do not match (no cut pair) |
| mean | neon | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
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
| scale | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| scale | o3 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| scale | o3fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| scale | neon | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| scale | vec2 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| scale | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| scale | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| offset | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| offset | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| offset | o3 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| offset | o3fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| offset | neon | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| offset | vec2 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| offset | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| offset | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| add | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| add | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| add | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| add | o3 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| add | o3fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| add | neon | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| add | vec2 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| add | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| add | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| mult | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| mult | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| mult | o3 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| mult | o3fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| mult | neon | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| mult | vec2 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| mult | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| mult | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| negate | ref | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| negate | fma | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| negate | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| negate | o3 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| negate | o3fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| negate | neon | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| negate | vec2 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| negate | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| negate | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| abs | ref | accept |  | 6.8e-49 | 2.9 | 0 | 0 |  |
| abs | fma | accept |  | 6.8e-49 | 3 | 0 | 0 |  |
| abs | unroll | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| abs | o3 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| abs | o3fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| abs | neon | cert-error |  |  |  | 0 | 0 | loop shapes do not match (no cut pair) |
| abs | vec2 | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| abs | vec2fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |
| abs | vec4fast | lean-error |  |  |  | 0 | 0 | timeout (300 s) |

- loop shapes do not match (no cut pair): 33
- timeout (300 s): 33
- proved: 16
- reduction with a vector loop and a scalar remainder: 4
- rejected at stage 1: 2
- two accumulators (unrolled reduction): 2
