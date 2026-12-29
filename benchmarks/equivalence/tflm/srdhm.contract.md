# Scalar int32 contract

`int32_t SaturatingRoundingDoublingHighMul(int32_t a, int32_t b)` accepts
every `a` and `b` in [−2³¹, 2³¹ − 1]. The product is formed in `int64_t`,
so it cannot overflow.

The result is `a * b / 2³¹` rounded to nearest, with exact ties rounded
toward positive infinity. The signed nudge before the truncating division
gives this rounding for both signs. The only result outside `int32_t` is
2³¹, from `a = b = −2³¹`, and the kernel saturates it to 2³¹ − 1.

For RV64 LP64 calls, both arguments arrive sign-extended to XLEN in `a0`
and `a1`. The result is sign-extended to XLEN in `a0`. The source contract
and the equivalence checker’s actual assumptions are recorded separately (see
[README.md](README.md)).
