# Scalar Q0.31 contract

`int32_t exp_on_interval_between_negative_one_quarter_and_0_excl(int32_t a)`
takes `a` in [−2²⁹, −1], which is [−1/4, 0) as a Q0.31 value. The interval is
the one the function name states. Callers pass values reduced to it.

The result is an approximation of `exp(a)` in Q0.31, from a fourth-order
Taylor expansion around −1/8. With `x = a + 1/8`, the kernel forms `x²`, `x³`
and `x⁴` by rounding doubling multiplies, each rounded to nearest with ties
toward positive infinity. The divisions by 4 and by 2 round to nearest with
ties away from zero. The rewrite returns the same `int32_t` as the original
for every input, not just a close value.

On this domain `|x| ≤ 2²⁸`, so no multiply reaches the saturating case
`INT32_MIN * INT32_MIN`. The rewrite relies on this and does not saturate, so
it is not claimed equal outside [−2²⁹, −1].

For RV64 LP64 calls, the argument arrives sign-extended to XLEN in `a0`, and
the result is sign-extended to XLEN in `a0`. The source contract and the
assumptions of the proof are recorded separately (see [README.md](README.md)).
