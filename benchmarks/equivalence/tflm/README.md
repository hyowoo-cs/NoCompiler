# TFLite Micro RV64 requantization

Two scalar INT8-inference kernels from TFLite Micro, compiled for
`RV64IM_Zba_Zbb` with Clang 15.0.7 at `-O3`, and rewritten in assembly
by gpt-6.2-sol. The [requantization](requant.c) and [rounding](rdpot.c)
extractions use TFLite Micro commit
[`57bd10c`](https://github.com/tensorflow/tflite-micro/tree/57bd10c0305c00b8d2a7df3d6c84bb6bf5fd5703).

## Modeled cycles per call

| Kernel and variant | Static instructions | SiFive U74 | SiFive P670 | SpacemiT X60 | XiangShan Nanhu |
| --- | ---: | ---: | ---: | ---: | ---: |
| MultiplyByQuantizedMultiplier, [Clang `-O3`](requant_O3.s) | 34 | 20.04–22.04 | 12.31–12.93 | 23.02–24.51 | 13.04 |
| [Scheduled](requant_sched.s) | 33 | 20.03 | 12.08–12.15 | 24.02–25.01 | 13.04 |
| [Branchless](requant_branchless.s) | 19 | **11.03** | **8.04** | 16.51 | **9.04** |
| [Branchless, X60 schedule](requant_branchless_x60.s) | 19 | 13.03 | **8.04** | **15.51** | **9.04** |
| RoundingDivideByPOT, [Clang `-O3`](rdpot_O3.s) | 12 | 7.04 | 5.05 | 7.01 | 5.05 |
| [Widened numerator](rdpot_widened.s) | 8 | **5.03** | **4.04** | 6.01 | **4.04** |
| [Rotate](rdpot_rotate.s) | 7 | 5.04 | 5.03 | **5.01** | 5.03 |

The multiply rows show nonsaturating paths. On the saturating path, Clang's
early return costs 6.33–6.57 cycles on P670 and 5.07–5.40 on Nanhu, below
the respective branchless costs of 8.04 and 9.04. LLVM 23.1.6 `llvm-mca`
replays each instruction path 100 times and reports total cycles divided by
100. These estimates cover one function call and exclude branch prediction.

From the repository root, run the [measurement driver](../../optimization/tflm/measure.py)
with LLVM 23.1.6 on your path or pass its location explicitly:

```sh
python3 benchmarks/optimization/tflm/measure.py --llvm-mca /path/to/llvm-mca
```

## Replay the equivalence proofs

With NoCompiler, Lean, Clang and LLD available, run from this directory:

```bash
set -e
rq=MultiplyByQuantizedMultiplier
for file in requant_sched.s requant_branchless.s requant_branchless_x60.s; do
  nocompiler equiv prove "requant_O3.s:$rq" "$file:$rq" \
    --strategy bv --outs a0 --sext a0,a1,a2 --range a2:-31:31
done

rd=rounding_divide_by_pot
for file in rdpot_widened.s rdpot_rotate.s; do
  nocompiler equiv prove "rdpot_O3.s:$rd" "$file:$rd" \
    --strategy bv --outs a0 --sext a0,a1 --range a1:0:31
done
```

The default native bit-vector route proves partial equivalence of the linked
machine-code functions under the supplied entry facts. The observations include the
return value in `a0`, return control flow and memory. The
[multiply contract](requant.contract.md) and [division contract](rdpot.contract.md)
give the source-domain and ABI details. Pass `--keep DIR` to retain the
generated Lean theorem and the linked images for a run.

## RoundingHalfSum

[`RoundingHalfSum<int32_t>`](rhs.c) from the same `fixedpoint.h` averages two
values with ties rounded away from zero. TFLite Micro uses it in the
Newton-Raphson division helpers behind the fixed-point `tanh` and `logistic`.
It was compiled with Clang 21.1.8 at `-O3` for `RV64IM_Zba_Zbb`
and rewritten in assembly by an AI agent in Cursor.

| Variant | Static instructions | SiFive U74 | SiFive P670 | SpacemiT X60 | XiangShan Nanhu |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Clang `-O3`](rhs_O3.s) | 8 | 7.04 | 7.03 | 7.01 | 7.03 |
| [Parallel odd-bit correction](rhs_ai.s) | 7 | **4.04** | **4.03** | **4.01** | **4.03** |

These cycles come from LLVM 21 `llvm-mca` with 100 iterations, not from the
LLVM 23.1.6 driver above. Clang's code adds the sign and then corrects the
shift rounding, so all seven instructions form one dependence chain. The
rewrite shifts the sum right by one and adds one only when the sum is
nonnegative and odd. After the add, `andi` and `srai 63` are independent,
and `andn` combines them, so the critical path drops from seven to four.
The [contract](rhs.contract.md) gives the source domain and ABI details.

Use a recent Clang for the ISA attributes in `rhs_O3.s` (tested with Clang 23.1.6).
Set `CLANG` to its executable if the default `clang` is older. From this directory:

```bash
rhs=RoundingHalfSum
nocompiler equiv prove "rhs_O3.s:$rhs" "rhs_ai.s:$rhs" --strategy bv --outs a0 --sext a0,a1
```

The checker accepts the rewrite. [`rhs_bad.s`](rhs_bad.s) drops the `andn`, so
odd negative sums round toward zero, and the checker rejects it.

## SaturatingRoundingDoublingHighMul

[`SaturatingRoundingDoublingHighMul<int32_t>`](srdhm.c) from the same
`fixedpoint.h` returns the high half of the doubled product, rounded and
saturated. It is the fixed-point multiply behind the gemmlowp-style helpers in
that header. It was compiled with Clang 21.1.8 at `-O3` for `RV64IM_Zba_Zbb`
and rewritten in assembly by an AI agent in Cursor.

| Variant | Path | Static instructions | SiFive U74 | SiFive P670 | SpacemiT X60 | XiangShan Nanhu |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [Clang `-O3`](srdhm_O3.s) | `a*b >= 0` | 20 | 12.02 | 8.03 | 14.01 | 9.03 |
| | `a*b < 0` | | 13.03 | 8.04 | 15.51 | 9.03 |
| | saturating | | 8.02 | **2.80** | 10.01 | **3.05** |
| [Branchless](srdhm_ai.s) | all | 8 | **6.02** | **5.03** | **9.01** | **6.03** |

These cycles come from LLVM 21 `llvm-mca` with 100 iterations, not from the
LLVM 23.1.6 driver above, and exclude branch prediction. Clang's code branches
on the sign of the product to choose the nudge and on the single saturating
input. The rewrite adds 2^30 and shifts right arithmetically by 31, which gives
the same rounding for both signs, and then clamps with `min`. On P670 and Nanhu
it is slower on the saturating path, which only `a = b = INT32_MIN` reaches.
The [contract](srdhm.contract.md) gives the source domain and ABI details.

With the same Clang requirement as `rhs_O3.s`, run from this directory:

```bash
f=SaturatingRoundingDoublingHighMul
nocompiler equiv prove "srdhm_O3.s:$f" "srdhm_ai.s:$f" --strategy bv --outs a0 --sext a0,a1
```

The checker accepts the rewrite. [`srdhm_bad.s`](srdhm_bad.s) uses `srli` in
place of `srai`, so products below −2^30 wrongly saturate, and the checker rejects it.

## exp_on_interval_between_negative_one_quarter_and_0_excl

[`exp_on_interval_between_negative_one_quarter_and_0_excl<int32_t>`](expq.c)
from the same `fixedpoint.h` evaluates `exp(a)` for `a` in [-1/4, 0). It is the
polynomial inside `exp_on_negative_values`, which the fixed-point `logistic` and
`tanh` call. It was compiled with Clang 21.1.8 at `-O3` for `RV64IM_Zba_Zbb` and
rewritten in assembly by an AI agent (Claude).

| Variant | Static instructions | Executed | SiFive U74 | SiFive P670 | SpacemiT X60 | XiangShan Nanhu |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Clang `-O3`](expq_O3.s) | 70 | 59–62 | 49.03–52.03 | 35.04 | 65.01–67.01 | 38.04 |
| [Branchless](expq_ai.s) | 33 | 33 | **32.03** | **27.04** | **43.01** | **30.04** |

These cycles come from LLVM 21 `llvm-mca` with 100 iterations, not from the
LLVM 23.1.6 driver above, and exclude branch prediction. The ranges cover the
four paths that inputs in the interval take. The kernel inlines five
`SaturatingRoundingDoublingHighMul` calls and two `RoundingDivideByPOT` calls.
The rewrite uses the single nudge from the section above for each multiply.
It drops the saturation checks, which no input in the interval reaches. The
[contract](expq.contract.md) gives the source domain and ABI details.

`--strategy bv` times out on this pair because of the chained multiplies, so
the proof is in [`expq_Proof.lean`](expq_Proof.lean). On each path it replaces
every product by an unknown word and keeps only its range, its sign, and that
equal factors give equal products. `bv_decide` closes the rest. With the Lean
project built, run from this directory:

```bash
proof=$PWD/expq_Proof.lean
cd ../../../lean
lake build NoCompiler.ISA.RV64.Rel.BvEquiv NoCompiler.Tactic.SignedProduct
lake env lean "$proof"
```

It ends by printing the axioms of `exp_on_interval_equiv`, which are the standard
ones and `bv_decide`'s. [`expq_bad.s`](expq_bad.s) rounds `x⁴/4` down where it
should round up. It differs from the original at `a = -536870705`, and the same
proof fails on it with a counterexample.
