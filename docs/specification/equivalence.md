# Functional equivalence of two functions

The relational checker proves that two functions, an original (left) and a rewrite (right), compute the same thing. It works on the decoded machine code of the linked images, so it trusts neither the assembler, the compiler, nor the author of the rewrite. How the checker establishes the statement is in [relational-checker.md](../implementation/relational-checker.md); the commands are in [cli.md](../reference/cli.md); replacing functions inside a whole program is in [replacement.md](replacement.md).

## 1. The statement

```lean
def PartialEquiv cL DL eL cR DR eR pre o : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

Both sides start in the same state; only the pc differs. `Run c D s s'` is a finished run: it stays in the domain `D` (the function and everything it calls) and ends at the first state outside it. Two finished runs must agree on the return pc, the exit status, the system-call trace, the result registers `o.outs`, and all memory except the zone `o.zone` (dead stack bytes below the entry `sp`). Other registers and the instruction count may differ.

`PartialEquiv` says nothing about runs that do not finish. Total equivalence adds termination and safety, which come from the type checker, not from the relational checker:

| Theorem | Gives | From |
|---|---|---|
| `ISA.RV64.Rel.check_sound` | `PartialEquiv` | an accepted certificate |
| `ISA.RV64.Rel.equiv_of_typed` | total equivalence: both runs terminate, are memory safe, meet their signatures (callee-saved registers included) and agree | both signatures type-check, plus an accepted certificate |
| `ISA.RV64.Rel.equiv_of_typed_left` | the same, assuming only the left signature | the right signature asks no more than the left (`sigWeaker`) |

```mermaid
flowchart LR
  cert["certificate (untrusted)"] --> chk["Lean relational checker"]
  chk -->|check_sound| pe["PartialEquiv"]
  tyL["left signature type-checks"] --> tot["total equivalence"]
  tyR["right signature type-checks, or sigWeaker"] --> tot
  pe --> tot
```

## 2. Trust

The statement and the machine model are trusted; everything that searches is not.

| Trusted | the definition of `PartialEquiv` and of each ISA's machine; the Lean kernel; in the default native mode also the Lean compiler (`native_decide`, `bv_decide`) |
|---|---|
| Untrusted | certificates, certificate inference (Rust and Lean), Presburger and linear-algebra searches, SMT solvers, lemma matching. A wrong certificate is rejected. |

`--kernel-only` replaces native evaluation by kernel reduction (standard axioms only, much slower). Every generated module prints its axioms, and the JSON verdict lists them ([trust.md](../trust.md)).

## 3. RV64

Rejected:

- system calls; indirect jumps other than the return; calls out of the compared code (calls into it are followed);
- loads that partially overlap a store, or are at a distance from it the checker cannot decide (a certificate's `sep` ranges can show they miss);
- loops needing an alignment the inference does not find, or an invariant outside what the checker can express (affine relations over registers and stack slots, plus products with the loop counter).

## 4. AArch64

The ISA comes from the ELF or `--target aarch64`; usage is the same. The statement additionally compares the AAPCS64 callee-saved registers (x19–x29, sp). For typed pairs every output register of the signature is observed, so a promised result cannot be hidden. `A64.Rel.equiv_of_sig` and `equiv_of_sig_left` give total and left-only equivalence. The checker is the ISA-generic one, with the AArch64 symbolic step proved against the vendored Arm model's evaluator.

- Flags N, Z, C, V are conditions, so `cmp; b.lt` meets `blt`; `csel` is a conditional term. A flag the checker cannot express is rejected when it is read.
- `bl` into the image is executed inline, so `-O0` code with helper calls can meet `-O2` code. Calls out of the image and `svc` are rejected.
- Vector registers (NEON) are held as lanes of 8, 16, 32 or 64 bits and recombined to the arrangement each instruction reads, so `ldr q` in 32-bit lanes meets scalar `ldr w`. Covered: loads and stores of d/q registers, `ld1`/`st1`/`ld1r`, bitwise and integer lane arithmetic, widening multiplies and adds, across-lane sums, lane moves, shifts, `SDOT`/`UDOT`, integer multiply by element (`mul`/`mla`/`mls`, `smull`/`umlal`/… `v.h[i]`, `v.s[i]`). Not covered: saturating, rounding, narrowing, pairwise and permute operations, table lookups, `ld2`–`ld4`. Vector registers are not carried across cuts, so a loop with a vector accumulator is rejected.
- Floating point: an FP operation is an uninterpreted function of its operands' bits (FPCR = 0). Equal operations on equal operands give equal results, so pairs with the same FP operations and different integer code are proved bit for bit; reordering, contraction (`fmadd` for `fmul` + `fadd`) or swapped operands are rejected. Vector `fadd`, `fsub`, `fmul`, `fmla`, `fmls` and `faddp` (`.2s`/`.4s`/`.2d`) are lane by lane the scalar operations; the vendored Arm model was extended with them (each lane the vendored scalar operation, FPSR flags ORed), tested against QEMU (`crates/nocompiler-typed/tests/a64_vfp.rs`: every form, lanes at ±0, ±∞, NaNs, subnormals, overflow and underflow, registers and FPSR compared). FPSR, half precision and the other vector FP instructions are not modelled.
- Error-bounded equivalence (`--approx EPS --fp-out ADDR --fp-in TERM:B` or `TERM:LO..HI`, opt-in): `A64.Rel.Approx.ApproxEquiv` is the statement above with one change: each declared output (a float stored at an address over the entry registers, or a vector register's low lane, `--fp-out d0` for a returned `double`) need only be finite on both sides and within `EPS` of the other, when each declared input (`dJ`, or `[ADDR]` in entry memory) is a finite float in `[-B, B]` (or `[LO, HI]`). Registers and every other byte of memory are still compared exactly. The checker bounds each side's rounding error from the vendored FP semantics (each operation within `u·|x| + η` of its exact result, overflow excluded) and bounds the difference of the two sides' exact values (polynomials in the inputs: 0 when they cancel, else the difference's range over the inputs' ranges, an algorithmic error such as a truncated series), so contraction, reassociation and vector lane / pairwise summation order are covered. The exact values are kept in intervals (`1 - x` for `x` in `[0, 1]` is in `[0, 1]`), the polynomials have rational coefficients and merge equal monomials (`(a + b) - b` is `a`), and an operation both sides compute is an opaque leaf whose rounding is counted once (`Rel/Approx/Diff.lean`: `inferDiff` computes one bound `E_L + |x_L - x_R| + E_R` on the difference, the better of with and without the opaque shared operations, compared with `EPS`). Operations: FADD/FSUB/FMUL/FMADD/FMSUB/FNMADD/FNMSUB, FNEG (exact, part of the polynomials) and FABS (exact; an opaque leaf whose range is `|x|`'s, and when both outputs are FABS the bound is also taken from their operands: `||x| - |y|| <= min(|x - y|, |x + y|)`). Straight-line code, or one reduction loop (`--fp-trip xR:N --fp-array xR:B`): the trip count is assumed at most `N` and each array's elements finite and bounded; at the loop head each side's accumulator is a cut variable, and the invariant (`LInv`) bounds both accumulators by `k·m` and their difference by `k·d` after `k` iterations, `m` and `d` checked for one iteration. The output bound is then `N·d` plus the last segment's errors. With `--fp-lanes 1:2` one side keeps a `.2d` accumulator (two elements per iteration, its lanes added at the end): the other side's loop runs twice per segment, the trip count is assumed even, and the invariant compares the sum of the lanes with the scalar accumulator. With `--fp32`, `.2s` (`1:2`) and `.4s` (`1:4`) accumulators: at a cut each 64-bit half is a cut variable and each binary32 lane one of its two 32-bit halves. A map loop (`--fp-aout xR`, one element per iteration) writes an output array instead: each of its trip-count elements must be finite and within `EPS` of the other side's, and memory outside it equal. Each array the loop reads is assumed to be the output array or disjoint from it (`disjOk`, part of `ASpec.Pre`). The two sides have a memory each at the loop head, and the invariant (`MInv`) says that after `k` iterations they differ only in the first `k` output elements, each within `EPS`. An iteration stores one element per side, and the right side's loads are read from the left memory: they read elements at index at least `k`, outside the elements written. Binary64, or binary32 with `--fp32`. The statement (`ASpec`) holds only the specification: outputs, `EPS`, input ranges, the trip-count bound and the multiple it is assumed to be, the arrays and their element bounds; its precondition `ASpec.Pre` reads nothing else. The proof's hints (`AHint`: the loop's cut variables, pointers, elements per iteration, growths `m` and `d`) are inferred, kept apart, and checked. Like `PartialEquiv`, `ApproxEquiv` is partial: it speaks of runs that both end, and says nothing of termination or memory safety. A `reject` means the bound was not proved (the inferred error bound exceeds `EPS`, or the checker found no proof), not that a counterexample exists. A scalar input (`--fp-in dJ:B`, e.g. axpy's `a`) may be used inside a loop: the cut binds the register to its entry value on both sides, and its range holds at the cut because its term names no variable of the cut and no memory but the entry's (`cutFixed`). Known limitation: a reduction whose iteration uses a scalar input (`s += a*x[i]*y[i]`) is rejected; map loops with scalar inputs (axpy) are accepted. Observed SIMD/FP state: the declared outputs (`--fp-out`: a stored float, or a vector register's lane such as `d0`) within `EPS`, and the low 64 bits of v8–v15 (callee-saved under the AAPCS64) exactly equal; every other SIMD/FP bit (v0–v7 beyond the declared lanes, v16–v31, the upper halves of v8–v15, FPSR) is unconstrained, as the AAPCS64 leaves it to the caller. The exact statement (`PartialEquiv`, `Obs.Eq`) compares general registers, flags and memory but no SIMD register. Inferred or given hints (`--fp-acc`, `--fp-lanes`, the inferred shape) never add an assumption: the specification is the outputs, `EPS`, the input and array bounds, the trip bound and `--fp-trip-multiple`, all listed in the report's `assumptions`. The loop's shape can be read from the instructions instead of given (`--fp-trip N --fp-elem B`: the trip-count register, the arrays with element bound `B`, the accumulator and its lanes; report field `inferred`). The arrays become part of the specification as if given with `--fp-array`, so the report shows them; the output array (`--fp-aout`) is never inferred. The error analysis (`NoCompiler.Rel.Approx`: exact values, rounding-error inference, the memory lemmas of map loops, the bound search) is ISA-independent, in `lean/NoCompiler/Rel/Approx/`; what it needs of an ISA is that its floating-point operations are the IEEE ones (`UfOk`, AArch64: `fpU_ok`), and the AArch64 files hold the statement and the checker instance. With `--approx-bound`, the report's `bound` (with `bound_exact`, a rational) is the least `EPS` the checker accepts with the same hints: the largest output bound over the paths, computed once (`boundA`); for a map loop, whose elements are checked at the cut, it is found by search to within a factor `1 + 2^-12` (`minEps`). It is reported whether or not the given `EPS` passed, and it is not itself proved; rerun with it to get the theorem.

For bounded loops that the checker cannot cut, `A64.Rel.exec_of_loop` lets a hand proof use an invariant indexed by the number of iterations left, relating vector lanes, registers and memory of both sides; `Deployment.Link.exec_of_common_reach` interleaves common steps with checked regions when both images reach the same state.

## 5. ARMv7E-M / Thumb-2 (experimental)

Equivalence goes through the same generic relational checker (`Armv7em.Rel.check`, `check_sound`), loops included, with 32-bit wraparound. It is ABI-level function equivalence: APSR (N, Z, C, V, Q) and the memory access trace are not observed. Floating-point and system instructions are refused; DSP instructions need the DSP profile. The ISA model is described in [isa.md](../implementation/isa.md).
