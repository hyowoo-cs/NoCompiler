# NoCompiler as a Lean library: examples

Most examples prove their statements in Lean with the tactics of `NoCompiler.Tactic`, from a
certificate the CLI exports. The Thumb erasure example instead starts from the instruction bytes.
Lean checks the proofs with standard axioms only.
Build: `cd lean && lake build LeanExamples`.

| File | Proves |
|---|---|
| `LeanExamples/AutoSafe.lean` | `sum` meets its signature (`nocompiler_safe`, fully automatic) |
| `LeanExamples/Residual.lean` | the same, with a residual goal `residual_0` closed by hand |
| `LeanExamples/Functional.lean` | `sum` is safe and returns the sum of its words (hand proof on top) |
| `LeanExamples/Relational.lean` | `parity_l` ≡ `parity_r` on `a0`, a checker goal closed by hand (`nocompiler_equiv … assuming`) |
| `LeanExamples/A64Safe.lean` | AArch64 `sum` meets its signature; an edited certificate with a residual proved beforehand (`assuming … using`) |
| [`LeanExamples/ThumbErasure.lean`](LeanExamples/ThumbErasure.lean) | Three Thumb instructions erase a word in r0 and memory, reach the specified PC and give identical observations for any two keys |
| `LeanExamples/ThumbSafe.lean` | ARMv7E-M `copy_pair` meets its signature, with a residual (`4 ∣ 3·dst → 4 ∣ dst`) |
| `LeanExamples/Compose.lean` | total equivalence of `sum` and `sum_endptr` from typed + relational theorems |
