# Proving in Lean

Read this when a checker rejects a pair or cannot decide a condition, when you need a property the
checkers do not state (what a function computes), or when you must audit a proof file. A
rejection by the automatic checker is not a blocker: continue here. The guides are
[docs/guides/lean-library.md](../../../docs/guides/lean-library.md) and
[docs/guides/handwritten-proofs.md](../../../docs/guides/handwritten-proofs.md).

## The library

NoCompiler is a Lean 4 library (`lean/`, package `nocompiler`, no other dependencies). The command
line defines no mathematics of its own: everything it proves can be proved directly in Lean.

```sh
(cd lean && lake build NoCompiler)            # the library
(cd lean && lake build LeanExamples)          # examples/lean/LeanExamples/*.lean
```

Start each file with `import NoCompiler` (or the narrower modules the examples import). Build one
heavy module per command. Lean jobs that exceed memory end with only "Terminated" or exit 143;
look for that before reading the proof.

## Close residual goals of the checkers

`nocompiler_equiv X assuming hs` evaluates the relational checker on certificate `X` and applies its
soundness theorem. Each hand goal in `hs` becomes a goal `residual_i : HandGoal e` (a list of
literals no environment satisfies). With `nocompiler.autoResidual` (default true) the tactic first
tries `goal_unfold; bv_omega`, and leaves only what that does not close.

- Goal: `NoCompiler.ISA.RV64.Rel.PartialEquiv …` (`lean/NoCompiler/Tactic/Equiv.lean`), the AArch64
  form `NoCompiler.ISA.AArch64.Rel.PartialEquiv` (`Tactic/AArch64.lean`), or the Thumb-2 form
  `NoCompiler.ISA.Armv7EM.Rel.PartialEquiv` (`Tactic/Armv7EM.lean`).
- Get `X` and the goal literals from `equiv prove … --keep DIR` (`DIR/cert.lean`, `goals.lem`).
- Close a residual with `goal_unfold` followed by `bv_decide`, `bv_omega`, `omega` or a lemma.
- Model: `examples/lean/LeanExamples/Relational.lean`. The same goal from the command line:
  `examples/equivalence/goals/parity.lem` names `(proof lean parity.lean low_bit_parity)`, and
  `equiv prove … --lemmas parity.lem` checks that the theorem states exactly that goal.

`nocompiler_safe fnc assuming qs` does the same for the typed checker; each residual is
`∀ ι, h₁ ∧ … → goal` over the checker's integer variables (`LeanExamples/Residual.lean`).

## Write a region proof by hand

When the checkers cannot express the pair (for example, an instruction with no checker term),
prove the region relation directly as a cut-point simulation (`Core.RelSim`).

- Model: `benchmarks/optimization/unzip/lean/Unzip/Equiv.lean`, AArch64 `crc32` against a rewrite
  with `crc32x`/`crc32b`. `crc32_region_equiv` is `Core.PartialEquiv` of the two regions under
  `Pre`; `crc32_region_refines` is `Core.CondTotalRefine` (if the original terminates, so does
  the rewrite, with a matching result). Build with `(cd lean && lake build Unzip.Equiv)`.
- State the relation between original and candidate. Use specification lemmas (here the CRC
  table step) inside the proof only, as facts about instructions.
- List every hypothesis in `Pre` and classify it (obligation on the original, calling convention,
  environment), as the unzip README does.

To plug a region theorem into a whole-program result:

```sh
nocompiler equiv prove ORIG.elf CAND.s --function F --region-proof F=Module.theorem
nocompiler proof export ORIG.elf:F CAND.s -o Obl.lean --namespace Obl    # region data + obligation
nocompiler proof check Proof.lean --theorem NS.thm --for ORIG.elf:F --candidate CAND.s
```

For one RV64 function, `proof export ORIG.elf:F CAND.s --name NAME` writes the statement, and
`--region-proof F=MODULE:THEOREM` proves it (`<ROOT>.NAME.Region`). The default root `Generated`
needs a `lean_lib` covering it; inside the NoCompiler checkout pass `--module-root Tests.Generated`
(otherwise exit 3, "no lean_lib glob covers `Generated`").
`proof export -o` (RV64 for `START:END`) writes `NS.codeL`, `NS.dom`, `NS.codeR`, `NS.fnL`/`NS.fnR`,
`NS.cert` when the checker found one, `NS.region_obligation`, and `NS.binding` over the ELF bytes.

## Prove what a function computes

Take the `Meets` theorem from `safe prove … --image LINKED.elf --export-lean OUT.lean`, state the
property as `Exec … (fun s => Done ∧ P s) s0` under the same hypotheses, and prove a cut-point
invariant (`Exec.refine_cutpoints`, `consume_segment`, `segment_vcs`). Model:
`examples/lean/LeanExamples/SumCorrect.lean`.

Never replace the original by such a specification in an original-vs-candidate comparison. Prove
the specification about the original, or prove the relation directly.

## Audit

```sh
nocompiler proof check FILE.lean --theorem NAME [--kernel-only] [--mem 8G] [--timeout S]
nocompiler proof inspect FILE.lean --theorem NAME
```

- `proof check` compiles FILE as its own module and audits it in a separate process. `proved`
  (exit 0) requires that NAME is a theorem of FILE, its axioms are `propext`, `Classical.choice`,
  `Quot.sound` plus the compiler axioms of `native_decide`/`bv_decide`, and FILE changes no
  elaboration. Anything else is `not-established` with a `reason` (`audit-failed`,
  `build-failed`, `timeout`, …).
- `--for ORIG.elf:F --candidate CAND.s` also requires that NAME states the generated statement for
  those bytes, and records the files' SHA-256.
- `proof inspect` prints the axioms and violations without a verdict. Use `#print axioms NAME` while
  developing; only `proof check` counts.
- `sorry` and user `axiom`s always fail the audit.

## Proof modes

The command line writes `set_option nocompiler.native true` into generated files: the checks run by
guarded `native_decide`/`bv_decide`, fast, trusting the Lean compiler. The library tactics alone
check by kernel reduction. `--kernel-only` (anywhere on a command line, or
`NOCOMPILER_KERNEL_ONLY=1`) is the high-assurance mode: standard axioms only, much slower. In
native mode a check part that mentions residual proofs is still checked by the kernel. For a relational check too
large for one kernel evaluation, `set_option nocompiler.split true` splits it into parts. See
[docs/trust.md](../../../docs/trust.md#2-proof-modes).
