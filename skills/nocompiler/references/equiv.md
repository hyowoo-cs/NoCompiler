# Equivalence and refinement: `equiv check`, `equiv prove`

Read this to relate an original (left, ORIG) and a candidate (right, CAND). The statements are in
[docs/specification/equivalence.md](../../../docs/specification/equivalence.md) and
[replacement.md](../../../docs/specification/replacement.md); the options are in
[docs/reference/cli.md](../../../docs/reference/cli.md#8-equivalence-equiv-prove-options). Check flags
with `nocompiler equiv prove --help`. For a real binary, follow [optimize.md](optimize.md).

## Check while iterating, prove at the end

```sh
nocompiler equiv check examples/equivalence/sum.s examples/equivalence/sum_endptr.s   # checker-accepted
nocompiler equiv prove examples/equivalence/sum.s examples/equivalence/sum_endptr.s   # Lean theorem
nocompiler equiv check examples/equivalence/sum.s examples/equivalence/sum_wrong.s     # unknown
```

- `equiv check` runs the checkers and reports `checker-accepted` (exit 0) or `unknown` (exit 1).
  It never yields a theorem.
- `equiv prove` takes the same arguments and builds the Lean theorem. Exit 0 means `proved`.
  Exit 1 is `unknown`, `not-established` or `proof-mode-mismatch`; 3 is bad input; 4 `unsupported`;
  5 `resource-limit`; 6 `tool-error`.
- Iterate with `check`: the Rust proposer (the default on every ISA) gives a verdict in seconds.
  The Lean proposer (`--infer lean`) searches inside a Lean job, even under `check`. On a
  non-equivalent pair that job can run for many minutes, up to `--timeout`.

## Inputs and scopes

| ORIG | CAND | Scope reached |
| --- | --- | --- |
| `FILE.s[:FN]` | `FILE.s[:FN]` | `function` (two typed RV64 functions: `--scope region` too) |
| `FILE.elf:FN` or `FILE.elf:START:END` | `FILE.elf:FN` or `FILE.elf:START:END` | `function`, bound to the ELF bytes |
| `FILE.elf` with `--function F[,G]` | `C1.s,C2.s` (one per function) or `CAND.elf` | `region` / `program` (replacement route) |
| `FILE.elf` | `CAND.elf` with `--certificate MODULE` (AArch64, Thumb-2) | `deployment` |

- `--function F=G` or `F=0xSTART:0xEND` names the candidate ELF's code (for a stripped file).
- `--scope function|region|program|deployment` sets the least the theorem must cover. Inputs that
  cannot reach it fail as `invalid-input` before any proof runs.
- `--property equivalence|refinement`. Deployment results are refinement only.
- The ISA comes from the ELF header or `--target riscv64|aarch64|thumb`. ELF inputs are ELF64 for
  RV64/AArch64 and ELF32 for Thumb-2.

## Strategies

`--strategy auto` (default) sends straight-line pairs to the shared-graph checker and everything
else to the path checker. `dag` and `path` force one of them. `bitvector` handles loop-free code
with branches by `bv_decide`, RV64 only. Loops always need a certificate: cut points and
invariants ([relational-checker.md](../../../docs/implementation/relational-checker.md#2-certificates)).

## Certificates and inference

- The Rust proposer is the default on every ISA (RV64, AArch64, Thumb-2) and for regions; it
  runs a port of the Lean proposer's search, then its own sampling candidates (random runs,
  affine fits). There is no automatic fallback: `--infer lean` selects the Lean proposer (fixed
  cut ratios, Houdini pruning) instead. The Lean check decides either proposal. When the Rust
  proposer fails on a loop, try `--infer lean` or a certificate (`--cert`).
- The report's `inference` names the proposer that produced the certificate, and `cert_text`
  points to it in the text notation. When the Rust proposer gives up, AArch64 and Thumb-2 reports
  carry `inference_failure.code` (`unsupported_cfg`, `different_loop_structures`,
  `no_loop_cut_alignment`, …).
- To steer the proof, copy `cert_text`, edit the cuts and facts, and pass `--cert FILE`
  (example: `examples/equivalence/copysum.rel`). Rejection reasons come back in the same notation.
- `equiv cert explain FILE` prints a Lean certificate line in the text notation.
  `equiv cert convert --to lean|text FILE` converts. `equiv cert infer --left FILE:ENTRY:SIZE
  --right …` proposes certificates for two linked RV64 ranges.

## Preconditions

The theorem holds only under the precondition. State only what every caller guarantees.

- Typed signatures (`#:` lines) on both sides give the entry conditions and make the theorem total.
- `--pre TERM` adds an entry fact in the certificate notation, with entry registers by name:
  `--pre 'a1 <u 2**32'` (RV64), `--pre 'x0 + 512 <=u sp - 16'` (AArch64), `--pre 'r1 <u 16'`
  (Thumb-2). Comparisons carry their signedness (`<u`, `<=s`, …). A parenthesized argument is
  taken as a Lean `Tm` term. A malformed fact exits 3 (`invalid-input`) before any Lean job.
  On typed pairs, put entry facts in the signatures' `where` instead: a `--pre` the signatures do
  not imply made RV64 `prove` fail (`unknown`) where `check` accepted.
- `--sext a0,a1` (sign-extended 32-bit arguments) and `--range REG:LO:HI` (signed range): RV64.
- `--region REG:OFF:LEN`: memory regions for the shared-graph checker (`:ro` suffix on AArch64).
- `--outs a0,a1` lists the result registers (default `a0`, `x0` on AArch64; `''` for none).
  `--zone N` leaves N dead stack bytes below the entry `sp` unobserved.

## Lemmas and goals (RV64)

`--lemmas FILE.lem` holds `(lemma …)` rewrite rules for the shared graph and `(goal …)` path
conditions proved in Lean. `prove` collects undecided conditions into `goals.lem`
(`--goal-secs N`, `--goal-rounds N`). A goal left unproved gives `verdict: accept (checker)`, no
theorem, and `sorry` slots to fill. Example: `examples/equivalence/goals/parity.lem`; Lean side in
[lean.md](lean.md).

## Limits and artifacts

- `--mem` (default 4G per Lean job) and `--timeout` (seconds, default 3600, shared among the
  stages). Raise them only after a `resource-limit` exit.
- Bound a run with `--timeout`, not an outer `timeout`: killing `nocompiler` from outside leaves
  its Lean child running. Kill such orphans by PID.
- `--keep DIR` keeps the generated files (`Stage1.lean`, exported sides) for inspection.
- Rejected on every ISA: calls out of the compared code and system calls. AArch64: NEON
  accumulators across cuts, reordered FP operations. Read the ISA sections of
  [equivalence.md](../../../docs/specification/equivalence.md#4-aarch64) before writing a candidate.

## Read the JSON report

1. `status` first: `proved` is a Lean theorem; `checker-accepted` is checker evidence only.
2. `verdict` (`accept`, `reject`, `not-proved`) and `why`. With `checker_verdict: accept` and
   `verdict: not-proved`, the checker accepted but Lean did not; `proof_failure` gives the stage.
3. `proof`: `partial` (finished runs agree), `total` (both terminate, are safe and agree),
   `total-left` (the same from the original's signature alone). `mode`: `native` or `kernel`.
4. `scope`, `property`, `route`, and `assumptions` (`{name, kind, statement}`) on the replacement
   route; deployment reports list `hypotheses`. Report every entry, and name the `checked-by-tool`
   ones ([trust.md](../../../docs/trust.md#5-assumptions-a-theorem-keeps)).

A `why` entry such as `differs on a0=… : left […] right […]` is a sampled divergence. Re-run it on
both binaries, and check the input against the precondition, before calling it a counterexample.
