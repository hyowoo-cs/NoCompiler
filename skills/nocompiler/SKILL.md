---
name: nocompiler
description: NoCompiler proves properties of linked machine code in Lean 4 for RV64, AArch64 and Thumb-2 (ARMv7E-M). Use it to check or prove memory safety of typed assembly (also generated from C, C++ or Rust); to prove that an optimized candidate is equivalent to, or refines, the original at function, region, whole-program or deployment scope; to optimize a hot function in a real binary and deliver a proof with the patch; to write or check hand proofs in Lean about ELF code; and to inspect binaries with its analysis toolkit.
---

# NoCompiler

NoCompiler is a Lean 4 library for verifying machine code, with one command-line front end,
`nocompiler`. It reasons about the instruction words of linked ELF files, never about source code.
Fast Rust checkers give diagnostics in seconds. Lean checkers proved sound turn certificates into
theorems. Everything that searches (Rust checkers, inference, SMT solvers, you) is untrusted and
only proposes.

## Choose the workflow

| Task | Commands | Read |
| --- | --- | --- |
| Memory safety of assembly, or of compiled C/C++/Rust | `safe check`, `safe prove`, `compile` | [references/safe.md](references/safe.md) |
| Equivalence or refinement of an original and a candidate | `equiv check`, `equiv prove`, `equiv cert` | [references/equiv.md](references/equiv.md) |
| Optimize a function in a real binary, with a proof | `equiv check`/`prove`, tests, Lean | [references/optimize.md](references/optimize.md) |
| A goal the checkers reject or cannot decide; hand proofs | Lean, `proof export`/`check`/`inspect` | [references/lean.md](references/lean.md) |
| Inspect, disassemble, decompile or diff a binary | `analyze …` | [references/toolkit.md](references/toolkit.md) |

Read the reference for the chosen task before acting. Check flags with
`nocompiler COMMAND --help`; the help is authoritative when it differs from a document.

## Set up

Use the Lean project and toolchain shown in `diagnostic.lean`. An installed CLI can use its
installed library. To build from a checkout, run these commands from the repository root.

```sh
cargo build --locked --release -p nocompiler-cli     # target/release/nocompiler; never a debug build
(cd lean && lake build NoCompiler)                   # once, before the first prove
```

The ISA comes from `--target riscv64|aarch64|thumb`, else from the ELF header, else from the
assembly. Each Lean job runs under `--mem` (default 4G) and `--timeout`; raise them one job at a
time and do not run several heavy Lean jobs at once.

## Resume an incomplete proof

Keep the original inputs, scope, exactness, observations, preconditions, certificate and trust
mode. Read `diagnostic.reason` before choosing a remedy. For residual goals, edit the reported
Lean template, register the theorems in the reported lemma file and use `diagnostic.rerun_argv`
from the original working directory. Check that the final theorem covers the requested claim.
A placeholder, an assumed goal or a smaller claim cannot discharge that request.

Use NoCompiler’s existing Lean semantics and proof infrastructure. Independent symbolic execution
can help debug a discrepancy. Its output cannot establish a NoCompiler proof.

## Rules of evidence

- `check` gives *checker-accepted* at best. It trusts the Rust implementation and is never a proof.
  Say "checker-accepted", not "verified".
- Call a property proved only when `prove` exits 0 with a theorem covering that property and scope, or when
  `nocompiler proof check FILE --theorem NAME` reports `proved`. Read the axioms it reports: native
  mode (the default) adds the compiler axioms of `native_decide`/`bv_decide`; `--kernel-only`
  allows the three standard axioms only ([docs/trust.md](../../docs/trust.md#2-proof-modes)).
- A sampled divergence or `unknown` is not a counterexample until you reproduce it on an input
  that satisfies the precondition. A rejection is not a disproof.
- Report every result with: the scope reached (`function`, `region`, `program`, `deployment`), the
  property (`equivalence` or `refinement`), the proof class (`partial`, `total`, `total-left`), the
  precondition you supplied (`--pre`, `--sext`, `--range`, `--region`, signatures), and every entry of
  `assumptions`, naming the `checked-by-tool` ones (they trust the Rust tool).
- A `partial` theorem says nothing about runs that do not finish. Only `total` gives termination.
- Never replace the original by a hand-written specification in an original-vs-candidate comparison.
  Hand proofs of residual goals, and functional specifications proved about the original, are fine.
- State what lies outside the theorem: the deployed file must be the exact ELF proven (compare
  SHA-256), the ISA models are tested rather than proved against the hardware, and the
  original-program, environment and deployment hypotheses are assumed
  ([docs/trust.md](../../docs/trust.md#5-assumptions-a-theorem-keeps)).

## Documents

Command reference: [docs/reference/cli.md](../../docs/reference/cli.md). Annotation grammar:
[docs/reference/syntax.md](../../docs/reference/syntax.md). Statements:
[docs/specification/](../../docs/specification/equivalence.md). Examples:
[examples/README.md](../../examples/README.md).
