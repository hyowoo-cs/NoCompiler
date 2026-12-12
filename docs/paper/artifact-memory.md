# Artifact guide: "Typed Assembly with Memory Safety Proved in Lean 4"

This guide maps the paper (`nocompiler-memory-paper.tex`) to the Lean development and the tools.

- The names below are for the current tree.
- The evaluation numbers in the paper were produced at the pinned commit `998ae0d` cited in the paper.
  At that commit some modules had other paths.
- Short names resolve with the namespaces `NoCompiler.ISA.RV64.Typed`, `NoCompiler.ISA.RV64`, `NoCompiler.Typed`,
  `NoCompiler.Logic` and `NoCompiler.Machine` open. Fully qualified names are given where they would be ambiguous.

## Building

```sh
cd lean
lake build NoCompiler          # the library: semantics, type system, checkers, soundness proofs
lake build Tests.Typed.Sum     # the running example `sum` and its six rejected variants
```

To check a linked RV64 binary and export a Lean proof module:

```sh
nocompiler safe prove --image LINKED.elf --export-lean OUT.lean --certs
```

## Definitions and theorems

### Types

| Paper | Lean |
| --- | --- |
| Index expressions, constraints, valuations | `NoCompiler.Logic.IExpr`, `Constr`, `Val` |
| Value type `int(e)` | `HasInt` |
| Capabilities, fields | `Cap`, `BytesCap`, `Field` |
| State type, held capability | `STy`, `HCap` |
| Signature | `NoCompiler.Typed.Sig` |

### Semantics and meaning

| Paper | Lean |
| --- | --- |
| Machine state, code image | `NoCompiler.ISA.RV64.State`, `Code` |
| Hardware step | `HwStep` |
| Permission | `Perm`, `Perm.canRead` |
| Permitted step | `Step` |
| Reach, Exec | `Reach`, `Exec` |
| Partial execution | `ReachP`, `ExecP` |
| Footprint, validity | `Cap.fp`, `Cap.valid` |
| Token meaning | `TokDef` |
| Separation | `Separated` |
| Pre, Perm, Post | `Sig.Pre`, `Sig.spec`, `Sig.Post` |
| Verified function | `Entry`, `Spec.Done`, `VerifiedImg` |
| Meaning of a signature | `Meets` (`lean/NoCompiler/ISA/RV64/Typed/Sem.lean`), `MeetsP` (ISA/RV64/Typed/SemPartial.lean) |
| Hardware transfer (theorem) | `NoCompiler.ISA.RV64.VerifiedImg.hw` (ISA/RV64/Model/Spec.lean) |

### Checking

| Paper | Lean |
| --- | --- |
| Certificates, query check | `Cert`, `Query.check` (Logic/Certificate.lean, Logic/Integer/Presburger.lean) |
| Soundness of entailment (theorem) | `Query.check_sound`, `Query.decide_sound` |
| Access condition | `Fn.inCap`, `Fn.addr` |
| Subtyping | `STy.sub` |
| Loops and edges | `Loop`, `Fn.edgeOk` |
| Return condition | `Fn.retOkOn` |
| Function description, entry type | `Fn`, `Fn.initTy` |
| Checker | `Fn.check` |
| Program check | `Prog.check` |

### Soundness

| Paper | Lean |
| --- | --- |
| Invariant | `Inv` |
| Initialization | `Fn.entry_inv` |
| Weakening | `Inv.sub` |
| Progress and preservation | `Fn.runStep` |
| Edges | `Fn.edgeOk_sound` |
| Return | `Fn.retOk_sound` |
| Calls | `Fn.callee_pre`, `Fn.afterCall_inv`, `Fn.call_step` |
| Soundness of the checker | `Fn.check_sound` (ISA/RV64/Typed/Checker/Soundness.lean) |
| Partial soundness | `Fn.check_soundP` |
| Programs | `Prog.check_sound`, `Prog.check_sound_closed` (ISA/RV64/Typed/Checker/Soundness/Prog.lean) |
| `sum` meets its signature | `Tests.Typed.Sum.sum_meets` (lean/Tests/Typed/Sum.lean) |

### Other instruction sets

| Paper | Lean |
| --- | --- |
| Shared lowering and its three obligations | `NoCompiler.Machine.IsaLowering`: `lower_exact`, `lower_access`, `lower_sys` (Machine/Lowering.lean) |
| Transfer over micro-operations | `NoCompiler.Machine.Transfer` (Machine/MOp/Transfer.lean) |
| AArch64 meaning (total, partial, external callee) | `NoCompiler.ISA.AArch64.Typed.Meets`, `MeetsFP`, `MeetsFA` |
| AArch64 soundness | `NoCompiler.ISA.AArch64.Typed.Fn.check_sound`, `Prog.check_sound` |
| AArch64 hardware transfer | `NoCompiler.ISA.AArch64.Adequacy.VerifiedImg.hw` |
| Armv7E-M meaning | `NoCompiler.ISA.Armv7EM.Typed.Meets`, `MeetsFP`, `MeetsFA` |
| Armv7E-M soundness | `NoCompiler.ISA.Armv7EM.Typed.Fn.check_sound`, `Prog.check_sound` |
| Armv7E-M hardware transfer | `NoCompiler.ISA.Armv7EM.VerifiedImg.hw` (ISA/Armv7EM/Model/Adequacy.lean) |

## Trusted definitions

- Decoder and instruction semantics:
  - `lean/isa/rv64/NoCompiler/ISA/RV64/Isa.lean` and `Machine.lean` in the same directory;
  - `NoCompiler/ISA/RV64/Model/Env.lean`, `Step.lean`, `Spec.lean`.
- Type language and meaning:
  - `NoCompiler/Typed/Language`;
  - `NoCompiler/Typed/Semantics`;
  - `NoCompiler/ISA/RV64/Typed/Sem.lean`, `SemPartial.lean`.
- Evaluation of the checker:
  - `native_decide` by default, which trusts the Lean compiler;
  - kernel reduction (`decide`) in the kernel-only mode. The check behind `sum_meets` (`fn_checked`) is proved by `decide`.
