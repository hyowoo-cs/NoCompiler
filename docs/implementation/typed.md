# The type system and its checkers

Memory safety of typed assembly is established by two checkers. They do the same job with different trust:

| Checker | What it does | Trust |
| --- | --- | --- |
| **Rust checker** | Reads assembly, infers a state type at every instruction, reports a verdict quickly | Trusts the Rust code |
| **Lean checker** | Re-checks the decoded words of the linked image against that state-type record | Proved sound, so its acceptance is a theorem |

A function gets one of two verdicts:

- `checked`: the Rust checker alone accepts it (trusts the Rust code).
- `proved`: the Lean theorem is built and its axioms pass the audit of the selected proof mode
  ([trust.md](../trust.md)).

What a signature means is in [memory-safety.md](../specification/memory-safety.md). The annotation language is
in [syntax.md](../reference/syntax.md).

```mermaid
flowchart LR
  S["typed assembly (.s with #: lines)"] --> R["Rust checker"]
  R -->|verdict| C["checked (trusts Rust)"]
  R -->|"export: signatures, point types, certificates (hints)"| L["Lean checker Fn.check / Prog.check"]
  E["linked ELF: code words, symbol addresses"] --> L
  L -->|"evaluated: native_decide or kernel"| T["check = true"]
  T -->|"Fn.check_sound / Prog.check_sound"| M["Meets c D entry T σ (proved)"]
```

## 1. The type language

The type language is independent of the instruction set. An ISA fixes only two numbers:

| ISA | Address width `w` | Field word size `k` |
| --- | --- | --- |
| RV64, AArch64 | 64 | 8 |
| ARMv7E-M | 32 | 4 |

Its parts:

- **Index expressions and constraints.** Linear integer expressions over index variables, with Presburger
  constraints (`≤`, divisibility, products of variables as uninterpreted facts).
  - They live in `NoCompiler.Logic`: integer expressions, constraints, the Presburger query and its
    cutting-plane certificate.
  - No ISA imports into `NoCompiler.Logic`.
- **Values.** `int(e)` is a word that represents the integer `e` modulo `2^w`.
- **Capabilities.**
  - `e ↦ bytes[n] ro|rw` with known fields;
  - guarded capabilities, usable where a guard is entailed;
  - opaque tokens with an invariant over their footprint;
  - the `heap` capability.
- **Signatures.** `in`, `borrow`, `take`, `where`, `out`, `give`, `stack`. `partial` marks functions without a
  termination measure.
- **State types**, one per program point. A state type holds:
  - the index expression of each register;
  - the facts;
  - stack slots;
  - held capabilities with identities, guards and fields;
  - the frame depth.

The meaning ⟦σ⟧ of a signature is a `Spec` (pre-condition, post-condition and footprint) over the ISA's
machine. `Meets c D entry T σ` says the function at `entry` in code image `c` meets it
([memory-safety.md](../specification/memory-safety.md)).

## 2. Main theorems

| Theorem | Says |
| --- | --- |
| `Fn.check_sound` | An accepted function meets its signature, given its callees meet theirs |
| `Prog.check_sound`, `Prog.check_sound_closed` | Theorem D: an accepted program, callee-first, meets every signature (closed: without externals) |
| `check_soundP` | The partial meaning (`MeetsP` / `MeetsFP`) for `partial` functions |
| `Query.check_sound`, `decideQ_sound` | An entailment accepted by the certificate checker holds |
| `VerifiedImg.hw` | `Meets` carries to the hardware step when the image is loaded and writable memory avoids the code |
| `PointFacts.Sound` | The checker's point facts hold at every reached state (used by the relational checker) |

Each ISA has the same theorems over its own step relation.

- **Proved once:** the ISA-independent parts (type language, point types, transfer over micro-operations,
  call composition).
- **Still proved per ISA:** the checker's own soundness (per-instruction steps, memory, calls)
  ([soundness.md](soundness.md)).

## 3. Where it lives

| Lean module | What |
| --- | --- |
| `NoCompiler.Logic.Integer.{Expression,Constraint,Presburger}` | Index variables and valuations (`Var`, `Val`, `IExpr`), constraints (`Constr`), Presburger queries (`Lit`, `Query`, `Query.check_sound`). `Logic.Integer.Search` is the untrusted search |
| `NoCompiler.Logic.Certificate`, `NoCompiler.Logic.BitVec` | Cutting-plane certificates (`Lin`, `CStep`, `Cert`, `Cert.check_sound`); `HasIntW` |
| `NoCompiler.Machine.*` | Memory regions and permissions, access safety, micro-operations, `IsaLowering` |
| `NoCompiler.Typed.Language`, `NoCompiler.Typed.Semantics` | The type language (`Cap`, `Borrow`, `Sig`, …) and its meaning (`CapW`, `SigW`, ⟦σ⟧) |
| `NoCompiler.Typed.Interface` | The pre- and post-condition of a signature, once for all ISAs |
| `NoCompiler.Typed.Point.*`, `NoCompiler.Typed.Point.Facts` | Point types, the generic transfer and its soundness, point facts (`PointFacts.Sound`) for the relational checker |
| `NoCompiler.ISA.{RV64,AArch64,Armv7EM}.Typed` | Per ISA: the checker (`Fn`, `Prog`, `Fn.check`), its `Meets` and the soundness theorems |

- `Logic`, `Machine` and `Typed` import no ISA.
- An ISA's checker implements `Typed.Interface` and `PointFacts`.

The Rust side mirrors it ([architecture.md](../architecture.md)):

- `nocompiler-typed`: parser, inference, checker, export to Lean;
- `nocompiler-frontend`: C/C++/Rust to typed assembly.

## 4. What a check is

A function is checked in one pass over its instructions, in a loop-contiguous order.

The state type at each point records:

- an index expression for each register (a fresh variable for an unknown `int`);
- Presburger facts over the index variables;
- stack slots;
- held capabilities with their identities, guards and known fields;
- the frame depth.

Capability validity is assumed in every query: `0 ≤ base`, `0 ≤ len`, `base + len ≤ 2^w`, field positions.

### 4.1 Structure

- Only the supported instructions occur.
- The only indirect jump is the return, or a register call whose target is provably one of a listed set.
- Branches stay in the function.
- Calls go to functions with signatures.
- Back edges go to `inv` labels, and the control-flow graph is reducible.
- `sp` moves only by the declared frame.
- There is no call cycle among safe functions.

### 4.2 Joins and loops

- A point's type is the join of its forward in-edges.
- At an annotated `inv`/`join` label, the type is the annotation instead. Every in-edge must entail it
  (subtyping).
- A back edge is checked against the loop head under the edge's substitution.
- Its measure must decrease. `partial` functions skip the measure.

### 4.3 Side conditions

- Every obligation is an entailment `facts ⊢ goal` in Presburger arithmetic.
- The Rust checker decides it with the Omega test. The Lean checker checks it from a cutting-plane certificate.
- Running out of budget means "not proved", never "proved".

### 4.4 Memory

- A load or store must lie inside a held capability (writable for a store) or the current stack frame.
- It must have the required alignment.
- A store drops the fields it overlaps.
- Fields of other capabilities survive, because writable capabilities are separated.

### 4.5 Calls

- A callee's `borrow`/`take` clauses are lent from held capabilities. A `take` removes them. Fields must match.
- After the call the caller:
  - keeps what was not lent for writing;
  - restores borrowed capabilities with the callee's exit fields;
  - gains what the callee gives.
- `give` at return must be covered by distinct held exclusive capabilities.

### 4.6 System calls

- The number register must be a known constant: `write`, `read`, `exit`, `exit_group`.
- The buffer must be covered by a held capability (writable for `read`).
- The result is a fresh value, related as the environment model says.

### 4.7 Static data

- In a linked image, each data symbol becomes a read-only borrow, with its linked address as an entry fact.
- So `auipc`/`adrp`-formed addresses meet the data capability.
- Writable symbols must be lent explicitly.

### 4.8 Tokens and heap

- Opaque tokens are borrowed unguarded and returned at depth 0.
- A `heap` capability is a live unit of the heap token. It is lent only whole.
- Other heap blocks survive a call.

### 4.9 Untyped points

Edges to untyped points are accepted only when the source facts are contradictory.

## 5. The Lean checker and its soundness

`Fn.check` runs on the decoded code image (the `.text` words), not on the assembly.

- Each instruction except calls, returns, tail calls and system calls is lowered to the shared
  micro-operations.
- The micro-operations are interpreted with the generic transfer ([soundness.md](soundness.md)).
- The instruction's execution, its accesses and its successor come from the lowering's correspondence theorem.

The soundness theorem:

```lean
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, Meets c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.size, ¬ Dg.mem (f.pcOf j)) :
    Meets c D f.entry T f.sig
```

- `D` holds the function's code and its callees' domains.
- Each callee is assumed to meet its own signature.

### 5.1 Theorem D

Theorem D composes a program.

- `Prog.check c E fs` checks the functions callee-first, with external functions `E`.
- `Prog.check_sound`: if every external meets its signature, every checked function meets its own.
- `Prog.check_sound_closed` is the case without externals.
- `partial` functions get the partial meaning (`MeetsP` / `MeetsFP`) from `check_soundP`. Theorem D composes
  total functions only.

### 5.2 Hardware and other ISAs

- `VerifiedImg.hw` carries `Meets` to the hardware step when the image is loaded and writable memory does not
  overlap the code ([memory-safety.md](../specification/memory-safety.md)).
- AArch64 and ARMv7E-M have the same theorems over their own machines ([isa.md](isa.md)).

### 5.3 What is trusted

**Trusted:**

- the machine model and its step relation;
- `Spec`/`VerifiedImg`;
- the type language and its meaning ⟦σ⟧;
- the Lean kernel (plus the Lean compiler in the default native mode).

**Not trusted:** everything given besides the image.

- The `Fn` record carries the signature (the claim), loops with measures and the state type of every point.
- A wrong record makes the check fail. It never yields a false theorem.
- Entailments come from an untrusted search whose certificates are checked (`Query.check_sound`).
- Every shortcut the checker takes (normal-form matching, folding, case splits) has its own soundness lemma.

## 6. From Rust to Lean

The Rust checker exports what it inferred as Lean definitions:

- one `Sig` per signature;
- one state type per reached instruction;
- one `Fn` per accepted safe function;
- the substitution for every edge into an annotated point.

Variables are numbered canonically: a signature's parameters, then its `out` variables, then the function's
other variables. So the same signature text gives the same `Sig` in every file, and declarations in one file
match definitions in another by equality.

Everything except the code image is a hint.

### 6.1 Linking

| Input | What the Lean checker gets |
| --- | --- |
| No linked image | Only same-section calls can be resolved. The Lean checker rejects any other call |
| The linked ELF | Entries and callees use linked addresses across files. Each data symbol's address becomes an entry fact. Each `auipc`/`%pcrel_lo` pair gets the linker's value. The program is listed callee-first |

The generated module then proves one of two theorems:

| Program | Theorem |
| --- | --- |
| Closed | `prog_meets`, from `Prog.check_sound_closed` |
| Calls declared-only functions | `prog_meets_rel`, which assumes the externals meet their signatures (`proved_assuming`) |

Several files linked into one image are proved as one program.

### 6.2 Certificates

Running the Presburger search inside the proof would be slow. So the record can instead carry its results:

- per point, a table of entailments, with the hypotheses to keep and a cutting-plane certificate;
- the case-split paths that were taken.

The Lean checker then searches nothing:

- An entailment holds iff its table entry passes the certificate checker on the selected hypotheses.
- Everything else is false.
- Soundness (`decideQ_sound`) covers every mode, so `Fn.check_sound` is unchanged.

With certificates, the proof is split into one theorem per point (or chunks of points), joined by
`Fn.check_of_parts`.

- `safe prove --image LINKED.elf --export-lean OUT.lean --certs` writes the module (`OUT.lean.certs.lean`),
  before its own kernel check.
- Large files can be replayed chunk by chunk in separate Lean processes:

```sh
nocompiler proof replay Record.lean.certs.lean replay
```

## 7. How the checkers are tested

- The Rust Presburger procedure is tested against brute force.
- Every typed corpus program must get its expected verdict and rule from both checkers.
- The assembled object must contain exactly the checked instructions and data.
- Every accepted function is run many times from random valid states on an interpreter that enforces the
  signature's permissions. It must never fault.
- Benchmarks check annotated C library code (musl, Redox relibc) against compiled objects, under QEMU and with
  closed Lean proofs.
