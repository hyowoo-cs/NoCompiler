# Soundness across ISAs: shared layers and per-ISA proofs

This page describes the target design and marks where the code is today
([architecture.md](../architecture.md), "Target design and current state"):

- the **relational checker** is proved once and instantiated per ISA;
- the **typed checker's** soundness is still proved per ISA, on top of the shared layers below.

The checkers run on three instruction sets: RV64, AArch64 and ARMv7E-M / Thumb-2. In the target design:

- soundness is proved once, over a shared micro-operation language;
- each ISA proves only that its instructions *are* sequences of micro-operations.

The per-ISA obligation states what an instruction does (addresses, widths, alignment, register, flag and pc
updates, faults). It never states why a checker is right. The machine models themselves are in
[isa.md](isa.md).

```mermaid
flowchart TD
  subgraph L1["Layer 1: shared primitives (proved once)"]
    Mem["Region, Perm, Dom, readLE/writeLE"]
    Acc["access safety"]
    BV["HasIntW, AddWithCarry / NZCV(Q)"]
    Cap["capability meaning CapW / SigW"]
    MOp["micro-operations MOp, MState, MOp.run"]
  end
  subgraph L2["Layer 2: per ISA"]
    Low["IsaLowering: view, lower, lower_exact, lower_access, lower_sys"]
    Abi["Abi: sp, link register, callee-saved, alignment"]
    Adq["fetch / decode adequacy"]
  end
  subgraph L3["Layer 3: generic checkers (proved once)"]
    Tr["Machine.Transfer (typed)"]
    Sym["NoCompiler.Rel.Symbolic.MicroOp.sym_sound (relational)"]
    Drv["Core.Reach / Core.Rank point driver"]
    Call["Core.CallProof calls and returns"]
    Pt["Core.reach_inv / reach_frames point invariants"]
  end
  L1 --> L2
  L2 --> L3
  L3 --> Th["Fn.check_sound, Prog.check_sound, Rel check_sound per ISA"]
```

## 1. Layer 1: shared primitives

These are defined once, for address width `w`, and are part of the trusted base ([trust.md](../trust.md)).

- **Memory.** Little-endian bytes addressed modulo `2^w`: regions, byte-wise permissions, code domains, and
  `readLE` / `writeLE` with their frame lemmas.
- **Access safety.** One lemma: an access covered by a capability or the stack frame, with the required
  alignment, is allowed and does not fault.
- **Bit vectors.** `HasIntW` (a word represents an integer modulo `2^w`) and the Arm `AddWithCarry` flag facts.
- **Capabilities and signatures.** One definition of their meaning (validity, separation, pools, tokens),
  parameterized by address width and field word size:

  | ISA | `w` | `k` |
  | --- | --- | --- |
  | RV64, AArch64 | 64 | 8 |
  | ARMv7E-M | 32 | 4 |

  A valid capability's region does not wrap past `2^w` (`Region.NoWrap`). Region membership stays modular,
  as on the machine.

## 2. The micro-operation language

An instruction is lowered to a list of `MOp w R X`:

| Operation | Meaning |
| --- | --- |
| set register | to a pure bit-vector expression |
| `load`, `store` | memory access |
| set flags, set pc, conditional branch | control and flags |
| `guard` | the ISA faults unless a condition holds |
| `opaque` | an ISA-supplied exact operation (DSP, SIMD, floating point) |
| `sys` | hand the state to the environment |
| `ite` | state-dependent execution, such as an IT block |

`MOp.run` is deterministic and exact:

- it ends `ok`, `fault`, or `trap` (at `sys`);
- it returns the access trace, one read or write event per `load` / `store`.

The concrete semantics has no "unknown value". Unknowns exist only in the abstract and symbolic transfers,
where they over-approximate `opaque`.

## 3. Layer 2: the per-ISA obligation

`IsaLowering w` packages an injective view of the ISA state as a shared `MState`, and three theorems for every
lowered instruction:

1. **`lower_exact`**: the ISA step is the lowered run, in both directions, for success and failure.
2. **`lower_access`**: when the run does not fault, the ISA's permission judgement for the instruction holds
   exactly when every event of the trace is allowed (plus what the environment needs at a handoff).
3. **`lower_sys`**: a trap reached by the run hands exactly the ISA's state to the environment.

These give, once for all ISAs:

- a successful lowered run means the ISA step exists, so "the lowered run does not fault" proves the machine is
  not stuck;
- a fault means the ISA has no step;
- a trap is the ISA's environment handoff.

**Multi-access instructions** (`ldm`/`stm`, `push`/`pop`, `ldp`/`stp`, `ldrd`/`strd`):

- lower to one access per transfer, from the initial base;
- do the writeback last, with guards for the ISA's own fault conditions;
- a partially executed one is not a state of the model.

The states between micro-operations are proof artefacts. An instruction is atomic: one thread, no interrupts,
no other writer of memory. The obligations are proved per opcode class by unfolding both sides.

Each ISA also supplies:

- its **ABI**: stack pointer and its alignment, link register and how a return address is formed,
  callee-saved registers;
- its **fetch/decode adequacy**, which is ISA-specific.

## 4. Layer 3: generic checkers

- **Typed transfer.** `Machine.Transfer` (`Machine.MOp.Transfer`) interprets micro-operations over the abstract
  state and is proved sound once against `MOp.run`.
  - An ISA may add value facts about its opaque operations.
  - ISA-local abstract extensions plug in as extra components with their own lemmas, so they do not
    reintroduce a whole-checker proof per ISA. Examples: RV64 byte tracking, AArch64 SIMD and owned
    capabilities, ARMv7E-M IT state and flags.
- **Points and termination.**
  - The program-point driver turns "from every point, the run reaches the goal or a point of smaller rank"
    into "every point reaches the goal" (`Core.Reach.points`). Loops are ranked by their measures.
  - Without termination (`partial`), every finite prefix is safe (`Core.ReachP.points`).
- **Calls.** `Core.CallProof` proves once: the checked call entry, the ABI and loan contract, composition with
  the callee's guarantee, and return and resumption. Each ISA gives a thin `CallTarget` adapter.
- **Relational step.** The symbolic step is obtained from the lowering. Its soundness is
  `NoCompiler.Rel.Symbolic.MicroOp.sym_sound`, for any `IsaLowering`. An `opaque` operation becomes an
  uninterpreted function, equal on both sides for equal arguments
  ([relational-checker.md](relational-checker.md)).

The public theorems are stated over each ISA's own step relation:

- the relational `check_sound` is an instance of the generic proof;
- `Fn.check_sound` and `Prog.check_sound` are today proved per ISA (`ISA/<ISA>/Typed/Checker/Soundness/`),
  using the shared transfer, call composition and point driver where the ISA has moved to them.

## 5. Point invariants on every prefix

The ranked theorem says a whole function run is safe. The type-guided relational checker needs more: a typed
fact at every machine state reached by any finite prefix, including states inside a callee.

- **`Core.reach_inv`** lifts an entry fact and one-step preservation to every prefix.
- **`Core.reach_frames`** does the same across calls, with a proof-only stack of activations:

  | Frame | Carries |
  | --- | --- |
  | Active | its function, current point, entry valuation and delegated permission |
  | Suspended | its return site and the continuation evidence of the checked call |

  - A **call** pushes a frame at the checked callee entry.
  - A **return** pops exactly the top frame and rebuilds the caller's type from loan containment and the
    callee's frame condition.
  - A **tail call** replaces the active frame.

For a closed linked program, this gives the checker's point facts on concrete prefixes. The linked view drops
entry-register bindings and keeps the facts witnessed by the active frame's valuation. A callee known only by
its signature has no points inside it.

## 6. The relational API

`PartialEquiv` relates only runs that finish on both sides. The model also has no step where the hardware may
still do something (an undefined encoding, a fault). So the public result of an optimisation check is a
conjunction under one precondition:

- **both sides are safe**: `Core.Exec` of the permission-restricted step (terminate, never stuck, accesses
  within the contract);
- **they are partially equivalent** (`Core.equiv_of_exec`).

See [equivalence.md](../specification/equivalence.md).

## 7. The Rust checker mirrors the layers

The Rust typed checker has the same split.

- **Shared:** a point record (register bindings, ordered facts, typed slots, held capabilities); a transfer over
  lowered operations; a point scheduler with edge, loop and call-boundary checks; entailment and certificate
  code.
- **Per ISA:** its parser, lowering, ABI and architectural extensions.

Its verdict is only ever `checked`. It becomes a theorem through the Lean checker ([typed.md](typed.md)).
