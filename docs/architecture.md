# Architecture

NoCompiler has two halves. The Lean library states and proves the theorems; its checkers are proved sound, so their acceptance is a theorem. The Rust crates parse, infer and search fast and export what they found to Lean as untrusted hints ([trust.md](trust.md)). This page gives the layers of each half and the direction of their dependencies: a module may depend only on modules in its own layer or below.

## 1. Repository

| Directory | What |
| --- | --- |
| `lean/isa/` | the machine models (decoders, semantics, step relations): trusted |
| `lean/NoCompiler/` | the library: everything proved |
| `lean/Tests/` | Lean tests: `Tests.{Typed,Rel,Deployment,ISA}` and committed generated replacement instances (`Tests.Generated.<Name>`, regression tests of the generator) |
| `examples/lean/` | Lean examples built with the library |
| `crates/` | the Rust crates (below) and the `nocompiler` CLI |
| `examples/` | small user-facing examples: `typed/`, `equivalence/`, `deployment/`, `lean/` |
| `benchmarks/` | evaluations on real programs: `memory-safety/`, `equivalence/`, `optimization/`, `reverse-engineering/` |
| `tests/` | `corpus/` (expected verdicts), `fixtures/` (inputs of crate and Lean tests), `regression/` (checker corner cases and negatives) |
| `docs/`, `scripts/` | documentation; build, CI and benchmark scripts |

## 2. Lean layers

```mermaid
flowchart BT
  isa["lean/isa: ISA models (trusted)"]
  machine["Machine: Word64, memory, permissions, micro-operations, IsaLowering"]
  logic["Logic: integer expressions, Presburger, certificates, bit vectors"]
  core["Core: Reach, Refine, Equiv, composition (any state type)"]
  typed["Typed: Language, Semantics, Interface, Point, PointFacts"]
  rel["Rel: relational spec, symbolic execution, certificates, checker, summaries, reorder, replacement (abstract)"]
  isaAd["ISA/<ISA>/{Lowering, Typed, Rel}: per-ISA instances"]
  dep["Deployment: ELF, binding, patching, Linux, bare metal"]
  users["Tests, examples, benchmarks (Person, Unzip, musl)"]
  isa --> machine
  machine --> core
  logic --> typed
  core --> typed
  machine --> typed
  typed --> rel
  logic --> rel
  rel --> isaAd
  isa --> isaAd
  isaAd --> dep
  dep --> users
```

Rules the layout keeps:

- `Machine.Word64` and `Machine.Memory.{Basic,Access}` are trusted definitions in `lean/isa/shared/`; the rest of `Machine` is proved.
- Only `ISA/<ISA>/` and `Deployment/` import an ISA model. `Logic`, `Machine`, `Core`, `Typed` and `Rel` are ISA-independent: they reach an ISA only through `IsaLowering` ([soundness.md](implementation/soundness.md)).
- `Core` knows a state type and a transition relation, nothing about machines or checkers.
- Target: a checker's soundness is proved once in `Typed` or `Rel`; an ISA instance proves its lowering and instantiates the theorems ([isa.md](implementation/isa.md)). Where the code stands today: below.
- Concrete binaries (ELF parsing, binding, relocation, patching, process start-up) are `Deployment`; the abstract replacement theorem (function equivalence gives program equivalence) is `Rel`.
- Namespaces follow module paths: `NoCompiler.Rel.Symbolic.MicroOp` is in `NoCompiler/Rel/Symbolic/MicroOp/`.

`Deployment/` is organised by function first, then by ISA where the content depends on one:

| Directory | Contents |
| --- | --- |
| `ELF/` (`ELF/RV64/`) | ELF parsing, images and segments; file paths read at elaboration (`ELF/FilePath`) |
| `Binding/` | binding code images to a target (`Basic`, `Target`, `Check`; per ISA `RV64`, `RV64C`, `RV64Mixed`, `RV64Pages`, `AArch64`, `AArch64Ready`, `Armv7EM`) |
| `Link/` | linking: branches, data, regions and slices, RV64 objects |
| `Analysis/{Address,ControlFlow,Liveness}/RV64`, `Analysis/Scan/AArch64` | placement-independent scans of a binary and their soundness (dead registers and stack, control flow, addresses) |
| `Replacement/{InPlace,OutOfPlace,HotPatch}/` | replacing a function in a binary: in place, out of place (zones), hot patch with a dead region |
| `Linux/{Common,RV64,AArch64}/` | the Linux process model: start-up, system calls, coupled runs, process-level replacement |
| `BareMetal/Armv7EM/` | reset, boot prefix, flash and start-up of ARMv7E-M images |

### 2.1 Target design and current state

The target: each checker is defined and proved sound once, over the micro-operation lowering; an ISA
supplies its model, its lowering proof (`IsaLowering`), its ABI and decoding adequacy, and instantiates
the theorems. What holds today:

- **ISA independence: holds.** No module of `Logic`, `Machine`, `Core`, `Typed` or `Rel` imports an
  ISA.
- **Relational checker: holds.** The checker is `NoCompiler.Rel.Gen.checkWith` (RV64 with the zone
  checks, `Gen.checkWithZoneChecks`), proved once in `Rel/Checker/Gen/Sound`; the per-ISA
  `check_sound` in `ISA/{RV64/Rel/Checker/Soundness, AArch64/Rel/Main, Armv7EM/Rel/Main}` instantiate it
  with the lowered ISA. Per-ISA relational code beyond the instance: RV64's signature lift
  (`ISA/RV64/Rel/Checker/SigPre`) and composition (`ISA/RV64/Rel/Composition`: replay, segments, write
  footprints, region pairs); AArch64's shared-graph checker (`ISA/AArch64/Rel/Dag*`) and signature lift
  (`ISA/AArch64/Rel/SigPre`).
- **Typed checker: not yet.** Shared today: the type language and signature meaning
  (`Typed.Interface`), point types and the transfer over micro-operations (`Typed.Point`,
  `Machine.MOp.Transfer`), call composition (`Core.CallProof`) and the point driver (`Core.Reach`). Each
  ISA still proves its own checker sound (`Fn.check_sound`, `Prog.check_sound`) over its own step
  relation:
  - RV64: `ISA/RV64/Typed/Checker/Soundness/*` (39 modules: per-instruction steps, memory, calls,
    byte tracking, arithmetic, ranks);
  - AArch64: `ISA/AArch64/Typed/Checker/Soundness/*` (25 modules: steps, loads and stores, pairs, SIMD,
    calls);
  - ARMv7E-M: `ISA/Armv7EM/Typed/Checker/Soundness/*` (4 modules; its step proof goes through the shared
    transfer, `Soundness/Transfer`).

`lean/` holds only the library and its tests: `NoCompiler/`, `isa/`, `Tests/`, `lakefile.toml`, `lean-toolchain`.

Lake libraries: `NoCompiler` and the ISA model libraries; `Tests` and `LeanExamples` (`examples/lean`) are default targets too; `TestsGenerated` (`Tests.Generated.+`, built by the tests that import it) and the benchmark libraries (e.g. `Person`, built per target: `lake build Person.Targets.Function`) are not default targets. Person's whole-program conv theorems were removed: their per-pc dead stack window (`DeadStackJumpHyp`) is context-insensitive, so the hypothesis is false on the current scan data (benchmarks/optimization/person/README.md, "Building").

## 3. Rust crates

Each crate depends only on crates below it (`cargo metadata`, normal dependencies; 21 crates + the
benchmark tools). Two halves share the bottom layers: the analysis/decompiler side (left) and the
verification side (right).

```mermaid
flowchart BT
  core["nocompiler-core: addresses, memory map, byte reader, Arch"]
  types["nocompiler-types: C types, demangling"]
  sleigh["nocompiler-sleigh: SLEIGH specs, decoder"]
  rv["nocompiler-rv: RV64 profile (mirrors lean/isa/rv64)"]
  logic["nocompiler-logic: integer expressions, Presburger, cutting-plane certificates"]
  proof["nocompiler-proof: run Lean, axiom policy, artifact audit, proof report"]
  format["nocompiler-format: ELF, PE, Mach-O loader; elf64 reader"]
  arch["nocompiler-arch: x86, AArch64, A32/T32 decoders"]
  ir["nocompiler-ir: p-code IR, lifting"]
  asm["nocompiler-asm: assembler"]
  analysis["nocompiler-analysis: functions, CFG, xrefs, strings"]
  db["nocompiler-db: signatures"]
  decomp["nocompiler-decomp: decompiler"]
  diff["nocompiler-diff: binary diff"]
  api["nocompiler-api: analysis/decompiler library surface"]
  typed["nocompiler-typed: type language, checker, rv64/a64/thumb, export"]
  rel["nocompiler-rel: relational checkers, certificates, symbolic, reorder, equivalence, deployment"]
  frontend["nocompiler-frontend: C/C++/Rust to typed assembly"]
  cli["nocompiler-cli: the nocompiler command"]
  core --> format
  types --> format
  core --> arch
  sleigh --> arch
  arch --> ir
  sleigh --> ir
  types --> ir
  arch --> asm
  arch --> analysis
  format --> analysis
  arch --> db
  types --> db
  ir --> decomp
  analysis --> diff
  db --> diff
  analysis --> api
  decomp --> api
  db --> api
  ir --> api
  format --> api
  core --> typed
  format --> typed
  logic --> typed
  proof --> typed
  typed --> rel
  logic --> rel
  proof --> rel
  rv --> rel
  format --> rv
  arch --> rel
  ir --> rel
  typed --> frontend
  format --> frontend
  logic --> frontend
  proof --> frontend
  api --> cli
  rel --> cli
  frontend --> cli
  diff --> cli
  asm --> cli
```

(Edges to `nocompiler-core`/`-types` are drawn only where they are a crate's only link to them; `nocompiler-cli`
depends on most crates directly, only its main ones are drawn.) Not in the graph, no workspace dependencies: `nocompiler-audit` (CI lint of the public
theorems' hypotheses, docs/audit/statements.toml), `nocompiler-negatives` (negative-case runner),
`nocompiler-sla` (.sla codec; only its tests use nocompiler-sleigh), the benchmark tools.

Rules the crates keep:

- **Rel above Typed**, as in Lean (Rel/Checker/TypedPointView, Rel/Replacement import Typed): a
  relational proof uses typed regions and typed point facts; the typed checker never needs rel.
- Lean running and the axiom policy are `nocompiler-proof`; integer arithmetic is `nocompiler-logic`.
  Nothing reaches them through `nocompiler-typed` (no re-exports).
- `nocompiler-logic::integer` has two sides on purpose: the exact side (`expression`, `constraint`,
  `presburger`, `certificate`) mirrors Lean `NoCompiler.Logic` definition for definition (its output is
  compared with Lean's, byte for byte); `checked` is the typed checker's own `i128` decision procedure
  (Omega test with budgets; an overflow can only reject).
- One enum for the verified ISAs: `nocompiler_typed::target::Target` (rel's certificate parser uses it).
  `nocompiler_core::Arch` is the analysis side's (every decodable architecture, SLEIGH included).
- ELF: two readers in one crate, on purpose. `nocompiler_format::elf64` is the verification side's
  (rv, typed, rel, cli): sections, symbols and program headers of a little-endian ELF64, borrowed
  from the file, no dependencies, short enough to review against the gABI. `nocompiler_format::elf`
  is the analysis side's full loader (relocations, dynamic linking, DWARF, the `nocompiler-types`
  object model), which the verifier does not need. Still separate: ELF32 headers in
  `nocompiler_rel::deployment::image` and `nocompiler_typed::toolchain` (Thumb), the object reader
  `nocompiler_typed::rv64::object`, the CLI's `skeleton::elf`.
- Registers in `nocompiler-typed`: `language::Reg` is a register number as each Lean model numbers
  it (Lean's shared `Reg`), with no names. Names are per ISA (`target::Target::{parse_reg,
  reg_name}`; RISC-V ABI names and callee-saved sets through `rv64::isa::Rv64Reg`). `language` and
  `checker` name no RV64 item; `checker::cfg` works on instruction indices and successor lists, and
  each ISA builds those (`rv64::cfg` from an RV64 `asm::Func`, AArch64/Thumb as closures).
- `nocompiler-rel`'s public API is `api` (the `proof` commands' entries) and `cli` (the
  `nocompiler-rel` binary and `nocompiler equiv`); every other module is `pub(crate)`.
- Upward edges only as dev-dependencies (tests): `nocompiler-ir`, `-db`, `-decomp` tests load
  fixtures through `nocompiler-analysis` / `nocompiler-api`; `nocompiler-sla` tests compile specs with
  `nocompiler-sleigh`.

## 4. Rust and Lean

The Rust checkers produce what the Lean checkers re-check; neither trusts the other's search.

| Concept | Rust | Lean |
| --- | --- | --- |
| type language | `nocompiler_typed::language` (syntax, sig) | `NoCompiler.Typed` (Language) |
| typed checker (shared parts) | `nocompiler_typed::checker` (cfg, point, transfer, program, diagnostic) | `NoCompiler.Typed.Checker.State`, `NoCompiler.Typed.Checker.Call` (RV64: `NoCompiler.ISA.RV64.Typed.Checker`) |
| per-ISA typed checkers | `nocompiler_typed::{rv64, a64, thumb}` | `NoCompiler.ISA.<ISA>.Typed` |
| integer arithmetic, Presburger, certificates | `nocompiler_logic::integer::{expression, constraint, presburger, certificate}`; typed's solver `integer::checked` | `NoCompiler.Logic.Integer.*`, `NoCompiler.Logic.Certificate` |
| relational checkers (Rust, untrusted) | `nocompiler_rel::checker::{straight_line, dag, general, bv, sigpre}` | `NoCompiler.Rel.Checker`, `NoCompiler.ISA.RV64.Rel.{Dag, BvEquiv}` |
| relational certificates, inference from samples | `nocompiler_rel::certificate` (`inference`, `edit`) | `NoCompiler.Rel.Certificate` |
| symbolic terms, normaliser, table queries | `nocompiler_rel::symbolic::{term, arithmetic, decision}` | `NoCompiler.Rel.Symbolic.{Term, Arithmetic, Decision}` |
| reorder explorer, loop summaries | `nocompiler_rel::reorder`, `reorder::summary::{sum, map}` (inside `reorder`: it shares the explorer's state) | `NoCompiler.Rel.Reorder`, `NoCompiler.Rel.Summary` (namespace `Rel.Reorder`) |
| equivalence pipeline (Stage 1 / Stage 2, Lean export) | `nocompiler_rel::equivalence` | `NoCompiler.Rel.Spec`, `NoCompiler.ISA.<ISA>.Rel` |
| replay bundles, derivation segments | `nocompiler_rel::composition::{replay, segment}` | `NoCompiler.ISA.RV64.Rel.Composition` |
| per-ISA relational pipelines | `nocompiler_rel::isa::{aarch64, armv7em, rv64}` | `NoCompiler.ISA.<ISA>.Rel` |
| ELF, binding of code images, placement-independent scans | `nocompiler_rel::deployment::{elf, image, analysis}` | `NoCompiler.Deployment.{ELF, Binding, Link, Analysis}` |
| replacement theorem generators | `nocompiler_rel::deployment::replacement::{generate, multi, context}` | `NoCompiler.Rel.Replacement`, `NoCompiler.Deployment.Replacement.{InPlace, OutOfPlace, HotPatch}` |
| running Lean, axiom policy, artifact audit, chunked replay | `nocompiler-proof` (`replay`: `nocompiler proof replay`) | `#print axioms`, `NativeGuard` |
| statement audit (CI) | `nocompiler-audit` | docs/audit/statements.toml |

Generated Lean (records, certificates, replay data, l4 instances) is written by the Rust side and checked by the Lean side; regenerating it from the recorded commands must give the committed files (`scripts/ci/regen-check.sh`).
