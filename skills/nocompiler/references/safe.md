# Memory safety: `safe check`, `safe prove`, `compile`

Read this to check or prove that machine code stays inside the memory its contract grants. The
annotation language is [docs/reference/syntax.md](../../../docs/reference/syntax.md); read it before
writing a contract. The statement is in
[docs/specification/memory-safety.md](../../../docs/specification/memory-safety.md). The workflow
guide is [docs/guides/typed-assembly.md](../../../docs/guides/typed-assembly.md).

## Write typed assembly

Typed assembly is ordinary assembly with `#:` comment annotations; it still assembles with clang.

```
#: fn sum [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
```

- Give each function a signature: entry registers (`in`), memory lent (`borrow`) or consumed
  (`take`), constraints (`where`), results (`out`), stack bytes below the entry `sp` (`stack`).
- Put an `inv [m] regs where φ decreases e` at every loop head. Mark the function `partial` to
  prove safety without termination. Use `join` at forward join points that lose facts.
- Give each callee a signature in the same file or in a file checked with it. `unsafe` and
  `extern` signatures are assumed contracts, not checked.
- Choose entry conditions that hold for every valid input of the API. A contract that excludes
  real callers proves nothing about them.
- Register names and supported instructions are ISA-specific
  ([Targets](../../../docs/reference/syntax.md#7-targets)). RV64: RV64IM + Zba + Zbb, assemble with
  `-mno-relax`. AArch64: `clang --target=aarch64-unknown-elf -c`, link with `ld.lld --no-relax`.
  Thumb-2 is experimental; some contracts pass `safe check` but not the Lean checker.

Start from compiled code so the text stays tied to the bytes:

```sh
nocompiler typed skeleton foo.o --function foo -o foo.s       # re-assembles to foo.o's bytes
nocompiler typed annotate foo.s foo.ann -o foo.typed.s        # insert the #: lines
nocompiler typed verify-text foo.typed.s foo.o --ann foo.ann  # still the compiled code?
```

`typed skeleton` reads the ISA from the object (`--target` overrides it).

## Check, then prove

```sh
nocompiler safe check examples/typed/sum.s                     # Rust checker, milliseconds
nocompiler safe check a.s b.s                                   # a group linked by direct calls
nocompiler safe prove foo.s:f,g                                 # RV64 only: each function alone
nocompiler safe prove --target aarch64 a.s b.s --image linked.elf --export-lean Out.lean --certs
```

- `safe check` exits 0 (checker-accepted), 1 (rejected) or 3 (invalid input). It is not a proof.
- `safe prove` exits 0 only when every requested theorem is established. Without `--image` it is
  RV64 only, one Lean job per function (`--mem`, default 4 GiB; `--timeout`).
- `--image LINKED.elf --export-lean OUT.lean` ties the proof to the linked executable, on all ISAs.
  `--certs` also checks the recorded per-point certificates (`OUT.lean.certs.lean`).
- `--object FILE.o` compares the checked instructions with an object file.
- `--ledger FILE` writes JSON: `status` (`checker-accepted`, `checker-rejected`, `proved`,
  `unknown`), the evidence per function (`total` or `partial`) and the assumed contracts.

## Read a rejection

A rejection prints `FILE:LINE: [rule] message`, then the abstract state at that instruction: the
registers, the facts, the capabilities and the failed goal. Fix the first one only, then check
again.

- `[loop-inv]` and failed `where` goals: usually a missing fact in the signature or an `inv` too
  weak to be re-established on the back edge.
- A memory access outside the capabilities: check the borrow's size and the pointer arithmetic in
  the `inv`.
- Add `--states` to print the abstract state at every instruction.

One rejected function makes the command exit 1, but others may still be accepted. Read each
function's line and evidence.

## Compile C, C++ or Rust

```sh
nocompiler compile foo.c --function foo -o out/ --prove
nocompiler compile --target aarch64 foo.c --function foo -o out/
nocompiler compile --bin my_app --function my_app::foo [--manifest-path Cargo.toml] -o out/
```

- `--target riscv64` (default), `aarch64` or `thumb`. RV64 accepts the most functions.
- Outputs in `out/current/`: `linked.elf`, `annotated.s`, `report.json`, `entry-contracts.json`, and
  `Proof.lean` with `--prove`. Re-check with
  `nocompiler safe check out/current/annotated.s --image out/current/linked.elf`.
- Compiler facts (MIR, LLVM IR, DWARF) only propose annotations; the checker re-checks them.
- Review `entry-contracts.json`: it states what callers must guarantee. Pin it with
  `--entry-contracts FILE`. External callees need `--extern-contracts FILE`, and results that use
  them are `proved_assuming` (success only with `--allow-assumptions`).
- `--deployment-elf FILE` requires the deployed file to match `linked.elf` byte for byte.
- A failure has `failure.class` in `report.json`: `unsupported/<code>`, `rejected/<rule>` or
  `rejected/call-sig/<kind>`. Details: [docs/guides/compile.md](../../../docs/guides/compile.md).

## Report

State the evidence per function (`checker-accepted`, `proved`, `proved_assuming`), the class
(`total` gives termination; `partial` gives safety of every finite prefix), the entry contract,
and any assumed `unsafe`/`extern` contract. The proof is about the linked ELF it names. Source-level
Rust soundness (aliasing, provenance) is outside it.
