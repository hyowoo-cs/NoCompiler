# Optimize a function in a real binary, with a proof

Read this to make a hot function or kernel of an existing binary faster and deliver the patched
binary with a theorem relating it to the original. Read [equiv.md](equiv.md) first for the
commands, and [lean.md](lean.md) for the hand-proof fallback. Worked examples:
`benchmarks/optimization/unzip/README.md` (AArch64, hand proof) and
`benchmarks/optimization/person/README.md` (RV64, whole program).

## 1. Pin the original

- Record the path, size and `sha256sum` of the binary you start from. Every claim refers to it.
- Find the function with `nocompiler analyze funcs FILE` and `nocompiler analyze disasm FILE SYMBOL`
  (or `llvm-objdump -d`). Record its start and end addresses.
- Profile before choosing. Confirm the function is hot on the workload you will report.

## 2. Extract the original so it re-assembles byte for byte

- With the object file, run `nocompiler typed skeleton OBJ.o --function F -o orig.s`. It
  re-assembles to the same bytes and relocations.
- Otherwise write the disassembly as `orig.s`, assemble and link it at the original address (a
  linker script such as `examples/deployment/layout.ld`), and compare the function's bytes with
  the original's (`cmp`). Fix the text until they are identical.
- Use `orig.s` (or the small ELF built from it) as ORIG while iterating. Do not pass a large
  shared library or executable as the input of every check: loading it can exhaust memory.
- Calls out of the compared code and system calls are rejected by the checkers. Choose a region
  without them, or plan a hand proof.

## 3. Write the candidate

- Keep the original's calling convention: the same result registers (`--outs`) and callee-saved
  registers, and no writes outside the original's memory.
- For in-place patching, keep the candidate no larger than the original's region. The replacement
  route otherwise places it in unused text or a new segment and reports `placement.kind`.
- Copy the original's `#:` signature onto the candidate when there is one: typed pairs give a
  `total` theorem.
- Avoid what the checkers reject on the target ISA, for example NEON accumulators across a loop on
  AArch64 ([equivalence.md](../../../docs/specification/equivalence.md#4-aarch64)).

## 4. Test differentially before proving

- Run the original and the candidate on random inputs and on edge inputs: zero and maximal
  lengths, unaligned pointers, sign boundaries, aliasing buffers where the API allows them.
- Make deliberately broken mutants of the candidate (off-by-one bound, dropped carry, wrong
  register) and confirm the harness catches each. A harness that misses mutants proves nothing.
- Model: `benchmarks/optimization/unzip/crc_test.sh` (lengths 0..4100, 16 offsets, NULL buffer).

## 5. Check, then prove

```sh
nocompiler equiv check orig.s:F cand.s:F --infer rust [--pre …]    # iterate here
nocompiler equiv prove orig.s:F cand.s:F [--pre …]                 # once it is accepted
```

- State only preconditions every caller guarantees. A narrower precondition is a narrower
  theorem: report it.
- If the checker rejects or cannot decide, read `why`, edit the certificate (`--cert`) or add goals
  (`--lemmas`). If the checkers cannot express the pair, write the region proof in Lean
  ([lean.md](lean.md)). A rejection is not a blocker and not a reason to give up the proof.

## 6. Bind to the binary

```sh
nocompiler equiv prove ORIG.elf cand.s --function F [--region-proof F=Module.theorem]
nocompiler equiv prove ORIG.elf PATCHED.elf --function F [--in-place]
```

- This lifts the function theorem to the program and reports `scope`, `placement` and
  `assumptions`. Whole-program theorems need a static RV64 `ET_EXEC`, an AArch64 or Thumb-2 pair
  with `--certificate MODULE`, or `--in-place` for two `ET_EXEC` files with the function at the
  same address; see
  [replacement.md](../../../docs/specification/replacement.md#8-supported-cases).
- If no route covers the binary, report the strongest scope actually proved (often `function`)
  and that the patched ELF differs from the original only in the region, checked by you.

## 7. Validate the patched binary

- Run the project's own test suite on the patched binary, not only your harness.
- Record the patched file's `sha256sum`. The deployed file must be the one proven.

## 8. Report honestly

- Speed: say whether a number is an estimate (instruction count, model) or measured (hardware,
  repetitions, variance). Separate the hot path from the whole function and the whole program.
  Name any input class that gets slower.
- Proof: give the scope, the property, the proof class, the precondition, the mode (native or
  kernel), and every remaining assumption. Say "checker-accepted" when only `check` passed.
- Never replace the original by a hand-written specification in the comparison. The theorem must
  relate the original's code and the candidate's code.
