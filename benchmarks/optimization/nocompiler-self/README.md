# NoCompiler's own compiled Lean code (AArch64)

The checker's decision procedures run as compiled Lean (`precompileModules`, `native_decide`).
This benchmark looks at that compiled code: where the time of a real proof goes, what the C that Lean
emits becomes on AArch64, and which functions can be replaced by faster code with a proof bound to
the library's bytes.

## Build

[build.sh](build.sh) compiles the C that Lean emitted for the checker modules
(`lean/.lake/build/ir/NoCompiler/**.c`) for AArch64 with the toolchain's own clang and lake's flags
(`-O3 -DNDEBUG -fPIC -fvisibility=hidden -ffunction-sections ...`, `--target=aarch64-unknown-linux-gnu`)
and links them (zig cc, glibc 2.36) against `libleanshared.so` of the aarch64 Lean 4.35.0 release
(`AARCH64_LEAN`, the release archive streamed through `tar` for `lib/lean/libleanshared.so` and
`include/` only). The modules: `Machine/Memory/Basic`, `Machine/Word64`, `Machine/Bytes`,
`Rel/Symbolic/Term`, `Rel/Symbolic/Arithmetic/Norm`. Each function's code is the same as in lake's
per-module library; they are linked into one `libncself.so`. Drivers run under `qemu-aarch64-static`.

## Survey

**`BitVec 64` is a `Nat` object.** `evalR`, `evalBr`, `evalI` ... call `l_BitVec_add`,
`l_BitVec_slt`, ... in `libleanshared` (nothing inlined). `BitVec.ofNat` computes `2 ^ 64` with
`lean_nat_pow` on every operation, and `2 ^ 64` is a big number (scalars are below `2 ^ 63`), so every
operation allocates; a word `≥ 2 ^ 63` (every negative one) is itself a big number. On the x86 host:

| operation | small operand | operand `≥ 2^63` |
|---|---|---|
| `BitVec.add 64` | 89 ns | 245 ns |
| `BitVec.mul 64` | 91 ns | 241 ns |
| `BitVec.slt 64` | 162 ns | 289 ns |
| `uint64` add | 0.4 ns | 0.4 ns |

**Leaves.** Only enum helpers are leaves: `ROp.ctorIdx` (`min tag 29`), `instDecidableEqROp`, the
other operation enums' `ctorIdx` / `DecidableEq`, `Option` equalities. Every other function calls the
runtime (`lean_nat_big_*`, `l_BitVec_*`, `lean_dec_ref_cold`, allocation).

**Jump tables.** `evalR`, `evalBr`, `Tm` equality, `ctorIdx`, `nfRop` compile their `switch` to a
table (`adr`, `ldrb`, `add`, `br`). `equiv prove` rejects them (`unsupported_cfg`): an indirect
branch other than the return.

**Where a proof's time goes** (no `perf` on the box: `gdb -batch` stack samples of the `lean`
process while `lake lean` checks a generated module, about one sample per 0.7 s; the innermost
NoCompiler frame of each busy thread counted):

| module | wall | busy samples | innermost NoCompiler frame |
|---|---|---|---|
| liboctomap binding (`Deployed.lean`, 8 MB `.so`) | 49.5 s | 857 | `ELF.Image.le` 249, `Image.byte` 83, `ofLE`/`leOf` 69, checker (`eqUnder`, `norm`, `decTabSub`, `evalR`) about 0 |
| OctoMap colour v5, level 1 (`Stage2.lean`) | 30 s | 52 | checker 2; imports and `bv_decide` the rest |

`Image.le` and `Image.byte` read `bytes.data[i]?`; `ByteArray.data` builds an `Array UInt8` of the
whole file in compiled code (`lean_byte_array_data`): 8.0 ms per read of an 8 MiB file.

## Source changes

1. **Fixed** (on main, PR #264): ELF byte reads in place (`ELF.byteAt`,
   `ByteArray.get!`), theorem statements unchanged. liboctomap binding proof 49.5 s → 13.0 s, a small
   `.so` binding 2.90 s → 2.52 s.
2. **Recommended, not done:** `UInt64` (a machine word in compiled code) instead of `BitVec 64` in the
   evaluator and the normalizer, with a lemma per operation back to `BitVec`: 89–289 ns → under 1 ns
   per operation, no allocation.

## Jump tables: `ROp.ctorIdx`

`ROp.ctorIdx` (the boxed constructor index, `2·min(tag, 29) + 1`) dispatches through a byte table
of branch offsets (`cmp; b.hi; adr; ldrb; add; br`, 29 entries at `0x1430b` in the read-only
segment). [candidates/ROp_ctorIdx_csel.s](candidates/ROp_ctorIdx_csel.s) computes it without the
table: `and; mov; cmp; csel; lsl; orr; ret`, 7 instructions instead of 13, no load and no indirect
branch. Written in place at the function's entry (`0x38284`, file offset `0x37284`) of the
`build.sh` library:

- original `libncself.so` `a3fe1cfcb92e5cb9f196e4ea07bb63095a52015183718936772c282e069de310`
- patched `27a59fe00591814be30cd4cf5a8eb569965daa322a2d7034993c52f9515838ce` (22 bytes differ)

```
nocompiler equiv prove ORIG/libncself.so PATCHED/libncself.so --function lp_nocompiler_NoCompiler_ROp_ctorIdx \
  --in-place --strategy path --infer rust
```

`proved`: `RelCheck.deployed_equiv` on the two files and `RelCheck.in_place` over
[0x38284, 0x38398). The checker reads the table out of the file (`nocompiler_analysis::jumptable`)
and takes its entries as the certificate's precondition (`pre lbu(M0, A) == V`, and `lb`, 58 facts):
the table's bytes are in memory at their link-time addresses, as `hL`/`hR` say of the code. The
jump splits into one case per entry; the case of none is refuted with the bound check.
Axioms: `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` auxiliaries (parse,
binding, checker). Test: [harness/ctoridx.c](harness/ctoridx.c) under qemu, all 256 tags, the same
results on both libraries (hash `f9f845ec1dedd1ef`).

## One library with every `ctorIdx` replaced

The six constructor-index functions of `ROp`, `RWOp` and `UOp` (each unboxed and `___boxed`) replaced by their
[candidates](candidates/) in one copy of the `build.sh` library, with the in-place patcher of the GStreamer benchmark
(the rest of each original range filled with `udf #0`):

```
P=benchmarks/optimization/nocompiler-self/candidates
python3 benchmarks/optimization/gstreamer/scripts/patch.py ORIG/libncself.so PATCHED/libncself.so \
  0x38284 0x114 $P/ROp_ctorIdx_csel.s   0x38398 0x110 $P/ROp_ctorIdx_boxed_csel.s \
  0x3de2c 0xa4  $P/RWOp_ctorIdx_csel.s  0x3ded0 0xa0  $P/RWOp_ctorIdx_boxed_csel.s \
  0x412a4 0x7c  $P/UOp_ctorIdx_csel.s   0x41320 0x78  $P/UOp_ctorIdx_boxed_csel.s
nocompiler equiv prove ORIG/libncself.so PATCHED/libncself.so --in-place --strategy path --infer rust \
  --function lp_nocompiler_NoCompiler_ROp_ctorIdx,lp_nocompiler_NoCompiler_ROp_ctorIdx___boxed,lp_nocompiler_NoCompiler_RWOp_ctorIdx,lp_nocompiler_NoCompiler_RWOp_ctorIdx___boxed,lp_nocompiler_NoCompiler_UOp_ctorIdx,lp_nocompiler_NoCompiler_UOp_ctorIdx___boxed
```

- original `a3fe1cfcb92e5cb9f196e4ea07bb63095a52015183718936772c282e069de310`
- patched `979ea387628e719cf21b8fed700f835e35c0c5b60b095f948b9e931a78e00991`

`proved` (16 min under `nc-lean`): `RelCheck.deployed_equiv` for each of the six functions and one `RelCheck.in_place`
over the union of their ranges. Hypotheses `hL`/`hR`/`xL`/`xR` (each file's code and the jump tables' bytes in memory
at their link-time addresses). Axioms: `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` auxiliaries
(parse, binding, checker).

Test: [harness/ctoridx6.c](harness/ctoridx6.c) under `qemu-aarch64-static`, all 256 tags through all six functions,
the same hash on both libraries (`9df1de971029780`).

**Speed.** Not a speedup in instruction count: over the 256 tags qemu counts 5.3–5.9 executed instructions per call
for the originals (an out-of-range tag leaves after the bound check) and 7 for the candidates; on a valid tag (below
30) it is 8 against 7. What the candidates remove is the table load and the indirect branch. In a real NoCompiler
check these functions take no measurable time (the time is in `instDecidableEqTm.decEq`, allocation and GMP), so the
library shows the binding of several proved replacements in NoCompiler's own binary rather than a faster checker.

## `instDecidableEqTm.decEq`: the constructor test

`decEq` on `Tm` is the hottest function of a real Stage 1 run (104 of 198 samples). It is
recursive: it calls itself through its PLT entry `0x888b0` once per field. Every call starts with a
constructor test: each argument's tag goes through its own 16-entry byte table of branch offsets
(`0x1588e`, `0x1589e`) to a handler that sets `2·tag + 1`, or 33 for a tag above 15, and then the
two are compared. [candidates/decEq_tags.s](candidates/decEq_tags.s) compares the tags themselves,
each clamped to 16 above 15. The outcome is the same because the table map is injective and never
gives 33. It is written in place over `[0x4a7d8, 0x4a978)`: 16 instructions, the rest `udf`.

- original `libncself.so` `a3fe1cfcb92e5cb9f196e4ea07bb63095a52015183718936772c282e069de310`
- patched `f49cb19d210b26bbfb1c1ec4732883825def489e0e7cd29d153e040b9bf2b31d`

**Measured.** [harness/deceq.c](harness/deceq.c) compares every ordered pair of 39 terms of the
kinds the checker's atoms have: variables, literals, loads, sums, stores. That is 1521 calls, or
1716 entries counting the recursion. Under qemu (`-one-insn-per-tb -d exec`, executed instructions
counted), both libraries give the same results (45 equal, hash `29427c204b8defbc`):

| | original | candidate |
|---|---|---|
| `decEq` instructions | 95,788 | 77,381 (−19%) |
| constructor test | 43,523 | 25,116 (−42%) |
| llvm-mca `cortex-a78`, test path of two objects | 9.6 cyc | 5.4 cyc |

mca does not model the original's two indirect branches. An end-to-end check with the patched
library is not possible here: the library is AArch64, and the checker runs on the x86 host with
lake's per-module libraries. With `decEq` at about half of a Stage 1 run, 19% fewer instructions
in it is an *estimated* 10% of that run.

**Proved: the block.** [block/](block/) holds the original's bytes `[0x4a7d8, 0x4a978)` and the
candidate's `[0x4a7d8, 0x4a818)` as two functions at `0x4a7d8` (`build.sh`, `SHA256SUMS`).
[certs/decEq_block.rel](certs/decEq_block.rel) has the exits `0x4a978` (same constructor) and
`0x4b010` (different). At them every register but x8–x11 must be equal; x8–x11 and the flags are
written before they are read there. The entry facts are the table bases (`x24`, `x25`) and the two
tables' bytes.

```
REL_STAGE1_NOCHECK=1 nocompiler equiv prove block/blk_l.elf:f block/blk_r.elf:f \
  --cert certs/decEq_block.rel --strategy path
```

`proved` (Stage 2 `native_decide`, 1628 s). Axioms: `propext`, `Classical.choice`, `Quot.sound`
and the `native_decide` auxiliary.

**Proved: the whole function, in place.** [certs/decEq_tags.rel](certs/decEq_tags.rel) covers the
whole function. Its lines:

- the recursive calls as `self 0x888b0 reads x0 x1`: a self call's two entries need equal x0, x1
  (and x30, sp, the callee-saved registers), checked at each call;
- the runtime callees as `same ADDR reads … results …`: `lean_nat_big_eq` reads x0, x1 and sets
  x0, `lean_dec_ref_cold` reads x0 and sets nothing, the `ctorIdx` functions read and set x0;
- the call sites' 96-byte frames;
- the tables as read-only facts (`pre`);
- the private frame `frame 96`: a load or store through a base other than sp misses the function's
  own frame;
- 33 cuts: the loop head `0x4a7d8`, the dispatch ends `0x4a978` and `0x4b010`, and the 30 points
  after a call.

```
REL_STAGE1_NOCHECK=1 nocompiler equiv prove ORIG/libncself.so deceq_tags.so \
  --function lp_nocompiler_NoCompiler_Rel_instDecidableEqTm_decEq --in-place \
  --cert certs/decEq_tags.rel --strategy path
```

`proved`, partial equivalence. Stage 2 takes 887 s with one module per segment, six at a time
(`REL_SPLIT_JOBS=6`): 881 s for the segment from the loop head, 185 s for one other, at most 26 s
for each of the rest. Axioms: `propext`, `Classical.choice`, `Quot.sound` and the `native_decide`
auxiliaries. The theorem's hypotheses, from the report:

- `selfCall`: `0x888b0` enters the function itself; the theorem holds for nested self calls of any
  depth, by induction;
- `sameCallee` and `abi@ADDR`: each runtime callee is the same bytes in both files, and reads and
  determines only the registers listed;
- `frame@RET`: each call keeps the callee-saved registers, sp and the caller's frame;
- `readOnly`: the table bytes keep their values;
- `frame 96`, as above.
