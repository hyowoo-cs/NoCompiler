# NoCompiler optimizing its own compiled code (AArch64)

NoCompiler's checker runs as compiled Lean. Here NoCompiler speeds up functions in its own compiled
library and proves each replacement equivalent in place, on the library's bytes.

## Results

| Function | Change | Effect (qemu, executed instructions) | Proof |
|---|---|---|---|
| `instDecidableEqTm.decEq` (the hottest function of a check) | constructor test without jump tables | **−19%** in `decEq` (−42% in the test) | whole function, in place (75 s) |
| six `ctorIdx` functions (`ROp`, `RWOp`, `UOp`, boxed and unboxed) | no jump table | none (7 vs 5.3–8 instructions); removes a load and an indirect branch | each whole function, in place, all six in one library (16 min) |

Each proof is `RelCheck.deployed_equiv` (the function in the two files) and `RelCheck.in_place`
(every other byte unchanged). Every theorem is partial equivalence (if both sides finish, they agree), stated on the two files'
bytes. Axioms: `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` auxiliaries.

## `decEq`: −19%, proved for the whole function

![decEq's constructor test: original vs candidate](deceq.gif)

`decEq` on `Tm` takes about half of a real Stage 1 run (104 of 198 stack samples). Each call first
compares the two arguments' constructors. The original sends each tag through its own 16-entry jump
table. The [candidate](candidates/decEq_tags.s) compares the tags directly (each clamped to 16 above
15), in 16 instructions written over `[0x4a7d8, 0x4a978)`.

**Speed.** [harness/deceq.c](harness/deceq.c) compares every ordered pair of 39 typical terms
(1521 calls) under qemu. Both libraries give the same results.

| | original | candidate |
|---|---|---|
| `decEq` instructions | 95,788 | 77,381 (**−19%**) |
| constructor test | 43,523 | 25,116 (−42%) |
| llvm-mca `cortex-a78`, test path | 9.6 cycles | 5.4 cycles |

The effect on a whole check is an estimate: about 10%, since `decEq` is about half of the run. It
can't be measured here, because the library is AArch64 and the checker runs on the x86 host.

**Proof.**

```
nocompiler equiv prove ORIG/libncself.so deceq_tags.so \
  --function lp_nocompiler_NoCompiler_Rel_instDecidableEqTm_decEq --in-place \
  --cert certs/decEq_tags.rel --strategy path
```

- original `libncself.so` `a3fe1cfcb92e5cb9f196e4ea07bb63095a52015183718936772c282e069de310`
- patched `f49cb19d210b26bbfb1c1ec4732883825def489e0e7cd29d153e040b9bf2b31d`
- time: 75 s in all (Stage 1 search 42 s, its check 35 s, Stage 2 28 s with one module per segment,
  four at a time). The loop-head segment takes 21 s, each of the rest at most 7 s. It was 887 s for
  Stage 2 alone: the checker's own observability showed the decider taking 883 of the loop-head
  segment's 886 s, now cut by reading tables and splitting jumps with range checks and by
  leaving the tables' bytes out of every cut's facts.

The theorem's hypotheses (listed in the report):

| Hypothesis | Meaning |
|---|---|
| `selfCall` | `0x888b0` calls the function itself; the theorem covers nested calls of any depth (induction) |
| `sameCallee`, `abi@ADDR` | each runtime callee has the same bytes in both files, and reads and sets only the registers listed |
| `frame@RET` | each call keeps the callee-saved registers, `sp` and the caller's frame |
| `readOnly` | the jump tables' bytes don't change |
| `frame 96` | a load or store through a base other than `sp` misses the function's own 96-byte frame |

The certificate [certs/decEq_tags.rel](certs/decEq_tags.rel) has 33 cuts: the loop head, the two
ends of the constructor test, and the 30 points after a call. Its call lines:

- `self 0x888b0 reads x0 x1` for the recursive calls;
- `same ADDR reads … results …` for the runtime callees: `lean_nat_big_eq` (reads x0, x1, sets x0),
  `lean_dec_ref_cold` (reads x0), the `ctorIdx` functions (read and set x0).

**The block alone.** Proved earlier, before the whole-function proof: [block/](block/) holds the
original and candidate blocks as two small functions, with [certs/decEq_block.rel](certs/decEq_block.rel).
Stage 2 took 1628 s.

```
REL_STAGE1_NOCHECK=1 nocompiler equiv prove block/blk_l.elf:f block/blk_r.elf:f \
  --cert certs/decEq_block.rel --strategy path
```

## Six `ctorIdx` functions in one library

Each computes a constructor index (`2·min(tag, N) + 1`) through a jump table. The
[candidates](candidates/) compute it with `csel`. For `ROp.ctorIdx` that's 7 instructions instead
of 13, with no load and no indirect branch.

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
- proved in 16 min: `RelCheck.deployed_equiv` for each function, and one `RelCheck.in_place` over
  the union of their ranges. Hypotheses: each file's code and jump tables are in memory at their
  link-time addresses.
- test: [harness/ctoridx6.c](harness/ctoridx6.c), all 256 tags through all six functions under qemu,
  the same hash on both libraries.

**Not a speedup.** The originals execute 5.3–5.9 instructions per call over all tags (8 on a valid
tag), the candidates 7. These functions also take no measurable time in a check. This result shows
several proved replacements bound into one library.

`ROp.ctorIdx` alone was proved first (patched
`27a59fe00591814be30cd4cf5a8eb569965daa322a2d7034993c52f9515838ce`, test
[harness/ctoridx.c](harness/ctoridx.c)). There the checker reads the jump table from the file and
takes its 58 bytes as the precondition.

## Background

**Build.** [build.sh](build.sh) compiles the C that Lean emits for five checker modules
(`Machine/Memory/Basic`, `Machine/Word64`, `Machine/Bytes`, `Rel/Symbolic/Term`,
`Rel/Symbolic/Arithmetic/Norm`) for AArch64, with lake's flags, and links them into one
`libncself.so` against `libleanshared.so` of the aarch64 Lean 4.35.0 release. Drivers run under
`qemu-aarch64-static`.

**Where a check's time goes.** From `gdb` stack samples of a real Stage 1 run: `decEq` about 50%,
allocation about 15%, GMP arithmetic (through `BitVec`) about 10%.

**Why `BitVec 64` is slow.** In compiled code it's an arbitrary-precision number, and every
operation allocates:

| operation (x86 host) | small operand | operand `≥ 2^63` |
|---|---|---|
| `BitVec.add 64` | 89 ns | 245 ns |
| `BitVec.mul 64` | 91 ns | 241 ns |
| `BitVec.slt 64` | 162 ns | 289 ns |
| `uint64` add | 0.4 ns | 0.4 ns |

**Source changes.**

- Done (PR #264): ELF byte reads in place. The OctoMap binding proof went from 49.5 s to 13.0 s.
- Recommended, not done: `UInt64` instead of `BitVec 64` in the evaluator and the normalizer, with a
  lemma per operation back to `BitVec`.
