# OctoMap 2.0.1 (AArch64): hot kernels, rewrites, proofs

See the [native measurements and assembly proof](../native/README.md#replacements-selected-after-timing)
for the v6 child color average. The library hashes below refer to the earlier candidates.

The method is the OpenCV benchmark's. The steps:

- find the hot machine-code functions of liboctomap (AArch64, -O3);
- write faster AArch64 for them by hand;
- prove each rewrite equivalent to the compiler's code with NoCompiler (original vs candidate, never a
  specification);
- estimate the speed with llvm-mca;
- run OctoMap's own unit tests on a library and test programs that use the rewrites.

Cycle numbers below are llvm-mca **estimates**, not measurements.

## Pinned versions

| what | version |
| --- | --- |
| OctoMap | v2.0.1, commit `f1370e911f981bdb06934056a4e35ea8d4e926d5` (only `octomap/`: liboctomap, liboctomath, unit tests) |
| compiler | zig 0.16.0 (clang) `-target aarch64-linux-gnu.2.28 -O3 -DNDEBUG`, armv8-a baseline, shared libraries, no OpenMP |
| liboctomap.so.2.0.1 | sha256 `4ef6003de1e829abe54dbd98648779be4159d15582a804d917d708c6e69f6ae9` |
| emulator | qemu-aarch64-static, glibc 2.36 loader (`QEMU_LD_PREFIX`) |
| llvm-mca | LLVM 23 (`~/.local/opt/llvm23`), `-mcpu=cortex-a78ae` (also cortex-a76, neoverse-n1) |

## Recipe

1. **Build.** [scripts/build.sh](scripts/build.sh) clones and builds into `~/work/octomap`; its
   toolchain wrappers are in [scripts/tools](scripts/tools). [scripts/run_tests.sh](scripts/run_tests.sh)
   runs the CTest suite under qemu.
2. **Profile.** I used a host gprof build of [harness/bench_lidar.cpp](harness/bench_lidar.cpp): a
   synthetic 32 × 1024-beam LiDAR room scan, 8 poses at 5 cm, then `search` queries and `castRay`.
3. **Extract.** [scripts/extract.py](scripts/extract.py) writes `orig/FUNC.s` from the built library;
   [scripts/check_extract.sh](scripts/check_extract.sh) checks that it re-assembles byte-identical.
   [scripts/extract_cut.py](scripts/extract_cut.py) replaces a cold range with a marker return; it is
   used only for computeRayKeys' error path.
4. **Test the candidate.** `scripts/diff.sh FUNC CAND.s N` runs `harness/diff_FUNC.c`: the original
   and the candidate on N random inputs (static, under qemu). Each harness also caught a mutant.
5. **Estimate.** `scripts/path_mca.py FUNC CAND.s harness/scen_*.c ARG` traces one call of each with
   `qemu -d exec` and runs llvm-mca on the executed instructions. [scripts/mca.py](scripts/mca.py) does
   the same on a whole loop body. Set `MCA_NOALIAS=false` to model store→load dependencies.
6. **Prove.** `nocompiler equiv prove orig/FUNC.s CAND.s --target aarch64 --infer rust [--cert
   certs/…]`; residual goals are closed in Lean ([lean/](lean/)).
7. **Run OctoMap's tests on the rewrites.** `scripts/patch_link.py OUT MANGLED=CAND.s …` relinks
   liboctomap **and every test program** with the candidates and overwrites each original entry with
   a branch to its candidate. Template instantiations (`OcTreeBaseImpl<OcTreeNode,…>::isNodeCollapsible`,
   `computeRayKeys`) have a copy in each executable that wins over the library's, so every copy is
   patched. `scripts/run_patched.sh OUT` runs the suite.

## Profile (host gprof, bench_lidar 8 scans)

| function | self time |
| --- | --- |
| `OcTreeNode::getMaxChildLogOdds` | 17% |
| `OcTreeBaseImpl::updateNodeRecurs` | 9% |
| `OcTreeBaseImpl::isNodeCollapsible` | 9% |
| `pruneNode` | 4% |
| `computeUpdate` | 4% |
| `computeRayKeys` | 2% |
| (unattributed: inlined hash set / std) | ~40% |

## Kernels

| kernel (symbol) | original (symbol size) | candidate (instructions) | llvm-mca a78ae (estimate) | proof | OctoMap tests |
| --- | --- | --- | --- | --- | --- |
| `ColorOcTreeNode::getAverageChildColor` | 152 insns (608 B) | [v5](candidates/getAverageChildColor_v5.s), 152, in place: one `udiv` + three `mul` instead of three `udiv`, compacter child tests | 8 children: 61 → 29 cyc/call; 4 children: 57 → 25 | **proved**, bound to the in-place patched `.so` (below) | 16/17 (= baseline) |
| `isNodeCollapsible` | 54 insns | [v5](candidates/isNodeCollapsible_v5.s), 98 (unrolled): same early exits, then `ldp`/`orr`/`ccmp` checks and seven `fcmp` | collapsible path: 87 insns / 19.5 cyc → 56 / 13.0; child 3 differs: 40 / 9.0 → 48 / 12.0 (**slower**); child 0 null or has children (96% of calls): unchanged | not proved (below) | 16/17 |
| `OcTreeNode::getMaxChildLogOdds` | 52 insns | [v3](candidates/getMaxChildLogOdds_v3_twochain_ldr.s), 50: two `fcmp`/`fcsel` chains merged | 8 children: latency 47 → 38 cyc, throughput 10.3 → 10.0; 4 children: 31 → 35 (**slower**) | not provable as stated (below) | 16/17 |
| `computeRayKeys` | 288 insns | [v1](candidates/computeRayKeys_v1.s), 250 (cold path cut as in `orig/`): DDA loop state in registers | loop step 28 → 13 cyc (a76/n1 27 → 15) with `MCA_NOALIAS=false` | not proved (below) | 16/17 |

The suite was run in two configurations:

- the patched library and test programs ([scripts/patch_link.py](scripts/patch_link.py)) with all four
  candidates: 16 of 17 tests pass;
- the unpatched build: also 16 of 17. `test_mapcollection` aborts in both (`free(): invalid pointer`).

Each candidate was also replaced by a `brk` trap, one at a time: 7 to 13 tests fail, so the tests do
run the rewrites.

Differential runs (`scripts/diff.sh`) found 0 mismatches:

- getAverageChildColor: 300k;
- isNodeCollapsible: 200–300k per version;
- getMaxChildLogOdds v3: 300k, and 1M for v2 (NaN included);
- computeRayKeys: 20k rays, 37.5M keys.

### getAverageChildColor

The compiler sums r, g, b over the children whose colour is set, then divides each sum by the count
c with `udiv`. The three divisions are serial on the divider, about half the function's cycles.

v3 keeps the compiler's code for the eight children. At the tail it computes one
`m = (65535 + c) / c = ceil(65536 / c)` and then `x / c = (x * m) >> 16` for each sum. This is exact
when `x < 8192` and `c ≤ 8`. The candidate tests that bound at run time and falls back to the three
`udiv` when it fails. The bound always holds in practice (c ≤ 8, x ≤ 2040), and the test makes the
equivalence unconditional. The quotients are packed with the compiler's own instructions.

v5 is v3 made to fit in the original's 608 bytes, so it replaces the function in place. Each child loads its
three bytes before the compiler's three compare-branches, which drops one load and one unconditional branch
per child. With no coloured child it returns `0xffffff` directly.

**Deliverable** (`results/getAverageChildColor_v5.inplace.json`, module `results/getAverageChildColor_v5.Deployed.lean`):

- patched library: `liboctomap.so.2.0.1`, sha256 `0580e46cefa90db5c66b7ff48997c943244949afa391a28d228ba4bea18c47c6`
  (`scripts/patch_inplace.py`, 479 bytes changed, all inside `[0x6b310, 0x6b570)`); the original is
  sha256 `4ef6003de1e829abe54dbd98648779be4159d15582a804d917d708c6e69f6ae9`;
- `RelCheck.deployed_equiv`: both files parse, the function's bytes in each file are the code images, and
  the patched function is equivalent to the original;
- `RelCheck.in_place`: outside `[0x6b310, 0x6b570)` the two files have the same ELF header, program
  headers, and bytes and permissions at every address of every `PT_LOAD`;
- hypotheses: only the loader's (`l2-relocation`: each file's executable bytes are in memory, executable,
  at their link-time addresses);
- the checker decides every condition but one, the division identity on the fast path. That goal is
  proved by hand in [lean/ColorDivNormalized.lean](lean/ColorDivNormalized.lean) (`colour_div`: the guard gives c in 1..8;
  each case is closed by `bv_decide`) and given to the checker with `--lemmas` [lean/colour_v5_normalized.lem](lean/colour_v5_normalized.lem);
- axioms: `propext`, `Classical.choice`, `Quot.sound`, and the `native_decide`/`bv_decide` auxiliaries.

Command:

```
nocompiler equiv prove build/liboctomap.so.2.0.1:_ZNK7octomap15ColorOcTreeNode20getAverageChildColorEv \
  inplace-color/liboctomap.so.2.0.1:_ZNK7octomap15ColorOcTreeNode20getAverageChildColorEv \
  --in-place --infer rust --cert certs/getAverageChildColor_v5.so.cert --lemmas lean/colour_v5_normalized.lem --strategy path
```

(`certs/getAverageChildColor_v5.so.cert` is the cut certificate of `certs/getAverageChildColor_v5.cert` at
the library's addresses.) The tool also writes the patched library itself: `equiv prove
build/liboctomap.so.2.0.1:_ZNK7octomap15ColorOcTreeNode20getAverageChildColorEv
candidates/getAverageChildColor_v5.s:getAverageChildColor --patched OUT.so --infer rust --cert
certs/getAverageChildColor_v5.placed.cert --lemmas lean/colour_v5_normalized.lem --strategy path` places v5 in place
(`placement.kind` `in-place`, zone `[0x6b310, 0x6b570)`), writes a file byte-identical to the one above
(sha256 0580e46c…), and proves `RelCheck.deployed_equiv` and `RelCheck.outside_zone` in about 90 s
(`certs/getAverageChildColor_v5.placed.cert`: library addresses on the left, the candidate's labels on
the right). The same proof on the assembly files: `equiv prove orig/getAverageChildColor.s
candidates/getAverageChildColor_v5.s --target aarch64 --infer rust --cert certs/getAverageChildColor_v5.cert
--lemmas lean/colour_v5_normalized.lem`.

Earlier versions:

- v1 loads each child's colour as one 32-bit word (r and b packed into one register);
- v2 skips the guard and needs facts about byte loads;
- v3 (168 instructions) does not fit in place;
- v4 merges each child's three tests with `ccmp`. The checker does not relate that flag chain to the
  original's branches without knowing that a byte load is below 256.

None of these has a proof.

### isNodeCollapsible: a gain on rare paths only

Exits over 246M calls on bench_lidar:

- child 0 is null: 43%;
- child 0 has children: 53%;
- a later child decides: ~3.7%;
- collapsible: 0.15%.

v5 keeps the original's instructions for the first two exits. So the gain is confined to the
remaining ~4% of calls, and on some of those (a child that differs early) v5 is slower. Overall it is
about neutral.

In place the function has 54 words; v5 (98) does not fit. The in-place variants:

- v7 ([candidates/isNodeCollapsible_v7.s](candidates/isNodeCollapsible_v7.s), 50 words): the compiler's code
  up to the loop, then a loop that compares the value first and scans the grandchildren with
  `ldp`/`orr`. Estimate: 19.5 → 19.0 and 9.0 → 8.5 cycles on the rare paths, unchanged on the rest.
  With the cut certificate, the checker leaves goals that the OR of the eight pointers is 0 while one
  is non-zero. I proved 8 of them by hand ([lean/IncOr.lean](lean/IncOr.lean), each `bv_decide` on
  two literals; the whole goal runs out of memory when unfolded). One goal remains open. Its
  literals are satisfiable (both sides take the next iteration), so it cannot be proved as stated, and
  the tool gives no reason for that pair.
- v8 (the compiler's order, only the grandchild scan changed): no gain on any modelled path (leaf
  children skip the scan), and also rejected.

No patched `.so` for this kernel. Even a proved v7 would gain at most half a cycle on about 4% of calls.

### getMaxChildLogOdds

The compiler's code is one serial chain, `fcmp`/`fcsel` per child. The two-chain v3 shortens the
latency with 8 children and lengthens it with 4. It also needs FP order facts that the checker does
not have: floating point is uninterpreted, so only the same FP operations on the same operands
compare equal. The merge `fcmp s3, s0; fcsel` is a new comparison. Rewrites that keep the chain
(v1: `ldp` for the pointers) are provable but no faster. I record it as an estimate only.

### computeRayKeys: no in-place patch

The compiler's DDA loop keeps `tMax`, `tDelta`, `step` and the current key in stack arrays indexed by
the axis, so every step stores and reloads them. v1 keeps them in registers (loop step 28 → 13 cycles,
estimate).

The equivalence needs one fact the code does not check: that the ray stores (`strh` at the ray pointer,
`str` to `ray.end_of_ray`) miss the function's own frame. The original reloads its state from the frame
after those stores; v1 does not. The number of steps has no static bound (the loop ends on a
floating-point test, and `KeyRay` has no capacity check under `NDEBUG`), so this is a property of the
run, not a precondition at entry. A provable candidate would test it at run time: each step checks
the store address against the frame (3 instructions), and on failure it spills the registers and
continues in a copy of the compiler's loop.

That does not fit in place. In the library, the function's bytes `[+0x124, +0x1d8)` (the
`OCTOMAP_WARNING` block, whose call sites the LSDA names by address) and the landing pad at `+0x46c` must
stay where they are. That leaves 165 words for the hot code. v1 already needs about 174, and the guard
and fallback add about 40 more. A patched `.so` for this kernel needs out-of-place placement (a new code
segment and a branch at the entry), which `equiv prove --patched` now does for `ET_DYN`, but this
library has no `PT_NOTE` to turn into a segment and no unused text (see the gaps below), and the
kernel has no function theorem anyway. So I give no theorem for computeRayKeys. Its numbers are the relinked build's (16/17 tests) and the estimate.

## What NoCompiler could not do (and reproducers)

Each item names the kernel it stopped, and a reproducer or command.

- **A byte load's range.** The path checker does not know that `ldrb` gives a value below 256. Colour v4
  tests each child's three bytes with one `cmp`/`ccmp` chain. Relating that chain to the original's
  three branches needs the range, so the run is rejected (61 open goals, many of them artifacts of
  assuming earlier ones). Reproducer: `equiv prove orig/getAverageChildColor.s
  candidates/getAverageChildColor_v4.s --target aarch64 --infer rust --cert
  certs/getAverageChildColor_v4.cert --goal-rounds 60`. v5 keeps the branches instead.
- **SIMD registers in certificates.** A cut can state only x registers. A value held in `s0` across a
  loop (isNodeCollapsible v1) cannot be related to the original's reload, so v6/v7 reload it as the
  compiler does.
- **Rust inference with FP in a loop.** It stops with "unsupported integer lift" (the sampler is
  integer-only). Loop kernels with FP need a hand cut certificate (`certs/`).
- **A store through an argument, then a reload from the frame.** See computeRayKeys above;
  [blockers/frame_alias.s](blockers/frame_alias.s) is the smallest case ("left exploration failed").
- **Jumps out of the function.** A cold path that leaves the function (the `OCTOMAP_WARNING` block) is
  rejected, so `orig/` replaces it with a marker return.
- **`fccmp`.** Not decoded by the Rust side and not in the relational layer; candidates use `fcmp`/`b.ne`.
- **Out-of-place placement for `ET_DYN`.** Now in the tool (`equiv prove ORIG.so:F CAND.s --patched
  OUT.so`, docs/deployment.md): unused text or a new segment from the `PT_NOTE` header, with
  `RelCheck.placed_equiv` and `RelCheck.outside_zone`. It does not help here: `liboctomap.so.2.0.1` as
  built has no `PT_NOTE` (no build-id) and no run of zero or `nop` words longer than 12 bytes, so
  neither placement applies to it without relinking; and no kernel that needs it (computeRayKeys,
  isNodeCollapsible v5) has a function theorem. A jump beyond ±128 MiB (a veneer) is not supported.

Fixed while doing this:

- `--in-place` for `ET_DYN` (`Image.sameOutside`);
- `Image.parse` of a shared library without an entry point;
- binding an 8 MB library: the code image was the whole `.text`, and `elf_file` built one numeral per
  byte, which ran out of 16 GB;
- `--lemmas`/`--strategy` on two ELF files.
