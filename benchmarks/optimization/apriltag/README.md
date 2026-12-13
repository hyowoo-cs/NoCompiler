# AprilTag on AArch64: hot integer kernels, faster rewrites, equivalence proofs

AprilTag 3.4.5 (`94be783968e5091bcc9972c72c84fd63efce2935`, tag `v3.4.5`), the fiducial-marker detector, built
for aarch64-linux-gnu at `-O3` (NEON baseline, no `-mcpu`) with zig 0.16.0's clang (`scripts/build.sh`;
`libapriltag.so.3.4.5` sha256 `c24ff2681bc714c6f458f0b9739584fe395c2b894bc3982dedde2919edb47e6f`).
Cycle numbers are **llvm-mca estimates** (LLVM 23, `-mcpu=cortex-a78ae` = Jetson AGX Orin's core), not
measurements. qemu runs check behaviour only.

## Recipe

| Step | Command |
| --- | --- |
| build (clone + cmake + ninja into `~/work/apriltag`) | `scripts/build.sh` |
| tests: ctest's 3 `test_detection` images + `apriltag_demo` (tag36h11, tagStandard41h12) on 640x480 / 1280x720 | `scripts/run_tests.sh [LIBDIR]` |
| re-assemblable original of a kernel, checked byte-identical | `scripts/extract.py LIB VA SIZE NAME > orig/NAME.s`; `scripts/check_extract.sh LIB VA SIZE orig/NAME.s` |
| llvm-mca of a loop body | `scripts/mca.py FILE.s START_LABEL END_LABEL` |
| patch a candidate into a copy of the library | `scripts/patch.py IN.so OUT.so VA SIZE CAND.s` |

Benchmark images (`~/work/apriltag/img`): `k720.pnm` (1280x720) and `k480.pnm` (640x480), grey crops/rescales
of AprilTag's own test image `test/data/33369213973_9d9bb4cc96_c.jpg` (12 tag36h11 tags).

## Profile (where the time goes)

`apriltag_demo -i 600` (tag36h11, quad_decimate 2.0, 1 thread), gprof of the same C at clang -O3 on x86-64
(proxy for the function split; no perf/valgrind on the box):

| Function | 1280x720 | 640x480 | Kind |
| --- | --- | --- | --- |
| `do_gradient_clusters` | 26.6% | 28.8% | hash map of boundary points; calls calloc/zarray_add |
| `do_unionfind_line2` | 17.6% | 16.9% | union-find with path compression (8 data-dependent inner loops) |
| `quad_decode_task` | 15.2% | 20.7% | homography sampling, FP |
| `fit_quad` / `fit_line` / `quad_segment_maxima` / `ptsort` / `compute_lfps` | 29% | 21% | FP, calls (calloc, qsort-like recursion) |
| `do_minmax_task` | 5.1% | 3.8% | 4x4 tile min/max, integer leaf |
| `do_blur_task` | 2.4% | 2.7% | 3x3 min/max over the tile grid, integer leaf |
| `do_threshold_task` | 2.0% | 2.7% | per-pixel threshold, integer leaf |
| `image_u8_decimate` | 0.7% | | calls image_u8_create |

The integer leaf kernels are about 10% of a frame; the rest is allocation-heavy clustering, union-find and
floating-point fitting. A faster `do_minmax_task` therefore moves the whole detector by a few percent at most.

## Kernels

| Function (source) | Symbol / VA, size | Original | Candidate | llvm-mca a78ae (a76 / n1), estimate | Proof | Tests (qemu) |
| --- | --- | --- | --- | --- | --- | --- |
| tile min/max (`apriltag_quad_thresh.c` `do_minmax_task`) | `do_minmax_task` 0x23b5c, 460 B, leaf | 92 insns per 4x4 tile: 16 `ldrb`, 30 `cmp`/`csel` pairs, struct pointers reloaded per tile | **proved:** `candidates/do_minmax_task_tree.s`: 32 insns per tile: 4 `ldr s`, 2 `ins`, `umin`/`umax .8b`, then 3 levels of `ext` + `umin`/`umax`; same loads and stores in the same order | 19.52 → 9.02 cyc/tile (31.5 → 14.0) | **proved**, bound to the `.so` (below) | 3/3 `test_detection` pass; demo detections identical |
| (same, faster, not proved) | | | `candidates/do_minmax_task.s`: 22 insns, `uminv`/`umaxv` | 19.52 → 6.02 cyc/tile (31.5 → 12.0) | not proved (B7: `uminv` is a sequential reduction) | 3/3 pass; detections identical; trap patch fails all 3 (kernel reached) |

### The proof bound to the library

`nocompiler equiv prove ORIG.so PATCHED.so --function do_minmax_task --in-place --target aarch64
--cert certs/do_minmax_task_mid.rel --strategy path --mem 8G`: status `proved`, level L2.

- Original `libapriltag.so.3.4.5` (ET_DYN, AprilTag v3.4.5 built by `scripts/build.sh`): sha256
  `c24ff2681bc714c6f458f0b9739584fe395c2b894bc3982dedde2919edb47e6f`.
- Patched (`scripts/patch.py … 0x23b5c 0x1cc candidates/do_minmax_task_tree.s`): sha256
  `246da36ebb4192b0459e4c4ebda7c57804dd0e5a768dfde37747ddceaa3fafc1`.
- Theorems: `RelCheck.deployed_equiv` (both files parse, their code is what the proof ran on, and
  `do_minmax_task` of the original and of the patched file are partially equivalent: from equal
  entry states, terminating runs return with equal callee-saved registers and equal memory,
  `PartialEquiv … (Pre cert) (obsOf cert)`) and `RelCheck.in_place` (outside `[0x23b5c, 0x23d28)`
  the two images have the same bytes and permissions at every link-time address, the same ELF header
  and program headers).
- Scope: the function `do_minmax_task` (scope `function`, property `equivalence`, partial: runs that
  terminate). The other functions are the same bytes (`in_place`).
- Hypotheses (environment): `hL`/`hR` each file's executable bytes are in memory at their link-time
  addresses, `xL`/`xR` and executable. No precondition on the arguments (`pre`, `sep`): the
  candidate keeps the original's loads and stores in the same order, so aliasing between the task
  struct, the image and the output buffers is covered.
- Proof: the certificate `certs/do_minmax_task_mid.rel` (three cuts: loop head, after 8 bytes, before
  the stores) checked by Lean (60 s kernel check); its 6 goals (the running min/max facts and both
  sides' tile min/max against one balanced 16-byte tree) by `bv_decide`. Axioms: `propext`,
  `Classical.choice`, `Quot.sound` and the `native_decide`/`bv_decide` ones (the default proof mode).

Hot path vs whole function: the loop body is the whole cost (prologue 22 insns, once per tile row). No path
gets slower.

Not done, with the reason:

| Function | Share | Why no candidate |
| --- | --- | --- |
| `do_gradient_clusters` | 27% | calls `calloc`, `zarray_add` (realloc) inside the loop; hash-chain walks |
| `do_unionfind_line2` | 18% | 8 data-dependent inner `while` loops (path compression writes `parent[]`); any rewrite that does less work writes different memory |
| `quad_decode_task`, `fit_quad`, `fit_line`, `quad_segment_maxima`, `compute_lfps`, `ptsort` | ~45% | floating point; `fit_line` already uses vector FP (`fsub`/`fdiv .2d`), not in the lane layer (B3); the others call `calloc`/`sqrtf`/recursion |
| `do_threshold_task` | 2% | per-pixel reloads of `im->buf`/`threshim->buf` (aliasing, B1) and per-byte `w`-index + `sxtw` (B6); a NEON tile needs both preconditions |
| `do_blur_task` | 2.4% | branchy 3x3 neighbourhood; the only exact rewrites keep per-tile loads (aliasing) and gain little |

## What NoCompiler could not do (and what it can), with reproducers

- **B1 aliasing — handled by a stated precondition.** AprilTag passes a task struct of pointers; without
  `restrict` clang reloads `task->im->buf`, `task->im_max`, … after every store. A rewrite that loads them once
  is equivalent only if the stores miss the structs. The certificate states it: `sep x0, 24, ld(M0, x0 + 16),
  lw(M0, x0)` plus cut facts over the cut memory. `repro/alias_orig.s` (clang -O2 of `repro/alias.c`) vs
  `repro/alias_hoist.s` with `repro/alias_hoist.rel`: **proved** (native mode, 3 s). The theorem's
  precondition is that separation. Typed signatures cannot give it (stores are rejected when a capability has
  fields).
- **B2 Rust proposer and structs of pointers — fixed on this branch.** The Rust sampler seeded flat buffers, so
  `task->im->buf` read unseeded memory and every sample was dropped (`insufficient_usable_samples`), and it
  rejected all vector instructions. Now (with G's vector sampling) a second pass seeds argument buffers with
  small counts and pointers into an arena whose pages are seeded on first read. `do_minmax_task` and the alias
  reproducer get Rust proposals.
- **B4 two normal forms of a sign-extended 32-bit load.** `ldr w; sxtw` is `addw(lwu(M, a), 0)`, `ldrsw` is
  `lw(M, a)`, and the checker never equates them (`repro/sext_load.s`: `ldr_sxtw` vs `ldrsw_`, `cmpw` vs
  `cmpx`, both rejected). Workaround: state the tautology `lw(M0, x0) == addw(lwu(M0, x0), 0)` as `pre` and carry
  it at cuts (as in `alias_hoist.rel`).
- **B5 vector min/max were uninterpreted.** `umin`/`umax`/`uminv`/`umaxv` lanes were `Tm.uf` terms, so a
  `cmp`/`csel` network never met them and no hand goal could (`HandOk` ranges over every interpretation).
  This branch makes the unsigned ones exact word terms (`vlaneMM`, proved against upstream's lane functions in
  `SoundVecInterp.lean`). Signed ones are still `uf`.
- **B6 32-bit indices.** `do_threshold_task` computes each byte's index with a 32-bit add then `sxtw`; a 4-byte
  vector access equals four byte accesses only if `idx + 3` does not overflow 32 bits: another precondition.
- **B7 min/max chains (worked around; `do_minmax_task` proved).** clang computes a tile's min and max with 15
  `cmp`/`csel` steps each, and every step mentions the running value twice, so a whole loop body is a term tree of
  about 2^15 nodes per chain. Reproducer: `repro/gen_minchain.py N` (min of N+1 bytes in order vs in reverse) with
  `nocompiler equiv check … --target aarch64 --outs x0`. The cost was the checker's decider, not the term size: a
  Fourier–Motzkin search per `ite` condition (N=2 0.8 s, N=3 8.4 s, N=4 212 s in Lean). Fixed on this branch:
  - the `nosearch` certificate directive (the path decider does no search; undecided conditions become goals,
    proved by `goal_unfold; bv_decide`); `goal_unfold` now handles term-level `ite`, normalises address sums and
    states that narrow loads are zero-extended; no `explain` search under `nosearch`. N=4 is proved in 34 s.
  - `decArithWith` skips its `ite` preparation past 128 `ite` occurrences (`iteLimit`, mirrored in Rust).
  - `certs/do_minmax_task_mid.rel` (from `scripts/gen_minmax_cert.py`) cuts the loop three times: at the head,
    after 8 bytes (the running min/max are cut variables stated by facts) and before the stores (each side's min
    and max are its own variables, all stated equal to one balanced 16-byte tree). A chain-form 16-byte fact is
    2^16 nodes written out (a 29 MB Stage1).
  - `uminv`/`umaxv` are sequential reductions with the same doubling (a 1.6 MB goal that ran out of 12G), so the
    proved candidate is `candidates/do_minmax_task_tree.s`: a balanced `ext` + `umin`/`umax` reduction
    (9.02 cycles/tile on cortex-a78ae vs 6.02 with `uminv`, llvm-mca estimates). `ext` was not in the
    Lean vector model; added on this branch with its soundness proof (`SoundVecExt.lean`). A `ushr v.2d`
    reduction does not work: it reads a byte-layout register as one 64-bit lane, and each level
    multiplies the lane terms by 8 (a 3.4 MB goal).
- **B8 diagnosing a given certificate in Rust.** `REL_CERT_EXPLAIN=1` (with `REL_SEARCH_ONLY=1` to stop before
  Lean) runs the search port's check of a `--cert` certificate and names the failing cut part. Two limits it showed:
  the port's SMT encoding treated narrow loads as 64-bit atoms (`0xffffffff & lbu(a)` and `lbu(a)` differed;
  fixed: narrow atoms, extended), and the port has no AdvSIMD instructions (`explore: stuck` at the first vector
  load, e.g. `do_minmax_task_tree.s` +0x60), so segments with vector code are only checked by Lean.
