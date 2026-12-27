# Nav2 (ROS 2 Jazzy) nav2_costmap_2d: costmap layer merges

The [December package check](../native/README.md#nav2-package-check) covers
the branchless updateWithMax patch and its native timings. Fetch that release
with `sh scripts/fetch.sh --native`. The historical results below use the
November package.

The deployed binary is the official arm64 package `ros-jazzy-nav2-costmap-2d` 1.3.14-1noble.20261106.010725
from packages.ros.org (`.deb` sha256 `340bd9e37effbb6dc9d494ce1afa93a9f5b555274a99b5b7ef145ba379b12060`).
It is extracted without install by `scripts/fetch.sh` (about 6 MB). Library hashes:
- `libnav2_costmap_2d_core.so`: sha256 `169f0d5c9bd898550d3ae5ef9e918a78a8e4850445ac353a43d0dd9c565eff36`
- `liblayers.so`: sha256 `e2ee74fc9af6f64022045eab7ee9bfa26651e09a1dc3035352db451650b72269`

## Default path

Each costmap update, `LayeredCostmap::updateMap` calls each plugin's `updateCosts` over the update window.
The merges are in `CostmapLayer`, in `libnav2_costmap_2d_core.so`:
- `ObstacleLayer` (and `VoxelLayer`) call `updateWithMax`, because `combination_method` defaults to 1
  (Maximum; `obstacle_layer.cpp:87`). In `liblayers.so`, `ObstacleLayer::updateCosts` dispatches on it
  (0x11e164–0x11e260).
- `StaticLayer` calls `updateWithTrueOverwrite`, or `updateWithMax` with `use_maximum`.

Function, address, size:

| Function | Address | Size |
| --- | --- | --- |
| `updateWithMax` | 0xedab0 | 0xe0 |
| `updateWithMaxWithoutUnknownOverwrite` | 0xedb90 | 0xe4 |
| `updateWithTrueOverwrite` | 0xedc74 | 0x10c |
| `updateWithOverwrite` | 0xedd80 | 0xcc |
| `updateWithAddition` | 0xede50 | 0xfc |

Each one calls `Costmap2D::getCharMap` and `getSizeInCellsX` through the PLT, then runs a scalar loop.
That loop has two data-dependent branches per cell and reloads `costmap_` (`ldr x6, [x20, #272]`) on
every cell, because the master store may alias it.

## Harness

- `scripts/extract.py LIB START SIZE NAME`: a re-assemblable `.s`; the PLT calls become calls to named
  stubs.
- `harness/merge_diff.c`: random grids (with 0, 253, 254 and 255 cells), random windows, an FNV hash of the
  master grid per merge; it defines the PLT accessors on a fake master.
- `harness/merge_ref.c`: the 1.3.14 source loops as C.

The extracted `.s` and the C reference give identical hashes on 300 cases per merge.

## Proved

| Function | Region | Candidate | Proof | llvm-mca a78ae, cycles/cell (resource bound) |
| --- | --- | --- | --- | --- |
| `updateWithMax` | [0xedb10, 0xedb74) | [updateWithMax_scalar_index.s](candidates/updateWithMax_scalar_index.s) | L2, in place, precondition `sep` | 255 cell 2.05→1.54 (1.8→1.4); no store 3.05→2.54 (2.8→2.4); store 3.55→3.04 (3.4→3.0) |
| `updateWithMaxWithoutUnknownOverwrite` | [0xedbf0, 0xedc58) | [..._hoist.s](candidates/updateWithMaxWithoutUnknownOverwrite_hoist.s) | L2, in place, precondition `sep` | 255 cell 2.01→1.67 (1.8→1.6); no store 2.68→2.51 (2.6→2.4); store 3.34→3.01 (3.2→3.0) |
| `updateWithOverwrite` | [0xedde0, 0xede30) | [..._hoist.s](candidates/updateWithOverwrite_hoist.s) | L2, in place, precondition `sep` | 255 cell 1.68→1.51 (1.6→1.4); store 2.34→2.01 (2.2→2.0) |
| `updateWithAddition` | [0xedeb0, 0xedf30) | [..._hoist.s](candidates/updateWithAddition_hoist.s) | L2, in place, precondition `sep` | old 255 3.51→3.34 (3.4→3.2); add 4.01→4.01 (3.8→3.6) |
| `updateWithTrueOverwrite` | [0xedccc, 0xedd18) | [..._hoist.s](candidates/updateWithTrueOverwrite_hoist.s) | L2, in place, precondition `sep` | copy 2.01→2.01 (1.8→1.6) |

Earlier individual hoist patches for `libnav2_costmap_2d_core.so` (each proof is in place: the files are equal outside
that region), sha256:
- `updateWithMax` (100 bytes at 0xedb10): `5bb36d79996b2aeb5909d6b2ba6c402dddb93c82f306cab1286b295d8a7b2459`
- `updateWithMaxWithoutUnknownOverwrite` (104 bytes at 0xedbf0): `d2672684c99f1c046a4c2a06e3797c35f8f1829497394596e51bde9c382ad0e7`
- `updateWithOverwrite` (80 bytes at 0xedde0): `cfeb10c0899fd3d26feeb5669d347bd981e07791110f3aebd754643171c1123c`
- `updateWithAddition` (128 bytes at 0xedeb0): `1710eff76576ac6fd09449f51674b3bfdc4e38ff3af0c385804452028632c8ba`
- `updateWithTrueOverwrite` (76 bytes at 0xedccc): `57e5459b12c18008333424c067de67a94c5d4572d89137e2fddb2ac609179c5a`

### One library with all five merges

The delivered `libnav2_costmap_2d_core.so` contains the five regions above and has SHA-256
`20f2a03769ca31d2dec7aa09acef649d91009148ac7cf945f20484c17f179d66`.
In `updateWithMax`, the layer and master accesses use the same zero-extended
index. The loop increments it after the merge decision and saves one
instruction per cell. QEMU agreed on 16,000 merges including overlapping
buffers, using bytes extracted from the patched ELF. Over 512 calls,
the whole function executed 623,588 → 518,832 guest instructions (−16.80%)
against the package binary and 570,969 → 518,832 (−9.13%) against the
earlier scalar hoist. The table uses 200-iteration Cortex-A78AE
llvm-mca 23 traces.

```sh
python3 ../gstreamer/scripts/patch.py ORIG.so COMBINED.so \
  0xedb10 0x64 candidates/updateWithMax_scalar_index.s \
  0xedbf0 0x68 candidates/updateWithMaxWithoutUnknownOverwrite_hoist.s \
  0xedccc 0x4c candidates/updateWithTrueOverwrite_hoist.s \
  0xedde0 0x50 candidates/updateWithOverwrite_hoist.s \
  0xedeb0 0x80 candidates/updateWithAddition_hoist.s
nocompiler equiv prove ORIG.so COMBINED.so --in-place --strategy path --infer rust \
  --function 0xedb10:0xedb74,0xedbf0:0xedc58,0xedccc:0xedd18,0xedde0:0xede30,0xedeb0:0xedf30 \
  --cert 0xedb10:0xedb74=certs/updateWithMax_hoist.rel,0xedbf0:0xedc58=certs/updateWithMaxWithoutUnknownOverwrite_hoist.rel,0xedccc:0xedd18=certs/updateWithTrueOverwrite_hoist.rel,0xedde0:0xede30=certs/updateWithOverwrite_hoist.rel,0xedeb0:0xedf30=certs/updateWithAddition_hoist.rel
```

Result: `proved`, route `in-place-functions`, L2 (about 1 min). Theorems:
- `RelCheck.deployed_equiv` per region, binding that region's bytes of the two files, with its certificate's
  precondition:

  | Region | Function | Precondition |
  | --- | --- | --- |
  | [0xedb10, 0xedb74) | `updateWithMax` | `sep x20 + 272, 8, x19, 0x100000000` |
  | [0xedbf0, 0xedc58) | `updateWithMaxWithoutUnknownOverwrite` | `sep x19 + 272, 8, x20, 0x100000000` |
  | [0xedccc, 0xedd18) | `updateWithTrueOverwrite` | `sep x19 + 272, 8, x20, 0x100000000` |
  | [0xedde0, 0xede30) | `updateWithOverwrite` | `sep x19 + 272, 8, x20, 0x100000000` |
  | [0xedeb0, 0xedf30) | `updateWithAddition` | `sep x20 + 272, 8, x19, 0x100000000` |

- `RelCheck.in_place`: outside the union of the five regions, the two files' images (link-time addresses)
  have the same bytes and permissions, ELF header and program headers.

Hypotheses: the L2 relocation ones (`hL`, `hR`, `xL`, `xR`). Axioms: `propext`, `Classical.choice`,
`Quot.sound` and `native_decide` auxiliaries. Test: the five merges extracted from the combined file
(`scripts/extract.py`; `updateWithTrueOverwrite` by hand, as above) give the original's five hashes in
`harness/merge_diff.c` on 1000 cases.

### updateWithMax

The region is the loop nest after the two PLT calls, up to the epilogue at 0xedb74. The proved region
ends at 0xedb74 (a certificate `exit`) because the epilogue's `autiasp` (like `paciasp` at the entry)
is a hint the model has no step for, so no Nav2 function can be proved whole.

The candidate keeps the original's tests and branches and loads `costmap_` (`this + 272`) once before the
loops instead of once per cell: one load fewer per cell and no load→load chain in front of the cell test.
The hypothesis is `sep x20 + 272, 8, x19, 2^32`: the layer's `costmap_` field is outside the master grid's
first 2^32 bytes (the cell index is a 32-bit `uxtw`). One `nop` at the region start pads the slot.

```
nocompiler equiv prove ORIG.so:0xedb10:0xedb74 PATCHED.so:0xedb10:0xedb74 --target aarch64 \
  --cert certs/updateWithMax_hoist.rel --strategy path --in-place
```

Result: `proved`, L2, scope function, theorem `RelCheck.deployed_equiv`. The `sep` hypothesis is in the
theorem's precondition (`Pre cert`); the other hypotheses are the L2 relocation ones (`hL`, `hR`, `xL`,
`xR`: both files' bytes at their link-time addresses, executable). Axioms: `propext`, `Classical.choice`,
`Quot.sound` and one `native_decide` auxiliary. Kernel check 1.9 s.

This needed two checker fixes (separate commit): the Rust search port did not handle certificate exits
or `nop`, and Lean's `Cert.toLean` dropped `exits` between Stage1 and Stage2.

Tests: `harness/merge_diff.c` with the composed function (`scripts/compose.sh`) gives the original's hash
on 1000 random cases (bd55c183). The mca numbers are per-path traces in `orig/mca_paths/` (`o_*` original,
`h_*` candidate).

The [branchless csel candidate](candidates/updateWithMax_csel.s) now has a
[region proof and native timings](../native/README.md#replacements-selected-after-timing).
Its unconditional store assumes a writable master grid. The proof uses
[byte and flag lemmas](lean/UpdateWithMaxCsel.lean) and the same separation
condition as the scalar rewrite. The combined library above uses scalar_index.

Not provable yet:
- [updateWithMax_ccmp.s](candidates/updateWithMax_ccmp.s), one branch (`cmp; ccmp; ccmp`): Rust
  accepts ([certs/updateWithMax_ccmp.rel](certs/updateWithMax_ccmp.rel)); Lean leaves one path condition
  open (the nested flag `ite`), and the hand proof of it runs out of memory in the kernel.

### updateWithMax, NEON (not proved yet)

[updateWithMax_neon.s](candidates/updateWithMax_neon.s): 16 cells per step, `new = umax(c + 1, old + 1) − 1`
per byte (255 wraps to 0, so a 255 costmap cell keeps the master and a 255 master cell takes the costmap),
where the row is wider than 16 cells, its indices do not wrap, both pointers are below 2^48 and the two rows
are at least W + 8 bytes apart (one vector loop for costmap_ below master, one for above); else, and for
the row's last 1–16 cells, the original's scalar loop. It replaces the region out of place (a new segment
at 0x170000, the entry `b` at 0xedb10, the exit `b orig_0xedb74` to the original epilogue). mca (a78ae):
3.35 cycles per 16 cells in the vector loop (0.21 per cell; the scalar paths take 1.7–3.3). Harness: the
original's hash on 1000 cases.

Certificate [certs/updateWithMax_neon.rel](certs/updateWithMax_neon.rel): cuts at the row, the two vector
heads and the scalar cell head, and one reorder block per vector loop (the original's cells
`S … S + 16·q − 1` against the vector loop's steps of 16 cells; the original's cell loop exits at its own
head). The Rust explain accepts it (`REL_SEARCH_LEANDEC=1 REL_SEARCH_FULLDEC=1`, the port of Lean's
decision, 130 s). The checker changes it needed (each a separate commit): reorder blocks in the AArch64
checker (`checkB`), read-modify-write cells in `agreeR`, `bvar` block variables, `canon` on the left
path's load addresses, and `decBytes` (byte arithmetic of vector lanes decided by enumerating two bytes).

Blocker: the Lean run (`equiv prove ORIG.so:0xedb10:0xedb74 candidates/updateWithMax_neon.s --patched
OUT.so --new-segment --cert certs/updateWithMax_neon.rel --strategy path --infer rust`) did not finish
stage 1 in an hour (stopped). Stage 1 runs the checker compiled (`precompileModules`), as stage 2's
`native_decide` will, so the cost is the check itself: `decBytes` proves each lane identity by all 65536
byte pairs (16 lanes × the original's paths × 2 blocks), each case evaluating the closed literals with
64-bit `BitVec` arithmetic, on top of Lean's linear decision; the Rust port does the same in 130 s.
(`REL_STAGE1_NOCHECK=1` skips stage 1's check, but halves the time at best.) Ways forward:
- the lane identities as goals over two `BitVec 8` variables (the relevant literals only), proved once each
  by `bv_decide` and looked up by the checker (`checkBH`, hand goals);
- one lemma for the byte identity `umax(c + 1, o + 1) − 1` against the scalar branches, used as a rewrite
  before the comparison;
- a cheaper enumeration (narrowed by the path's literals on each byte, or 256 values of one byte when the
  other is fixed by them).

### updateWithMaxWithoutUnknownOverwrite

The same method as `updateWithMax`: the region after the PLT calls up to the epilogue (exit 0xedc58),
`costmap_` hoisted under `sep x19 + 272, 8, x20, 2^32` (here x19 is `this`, x20 the master grid), the
original's tests kept. The row loop's `b.lt cell; b next` becomes one `b.ge next`; three `nop`s pad the slot.
Certificate [certs/updateWithMaxWithoutUnknownOverwrite_hoist.rel](certs/updateWithMaxWithoutUnknownOverwrite_hoist.rel);
proved L2, in place (`RelCheck.deployed_equiv`, kernel 1.9 s). The harness gives the original's hash on 1000
cases (65339d38). mca traces: `orig/mca_paths/wo_*` and `wh_*`.

### updateWithOverwrite

Exit 0xede30; `sep x19 + 272, 8, x20, 2^32`; one `nop` pads the slot (the original's loop-alignment `nop`
is dropped). Certificate [certs/updateWithOverwrite_hoist.rel](certs/updateWithOverwrite_hoist.rel); proved
L2, in place (kernel 1.9 s). Harness: the original's hash on 1000 cases (75bde76e). mca: `vo_*`, `vh_*`.

### updateWithAddition

Exit 0xedf30; here x19 is the master grid and x20 `this`: `sep x20 + 272, 8, x19, 2^32`. The original's
layout is kept (the clamp `csel` path out of line); the loaded byte moves to w12 since x6 now holds the
hoisted pointer; one `nop` pads the slot. Certificate [certs/updateWithAddition_hoist.rel](certs/updateWithAddition_hoist.rel);
proved L2, in place (kernel 2.6 s). Harness: the original's hash on 1000 cases (1f767747). mca: `ao_*`,
`ah_*` (the add path's estimate does not change; its resource bound does).

### updateWithTrueOverwrite

A plain copy of the window. Exit 0xedd18; `sep x19 + 272, 8, x20, 2^32`; two `nop`s pad the slot (the
original's two loop-alignment `nop`s are dropped). Certificate
[certs/updateWithTrueOverwrite_hoist.rel](certs/updateWithTrueOverwrite_hoist.rel); proved L2, in place
(`RelCheck.deployed_equiv`, 10 s in all). `orig/updateWithTrueOverwrite.s` is extracted by hand
(`extract.py` stops at the exception path's pc-relative data; the `costmap_ == nullptr` throw is a `brk`,
which the harness never reaches). Harness: the original's hash on 1000 cases (2af60cfc; built with
`zig cc -target aarch64-linux-musl`, run under `qemu-aarch64-static`). mca: `to_copy`, `th_copy` (the
estimate does not change; the resource bound does).

## Voxel column and cell candidates

The pinned ROS 2 Jazzy arm64 `ros-jazzy-nav2-voxel-grid` package is
`1.3.14-1noble.20261106.005204`, SHA-256
`25d0bb13f49ddf6db8365dad884ca4a2ea2ab871baae9053f4d056e6133b2d2e`.
Its `libvoxel_grid.so` inlines both helpers.

- `getVoxel` only tests whether the masked cell contains zero, one or more than one set
  bit. The [deployed region](candidates/voxel_state_onehot.s) uses one bit-clearing
  step for the nonzero classification in place of `cnt` and `addv`.
- `getVoxelColumn` applies `bitsBelowThreshold` to the marked and unknown masks.
  [The candidate](candidates/voxel_column_popcount.s) retains the zero shortcuts and
  uses `cnt` and `addv` for the general threshold comparison. Performance depends
  on how many bits the original early-exit loops visit.

```sh
python3 ../gstreamer/scripts/patch.py libvoxel_grid.so libvoxel_grid.candidate.so \
  0x2fdc 36 candidates/voxel_state_num_bits.s 0x31dc 80 candidates/voxel_column_popcount.s
```

The combined candidate SHA-256 is
`2fd4a6100850f2ed09c17b405b2a9c5a081a3429729d4a3e2c5626689d5357cc`.
The QEMU harness `harness/voxel_diff.c` compared 100,000 generated two-layer columns
and all 16 cells in each column using the regions extracted from both libraries.
Both matched. The SIMD threshold loops in this combined candidate remain unproved.

Agent C's PCL table-scene replay used 460,400 recorded points, voxelized into
1,696 columns at 4 cm XY resolution and 16 height bands. The QEMU replay
matched both implementations. With unknown threshold 15, column instruction
counts were 59,167 → 12,961 at marked threshold 0, 80,264 → 20,641 at threshold 1
and 160,270 → 26,197 at threshold 4. Cell-state counts were 271,360 → 217,088.
The replay source is `harness/voxel_replay.c` and the input generator is
`scripts/voxelize_scan.py`. These are QEMU guest instruction counts for the
experimental SIMD build.

## Bresenham steps

The pinned Jazzy package inlines both 2D loops into
`ObstacleLayer::raytraceFreespace` in `liblayers.so`. Each replacement uses
`csel` for the minor-axis correction. The in-place proof returned `proved`
and exit 0 for both regions together. QEMU matched 10,000 rays across both
major axes, all direction signs and varied clipping lengths.

The voxel package inlines its 3D loops into `clearVoxelLineInMap`. The
z-major candidate applies the same transformation to one minor-axis step.
It assumes the incoming column index in `x17` is zero-extended from 32 bits,
as it is in this loop. Its region proof returned `proved`, exit 0. QEMU
matched 130,560 isolated steps.

Cortex-A78AE llvm-mca 23 estimates for the correction path are 2.50 → 4.00
cycles per 2D iteration and 1.00 → 1.25 cycles per isolated 3D correction.
These traces exclude branch misprediction costs. Native costmap timings
are pending.

```sh
python3 ../gstreamer/scripts/patch.py liblayers.so liblayers.patched.so \
  0x122320 0x30 candidates/bresenham2D_x_csel.s 0x122468 0x34 candidates/bresenham2D_y_csel.s
nocompiler equiv prove liblayers.so liblayers.patched.so --in-place --strategy path --infer rust \
  --function 0x122320:0x122350,0x122468:0x12249c \
  --cert 0x122320:0x122350=certs/bresenham2D_x_csel.rel,0x122468:0x12249c=certs/bresenham2D_y_csel.rel
sh harness/run_bresenham2d_diff.sh liblayers.so liblayers.patched.so

python3 ../gstreamer/scripts/patch.py libvoxel_grid.so libvoxel_grid.patched.so \
  0x2934 0x14 candidates/bresenham3D_zmajor_csel.s
nocompiler equiv prove libvoxel_grid.so:0x2934:0x2948 libvoxel_grid.patched.so:0x2934:0x2948 \
  --in-place --strategy path --infer rust --cert certs/bresenham3D_zmajor_csel.rel
sh harness/run_bresenham3d_diff.sh libvoxel_grid.so libvoxel_grid.patched.so
```

SHA-256 of patched `liblayers.so` is
`8fd7529c52eee1df94b23f46f4e2c4c1296aac006468962d8665facb934b4748`.
SHA-256 of patched `libvoxel_grid.so` is
`f554847baa6768b44afee6abfb5f3dcf6d087bf62f2ad0b498d53e5a78bafbbc`.

## Costmap downsampling and inflation

The arm64 SMAC planner package is
`ros-jazzy-nav2-smac-planner_1.3.14-1noble.20261109.082743_arm64.deb`
(SHA-256 `a69d3afcc7d6b8d182f95f6a0d548cabd5dc66f8cb5fdecdfb23a65c90aaf8b6`).
In `libnav2_smac_planner.so`, `setCostOfCell` calls `getCost` through the PLT.
It updates an eight-bit min/max accumulator at `0xb3edc:0xb3ee8` and
`0xb3f40:0xb3f4c`. The candidate masks the returned cost before the
comparison, off the accumulator data dependency. The isolated Cortex-A78AE
cycle estimate is 4.00 → 2.00 per reduction. Both regions returned `proved`,
exit 0, with `x20 ≤ 255`. QEMU matched all 131,072 min/max comparisons.

`InflationLayer::updateCosts` also masks a selected cost before a byte store.
Removing that redundant mask cuts the estimated correction trace from 3.00
to 2.00 Cortex-A78AE cycles. The region `0xe05a8:0xe05b8` returned `proved`,
exit 0 in the combined `liblayers.so` with the 2D Bresenham regions. The test
compared 65,280 known-cell inflation stores and the surrounding buffers.
The unknown-cell branches enter at the original store address.

```sh
python3 ../gstreamer/scripts/patch.py libnav2_smac_planner.so smac.patched.so \
  0xb3edc 12 candidates/downsample_max_early_uxtb.s 0xb3f40 12 candidates/downsample_min_early_uxtb.s
nocompiler equiv prove libnav2_smac_planner.so smac.patched.so --in-place --strategy path --infer rust \
  --function 0xb3edc:0xb3ee8,0xb3f40:0xb3f4c \
  --cert 0xb3edc:0xb3ee8=certs/downsample_max_early_uxtb.rel,0xb3f40:0xb3f4c=certs/downsample_min_early_uxtb.rel
sh harness/run_downsample_diff.sh libnav2_smac_planner.so smac.patched.so
```

For the combined `liblayers.so`, extend the 2D Bresenham command with the
patch triple `0xe05a8 16 candidates/inflation_store_byte.s` and the proof region
`0xe05a8:0xe05b8` paired with `certs/inflation_store_byte.rel`.
Run `sh harness/run_inflation_store_diff.sh liblayers.so liblayers.patched.so`.
Combined SHA-256 `aaa9bb54333205ea3355f2ccd6a2f1d447f4bdb7c7397bb3078fe5a7b6956c65`.
Patched SMAC SHA-256 `e9ba38ee2221cdb649d29f11db9505091ae666d8adc5d286cc41c99bf35ce9e2`.

## Additional voxel candidates

In `VoxelLayer::updateBounds`, the inlined `markVoxelInMap` sets both bits
of a marked voxel. The candidate at `0x155f48:0x155f54` shifts the combined
two-plane mask once. The extracted region matched 131,072 inputs under QEMU.
The relational proof still needs the word-shift identity at that region.

The deployed `VoxelLayer::updateBounds` region `0x155f48:0x155f8c`
combines the inlined `markVoxelInMap` column update and marked-threshold
loop. The load and store use `[x4, w2, sxtw #2]`. The countdown exits when
the remaining mask becomes zero. The proof assumes the incoming count is
1 and the unsigned marked threshold is at most 16. The preceding block sets
the count to 1. The successors at `0x155c08` and `0x15619c` overwrite
`x1` and `x2` before use.

QEMU matched 358,400 extracted column updates and threshold decisions,
including negative indices and both signed 32-bit extremes. On the
1,696-column point-cloud replay, executed instructions in this region at
marked thresholds 0, 1, 4, and 16 were 23,744 → 23,744, 36,181 → 33,921,
49,188 → 42,820, and 50,382 → 43,598 compared with the prior deployed
indexed CCMP patch.

In `clearVoxelLineInMap`, `ClearVoxelInMap::operator()` tests the marked
population after writing the cleared column. The candidate at
`0x28ac:0x28d8` replaces per-bit iteration with `cnt` and `addv` for the
first threshold check in the z-major path. All 1,179,648 combinations of
column and threshold 0–17 matched under QEMU. The candidate awaits the
population-count proof.

The deployed scalar countdown replaces both checks on that z-major path.
The marked region is `0x28ac:0x28d8`; the unknown region is
`0x28d8:0x2908`. Both preserve the empty-mask exit before decrementing the
remaining threshold. Both proofs cover every 32-bit threshold. The marked
mask fits in 16 bits by the preceding shift, and the unknown region
computes its own 16-bit mask.

QEMU matched 1,703,936 cases per region, including `0xffffffff` and
nonzero upper threshold-register bits. The 1,696-column point-cloud replay
cleared one height band per column with unknown threshold 15. It obtained
the following guest instruction counts across the two clear regions:

| Marked threshold | Earlier deployed library | Countdown loops | Reduction |
| --- | ---: | ---: | ---: |
| 0 | 65,548 | 57,073 | 12.93% |
| 1 | 93,164 | 80,891 | 13.17% |
| 4 | 168,135 | 141,661 | 15.75% |
| 16 | 172,641 | 145,291 | 15.84% |

The single-orientation NEON merge candidate and its certificate restrict
vector execution to layer rows below the master. It retains the scalar
path for the opposite orientation. The proof trace reaches the reorder
block's arithmetic and load-alias checks.

The deployed `getVoxel` region `0x2fe4:0x3000` starts on the nonzero
edge of the original 32-bit `ands`/branch pair. Those instructions establish
the proof precondition `1 ≤ x0 ≤ 0xffffffff`. The handwritten Lean lemma
connects the sum of extracted bits in the `cnt` model to the one-set-bit
test `x & (x - 1) == 0` for a nonzero 32-bit word. The replacement executes
five instructions per nonzero classification instead of seven. The
Cortex-A78AE llvm-mca 23 trace estimates about 14.0 → 4.0 cycles, with the
resource bound at 3.0 → 1.0. QEMU matched 4,194,432 classifications,
including the unchanged zero path and the unrestricted nonzero word case.

| Inlined operation | Library and region | Result |
| --- | --- | --- |
| `getVoxelColumn` marked check | `libvoxel_grid.so:0x31dc:0x3204` | proved in place, exit 0 |
| `getVoxelColumn` unknown check | `libvoxel_grid.so:0x3204:0x322c` | proved in place, exit 0 |
| `markVoxelInMap` column update and marked check | `liblayers.so:0x155f48:0x155f8c` | proved in place, exit 0 |
| `ClearVoxelInMap::operator()` marked check | `libvoxel_grid.so:0x28ac:0x28d8` | proved in place, exit 0 |
| `ClearVoxelInMap::operator()` unknown check | `libvoxel_grid.so:0x28d8:0x2908` | proved in place, exit 0 |
| `getVoxel` nonzero classification replacing the inlined `numBits` | `libvoxel_grid.so:0x2fe4:0x3000` | proved in place, exit 0 |

The earlier classifier-only patch at `0x2ff4:0x3000` retained the population
count. The two clear checks can be tested with
`python3 harness/run_voxel_threshold_diff.py ORIGINAL.so PATCHED.so --region clear-marked`
and the same command with `--region clear-unknown`.

The deployed `getVoxelColumn` loops count down from the threshold and exit
as soon as the remaining mask is zero. The unknown loop uses five
instructions instead of six on each continuing iteration. The marked
loop exits earlier when it consumes the last set bit. The proofs require
each incoming population mask to fit in 16 bits and cover every 32-bit
threshold, regardless of the register's high bits. Their loop cuts bound
the sum of the remaining mask and the original iteration count, which
excludes counter wraparound. QEMU matched 1,703,936 cases per loop, with
wide thresholds through `0xffffffff` and nonzero upper register bits.

On the same 1,696 recorded columns with unknown threshold 15, QEMU guest
instructions in the combined marked and unknown regions were:

| Marked threshold | Original library | Earlier deployed library | Both countdown loops | Reduction vs earlier deploy |
| --- | ---: | ---: | ---: | ---: |
| 0 | 58,028 | 58,028 | 50,230 | 13.44% |
| 1 | 79,266 | 78,691 | 68,355 | 13.13% |
| 4 | 160,198 | 161,813 | 136,107 | 15.89% |
| 16 | 165,094 | 166,859 | 140,211 | 15.97% |

Cortex-A78AE llvm-mca 23 estimates about two cycles per continuing iteration
for both loops. The unknown loop's resource bound is 1.2 → 1.0 cycles.

The three `updateWithMax` NEON variants matched 16,000 QEMU differential
cases each. The test covers partially overlapping buffers, both disjoint
buffer orders, empty windows and 65-cell rows. In 512 extracted merge
calls the original executed 623,588 guest instructions and the full NEON
candidate 156,901. These counts exclude the wrapper and its accessors.
Use `sh harness/run_merge_neon_diff.sh candidates/updateWithMax_neon.s`.

The full NEON candidate's Lean replay reached the 30-minute limit
(exit 124) during memory-alias and arithmetic side-condition checking.
The distributed layers library has four proved regions and the voxel library has six:

| Library | SHA-256 |
| --- | --- |
| `liblayers.so` | `6b0cda5f520dd5a1415ac8a514e161a5064cf30c208d87383c9ee7b884737bc7` |
| `libvoxel_grid.so` | `375d9ce29376862938dad5a3de2d740dd4dc14d42c41ecf8f3dfa66d4acb04fb` |

To reproduce the final voxel library, append the following patch triples to
the 3D Bresenham patch command:

```text
0x28ac 0x2c candidates/clear_voxel_marked_countdown.s
0x28d8 0x30 candidates/clear_voxel_unknown_countdown.s
0x2fe4 0x1c candidates/voxel_state_onehot.s
0x31dc 0x28 candidates/voxel_column_marked_countdown.s
0x3204 0x28 candidates/voxel_column_unknown_countdown.s
```

Use the five corresponding `start:end` intervals in the combined proof,
paired with the same stems under `certs/` and extension `.rel`. Pass
`--lemmas 0x2fe4:0x3000=lean/voxel_state_onehot.lem` with the combined proof.
Run `python3 harness/run_voxel_threshold_diff.py ORIGINAL.so PATCHED.so --region state-onehot`
for the classifier comparison. For the final layers library append `0x155f48 0x44 candidates/mark_voxel_indexed_countdown.s`
to the 2D Bresenham and inflation command and pair the proof region
`0x155f48:0x155f8c` with `certs/mark_voxel_indexed_countdown.rel`. To compare
the voxel stores and exit decisions, run
`python3 harness/run_voxel_threshold_diff.py ORIGINAL.so PATCHED.so --region mark-countdown`.

The one-sided and 65-cell diagnostic proofs also hit their limits, after
30 and 20 minutes respectively. In the one-sided case, disabling search
exposes the arithmetic obligations before the reorder block. Five checked
helper theorems in `lean/UpdateWithMaxBounds.lean` discharge the initial
32-bit mask bounds and the equality between the machine row width and the
non-wrapping index difference. The check then stops at the strict lower
bound for the rounded vector trip count. To reproduce this result from
the Nav2 benchmark directory:

```sh
sed '3i nosearch' certs/updateWithMax_neon_below.rel > /tmp/updateWithMax-neon-nosearch.rel
nocompiler equiv prove ORIGINAL.so:0xedb10:0xedb74 candidates/updateWithMax_neon_below.s \
  --new-segment --patched /tmp/updateWithMax-neon-below.so \
  --cert /tmp/updateWithMax-neon-nosearch.rel --lemmas certs/updateWithMax_neon_bounds.lem \
  --strategy path --infer rust
```

The [guarded count variant](candidates/updateWithMax_neon_guarded_count.s)
checks the trip-count bounds before entering the vector loop and counts
vector steps directly. It passed 16,000 differential cases. It passed the
earlier trip-count checks with search disabled, then reached an unresolved
pair of loop cuts. The guarded candidate executed 388,767 guest instructions
against 623,588 for the original over the first 512 calls (37.66% fewer).
These counts cover the merge functions. Its vector loop takes an estimated
3.02 Cortex-A78AE cycles per 16 cells with LLVM 23. Rust explanation
accepts the certificate. The guarded variant vectorizes only
when the layer is below the master buffer.

An eight-byte experiment matched 16,000 QEMU cases and executed 389,585
guest instructions over the same 512 calls. Its 260-byte body fits
existing executable padding at `0xfd7f0:0xfd8f4`. Native proof replay
reached a 180-second cap with the eight-byte visit shortcuts enabled.
A stack sample reached address canonicalization during per-cell value
agreement. The eight-byte variant remains unproved.

```sh
MERGE_PROFILE=1 sh harness/run_merge_neon_diff.sh candidates/updateWithMax_neon_guarded_count.s
```

The same command with `candidates/updateWithMax_neon.s` reproduces the
two-orientation candidate's 156,901 instructions.
The one-byte theorem `merge_byte_eq_neon` checks the scalar merge against
the wrapped add/max/sub operation for all byte pairs, including sentinel
255. The sampled full replay spends time on the reorder check's memory
range queries and on proving that different vector visits write to distinct
bytes. The standalone theorem `merge_visit_addresses_ne` proves the
distinct-address identity for a common base, including when address
addition wraps.

For the guarded block, 240 of the 256 cross-visit address pairs differ in
their low four bits. The other 16 use the same lane offset and differ by
16 times the rank difference. The applicable rank bounds were checked for
both visits. Each of the 16 stores also fits the shared output-interval
formula. Lean checks these local rules and retains its general solver for
other layouts. A sampled full replay still spent time searching for
equivalent read addresses. The five deployed scalar regions replayed
successfully with the updated checker.

The guarded vector endpoint has 65 read occurrences and 33 distinct read
addresses in each of its two explored paths. The checker shares address
choices and read-range decisions within an expression and shares choices
across byte-dependent path literals. A second guarded variant used
`[base, w1, uxtw]` for the three vector memory instructions. It matched all
16,000 QEMU cases and the existing 512-call instruction count. Rust accepted
both variants and made 1,836 refutation calls for the extended-index variant
versus 1,742 for the existing variant. The extended-index Lean replay
reached its 220-second diagnostic limit.

An observed alias query reduces to whether the two row bases are equal.
With an explicit distinct-base fact, the linear decision returns false for
that query without invoking the general search. The standalone theorem
`merge_guard_bases_ne` checks that the width and below-row pointer guards
imply this fact. The one-sided certificate includes
`fact ld(M2, x20 + 272) != x19` at the vector head and
`fact L x6 != x19` and `fact R x6 != x19` in the reorder block.
The existing guarded binary with those facts reduced Rust refutation calls
from 1,742 to 1,613. A variant with an explicit `cmp x6, x19` and
`b.eq .Lscalar` also matched all 16,000 QEMU cases.

On 24 arithmetic queries captured from this guarded replay, the updated
Lean search returned the same answers as the previous search, including
12 refutations. In the same host evaluator it took 40.806 s versus
92.060 s. It reuses the negated coefficients when finding matching
equalities and the best score when choosing an elimination variable.
Separately, 16 cutting-plane certificates emitted by Rust for captured
queries all passed Lean's certificate checker. The reorder proof also
checks a single address for byte loads and retains the eight-byte rule.
