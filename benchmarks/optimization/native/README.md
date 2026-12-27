# Native AArch64 timings

Measured on 2026-12-27.

See [Fast-CDR and TFLM](arrays.md) for package downloads, proof replay and native timings.

Run on Linux/AArch64 with Bash, GNU tools and GCC. Pick an available CPU.

```sh
taskset -c 4 benchmarks/optimization/native/run.sh
```

## Nav2 package check

**The roughly 8× result is specific to randomized costs.** Keeping every
(layer, master) pair and grouping the pairs by the original branch outcomes
reduced the speedup to 1.10×. The three Jazzy example maps gave 0.97–1.40×.
These are function timings on synthetic master grids, not navigation latency.

```sh
taskset -c 4 benchmarks/optimization/native/nav2.sh
benchmarks/optimization/native/nav2.sh --prove
```

These commands fetch the arm64 Debian packages into `$HOME/work/nav2`
(or `NAV2_WORK`), verify pinned hashes and extract without installing ROS.
The timer needs GCC, binutils, curl, zstd, dpkg-deb, Python, Clang and LLVM.
Linux perf branch counters are optional. The proof also needs the built
NoCompiler CLI and Lean project.

The [runner](nav2.sh) uses `ros-jazzy-nav2-costmap-2d` version
`1.3.14-1noble.20261213.053003`. The original 100 bytes match the earlier
assembly. Lean reported `region-proved` (L2) and `RelCheck.in_place` for
[0xedb10, 0xedb74) in the two actual shared libraries. SHA-256 values for
`libnav2_costmap_2d_core.so` were
`8eba939457d16a18c7e48dc5bc9742e38deedb595dd898a5ac1b2d2f2f0f1899`
before and `1b8535cbe7d531dd55a7c2877ab82ce484a79a6b102e33d699a146f10e7bdce2`
after patching. The previous November library results remain separate.

[The timing binary](nav2_bytes.S) embeds the exact 224 bytes of each
updateWithMax function and the two package accessors. Branches at the PLT
slots connect the accessors directly. The [harness](nav2_audit.c) uses
minimal objects with the package field offsets. It checks both outputs
against a C reference, varies the random seed each trial and alternates
order. Each invocation measures 41 pairs after three warmups. The table
shows medians across five CPU 4 invocations, including the range of the
five median speedups. User-mode branch misses per 1,000 cells include
the clock reads. No data generation or reset is timed.

| Layer / master | Speedup | Range | Misses before | Misses after |
|---|---:|---:|---:|---:|
| Random mixed | 7.970 | 7.914–8.008 | 593.32 | 2.09 |
| Same pairs grouped | 1.100 | 1.099–1.102 | 2.79 | 2.08 |
| 5% lethal, rest free / free | 2.001 | 1.995–2.013 | 57.86 | 2.04 |
| Random, already merged | 3.844 | 3.835–3.861 | 224.88 | 2.08 |
| All lethal / free | 0.975 | 0.973–0.977 | 2.02 | 1.99 |
| tb3_sandbox / free | 1.335 | 1.333–1.336 | 5.04 | 2.63 |
| tb3_sandbox / unknown | 1.300 | 1.299–1.300 | 4.34 | 2.64 |
| depot / free | 1.386 | 1.386–1.387 | 15.16 | 1.68 |
| depot / unknown | 0.974 | 0.973–0.974 | 1.68 | 1.68 |
| warehouse / free | 1.399 | 1.389–1.409 | 9.50 | 1.00 |
| warehouse / unknown | 1.101 | 1.088–1.105 | 6.69 | 1.00 |

The first five cases use 512 × 320 grids. Random mixed uses 20% unknown
layer and 1/7 unknown master cells with other costs uniform in 0–254.
The last six use complete PGM files from `ros-jazzy-nav2-bringup`
`1.3.14-1noble.20261215.204714` and their YAML thresholds to make
free (0), lethal (254) and unknown (255) cells. No live sensor data,
inflation or planner was involved.

## Replacements selected after timing

The same synthetic inputs and measurement procedure were used for both rounds.
Each column compares the selected candidate with the original in its own run.
The first round used scalar_index, lerp and color v5. Each of the previously
slower cases beat the original in all five reruns. Random child presence still
has a wide range and gives no clear speedup.

| Case | First speedup | Revised speedup |
|---|---:|---:|
| Nav2 Max, mixed | 0.924 | 7.943 |
| Nav2 Max, zero layer | 0.946 | 3.153 |
| GStreamer resample | 0.949 | 1.168 |
| OctoMap 8 children | 0.906 | 1.059 |
| OctoMap 4 children | 0.894 | 1.071 |
| OctoMap random | 1.007 | 1.044 |

Run [check.sh](check.sh) for the independent tests and [prove.sh](prove.sh)
to replay the Lean proofs from the repository root. The latter uses the release
NoCompiler CLI, the built Lean project, Python 3, Clang, LLD and LLVM tools
(including llvm-readelf and llvm-objcopy) on AArch64 Linux.

```sh
benchmarks/optimization/native/check.sh
benchmarks/optimization/native/prove.sh
```

- **Nav2** uses [csel](../nav2/candidates/updateWithMax_csel.s) in the same
  100-byte slot. The [lemmas](../nav2/lean/UpdateWithMaxCsel.lean) show that
  the branch and selection flags agree and storing a loaded byte preserves
  its value. The region requires the costmap pointer field outside the
  4 GiB master index range. Use ordinary writable, exclusively accessed grids.
  This version reads and writes even skipped master cells. The proof compares
  final memory, without comparing access traces or concurrent behavior.
  See the [Jazzy package check](#nav2-package-check) for the deployed proof.
- **GStreamer** uses [two indexed loads](../gstreamer/candidates/resample_h_2tap_1u8_lq_indexed.s).
  The second base is set to source + 1 once. Both addresses use the same
  signed index. The filter keeps the original integer formula and byte order.
  The [certificate](../gstreamer/certs/resample_h_2tap_1u8_lq_indexed.rel)
  tracks the second base across iterations. 10,000 trials with wrapping
  fixed-point positions, signed offsets and lengths from −1 to 1,024 matched.
- **OctoMap** [v6](../octomap/candidates/getAverageChildColor_v6.s)
  loads pairs of child pointers and moves the remaining white tests off
  the common path when red differs from 255. Eight colored children use
  shifts. Other nonzero counts use three independent divides.
  The [packing lemma](../octomap/lean/ColorEight.lean) handles the eight-child
  case for arbitrary channel sums at the cut.

GStreamer and OctoMap returned `proved` for function equivalence on the
assembly pairs. These proofs cover terminating executions under the checker
model. They use native decision procedures. The function proofs for these two libraries do not bind upstream shared-library hashes. [RESULTS.md](../RESULTS.md)
retains the previous library artifacts and their proof commands.

## Input sensitivity

A second series of five runs added three uniform Nav2 workloads at the end
of the harness. These exercise predictable branches. The branchless merge
lost about 2% when every cell needed a write. The large mixed-grid gain
does not generalize to this input.

| Max inputs | Original ns/cell | Candidate ns/cell | Speedup | Range |
|---|---:|---:|---:|---:|
| Layer 255, mixed master | 0.616 | 0.518 | 1.189 | 1.182–1.199 |
| Both grids 0 | 0.617 | 0.520 | 1.196 | 1.183–1.200 |
| Layer 254, master 0 | 0.507 | 0.518 | 0.983 | 0.974–0.988 |

In that series mixed Max reached 7.883×, zero-layer Max 3.144×,
resampling 1.169× and OctoMap 1.065× (8) and 1.067× (4).
Random OctoMap fell to 0.945× (0.899–1.063). This series ran alongside
proof replay. One unrelated matrix run had an outlying 15.982× ratio
(the other four were 1.178–1.196×). The table below uses the first series.

## Kernel measurements

Host at revision `4078eed16` plus this harness, Qualcomm part 0x001,
WSL2 Linux 6.6.87.2, guest CPU 4. Host scheduling and frequency were uncontrolled.
The harness links 64-byte-aligned assembly functions and times them with
`CLOCK_MONOTONIC_RAW`. It alternates order for 24 pairs after two warmups,
restores inputs outside the timer and compares full output buffers after
each pair. All comparisons passed. The speedup is original time divided by
candidate time, so **below 1 means slower**. Each invocation prints medians
and the middle half of paired ratios. The table gives the median of each
column over five invocations and the range of their speedup medians.
Separately aggregated time medians need not yield the paired ratio.

| Kernel | Original ns | Candidate ns | Speedup | Range |
|---|---:|---:|---:|---:|
| updateWithMax | 4.292 | 0.520 | 7.943 | 7.938–8.146 |
| updateWithMaxWithoutUnknownOverwrite | 3.895 | 3.842 | 1.013 | 1.003–1.024 |
| updateWithOverwrite | 1.614 | 1.454 | 1.103 | 1.100–1.113 |
| updateWithAddition | 2.569 | 2.355 | 1.072 | 1.063–1.084 |
| updateWithTrueOverwrite | 0.315 | 0.317 | 0.999 | 0.999–1.000 |
| Max zero layer | 1.633 | 0.511 | 3.153 | 3.143–3.172 |
| Overwrite zero layer | 0.365 | 0.348 | 1.026 | 1.007–1.035 |
| matrix | 1.117 | 0.864 | 1.172 | 1.166–1.185 |
| chroma8 | 0.805 | 0.697 | 1.169 | 1.159–1.173 |
| chroma16 | 0.887 | 0.758 | 1.149 | 1.136–1.162 |
| resample | 0.968 | 0.829 | 1.168 | 1.161–1.185 |
| unpack | 2.343 | 2.312 | 1.100 | 1.075–1.101 |
| mixer 1->2 | 1.610 | 1.047 | 1.568 | 1.551–1.574 |
| mixer 2->1 | 1.915 | 1.796 | 1.065 | 1.063–1.076 |
| minmax per tile | 6.073 | 1.712 | 3.815 | 3.691–3.840 |
| color hot 8 | 4.943 | 4.450 | 1.061 | 1.046–1.072 |
| color 8 | 5.019 | 4.807 | 1.059 | 1.038–1.080 |
| color hot 4 | 3.606 | 3.314 | 1.091 | 1.074–1.102 |
| color 4 | 3.732 | 3.436 | 1.071 | 1.051–1.092 |
| color random | 25.162 | 24.777 | 1.044 | 0.947–1.133 |

- Nav2 times are per cell on a 512 × 320 grid. The first five rows use
  random bytes with 255 forced on about 20% of layer and 14% of master cells.
  The next two set the layer to zero. The original accessors use the
  [merge harness](../nav2/harness/merge_diff.c) layout. The Max candidate
  is csel. The other four use hoist. The separate merge harness
  produced matching hashes over 2,000 cases per function.
- GStreamer video times are per pixel, 128 rows of 1,280 pixels, synthetic
  lookup tables, 2× horizontal resampling and I420_10LE unpack with flags 0.
  Audio is per output sample on 163,840 frames of interleaved S16.
  [run.sh](run.sh) lists the exact candidates. These isolated measurements
  omit pipeline setup, dispatch and ORC.
- AprilTag times are per 4 × 4 tile on 1,280 × 128 grayscale input.
- OctoMap times are per call with the first 4 or 8 children present on one
  repeated node (hot) or 4,096 nodes in sequence. Random gives each child
  a 50% chance of being present. The separate differential harness passed
  1,000,000 cases with v6.

The two missing full originals were extracted with
[extract.py](../apriltag/scripts/extract.py) and checked against the local
machine code after reassembly. Both used Zig 0.16.0 targeting
`aarch64-linux-gnu.2.28`.

- [tag.s](tag.s) comes from AprilTag v3.4.5, `do_minmax_task` at 0x23b5c,
  460 bytes, SHA-256 `4fc9efeff9faea99b3a0e49a2f0099513907f33b93cdec8e301d1bfd66b05a1c`.
- [mix.s](mix.s) comes from gst-plugins-base 1.28.10,
  `gst-libs/gst/audio/audio-channel-mixer.c`. The interleaved S16
  `DEFINE_INTEGER_MIX_FUNC` and data accessors were compiled in isolation
  with the matching struct offsets, precision 10, signed 16-bit clamp,
  `-O2 -fPIC -fno-strict-aliasing`. The 324-byte function matches the
  recorded hot paths. SHA-256 `ad809fba45c3e04405b010ac26847d2100e10e0389addbbaf4394cd490ea034e`.
  Identity with the entire released audio function was not verified.

## AprilTag detector

The detector's own timer covers detection through cleanup. The demo used
tag36h11, one thread and decimation 2. For each of 20 alternating pairs
we discarded 10 warmup frames and took the median of 100 frames per build.
The same test photo was used repeatedly. Both libraries passed the three
upstream detection tests. Detection histograms and quad counts agreed.
The middle half of ratios spans 1 at both sizes, so the whole-detector
gain remains uncertain.

| Input | Tags | Original ms | Patched ms | Paired speedup | Q1–Q3 | Faster pairs |
|---|---:|---:|---:|---:|---:|---:|
| 1280 × 720 | 12 | 7.576 | 7.411 | 1.016 | 0.971–1.057 | 12/20 |
| 640 × 480 | 7 | 2.767 | 2.713 | 1.026 | 0.991–1.078 | 13/20 |

Reproduce with Zig 0.16.0, CMake, Ninja, Clang, LLVM tools and ImageMagick.
The local library hashes differ from the files used for the published proofs.
No proof was rerun. Local SHA-256 before and after patching were
`38a47355fe6cceb157dc41677240f9d71c62645a42695c4afedf7281c7b8f1a7` and
`c7dddd94bc3b3ca232457f9d0878a17352a2370d3ce920f038ccd0bdf9471144`.

```sh
base=$PWD/benchmarks/optimization
work=$(mktemp -d)
sh "$base/apriltag/scripts/build.sh" "$work"
cd "$work"
mkdir patch
nm -S build/libapriltag.so | grep '0000000000023b5c 00000000000001cc T do_minmax_task$' || exit 1
python3 "$base/apriltag/scripts/patch.py" build/libapriltag.so patch/libapriltag.so.3 \
  0x23b5c 0x1cc "$base/apriltag/candidates/do_minmax_task_tree.s"
convert src/test/data/33369*.jpg -resize '1280x720^' -gravity center -extent 1280x720 \
  -colorspace gray -depth 8 pgm:k720.pnm
convert k720.pnm -resize '640x480!' pgm:k480.pnm
taskset -c 4 python3 "$base/native/detector.py"
```
