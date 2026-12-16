# Optimized and proved functions

Functions of released libraries and programs, replaced in the binary by a faster hand-written version
and proved equivalent to the original in Lean. Each row links to its directory, with the command, the
certificate, the tests and the patched file's sha256 ([RESULTS.md](RESULTS.md) has the hashes of the AArch64
library rows).

| Library | Genre | Function | Arch | Gain | Edit distance | Precondition | Hand-written Lean (lines) | Theorem |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| TFLM person detection | ML inference | `MultiplyByQuantizedMultiplier` | RV64GC | 2.3 % (whole program) ᵠ | 34 | x, m are int32 and s ∈ [−31, 31] | 226 (12 goals) + 598 (composition) | [whole program](person/README.md) |
| CMSIS-NN v8.0.0 | ML inference | `arm_q7_to_q15_with_offset` | Cortex-M7 (Thumb-2 DSP) | 11.1 % ᵐ | 12 | none | 182 (7 goals) | [function, in place](cmsis-nn/cortex-m/README.md) |
| AprilTag 3.4.5 | computer vision | `do_minmax_task` | AArch64 NEON | 53.8 % | 86 | none | 0 | [function, in place](apriltag/README.md) |
| OctoMap 2.0.1 | robotics | `ColorOcTreeNode::getAverageChildColor` | AArch64 | 52.5 % | 59 | none | 48 (1 lemma) | [function, in place](octomap/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMax` ˡ | AArch64 | 16.80 % ᵠ | 13 | costmap pointer field disjoint from the master output | 0 | [loop region, in place](nav2/README.md#one-library-with-all-five-merges) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMaxWithoutUnknownOverwrite` ˡ | AArch64 | 16.9 % | 13 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithOverwrite` ˡ | AArch64 | 10.1 % | 7 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithAddition` ˡ | AArch64 | 4.8 % | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithTrueOverwrite` ˡ | AArch64 | 0 % (bound 1.8 → 1.6) | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_converter_matrix8_table` | AArch64 | 61.5 % | 9 | the row does not overlap the table pointers | 0 | [function, in place](gstreamer/README.md) |
| GStreamer audio 1.28.10 | multimedia | `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` | AArch64 | 33.2 % | 32 | none | 1 goal, closed by `bv_decide` | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `unpack_I420_10LE` | AArch64 | 11.1 % | 26 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u8` | AArch64 | 6.2 % | 21 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u16` | AArch64 | 6.2 % | 22 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `_backup_video_orc_resample_h_2tap_1u8_lq` | AArch64 | 0 % (bound 3.0 → 2.8) | 6 | none | 0 | [function, in place](gstreamer/README.md) |
| Info-ZIP unzip 6.0 | compression | `crc32` | AArch64 + CRC32 | 98.2 % ⁿ | 50 | the table is the CRC-32 table; the saved return address is outside both regions | 2,172 (the whole proof) | [function, in place](unzip/README.md) |
| NoCompiler's own checker | compiler / tooling | `instDecidableEqTm.decEq` ʳ | AArch64 | 19.2 % ᵠ | 96 | none | 0 | [function, in place](nocompiler-self/README.md) |
| NoCompiler's own checker | compiler / tooling | six `ctorIdx` (`ROp`, `RWOp`, `UOp`, boxed and unboxed) | AArch64 | slower (no jump table) ᵠ | 29–67 | none | 0 | [functions, in place, one library](nocompiler-self/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `bresenham2D` ˡ | AArch64 | +1.50 cycles/iteration ᵃ | 5 / 6 | none | 0 | [two regions, in place](nav2/README.md#bresenham-steps) |
| Nav2 voxel_grid (Jazzy) | robotics | `bresenham3D` ˡ | AArch64 | +0.25 cycles/correction ᵃ | 5 | 32-bit column index | 0 | [region, in place](nav2/README.md#bresenham-steps) |
| Fast-CDR 2.2.8 | serialization | `serialize_array(const int16_t*)` ˡ | AArch64 | 25.0 % ᵃ | 8 | source, destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| Fast-CDR 2.2.8 | serialization | `serialize_array(const int32_t*)` ˡ | AArch64 | 42.8 % ᵃ | 15 | source, destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| Fast-CDR 2.2.8 | serialization | `deserialize_array(int16_t*)` ˡ | AArch64 | 0 % ᵃ | 3 | destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| Fast-CDR 2.2.8 | serialization | `deserialize_array(int32_t*)` ˡ | AArch64 | 42.8 % ᵃ | 18 | source, destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| GStreamer video 1.28.10 | multimedia | `unpack_I422_10LE` | AArch64 | 11.1 % ᵃ | 25 | none | 0 | [function, in place](gstreamer/README.md#additional-aarch64-kernels) |
| GStreamer video 1.28.10 | multimedia | `pack_BGR` ˡ | AArch64 | 3.10 % ᵠ | 6 | none | 0 | [scalar tail, in place](gstreamer/README.md#bgr-scalar-tails) |
| GStreamer video 1.28.10 | multimedia | `unpack_BGR` ˡ | AArch64 | 3.58 % ᵠ | 7 | none | 0 | [scalar tail, in place](gstreamer/README.md#bgr-scalar-tails) |
| GStreamer video 1.28.10 | multimedia | `unpack_BGR` ˡ | AArch64 | 0.50 % ᵠ | 6 | none | 458 | [eight-pixel SIMD loop, in place](gstreamer/README.md#bgr-simd-loops) |
| GStreamer video 1.28.10 | multimedia | `unpack_BGR` ˡ | AArch64 | 1.61 % vs the previous delivery ᵠ | 5 | none | 452 | [sixteen-pixel SIMD loop, in place](gstreamer/README.md#bgr-simd-loops) |
| GStreamer video 1.28.10 | multimedia | `pack_RGB` ˡ | AArch64 | 13.32 % ᵠ | 13 | six TBL masks in v0–v5 | 893 | [sixteen-pixel SIMD loop, in place](gstreamer/README.md#rgb-16-pixel-packing-loop) |
| GStreamer video 1.28.10 | multimedia | `pack_BGR` ˡ | AArch64 | 10.27 % vs the previous delivery ᵠ | 13 | six TBL masks in v0–v5 | 923 | [sixteen-pixel SIMD loop, in place](gstreamer/README.md#bgr-16-pixel-packing-loop) |
| GStreamer video 1.28.10 | multimedia | `pack_BGR` ˡ | AArch64 | 0.51 % vs the previous delivery ᵠ | 5 | none | 507 | [eight-pixel SIMD remainder, in place](gstreamer/README.md#bgr-8-pixel-packing-remainder) |
| GStreamer video 1.28.10 | multimedia | `unpack_GRAY16_LE` ˡ | AArch64 | 3.15 % ᵠ | 5 | none | 0 | [scalar tail, in place](gstreamer/README.md#additional-aarch64-kernels) |
| GStreamer codecparsers 1.28.10 | multimedia | `nal_reader_get_ue` ˡ | AArch64 | 12.93 % ᵠ | 5 per region | 1–8 pending bits; low word of `x22` is 9 on the loop path | 155 | [two regions, in place](gstreamer/README.md#codecparser-exp-golomb-bit-extraction) |
| GStreamer base 1.28.10 | multimedia | `gst_byte_reader_masked_scan_uint32` ˡ | AArch64 | 16.1 % ᵃ | 9 | window base equals the original load pointer | 0 | [region, in place](gstreamer/README.md#additional-aarch64-kernels) |
| Nav2 costmap_2d (Jazzy) | robotics | `InflationLayer::updateCosts` ˡ | AArch64 | 33.3 % ᵃ | 1 | none | 0 | [region, in place](nav2/README.md#costmap-downsampling-and-inflation) |
| Nav2 SMAC planner (Jazzy) | robotics | `CostmapDownsampler::setCostOfCell` ˡ | AArch64 | 50.0 % ᵃ | 3 per path | 8-bit accumulator | 0 | [two regions, in place](nav2/README.md#costmap-downsampling-and-inflation) |
| GStreamer video 1.28.10 | multimedia | `pack_I420_10LE` ˡ | AArch64 | 19.9 % ᵃ | 5 | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `pack_P010_10LE` ˡ | AArch64 | 19.9 % ᵃ | 5 | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `unpack_P010_10LE` ˡ | AArch64 | 33.0 % ᵃ | 4 | zero-extended low halfwords | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `pack_NV12_10LE40` ˡ | AArch64 | +1.00 cycles/store pair ᵃ | 2 per region | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `unpack_NV12_10LE40` ˡ | AArch64 | 33.0 % ᵃ | 2 | zero-extended alpha | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `pack_v210` ˡ | AArch64 | +1.00 cycles/store pair ᵃ | 2 | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `unpack_v210` ˡ | AArch64 | 0 % (bound 2.0 → 1.2) ᵃ | 4 | zero-extended alpha | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| Nav2 voxel_grid (Jazzy) | robotics | `getVoxelColumn` ˡ | AArch64 | 13.1–16.0 % vs the earlier deployed library ᵠ | 8 / 4 | 16-bit masks | 0 | [marked and unknown loops, in place](nav2/README.md#additional-voxel-candidates) |
| Nav2 costmap_2d (Jazzy) | robotics | `markVoxelInMap` ˡ | AArch64 | 0–13.5 % vs the earlier deployed library ᵠ | 10 | threshold at most 16; initial count 1 | 0 | [region, in place](nav2/README.md#additional-voxel-candidates) |
| Nav2 voxel_grid (Jazzy) | robotics | `ClearVoxelInMap::operator() / clearVoxelLineInMap` ˡ | AArch64 | 12.9–15.8 % vs the earlier deployed library ᵠ | 8 / 8 | 16-bit marked mask | 0 | [marked and unknown loops, in place](nav2/README.md#additional-voxel-candidates) |
| Nav2 voxel_grid (Jazzy) | robotics | `getVoxel (nonzero-cell classification)` ˡ | AArch64 | 71.4 % ᵃ | 6 | nonzero 32-bit masked cell | 135 | [region, in place](nav2/README.md#additional-voxel-candidates) |

How to read it:

- **Gain**: the reduction in llvm-mca's cycle estimate for Cortex-A78AE on the hot loop or call (each
  README says which, with the numbers), unless marked: ᵠ instructions executed under qemu, ⁿ llvm-mca for
  Neoverse V2, ᵐ llvm-mca for Cortex-M7 (per 4 bytes), ᵃ llvm-mca 23 for Cortex-A78AE. "bound" is llvm-mca's resource bound, when the estimate itself does not move.
- **Edit distance**: how many instructions were inserted, deleted or replaced (Levenshtein distance over the
  instruction sequences, original disassembled from the released binary, branch targets ignored).
  ˡ the proof covers a region within the function; ʳ only decEq's constructor test was replaced
  (the proof still covers the whole function).
- **Precondition**: what the theorem assumes about the inputs. "The rows do not overlap": the input and
  output arrays are separate in memory. "none": the two versions agree on every input.
- **Hand-written Lean**: lines of Lean proof written by hand. 0 means the tool checked everything by
  itself. OctoMap and the mixer needed a lemma (or a goal) the checker could not decide on its own,
  given to it with `--lemmas`. Person's 12 goals are such lemmas, and its other 598 lines put the whole-program theorem
  together. unzip's crc32 was proved entirely by hand, without the checker.
- **Theorem**, from weaker to stronger:
  - *function, in place*: the optimized function returns the same results as the original on every
    input that meets the precondition, and the two library files are identical outside the replaced
    bytes. So a program that loads the patched library computes what it computed before.
  - *whole program*: the same, stated for the program itself: every run of the original executable,
    from start to exit under Linux, is matched by a run of the patched one with the same results.
  Every theorem also assumes the files' code is loaded at its link-time addresses; q7_to_q15's also
  that a store through a base other than sp misses its 20-byte stack frame.

Not proved yet (candidates and the reason, in each README): OctoMap `isNodeCollapsible`,
`getMaxChildLogOdds`, `computeRayKeys`; AprilTag's `uminv`/`umaxv` variant;
Nav2 [`updateWithMax` NEON and SIMD marked-threshold candidates](nav2/README.md);
GStreamer [the `unpack_GRAY16_LE` SIMD loop](gstreamer/README.md);
CMSIS-NN `arm_depthwise_conv_3x3_s8` and `arm_nn_mat_mult_nt_t_s8` on AArch64; TFLM `kf_work`, `MaxAbs16`;
person detection `ConvPerChannel`; OpenCV `vlineSmooth3N121_u8`, `PyrDownVecV_u8`, `cornerScore16`.

See [AArch64 shared-library proof coverage](aarch64-shared-libraries.md) for the
installed ELF files and the scope of each proved region.

## Animations

[scripts/explain_gif.py](scripts/explain_gif.py) draws a rewrite as an animated GIF, the original and the
candidate side by side (needs Pillow and the DejaVu fonts):

```sh
# straight from two assembly files: removed and added instructions highlighted, the edit distance at the end
python3 scripts/explain_gif.py diff gstreamer/orig/video_converter_matrix8_table.s \
  gstreamer/candidates/video_converter_matrix8_table_hoist2.s matrix8.gif \
  --title "video_converter_matrix8_table: −61% cycles/pixel" --subtitle "libgstvideo 1.28.10, AArch64"

# a hand-written walkthrough (as nocompiler-self/deceq.gif)
python3 scripts/explain_gif.py spec nocompiler-self/deceq_gif.json deceq.gif
```

`diff --dump-spec FILE` writes the generated walkthrough as a spec, to add captions and register values
by hand.
