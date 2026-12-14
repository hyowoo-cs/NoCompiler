# Optimized and proved functions

Functions of released libraries and programs, replaced in the binary by a faster hand-written version
and proved equivalent to the original. Each row links to its directory, which has the command, the
certificate, the tests and the patched file's sha256. [RESULTS.md](RESULTS.md) has the hashes of the AArch64
library rows.

| Library | Genre | Function | Arch | Size (insns) | Original | Optimized | Gain | Edit distance | Precondition | Proof |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| TFLM person detection | ML inference | `MultiplyByQuantizedMultiplier` | RV64GC | 35 → 35 | 107.5 M | 105.0 M insns/inference ᵠ | 2.3 % (whole program) | 34 | x, m ∈ int32, s ∈ [−31, 31] | [whole program](person/README.md) |
| AprilTag 3.4.5 | computer vision | `do_minmax_task` | AArch64 NEON | 115 → 55 | 19.52 | 9.02 cyc/tile | 53.8 % | 86 | none | [in place](apriltag/README.md) |
| OctoMap 2.0.1 | robotics | `ColorOcTreeNode::getAverageChildColor` | AArch64 | 152 → 152 | 61 | 29 cyc/call | 52.5 % | 59 | none | [in place](octomap/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMax` | AArch64 | 25 → 25 ˡ | 2.01 | 1.67 cyc/cell | 16.9 % | 8 | rows disjoint | [in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMaxWithoutUnknownOverwrite` | AArch64 | 26 → 26 ˡ | 2.01 | 1.67 cyc/cell | 16.9 % | 13 | rows disjoint | [in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithOverwrite` | AArch64 | 20 → 20 ˡ | 1.68 | 1.51 cyc/cell | 10.1 % | 7 | rows disjoint | [in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithAddition` | AArch64 | 32 → 32 ˡ | 3.51 | 3.34 cyc/cell | 4.8 % | 8 | rows disjoint | [in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithTrueOverwrite` | AArch64 | 19 → 19 ˡ | 2.01 | 2.01 cyc/cell | 0 % (bound 1.8 → 1.6) | 8 | rows disjoint | [in place](nav2/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_converter_matrix8_table` | AArch64 | 28 → 28 | 13.01 | 5.01 cyc/pixel | 61.5 % | 9 | row and table pointers disjoint | [in place](gstreamer/README.md) |
| GStreamer audio 1.28.10 | multimedia | `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` | AArch64 | 81 → 81 | 7.52 | 5.02 cyc/sample | 33.2 % | 32 | none | [in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `unpack_I420_10LE` | AArch64 | 77 → 77 | 9.01 | 8.01 cyc/iter | 11.1 % | 26 | none | [in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u8` | AArch64 | 39 → 36 | 8.01 | 7.51 cyc/iter | 6.2 % | 21 | none | [in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u16` | AArch64 | 39 → 36 | 8.01 | 7.51 cyc/iter | 6.2 % | 22 | none | [in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `_backup_video_orc_resample_h_2tap_1u8_lq` | AArch64 | 22 → 21 | 3.01 | 3.01 cyc/iter | 0 % (bound 3.0 → 2.8) | 6 | none | [in place](gstreamer/README.md) |
| Info-ZIP unzip 6.0 | compression | `crc32` | AArch64 + CRC32 | 73 → 29 | 56.0 | 1.0 cyc/8 bytes ⁿ | 98.2 % | 50 | the table is the CRC-32 table; the saved return address is outside both regions | [hand-written relational proof](unzip/README.md) |
| NoCompiler's own checker | compiler / tooling | `instDecidableEqTm.decEq` | AArch64 | 104 → 16 ʳ | 95,788 | 77,381 insns ᵠ | 19.2 % | 96 | none | [whole function, in place](nocompiler-self/README.md) |
| NoCompiler's own checker | compiler / tooling | six `ctorIdx` (`ROp`, `RWOp`, `UOp`, boxed and unboxed) | AArch64 | 30–69 → 7 | 5.3–5.9 | 7 insns/call ᵠ | slower (no jump table) | 29–67 | none | [in place, one library](nocompiler-self/README.md) |

- **Cycles** are llvm-mca estimates for Cortex-A78AE on the loop or call the README names, unless marked:
  ᵠ executed instructions under qemu; ⁿ llvm-mca for Neoverse V2. "bound" is llvm-mca's resource bound
  when the estimate does not change.
- **Size** is original → optimized instructions of the whole function, except ˡ the replaced loop region
  of the function and ʳ the replaced constructor-test region (the proof covers the whole function).
  Padding (`udf`) that fills the original's slot is not counted.
- **Edit distance** is the instruction-level Levenshtein distance between the original (disassembled from
  the released binary) and the optimized version (assembled), with branch targets masked.
- **Precondition** is the assumption on the inputs that the theorem needs. Every in-place proof also
  assumes that each file's code is loaded at its link-time addresses. decEq's adds its call ABI and frame
  hypotheses (see its README).
- **Proof**: "in place" means `RelCheck.deployed_equiv` (the function in the two files is equivalent) and
  `RelCheck.in_place` (outside the replaced region the two files have the same bytes and headers).

Not proved yet (candidates and the reason, in each README): OctoMap `isNodeCollapsible`,
`getMaxChildLogOdds`, `computeRayKeys`; AprilTag's `uminv`/`umaxv` variant; Nav2 `updateWithMax` NEON;
CMSIS-NN `arm_depthwise_conv_3x3_s8` and `arm_nn_mat_mult_nt_t_s8` on AArch64; TFLM `kf_work`, `MaxAbs16`;
person detection `ConvPerChannel`; OpenCV `vlineSmooth3N121_u8`, `PyrDownVecV_u8`, `cornerScore16`.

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
