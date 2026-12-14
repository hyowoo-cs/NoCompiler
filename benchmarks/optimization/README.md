# Optimized and proved functions

Functions of released libraries and programs, replaced in the binary by a faster hand-written version
and proved equivalent to the original in Lean. Each row links to its directory, with the command, the
certificate, the tests and the patched file's sha256 ([RESULTS.md](RESULTS.md) has the hashes of the AArch64
library rows).

| Library | Genre | Function | Arch | Original | Optimized | Gain | Edit distance | Precondition | Hand-written Lean (lines) | Theorem |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| TFLM person detection | ML inference | `MultiplyByQuantizedMultiplier` | RV64GC | 107.5 M ᵠ | 105.0 M ᵠ | 2.3 % (whole program) | 34 | x, m are int32 and s ∈ [−31, 31] | 226 (12 goals) + 598 (composition) | [whole program](person/README.md) |
| AprilTag 3.4.5 | computer vision | `do_minmax_task` | AArch64 NEON | 19.52 | 9.02 | 53.8 % | 86 | none | 0 | [function, in place](apriltag/README.md) |
| OctoMap 2.0.1 | robotics | `ColorOcTreeNode::getAverageChildColor` | AArch64 | 61 | 29 | 52.5 % | 59 | none | 48 (1 lemma) | [function, in place](octomap/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMax` ˡ | AArch64 | 2.01 | 1.67 | 16.9 % | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMaxWithoutUnknownOverwrite` ˡ | AArch64 | 2.01 | 1.67 | 16.9 % | 13 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithOverwrite` ˡ | AArch64 | 1.68 | 1.51 | 10.1 % | 7 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithAddition` ˡ | AArch64 | 3.51 | 3.34 | 4.8 % | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithTrueOverwrite` ˡ | AArch64 | 2.01 | 2.01 | 0 % (bound 1.8 → 1.6) | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_converter_matrix8_table` | AArch64 | 13.01 | 5.01 | 61.5 % | 9 | the row does not overlap the table pointers | 0 | [function, in place](gstreamer/README.md) |
| GStreamer audio 1.28.10 | multimedia | `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` | AArch64 | 7.52 | 5.02 | 33.2 % | 32 | none | 1 goal, closed by `bv_decide` | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `unpack_I420_10LE` | AArch64 | 9.01 | 8.01 | 11.1 % | 26 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u8` | AArch64 | 8.01 | 7.51 | 6.2 % | 21 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u16` | AArch64 | 8.01 | 7.51 | 6.2 % | 22 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `_backup_video_orc_resample_h_2tap_1u8_lq` | AArch64 | 3.01 | 3.01 | 0 % (bound 3.0 → 2.8) | 6 | none | 0 | [function, in place](gstreamer/README.md) |
| Info-ZIP unzip 6.0 | compression | `crc32` | AArch64 + CRC32 | 56.0 ⁿ | 1.0 ⁿ | 98.2 % | 50 | the table is the CRC-32 table; the saved return address is outside both regions | 2,172 (the whole proof) | [function, in place](unzip/README.md) |
| NoCompiler's own checker | compiler / tooling | `instDecidableEqTm.decEq` ʳ | AArch64 | 95,788 ᵠ | 77,381 ᵠ | 19.2 % | 96 | none | 0 | [function, in place](nocompiler-self/README.md) |
| NoCompiler's own checker | compiler / tooling | six `ctorIdx` (`ROp`, `RWOp`, `UOp`, boxed and unboxed) | AArch64 | 5.3–5.9 ᵠ | 7 ᵠ | slower (no jump table) | 29–67 | none | 0 | [functions, in place, one library](nocompiler-self/README.md) |

How to read it:

- **Original / Optimized**: llvm-mca's cycle estimate for Cortex-A78AE on the hot loop or call (each
  README says which), unless marked: ᵠ instructions executed under qemu, ⁿ llvm-mca for Neoverse V2.
  "bound" is llvm-mca's resource bound, when the estimate itself does not move.
- **Edit distance**: how many instructions were inserted, deleted or replaced (Levenshtein distance over the
  instruction sequences, original disassembled from the released binary, branch targets ignored). ˡ only
  the function's inner loop was replaced; ʳ only decEq's constructor test was replaced (the proof still
  covers the whole function).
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
  Every theorem also assumes the files' code is loaded at its link-time addresses.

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
