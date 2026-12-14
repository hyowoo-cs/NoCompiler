# CMSIS-NN on Cortex-M7 (Thumb-2, in place) — work in progress

- Image: `build.sh ~/work/tflm/cmsis-nn OUT` — CMSIS-NN v8.0.0 (13c97dbb), the 114 integer sources,
  clang 23.1.6 `--target=thumbv7em-none-eabihf -mcpu=cortex-m7 -mfloat-abi=hard -mfpu=fpv5-d16 -O3`
  (ARM_MATH_DSP), one static ET_EXEC (`support/m7.ld`, flash 0x08000000). sha256
  `53068bf825de510009576cb1869c2272daf5df4165a80395fcabe3bcf9032df5`.
- Candidates are written in place (`scripts/patch_inplace.py`) and proved with
  `nocompiler equiv prove ORIG.elf:F PATCHED.elf:F --in-place --cert certs/F.rel`.
- Status (2026-12-14 19:00; stopped; neither kernel proved end to end):
  - `arm_q7_to_q15_with_offset`: candidate 9 instead of 11 instructions per 4 bytes,
    `certs/q7_to_q15.rel` (frame 20; a loop cut and a tail cut; the saved lr as a slot so the final
    `pop {…, pc}` returns). Stage 1 and Stage 2 were accepted (entry 3 paths, loop 2, tail 5; axioms
    `propext`, `Classical.choice`, `Quot.sound`, `native_decide`). The deployment binding then ran
    out of memory without a message: the 200 KB firmware embedded as a byte-array literal took
    more than 10 GB (fix: `elf_file` above 64 KB as one number, branch `rel/thumb-elf-literal`).
    Proof state (19:00, branch `k/q7-good`, commit 52985e57 = 9bc0deb7, the checker before #281,
    with `elf_file` above 64 KB as one number cherry-picked): Stage 1 (entry, loop and tail
    segments) and Stage 2 accepted (18:04–18:19); the in-place binding module (Deployed.lean:
    the ELF files parse, the code images are bound to them, same bytes outside the function) did
    not finish (run stopped by its 3000 s limit at 18:54) (single core at 100%, 1.8 GB; with the byte-array literal it had run out of
    memory at > 10 GB). Not proved end to end: no deployed theorem.
    On main after #281 the same Stage 1 does not finish in 1500 s (entry segment 229 s for the
    same decisions instead of 38 s; the loop segment does not finish); the tip of #281's branch
    (566d1ef2) is already slow, the tree before it (9bc0deb7) is not; the commit within #281 is not
    isolated.
  - `arm_nn_mat_mult_kernel_s8_s16`: stopped (not proved). The Rust port of the checker accepts
    `certs/mat_mult_kernel_s8_s16.rel` (10 cuts, all segments). In Lean the entry, row-loop, 2x2
    and 1x2 loop segments passed; the gaps found:
    - the requantisation segments store the output bytes through pointers reloaded from stack
      spills (`[sp, #44]`, `[sp, #36]`). With the spills as slot variables (`slot … (sp - 44) 4 = out`)
      the Rust port accepts, but Lean's entry segment fails "left memory" at the cuts it reaches
      (0x8010888, then 0x8010934): the slot addresses were first not normalised alike
      (`sp - 44` vs `sp + 0xffffffd4`, fixed by the normaliser rule `lowC`), then the slots still did
      not match the path's memory at cuts where the slot is not written on that path. Rust and Lean
      differ here; the cause was not isolated.
    - the last certificate moves the three requantisation cuts between each pointer's reload and
      the store through it (no slot variables, the address a register variable as in q7); the Rust
      port accepts it; the Lean run was stopped before a result.
    - the carry of `lsls` at a cut is havoc (cut 0x801058a moved to 0x80105aa).

## arm_q7_to_q15_with_offset (candidate; proof in progress)

`candidates/q7_to_q15.s`: clang's software-pipelined loop with the byte rotation folded into
`sxtab16 …, ror #8` and the counter one lower (`subs`/`bne` instead of `subs`, `cmp #1`, `bhi`);
prologue, frame and tail unchanged. In place: 158 → 144 bytes (rest `udf`).

| loop (4 bytes / iteration) | instructions | llvm-mca Cortex-M7 cycles (body, branch excluded) |
|---|---|---|
| original → candidate | 11 → 9 | 9 → 8 |

Differential test: `test/diff_q7.c` (freestanding, qemu-arm) runs the original's bytes (symbol
`q7_o`) and the candidate (`q7_c`) on 4000 random lengths 0–511, offsets and source alignments and
compares every output halfword (with guards): equal; the candidate with one `ror #8` dropped
differs. Build as for mat_mult below.

- Images: original sha256 `53068bf825de510009576cb1869c2272daf5df4165a80395fcabe3bcf9032df5`,
  patched (`patch_inplace.py`) sha256 `f4847bbe77ec7e7f105faea71d95b16120a7ab78e7805b355da0278b9685a74b`.
- Proof: `nocompiler equiv prove ORIG.elf:arm_q7_to_q15_with_offset Q7.elf:arm_q7_to_q15_with_offset
  --in-place --cert certs/q7_to_q15.rel` (branch `rel/thumb-dsp-mul`: `sxtab16 … ror` normaliser
  rule `hiStrip`). Certificate: frame 20, one loop cut with the stacked lr as a slot and the entry
  sp's bounds as facts.

## arm_nn_mat_mult_kernel_s8_s16 (candidate, not yet proved)

`candidates/mat_mult_kernel_s8_s16.s`: the original reassembled byte for byte (1222 bytes), with
the byte rotations folded into `sxtb16 …, ror #8` and the 2x2 SMLAD loop rescheduled (independent
loads and ALU ops in the SMLAD gaps); 1210 bytes in place.

| loop | instructions / iteration | llvm-mca Cortex-M7 cycles / iteration |
|---|---|---|
| 2x2 (4 SMLAD x 2) | 24 → 22 | 17 → 15 |
| 1x2 (2 SMLAD x 2) | 13 → 12 | 12 → 12 |

The rotation fold alone does not change mca's cycles (the M7 dual-issues the `ror`); the schedule
does. Differential test: `test/diff_mat_mult.c` (freestanding, qemu-arm) runs the original and the
candidate on 4000 random shapes and inputs (odd channel counts, bias or none, padded columns) and
compares every output byte and the returned pointer: equal; a variant with one `ror #8` dropped
differs. Build: assemble both as thumbv7em objects (symbols `mm_o`, `mm_c`), link with
`clang --target=armv7a-linux-gnueabihf -mthumb -ffreestanding -nostdlib -static -fuse-ld=lld`.

## arm_depthwise_conv_3x3_s8 (exploration; no worthwhile candidate yet)

clang already folds the byte rotations here (`sxtab16 …, ror #8`). The loops reload loop-invariant
stack values (the packed input offset `[sp, #288]` up to 5 times per iteration of the interior
three-tap loop at 0x8004538), but every register is live there. `candidates/depthwise_conv_3x3_s8.s`
(the original reassembled byte for byte, 3140 bytes, plus one change) hoists the offset into r10
in the one-tap loop at 0x8004630, where r10 is free: 19 → 18 instructions, mca 16 → 15 cycles per
iteration. That loop only runs for inputs one column wide (left tap padded and right tap past the
edge), so the gain is negligible. `test/diff_dw3x3.c` (qemu-arm, 3000 random shapes including width
and height 1, with and without bias): equal; two broken variants of the loop differ (shapes of
width 3 and more never reach it). Worth doing: a re-allocation of the three-tap loop's registers.
