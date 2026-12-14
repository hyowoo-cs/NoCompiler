// lp_nocompiler_NoCompiler_Rel_instDecidableEqTm_decEq (libncself.so 0x4a79c), bytes [0x4a7d8, 0x4a978):
// the constructor test. The original maps each argument's tag t (the object's tag byte, or a boxed
// scalar's value) through a 16-entry jump table to 2t+1 (33 for t > 15) and compares the two; the
// candidate compares the tags themselves, each clamped to 16 above 15 (the same outcome: the map is
// injective and never 33). Then on at 0x4a978 (equal) or 0x4b010 (different), as the original.
    .text
.L0:
    tbnz w20, #0, 1f
    ldrb w8, [x20, #7]
    b 2f
1:  lsr x8, x20, #1
2:  tbnz w19, #0, 3f
    ldrb w9, [x19, #7]
    b 4f
3:  lsr x9, x19, #1
4:  mov w10, #16
    cmp w8, #15
    csel w8, w8, w10, ls
    cmp w9, #15
    csel w9, w9, w10, ls
    cmp w8, w9
    b.ne .L0 + (0x4b010 - 0x4a7d8)
    b .L0 + (0x4a978 - 0x4a7d8)
