.text
// STRB already takes the low byte. w2 is dead on exit from this region.
    cmp w0, w2
    csel w2, w0, w2, hi
    nop
    strb w2, [x28, w21, uxtw]
