// ColorOcTreeNode::getAverageChildColor() const — candidate.  x0 = this; layout {children @0, float @8,
// r @12, g @13, b @14, pad @15}; result w0 = r | g<<8 | b<<16 (Color in a register).
// Per child: one 32-bit load of r,g,b(,pad) instead of up to three byte loads; "colour set" is
// (w & 0xffffff) != 0xffffff, tested as (w << 8) != 0xffffff00 (cmn #256). r and b are summed packed
// (w & 0xff00ff: sums <= 8*255 never reach the next field), g separately.
// Tail: the compiler divides the three sums by the count c (1..8) with three udiv, which serialize on the
// divider. Here one udiv gives m = (65535 + c) / c = ceil(65536 / c) and x / c = (x * m) >> 16, exact for
// x <= 2040 and c <= 8 ((m*c - 65536) * 2040 < 65536).
    .text
    .globl getAverageChildColor
    .p2align 2
    .type getAverageChildColor,%function
getAverageChildColor:
    ldr x12, [x0]
    cbz x12, .Lwhite
    mov w9, wzr
    mov w8, wzr
    mov w11, wzr
    ldr x15, [x12, #0]
    cbz x15, .Lc0
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc0
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc0:
    ldr x15, [x12, #8]
    cbz x15, .Lc1
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc1
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc1:
    ldr x15, [x12, #16]
    cbz x15, .Lc2
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc2
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc2:
    ldr x15, [x12, #24]
    cbz x15, .Lc3
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc3
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc3:
    ldr x15, [x12, #32]
    cbz x15, .Lc4
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc4
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc4:
    ldr x15, [x12, #40]
    cbz x15, .Lc5
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc5
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc5:
    ldr x15, [x12, #48]
    cbz x15, .Lc6
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc6
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc6:
    ldr x15, [x12, #56]
    cbz x15, .Lc7
    ldr w14, [x15, #12]
    lsl w1, w14, #8
    cmn w1, #256
    b.eq .Lc7
    and w2, w14, #0xff00ff
    ubfx w3, w14, #8, #8
    add w9, w9, w2
    add w8, w8, w3
    add w11, w11, #1
.Lc7:
    cbz w11, .Lwhite
    mov w1, #65535
    add w1, w1, w11
    udiv w1, w1, w11
    lsr w10, w9, #16
    and w9, w9, #0xffff
    mul w10, w10, w1
    mul w8, w8, w1
    mul w9, w9, w1
    and w0, w10, #0xffff0000
    lsr w8, w8, #16
    bfi w0, w8, #8, #8
    bfxil w0, w9, #16, #8
    ret
.Lwhite:
    mov w0, #0xffffff
    ret
    .size getAverageChildColor, .-getAverageChildColor
