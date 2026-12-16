.text
// 00 00 01 fast path. Use x10 as the window base without load writeback.
.Lstart:
    b .Lscan
.Lskip3:
    add x11, x10, #3
.Ladvance:
    cmp x11, x9
    mov x10, x11
    b.hi .Lstart + 0x90
.Lscan:
    ldrb w12, [x10, #2]
    cmp w12, #2
    b.hs .Lskip3
    ldrb w14, [x10, #1]
    cbnz w14, .Lskip2
    cmp w12, #1
    b.ne .Lskip1
    ldrb w12, [x10]
    cbz w12, .Lstart + 0x9c
.Lskip1:
    add x11, x10, #1
    b .Ladvance
.Lskip2:
    add x11, x10, #2
    b .Ladvance
    nop
