// Inlined Bresenham loop. Select the minor-axis correction with unsigned flags.
.text
    mov w2, #0
.Lloop:
    add w1, w1, w6
    strb wzr, [x26, w0, uxtw]
    add w0, w0, w4
    cmp w7, w1
    csel w8, w9, wzr, ls
    add w0, w0, w8
    csel w8, w7, wzr, ls
    sub w1, w1, w8
    add w2, w2, #1
    cmp w2, w3
    b.ne .Lloop
    b .Lloop - 0x11c
