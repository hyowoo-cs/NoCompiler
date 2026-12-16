// Inlined Bresenham loop. Select the minor-axis correction with unsigned flags.
.text
    mov w2, #0
.Lloop:
    add w1, w1, w7
    strb wzr, [x26, w0, uxtw]
    add w0, w0, w9
    cmp w6, w1
    csel w8, w4, wzr, ls
    add w0, w0, w8
    csel w8, w6, wzr, ls
    sub w1, w1, w8
    add w2, w2, #1
    cmp w2, w3
    b.ne .Lloop
