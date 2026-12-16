.text
.Lstart:
    cbz w1, .Lstart + 0x28
    cbz w4, .Lstart + 0xe0
    mov w5, w4
.Lcount:
    sub w2, w1, #1
    ands w1, w1, w2
    b.eq .Lstart + 0x28
    subs w5, w5, #1
    b.ne .Lcount
    b .Lstart + 0xe0
    .org 0x28
