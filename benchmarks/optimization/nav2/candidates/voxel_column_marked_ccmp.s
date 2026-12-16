.text
.Lstart:
    cbz w1, .Lstart + 0x28
    cbz w4, .Lstart + 0xe0
    mov w5, w4
.Lcount:
    sub w2, w1, #1
    ands w1, w1, w2
    sub w5, w5, #1
    ccmp w5, #0, #4, ne
    b.ne .Lcount
    cbnz w1, .Lstart + 0xe0
    nop
