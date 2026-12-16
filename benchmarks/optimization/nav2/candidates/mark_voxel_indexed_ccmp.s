.text
.Lstart:
    lsl w0, w1, w0
    ldr w10, [x4, w2, sxtw #2]
    orr w0, w0, w0, lsl #16
    orr w0, w0, w10
    str w0, [x4, w2, sxtw #2]
    lsr w0, w0, #16
    cbz w0, .Lstart - 0x340
    cbz w3, .Lstart + 0x254
    mov w1, w3
.Lcount:
    sub w2, w0, #1
    ands w0, w0, w2
    sub w1, w1, #1
    ccmp w1, #0, #4, ne
    b.ne .Lcount
    cbnz w0, .Lstart + 0x254
    b .Lstart - 0x340
    .org 0x44
