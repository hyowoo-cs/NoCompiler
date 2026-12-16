.text
.Lstart:
    cbz w0, .Lstart - 0x35c
    cbz w3, .Lstart + 0x238
    mov w1, w3
.Lcount:
    sub w2, w0, #1
    ands w0, w0, w2
    sub w1, w1, #1
    ccmp w1, #0, #4, ne
    b.ne .Lcount
    cbnz w0, .Lstart + 0x238
    b .Lstart - 0x35c
