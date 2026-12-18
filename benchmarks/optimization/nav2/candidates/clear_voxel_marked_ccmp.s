.text
.Lstart:
    cbz w8, .Lstart + 0x2c
    cbz w3, .Lstart + 0x60
    mov w0, w8
    mov w7, w3
.Lcount:
    sub w6, w0, #1
    ands w0, w0, w6
    sub w7, w7, #1
    ccmp w7, #0, #4, ne
    b.ne .Lcount
    cbnz w0, .Lstart + 0x60
    b .Lstart + 0x2c
