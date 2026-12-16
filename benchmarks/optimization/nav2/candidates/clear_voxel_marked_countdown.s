.text
.Lstart:
    cbz w8, .Lstart + 0x2c
    cbz w3, .Lstart + 0x60
    mov w0, w8
    mov w7, w3
.Lcount:
    sub w6, w0, #1
    ands w0, w0, w6
    b.eq .Lstart + 0x2c
    subs w7, w7, #1
    b.ne .Lcount
    b .Lstart + 0x60
    .org 0x2c
