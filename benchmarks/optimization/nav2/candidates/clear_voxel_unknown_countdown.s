.text
.Lstart:
    eor w0, w8, w18
    ands w0, w0, #0xffff
    b.eq .Lstart + 0x30
    cbz w2, .Lstart + 0x2e4
    mov w7, w2
.Lcount:
    sub w6, w0, #1
    ands w0, w0, w6
    b.eq .Lstart + 0x30
    subs w7, w7, #1
    b.ne .Lcount
    b .Lstart + 0x2e4
    .org 0x30
