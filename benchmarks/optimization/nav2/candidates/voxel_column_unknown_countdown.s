.text
.Lstart:
    cbz w0, .Ldone
    cbz w3, .Lunknown
    mov w2, w3
.Lcount:
    sub w1, w0, #1
    ands w0, w0, w1
    b.eq .Ldone
    subs w2, w2, #1
    b.ne .Lcount
    nop
.Lunknown:
    mov w0, #1
.Ldone:
