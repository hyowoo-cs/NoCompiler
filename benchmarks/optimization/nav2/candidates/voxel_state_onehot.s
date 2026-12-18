.text
    sub w1, w0, #1
    tst w0, w1
    cset w0, ne
    add w0, w0, #1
    b .Ldone
    .org 0x1c
.Ldone:
