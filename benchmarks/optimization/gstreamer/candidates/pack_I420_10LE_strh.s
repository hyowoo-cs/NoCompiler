.text
.Lstart:
    add x9, x9, #1
.Lloop:
    ldrh w11, [x8], #8
    subs x10, x10, #1
    lsr w11, w11, #6
    sturh w11, [x9, #-1]
    add x9, x9, #2
    b.ne .Lloop
    nop
