.text
    add x10, x10, #1
.Lloop:
    ldrh w11, [x9], #8
    subs x8, x8, #1
    and w11, w11, #0xffc0
    sturh w11, [x10, #-1]
    add x10, x10, #2
    b.ne .Lloop
    nop
