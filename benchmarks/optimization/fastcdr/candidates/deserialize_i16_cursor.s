.text
    add x1, x4, #1
    str x1, [x19, #152]
    mov x3, x0
    ldrb w4, [x4]
    strb w4, [x0, #1]
    b .Lsecond
.Lloop:
    ldr x0, [x19, #152]
    add x1, x0, #1
    str x1, [x19, #152]
    ldrb w0, [x0]
    strb w0, [x3, #1]
.Lsecond:
    mov x0, x1
    add x1, x0, #1
    str x1, [x19, #152]
    ldrb w0, [x0]
    strb w0, [x3], #2
    cmp x2, x3
    b.hi .Lloop
