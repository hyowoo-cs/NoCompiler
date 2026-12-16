.text
.Lstart:
    ldrb w1, [x3, #1]
    strb w1, [x0]
    add x1, x0, #2
    str x1, [x19, #152]
    ldrb w1, [x3], #2
    strb w1, [x0, #1]
    add x0, x0, #1
    cmp x2, x3
    b.hi .Lstart - 4
    b .Lexit
    .org 0x2c
.Lexit:
