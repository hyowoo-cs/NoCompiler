.text
.Lstart:
    ldrb w1, [x20, #3]
    strb w1, [x0]
    ldrb w1, [x20, #2]
    strb w1, [x0, #1]
    ldrb w1, [x20, #1]
    strb w1, [x0, #2]
    add x1, x0, #4
    str x1, [x19, #152]
    ldrb w1, [x20], #4
    strb w1, [x0, #3]
    add x0, x0, #3
    cmp x2, x20
    b.hi .Lstart - 4
    b .Lexit
    .org 0x54
.Lexit:
