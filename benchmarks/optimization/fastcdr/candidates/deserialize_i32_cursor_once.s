.text
.Lstart:
    ldrb w3, [x1]
    strb w3, [x0, #3]
    ldrb w3, [x1, #1]
    strb w3, [x0, #2]
    ldrb w3, [x1, #2]
    strb w3, [x0, #1]
    add x3, x1, #4
    str x3, [x19, #152]
    ldrb w1, [x1, #3]
    strb w1, [x0], #4
    cmp x2, x0
    b.hi .Lstart - 4
    b .Lexit
    .org 0x54
.Lexit:
