.text
    ldp w2, w7, [x24, #8]
    madd w2, w6, w2, w10
    madd w2, w2, w7, w16
    ldp w1, w15, [x23, #8]
    ldr w17, [x24, #16]
    ldr w7, [x23, #16]
    mul w2, w2, w17
    madd w1, w14, w1, w12
    madd w1, w1, w15, w27
    mul w7, w1, w7
    ldr w1, [sp, #152]
    cmp w1, #14
