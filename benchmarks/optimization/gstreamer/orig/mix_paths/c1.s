.Ls:
    cmp w10, #1
    b.lt tgt
    ldr x4, [x1]
    ldr x3, [x0, #24]
    b.ne tgt
    add x4, x4, x17
    ldr x7, [x3]
    ldrsh w19, [x4]
    ldr w7, [x7, x18, lsl #2]
    mul w5, w7, w19
    add w3, w5, #512
    asr w3, w3, #10
    cmn w3, #8, lsl #12
    ldr x4, [x2]
    csel w3, w3, w14, gt
    cmp w3, w15
    add x4, x4, x18, lsl #1
    add x18, x18, #1
    csel w3, w3, w15, lt
    cmp x18, x11
    strh w3, [x4, x16, lsl #1]
    b.eq tgt


.Le:
