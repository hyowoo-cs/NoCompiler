.Ls:
    cmp w10, #1
    b.lt tgt
    ldr x4, [x1]
    ldr x3, [x0, #24]
    cmp w10, #1
    b.ne tgt
    mov x6, xzr
    mov w5, wzr
    b tgt
add x4, x4, x17
    add x3, x3, x6, lsl #3
    add x4, x4, x6, lsl #1
    sub x6, x10, x6
    ldr x7, [x3], #8
    subs x6, x6, #1
    ldrsh w19, [x4], #2
    ldr w7, [x7, x18, lsl #2]
    madd w5, w7, w19, w5
    b.ne tgt
    add w3, w5, #512
    asr w3, w3, #10
    b tgt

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
