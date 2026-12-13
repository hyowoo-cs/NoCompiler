.Ls:
    cmp w10, #1
    b.lt tgt
    ldr x4, [x1]
    ldr x3, [x0, #24]
    cmp w10, #1
    b.ne tgt

    add x7, x4, x17
    mov w5, wzr
    mov w6, wzr
    add x7, x7, #2
    add x19, x3, #8
    mov x20, x13
    ldp x21, x22, [x19, #-8]
    subs x20, x20, #2
    ldursh w23, [x7, #-2]
    ldrsh w24, [x7]
    add x7, x7, #4
    add x19, x19, #16
    ldr w21, [x21, x18, lsl #2]
    ldr w22, [x22, x18, lsl #2]
    madd w5, w21, w23, w5
    madd w6, w22, w24, w6
    b.ne tgt

    cmp x13, x10
    add w5, w6, w5
    mov x6, x13
    b.eq tgt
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
