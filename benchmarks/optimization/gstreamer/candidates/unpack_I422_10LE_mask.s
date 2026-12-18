// Hoist the range flag and use the same byte loads as unpack_I420_10LE.
.text
.global unpack_I422_10LE
unpack_I422_10LE:
    cmp w7, #1
    b.lt .Lu_ret
    ldp w9, w10, [x0, #88]
    ldr w12, [x0, #96]
    sxtw x13, w5
    ldr w17, [x0, #104]
    ldp w18, w14, [x0, #108]
    ldr w11, [x4, x9, lsl #2]
    ldr x15, [x3, x12, lsl #3]
    mov x8, xzr
    ldrsw x12, [x4, x12, lsl #2]
    ldr x16, [x3, x10, lsl #3]
    ldrsw x10, [x4, x10, lsl #2]
    mul w11, w11, w6
    add x14, x15, x14
    ldr x9, [x3, x9, lsl #3]
    smaddl x12, w12, w6, x14
    asr w14, w5, #1
    add x15, x16, x18
    smaddl x15, w10, w6, x15
    sxtw x11, w11
    add x10, x11, x13, lsl #1
    sbfiz x11, x14, #1, #32
    add x13, x17, x9
    mov w9, w7
    mov w14, #65535
    add x13, x10, x13
    add x10, x12, x11
    add x11, x15, x11
    add x12, x13, #1
    add x13, x2, #4
    tst w1, #0x1
    mov w1, #0xfc00
    csel w1, w1, wzr, eq
.Lu_loop:
    and x16, x8, #0xfffffffe
    ldrb w17, [x12]
    ldurb w2, [x12, #-1]
    add x18, x11, x16
    add x16, x10, x16
    ldrb w0, [x18, #1]
    ldrb w3, [x16, #1]
    ldrb w18, [x18]
    ldrb w16, [x16]
    add x8, x8, #1
    lsl w17, w17, #14
    lsl w0, w0, #14
    lsl w3, w3, #14
    orr w17, w17, w2, lsl #6
    orr w18, w0, w18, lsl #6
    orr w16, w3, w16, lsl #6
    sturh w14, [x13, #-4]
    add x12, x12, #2
    and w0, w17, w1
    orr w4, w17, w0, lsr #10
    and w2, w18, w1
    and w3, w16, w1
    orr w18, w18, w2, lsr #10
    orr w16, w16, w3, lsr #10
    sturh w4, [x13, #-2]
    tst w5, #0x1
    strh w16, [x13, #2]
    ubfiz x16, x5, #1, #1
    csel w5, w5, wzr, eq
    strh w18, [x13]
    cmp x9, x8
    add x11, x11, x16
    add x10, x10, x16
    add x13, x13, #8
    b.ne .Lu_loop
.Lu_end:
    and w0, w17, #0xfc00
    orr w0, w17, w0, lsr #10
.Lu_ret:
    ret
