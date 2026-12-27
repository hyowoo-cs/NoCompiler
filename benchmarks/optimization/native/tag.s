// AprilTag v3.4.5, apriltag_quad_thresh.c, do_minmax_task. See README.md for build and hash.
    .text
    .globl do_minmax_task
    .p2align 2
    .type do_minmax_task,%function
do_minmax_task:
    ldr x8, [x0, #0x8]
    ldr w11, [x8]
    cmp w11, #0x4
    b.lt .Ldo_minmax_task_1c8
    ldrsw x12, [x0]
    mov w14, #0x2               // =2
    ldrsw x13, [x8, #0x8]
    mov w10, #0x1               // =1
    lsr x15, x11, #2
    bfi x14, x12, #2, #62
    lsl x9, x12, #2
    bfi x10, x12, #2, #62
    mul w16, w15, w12
    mul x11, x14, x13
    mov w14, #0x3               // =3
    bfi x14, x12, #2, #62
    mul x9, x9, x13
    mul x10, x10, x13
    mul x12, x14, x13
    sxtw x13, w16
    lsl x14, x15, #2
    mov x15, xzr
.Ldo_minmax_task_58:
    ldr x16, [x8, #0x10]
    add x17, x9, x15
    add x17, x16, x17
    ldrb w18, [x17]
    ldrb w1, [x17, #0x1]
    ldrb w2, [x17, #0x2]
    ldrb w17, [x17, #0x3]
    cmp w1, w18
    csel w3, w1, w18, lo
    csel w18, w1, w18, hi
    add x1, x10, x15
    cmp w2, w3
    add x1, x16, x1
    csel w3, w2, w3, lo
    cmp w2, w18
    csel w18, w2, w18, hi
    ldrb w2, [x1]
    cmp w17, w3
    csel w3, w17, w3, lo
    cmp w17, w18
    csel w17, w17, w18, hi
    ldrb w18, [x1, #0x1]
    cmp w2, w3
    csel w3, w2, w3, lo
    cmp w2, w17
    csel w17, w2, w17, hi
    cmp w18, w3
    ldrb w2, [x1, #0x2]
    csel w3, w18, w3, lo
    cmp w18, w17
    ldrb w1, [x1, #0x3]
    csel w17, w18, w17, hi
    add x18, x11, x15
    cmp w2, w3
    add x18, x16, x18
    csel w3, w2, w3, lo
    cmp w2, w17
    csel w17, w2, w17, hi
    ldrb w2, [x18]
    cmp w1, w3
    csel w3, w1, w3, lo
    cmp w1, w17
    csel w17, w1, w17, hi
    ldrb w1, [x18, #0x1]
    cmp w2, w3
    csel w3, w2, w3, lo
    cmp w2, w17
    csel w17, w2, w17, hi
    cmp w1, w3
    ldrb w2, [x18, #0x2]
    csel w3, w1, w3, lo
    cmp w1, w17
    ldrb w18, [x18, #0x3]
    csel w17, w1, w17, hi
    cmp w2, w3
    add x1, x12, x15
    add x16, x16, x1
    csel w1, w2, w3, lo
    cmp w2, w17
    csel w17, w2, w17, hi
    cmp w18, w1
    ldrb w2, [x16]
    csel w1, w18, w1, lo
    cmp w18, w17
    add x15, x15, #0x4
    csel w17, w18, w17, hi
    cmp w2, w1
    ldrb w18, [x16, #0x1]
    csel w1, w2, w1, lo
    cmp w2, w17
    csel w17, w2, w17, hi
    cmp w18, w1
    ldrb w2, [x16, #0x2]
    csel w1, w18, w1, lo
    cmp w18, w17
    ldrb w16, [x16, #0x3]
    csel w17, w18, w17, hi
    cmp w2, w1
    csel w18, w2, w1, lo
    cmp w2, w17
    ldr x1, [x0, #0x10]
    csel w17, w2, w17, hi
    cmp w16, w18
    csel w18, w16, w18, lo
    cmp w16, w17
    csel w16, w16, w17, hi
    strb w16, [x1, x13]
    cmp x14, x15
    ldr x16, [x0, #0x18]
    strb w18, [x16, x13]
    add x13, x13, #0x1
    b.ne .Ldo_minmax_task_58
.Ldo_minmax_task_1c8:
    ret
    .size do_minmax_task, .-do_minmax_task
