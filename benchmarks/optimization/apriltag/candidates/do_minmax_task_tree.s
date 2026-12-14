// do_minmax_task (apriltag_quad_thresh.c): one 4x4 tile per iteration; umin/umax of the two 8-byte halves, then a balanced reduction (ext rotation by 4/2/1 bytes + umin/umax; lane 0 ends as the min/max). Proof-friendly variant: uminv/umaxv are sequential (each step uses the running value twice, a term that doubles per lane).
// Same loads/stores in the same order as the original (im->buf, task->im_max, task->im_min reloaded per tile).
    .text
    .globl do_minmax_task
    .p2align 2
    .type do_minmax_task,%function
do_minmax_task:
    ldr x8, [x0, #8]
    ldr w11, [x8]
    cmp w11, #4
    b.lt .Ldo_minmax_task_1c8
    ldrsw x12, [x0]
    mov w14, #2
    ldrsw x13, [x8, #8]
    mov w10, #1
    lsr x15, x11, #2
    bfi x14, x12, #2, #62
    lsl x9, x12, #2
    bfi x10, x12, #2, #62
    mul w16, w15, w12
    mul x11, x14, x13
    mov w14, #3
    bfi x14, x12, #2, #62
    mul x9, x9, x13
    mul x10, x10, x13
    mul x12, x14, x13
    sxtw x13, w16
    lsl x14, x15, #2
    mov x15, xzr
.Ldo_minmax_task_58:
    ldr x16, [x8, #16]
    add x16, x16, x15
    ldr s0, [x16, x9]
    ldr s1, [x16, x10]
    ldr s2, [x16, x11]
    ldr s3, [x16, x12]
    mov v0.s[1], v1.s[0]
    mov v2.s[1], v3.s[0]
    umin v4.8b, v0.8b, v2.8b
    umax v5.8b, v0.8b, v2.8b
    ext v6.8b, v4.8b, v4.8b, #4
    ext v7.8b, v5.8b, v5.8b, #4
    umin v4.8b, v4.8b, v6.8b
    umax v5.8b, v5.8b, v7.8b
    ext v6.8b, v4.8b, v4.8b, #2
    ext v7.8b, v5.8b, v5.8b, #2
    umin v4.8b, v4.8b, v6.8b
    umax v5.8b, v5.8b, v7.8b
    ext v6.8b, v4.8b, v4.8b, #1
    ext v7.8b, v5.8b, v5.8b, #1
    umin v4.8b, v4.8b, v6.8b
    umax v5.8b, v5.8b, v7.8b
    add x15, x15, #4
    ldr x1, [x0, #16]
    umov w17, v5.b[0]
    umov w18, v4.b[0]
.Ldo_minmax_task_store:
    strb w17, [x1, x13]
    ldr x16, [x0, #24]
    strb w18, [x16, x13]
    cmp x14, x15
    add x13, x13, #1
    b.ne .Ldo_minmax_task_58
.Ldo_minmax_task_1c8:
    ret
    .size do_minmax_task, .-do_minmax_task
