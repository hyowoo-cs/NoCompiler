// NOT a proof candidate: 4 tiles per iteration. Equivalent to the original only when the stores to
// task->im_max / task->im_min cannot alias the image or the task/image structs (separation), which the
// checker cannot be told today (see README, blocker B2). Loop body only, for the llvm-mca estimate;
// a full function would also need a remainder loop for tw % 4 != 0.
.Lx4:
    ldr x16, [x8, #16]
    add x16, x16, x15
    ldr q0, [x16, x9]
    ldr q1, [x16, x10]
    ldr q2, [x16, x11]
    ldr q3, [x16, x12]
    umin v4.16b, v0.16b, v1.16b
    umin v5.16b, v2.16b, v3.16b
    umax v6.16b, v0.16b, v1.16b
    umax v7.16b, v2.16b, v3.16b
    umin v4.16b, v4.16b, v5.16b
    umax v6.16b, v6.16b, v7.16b
    uminp v4.16b, v4.16b, v4.16b
    umaxp v6.16b, v6.16b, v6.16b
    uminp v4.8b, v4.8b, v4.8b
    umaxp v6.8b, v6.8b, v6.8b
    add x15, x15, #16
    ldr x1, [x0, #16]
    str s6, [x1, x13]
    ldr x1, [x0, #24]
    str s4, [x1, x13]
    add x13, x13, #4
    cmp x14, x15
    b.ne .Lx4
.Lend:
