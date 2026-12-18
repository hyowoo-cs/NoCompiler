@ arm_mat_mult_q15: four packed terms at [0x80000a0, 0x80000c2).
.syntax unified
.thumb
.text
    ldr.w r0, [r9, r10]
    ldr.w r6, [r7, r10]
    add.w r12, r10, #4
    add.w r10, r10, #8
    smlald r3, r4, r0, r6
    ldr.w r5, [r9, r12]
    ldr.w r1, [r7, r12]
    cmp r2, r10
    smlald r3, r4, r5, r1
