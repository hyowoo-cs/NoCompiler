@ Reschedule the loop body before the original back edge.
.syntax unified
.thumb
.text
    ldr r2, [sp, #24]
    ldr.w r9, [r2, r7, lsl #2]
    smuad r3, r0, r9
    asrs r5, r3, #31
    smlald r3, r5, r4, r6
    smlald r3, r5, r1, r8
    lsr.w r3, r3, r11
    lsl.w r5, r5, r10
    orrs r3, r5
    smuadx r5, r0, r9
    ssat lr, #16, r3
    pkhbt r3, r9, r6, lsl #16
    asrs r6, r5, #31
    pkhbt r2, lr, r8, lsl #16
    smlald r5, r6, r4, r3
    smlald r5, r6, r1, r2
    lsr.w r2, r5, r11
    lsl.w r3, r6, r10
    ldr r5, [sp, #20]
    orrs r2, r3
    ror.w r6, r9, #16
    ssat r12, #16, r2
    pkhbt r2, lr, r12, lsl #16
    str.w r2, [r5, r7, lsl #2]
    pkhbt r8, r12, lr, lsl #16
    adds r7, #1
    ldr r2, [sp, #16]
    cmp r2, r7
