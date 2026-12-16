@ Schedule the radix-4 butterfly in the original fixed16 kf_work.
.syntax unified
.thumb
.text
    ldr r0, [sp, #68]
    asrs r6, r5, #15
    add.w r4, r12, r0, lsl #1
    mul r5, r1, r2
    ldr r0, [sp, #72]
    mul r9, r10, r9
    smlabb r9, r11, r0, r9
    strh lr, [r7, #-2]
    mls r5, r6, r3, r5
    ldr.w r11, [sp, #64]
    asr.w r10, r4, #16
    muls r1, r3, r1
    add.w r5, r12, r5, lsl #1
    smlabb r1, r6, r2, r1
    ldr r2, [sp, #88]
    add.w r6, r12, r9, lsl #1
    strh.w r8, [r7]
    add.w r1, r12, r1, lsl #1
    asrs r3, r5, #16
    add.w r3, r3, r4, asr #16
    sub.w r4, lr, r3
    strh r4, [r2, #-2]
    asrs r4, r1, #16
