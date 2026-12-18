@ Scalar radix-2 butterfly subregion at kf_work+0xce2.
.syntax unified
.thumb
.text
.Lstart:
    mov.w r12, #16384
    ldrh.w r3, [r6, #264]
    add.w r2, r2, #16384
    lsrs r7, r2, #15
    strh r7, [r1, #2]
    ldrh.w r6, [r6, #266]
    pkhbt r3, r3, r6, lsl #16
    pkhbt r0, r0, r7, lsl #16
    ldrh r7, [r4]
    ldrh r6, [r4, #2]
    smlsd r2, r0, r3, r12
    smladx r0, r0, r3, r12

    sub.w r3, r7, r2, lsr #15
    strh.w r3, [r4, r11, lsl #2]
    sub.w r3, r6, r0, lsr #15
    strh r3, [r1, #2]
    ldrh r3, [r4]
    adds r1, #4
    ldrh r7, [r4, #2]
    add.w r2, r3, r2, lsr #15
    strh r2, [r4]
    add.w r0, r7, r0, lsr #15
    strh r0, [r4, #2]
    adds r4, #4
    cmp.w r11, #1
    bne .Lmany
    b.w .Lreturn
.org 94
.Lmany:
.set .Lreturn, .Lstart + 406
