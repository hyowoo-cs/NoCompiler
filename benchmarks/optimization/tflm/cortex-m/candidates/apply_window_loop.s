@ 0x80001a0..0x8000208 in the Cortex-M7 signal image.
.syntax unified
.thumb
.text
.Lloop:
    ldrh r6, [r0, r5]
    ldrh r7, [r1, r5]
    adds r4, r1, r5
    smulbb r6, r7, r6
    adds r7, r0, r5
    asr.w r6, r6, r3
    ssat r6, #16, r6
    strh.w r6, [r12, r5]
    ldrh r6, [r7, #2]
    ldrh r2, [r4, #2]
    smulbb r2, r6, r2
    add.w r6, r12, r5
    adds r5, #8
    add.w r9, r9, #4
    cmp r8, r9
    asr.w r2, r2, r3
    ssat r2, #16, r2
    strh r2, [r6, #2]
    ldrh.w r10, [r7, #4]
    ldrh r2, [r4, #4]
    smulbb r2, r2, r10
    asr.w r2, r2, r3
    ssat r2, #16, r2
    strh r2, [r6, #4]
    ldrh r2, [r7, #6]
    ldrh r4, [r4, #6]
    smulbb r2, r4, r2
    asr.w r2, r2, r3
    ssat r2, #16, r2
    strh r2, [r6, #6]
    bne .Lloop
    b .Lexit
.org 104
.Lexit:
