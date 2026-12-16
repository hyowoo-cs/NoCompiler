.syntax unified
.thumb
.text
    asr.w	r9, r7, #31
    str	r0, [sp, #72]
    adc.w	r0, r10, r11
    umull	r7, lr, r5, r7
    str	r0, [sp, #76]
    mla	lr, r5, r9, lr
    ldr	r1, [sp, #72]
    adds.w	r9, r7, r2
    ldrsh.w	r7, [r6, #2]
    ldrsh.w	r2, [r8, #4]
    adc.w	lr, lr, r12
    asrs	r0, r7, #31
    umull	r7, r11, r7, r5
    ldrsh.w	r12, [r6, #4]
    mla	r11, r0, r5, r11
    asrs	r5, r2, #31
    umull	r2, r0, r4, r2
    mla	r0, r4, r5, r0
    asr.w	r5, r12, #31
    umull	r12, r10, r12, r4
    mla	r4, r5, r4, r10
    ldr	r5, [sp, #76]
    adds	r7, r7, r1
