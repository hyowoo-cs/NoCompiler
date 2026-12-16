.syntax unified
.thumb
.text
    orr.w	r3, r3, r3, lsl #8
    uxtb16	r3, r3
    sxtb16	r5, r3
    lsl.w	r3, r3, #4
    sxtb16	r6, r3
    ldr.w	r3, [lr]
    ror.w	r6, r6, #4
    sxtb16	r7, r6
    ror.w	r5, r5, #4
    sxtb16	r2, r5
    pkhtb	r12, r2, r7, asr #16
    pkhbt	r2, r7, r2, lsl #16
    ldr.w	r5, [lr, r4, lsl #1]
