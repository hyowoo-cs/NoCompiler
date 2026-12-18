.syntax unified
.thumb
.text
@ Replace the vector-loop setup and body. The tail receives updated pointers.
.Lloop:
    ldr.w r5, [r0], #8
    ldr.w r6, [r1], #8
    ldr r4, [r0, #-4]
    ldr r7, [r1, #-4]
    smulbb lr, r5, r6
    smultt r5, r5, r6
    smulbb r6, r4, r7
    smultt r4, r4, r7
    ssat lr, #16, lr, asr #15
    ssat r5, #16, r5, asr #15
    ssat r6, #16, r6, asr #15
    ssat r4, #16, r4, asr #15
    pkhbt r5, lr, r5, lsl #16
    pkhbt r4, r6, r4, lsl #16
    str.w r5, [r2], #8
    str r4, [r2, #-4]
    subs.w r12, r12, #1
    bne .Lloop
    b.n .Ltail
.org 94
.Ltail:
