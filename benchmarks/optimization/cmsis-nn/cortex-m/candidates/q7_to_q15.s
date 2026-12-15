@ arm_q7_to_q15_with_offset(src r0, dst r1, block_size r2, offset r3), Cortex-M7.
@ clang -O3's loop (software-pipelined: the first group of 4 peeled, the stores one group behind)
@ takes 11 instructions per 4 bytes: a separate ror.w before sxtab16, and subs + cmp #1 + bhi.
@ Here the same pipeline with the rotation folded into sxtab16 (ror #8) and the counter one
@ lower (subs/bne): 9 instructions per 4 bytes. Prologue, frame and tail as in the original.
    .syntax unified
    .thumb
    .text
    .thumb_func
    .globl q7_to_q15
q7_to_q15:
    push    {r4, r5, r6, r7, lr}
    asrs    r5, r2, #2
    pkhbt   r12, r3, r3, lsl #16
    cmp     r5, #1
    blt     .Ltail
    subs    r0, #4
    subs    r4, r5, #1
    subs    r1, #8
    ldr     r5, [r0, #4]!
    sxtab16 r7, r12, r5, ror #8
    sxtab16 r5, r12, r5
    pkhtb   lr, r7, r5, asr #16
    pkhbt   r5, r5, r7, lsl #16
    cbz     r4, .Lend
.Lloop:
    ldr     r6, [r0, #4]!
    str     r5, [r1, #8]!
    str.w   lr, [r1, #4]
    sxtab16 r5, r12, r6, ror #8
    sxtab16 r6, r12, r6
    subs    r4, #1
    pkhtb   lr, r5, r6, asr #16
    pkhbt   r5, r6, r5, lsl #16
    bne     .Lloop
.Lend:
    str     r5, [r1, #8]!
    adds    r0, #4
    str.w   lr, [r1, #4]
    adds    r1, #8
.Ltail:
    asrs    r7, r2, #31
    add.w   r7, r2, r7, lsr #30
    bic     r7, r7, #3
    subs    r2, r2, r7
    cmp     r2, #1
    blt     .Ldone
    ands    r2, r2, #3
    beq     .Ldone
    ldrsb.w r7, [r0]
    cmp     r2, #1
    add     r7, r3
    strh    r7, [r1]
    beq     .Ldone
    ldrsb.w r7, [r0, #1]
    cmp     r2, #2
    add.w   r2, r3, r7
    strh    r2, [r1, #2]
    it      eq
    popeq   {r4, r5, r6, r7, pc}
    ldrsb.w r0, [r0, #2]
    add     r0, r3
    strh    r0, [r1, #4]
.Ldone:
    pop     {r4, r5, r6, r7, pc}
