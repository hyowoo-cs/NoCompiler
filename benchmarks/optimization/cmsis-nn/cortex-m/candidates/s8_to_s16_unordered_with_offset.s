@ q7_c lets test/diff_q7.c drive the candidate with the conversion ABI.
.syntax unified
.thumb
.text
.global q7_c
.thumb_func
q7_c:
    push {r4, r5, r7, lr}
    asr.w lr, r2, #2
    pkhbt r12, r3, r3, lsl #16
    cmp.w lr, #1
    blt .Ltail
    subs r1, #8
    subs r0, #4
.Lgroups:
    ldr r4, [r0, #4]!
    sxtab16 r5, r12, r4
    str r5, [r1, #8]!
    sxtab16 r4, r12, r4, ror #8
    str r4, [r1, #4]
    subs.w lr, lr, #1
    bne .Lgroups
    adds r1, #8
    adds r0, #4
.Ltail:
    asrs r5, r2, #31
    add.w r5, r2, r5, lsr #30
    bic r5, r5, #3
    subs r2, r2, r5
    cmp r2, #1
    blt .Lreturn
    ands r2, r2, #3
    beq .Lreturn
    ldrsb.w r5, [r0]
    cmp r2, #1
    add r5, r3
    strh r5, [r1]
    beq .Lreturn
    ldrsb.w r5, [r0, #1]
    cmp r2, #2
    add.w r2, r3, r5
    strh r2, [r1, #2]
    it eq
    popeq {r4, r5, r7, pc}
    ldrsb.w r0, [r0, #2]
    add r0, r3
    strh r0, [r1, #4]
.Lreturn:
    pop {r4, r5, r7, pc}
.size q7_c, .-q7_c
