.syntax unified
.thumb
.text
.Lcols:
    adds r6, r0, r4
    ldr r7, [r1]
    ldr.w r12, [r1, r10]
    ldr r4, [r0, #4]!
    ldr r6, [r6, #4]
    sxtb16 r2, r4
    sxtb16 r3, r6
    smlad r11, r2, r7, r11
    smlad r2, r2, r12, lr
    smlad r8, r3, r7, r8
    smlad r12, r3, r12, r9
    add.w r3, r1, r10
    sxtb16 r4, r4, ror #8
    ldr r7, [r1, #4]
    ldr r3, [r3, #4]
    smlad r11, r4, r7, r11
    smlad lr, r4, r3, r2
    sxtb16 r2, r6, ror #8
    ldr r4, [sp, #104]
    add.w r1, r1, #8
    smlad r8, r2, r7, r8
    smlad r9, r2, r3, r12
    subs r5, #1
    bne .Lcols
    ror.w r6, r6, #8
    b.n .Ltail
.org 88
.Ltail:
