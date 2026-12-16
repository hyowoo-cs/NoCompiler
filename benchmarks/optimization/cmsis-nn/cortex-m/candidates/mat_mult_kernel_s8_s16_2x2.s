.syntax unified
.thumb
.text
.Ldot:
    add.w r5, r0, r11
    ldr r7, [r1]
    ldr.w r11, [r1, r9]
    ldr r3, [r0, #4]!
    ldr r5, [r5, #4]
    sxtb16 r4, r3
    sxtb16 r6, r5
    smlad r2, r4, r7, r2
    sxtb16 r3, r3, ror #8
    smlad r4, r4, r11, r10
    subs.w r12, r12, #1
    smlad r8, r6, r7, r8
    ldr r7, [r1, #4]
    smlad lr, r6, r11, lr
    add.w r6, r1, r9
    ldr.w r11, [sp, #104]
    add.w r1, r1, #8
    ldr r6, [r6, #4]
    smlad r2, r3, r7, r2
    smlad r10, r3, r6, r4
    sxtb16 r3, r5, ror #8
    smlad r8, r3, r7, r8
    smlad lr, r3, r6, lr
    bne .Ldot
    ror.w r5, r5, #8
    b.n .Lexit
.org 94
.Lexit:
