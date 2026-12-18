.syntax unified
.thumb
.text
    push.w {r4-r11, lr}
    mov r4, r0
    mov r5, r1
    mov r6, r2
    movs r7, #0
    mov.w r8, #0
    mov.w r9, #0
.Lchannel:
    ldr r0, [r4]
    cmp r7, r0
    bgt .Ldone
    mov.w r10, #0
    mov.w r11, #0
    ldr r0, [r4, #12]
    ldrsh.w r3, [r0, r7, lsl #1]
    cmp r3, #0
    ble .Lstore
    ldrd r1, r2, [r4, #4]
    ldrsh.w r0, [r1, r7, lsl #1]
    ldrsh.w lr, [r2, r7, lsl #1]
    ldrd r1, r2, [r4, #16]
    add.w r0, r5, r0, lsl #2
    add.w r1, r1, lr, lsl #1
    add.w r2, r2, lr, lsl #1
.Lbin:
    ldr.w r12, [r0], #4
    ldrsh lr, [r1], #2
    cmp r12, #0
    bmi .Lunsigned
    smlal r8, r9, r12, lr
    ldrsh lr, [r2], #2
    smlal r10, r11, r12, lr
    subs r3, #1
    bne .Lbin
    b .Lstore
.Lunsigned:
    @ Signed multiply-long sees bit 31 of the unsigned energy as negative.
    @ Add the signed weight to the high word when that bit was set.
    smlal r8, r9, r12, lr
    and.w lr, lr, r12, asr #31
    add r9, lr
    ldrsh lr, [r2], #2
    smlal r10, r11, r12, lr
    and.w lr, lr, r12, asr #31
    add r11, lr
    subs r3, #1
    bne .Lbin
.Lstore:
    strd r8, r9, [r6], #8
    mov r8, r10
    mov r9, r11
    adds r7, #1
    b .Lchannel
.Ldone:
    pop.w {r4-r11, pc}
