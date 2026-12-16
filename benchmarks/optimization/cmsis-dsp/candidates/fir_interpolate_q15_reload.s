.syntax unified
.thumb
.text
.Ltaps:
    str r3, [sp, #112]
    ldr r5, [sp, #88]
    str r1, [sp, #96]
    mov r1, lr
    str r2, [sp, #104]
    sxth.w r2, r12
    sxth.w r12, r1
    ldr r1, [sp, #108]
    ldrsh.w lr, [r3, r5]
    ldr r5, [sp, #80]
    smlal r7, r11, lr, r2
    ldrsh r2, [r1, #8]!
    str r2, [sp, #100]
    mov r3, r1
    ldr r1, [sp, #104]
    smlal r0, r4, lr, r12
    ldr r2, [sp, #112]
    sxth r1, r1
    str r1, [sp, #92]
    smlal r6, r8, lr, r1
    ldrsh r1, [r2, r5]
    ldr r2, [sp, #100]
    ldr r5, [sp, #76]
    smlal r7, r11, r1, r12
    smlal r10, r9, lr, r2
    mov lr, r3
    ldrsh.w r3, [r3, #2]
    smlal r6, r8, r1, r2
    str r3, [sp, #104]
    ldr r2, [sp, #112]
    ldr r3, [sp, #92]
    str.w lr, [sp, #108]
    ldrsh.w r12, [r2, r5]
    ldrsh.w lr, [lr, #4]
    smlal r0, r4, r1, r3
    ldr r5, [sp, #100]
    ldr r2, [sp, #104]
    smlal r7, r11, r12, r3
    ldr r3, [sp, #72]
    smlal r0, r4, r12, r5
    smlal r10, r9, r2, r1
    ldr r1, [sp, #96]
    smlal r6, r8, r12, r2
    ldr r2, [sp, #112]
    smlal r10, r9, lr, r12
    ldr.w r12, [sp, #104]
    ldrsh r3, [r2, r3]
    ldr r2, [sp, #108]
    subs r1, #1
    smlal r7, r11, r3, r5
    ldrsh.w r5, [r2, #6]
    smlal r0, r4, r3, r12
    smlal r6, r8, r3, lr
    smlal r10, r9, r5, r3
    ldr r3, [sp, #112]
    uxth r2, r5
    ldr r5, [sp, #84]
    uxth.w r12, r12
    add r3, r5
    uxth.w lr, lr
    bne .Ltaps
    b.n .Ltail
.org 180
.Ltail:
