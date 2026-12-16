.syntax unified
.thumb
.text
    ldr r2, [sp, #24]
    movs r7, #0
    mov.w r12, #0
    mov.w r10, #0
    mov.w r8, #0
    mov.w r11, #0
    mov.w r9, #0
    ldr r4, [sp, #76]
    ldr r5, [sp, #72]
.Ltaps:
    ldr r0, [r5]
    ldr r1, [r4, #8]
    add.w r7, r7, #24
    smlal r11, r9, r0, lr
    ldr.w lr, [r4, #24]
    smlal r10, r8, r0, r6
    smlal r3, r12, r1, r0
    ldr r0, [r5, #4]
    smlal r11, r9, r0, r6
    ldr r6, [r4, #12]
    smlal r10, r8, r0, r1
    smlal r3, r12, r6, r0
    ldr r0, [r5, #8]
    smlal r11, r9, r0, r1
    ldr r1, [r4, #16]
    smlal r10, r8, r0, r6
    smlal r3, r12, r1, r0
    ldr r0, [r5, #12]
    smlal r11, r9, r0, r6
    ldr r6, [r4, #20]
    smlal r10, r8, r0, r1
    smlal r3, r12, r6, r0
    ldr r0, [r5, #16]
    smlal r11, r9, r0, r1
    smlal r10, r8, r0, r6
    smlal r3, r12, lr, r0
    ldr r0, [r5, #20]
    smlal r11, r9, r0, r6
    ldr r6, [r4, #28]
    smlal r10, r8, r0, lr
    smlal r3, r12, r6, r0
    adds r4, #24
    adds r5, #24
    subs r2, #2
    bne .Ltaps
.org 138
.Ltail:
