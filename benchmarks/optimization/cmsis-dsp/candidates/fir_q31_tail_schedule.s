.syntax unified
.thumb
.text
    ldr	r0, [sp, #72]
    adds	r2, r0, r7
    ldr	r1, [r4]
    ldr	r0, [r2]
    smlal	r10, r8, r0, r6
    mov	r5, r4
    smlal	r3, r12, r1, r0
    ldr	r4, [r2, #4]
    smlal	r11, r9, r0, lr
    ldr	r0, [r2, #8]
    smlal	r10, r8, r4, r1
    ldr.w	lr, [r5, #4]
    smlal	r11, r9, r4, r6
    smlal	r10, r8, r0, lr
    smlal	r11, r9, r0, r1
    ldr	r6, [r5, #8]
    smlal	r3, r12, lr, r4
    smlal	r3, r12, r6, r0
    add.w	r4, r5, #12
