.syntax unified
.thumb
.text
    add.w r7, lr, r1
    adds r1, #4
    ldrsb.w r6, [r7, #1]
    ldrsb.w r5, [r7, #2]
    ldrsb.w r4, [r7, #3]
    ldrsb.w r7, [r7, #4]
    cmp r12, r6
    it gt
    movgt r6, r12
    cmp r6, r5
    it le
    movle r6, r5
    cmp r6, r4
    it le
    movle r6, r4
    cmp r6, r7
    it le
    movle r6, r7
    cmp r0, r1
    mov r12, r6
