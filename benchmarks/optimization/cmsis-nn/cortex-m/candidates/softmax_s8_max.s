.syntax unified
.thumb
.text
    movs r1, #0
    ldr r0, [sp]
    uxtb.w r4, r12
    mov.w r7, #0x01010101
    mul r4, r4, r7
    add.w r5, lr, #1
.Lpacked:
    ldr r7, [r5, r1]
    ssub8 r6, r4, r7
    sel r4, r4, r7
    adds r1, #4
    cmp r1, r0
    bne .Lpacked

    ror.w r7, r4, #16
    ssub8 r6, r4, r7
    sel r4, r4, r7
    ror.w r7, r4, #8
    ssub8 r6, r4, r7
    sel r4, r4, r7
    sxtb.w r12, r4
    ldr r0, [sp, #8]
    b .Ltail

.org 68
.Lshort:
    movs r1, #0
    ldr r0, [sp, #8]
.Ltail:
    cbz r0, .Ldone
    adds r1, #1
.Lbyte:
    ldrsb.w r7, [lr, r1]
    cmp r12, r7
    it lt
    movlt r12, r7
    adds r1, #1
    subs r0, #1
    bne .Lbyte
    b .Ldone
.org 112
.Ldone:
