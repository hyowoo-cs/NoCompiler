.syntax unified
.thumb
.text
.global max_abs16_candidate
.thumb_func
max_abs16_candidate:
    cmp r1, #0
    ble .Lzero
    push {r4, r5, r6, r7, lr}
    movs r2, #0
    tst.w r0, #3
    bne .Lscalar

    movw r5, #1
    movt r5, #1
    movw r6, #0x8000
    movt r6, #0x8000
    movs r7, #0
    lsrs r3, r1, #1
    beq .Llanes
.Lpair:
    ldr r4, [r0], #4
    eor.w r12, r4, r6
    sub.w lr, r12, r5
    bic.w lr, lr, r12
    tst lr, r6
    bne .Lsentinel
    ssub16 r12, r7, r4
    sel r4, r12, r4
    ssub16 r12, r4, r2
    sel r2, r4, r2
    subs r3, #1
    bne .Lpair
.Llanes:
    uxth r3, r2
    lsrs r2, #16
    cmp r2, r3
    it lo
    movlo r2, r3
    ands r1, r1, #1
    beq .Lresult
    b .Lscalar

.Lsentinel:
    subs r0, #4
    ands r1, r1, #1
    add.w r1, r1, r3, lsl #1
    movs r2, #0
.Lscalar:
    ldrsh r3, [r0], #2
    cmp r3, r2
    bgt .Lpositive
    rsbs r3, r3, #0
    cmp r3, r2
    it gt
    sxthgt r2, r3
    b .Lnext
.Lpositive:
    mov r2, r3
.Lnext:
    subs r1, #1
    bne .Lscalar
.Lresult:
    sxth r0, r2
    pop {r4, r5, r6, r7, pc}
.Lzero:
    movs r0, #0
    bx lr
.size max_abs16_candidate, .-max_abs16_candidate
