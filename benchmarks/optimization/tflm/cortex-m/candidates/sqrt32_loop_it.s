@ Group consecutive carry-clear operations under one IT instruction.
.syntax unified
.thumb
.text
.Lloop:
    adds r2, r0, r1
    add.w r3, r0, r1, lsr #1
    subs r2, r4, r2
    itt lo
    lsrlo r3, r1, #1
    movlo r2, r4
    lsrs r4, r0, #2
    add.w r1, r3, r0, lsr #2
    subs r1, r2, r1
    itt lo
    movlo r4, #0
    movlo r1, r2
    add.w r3, r4, r3, lsr #1
    add.w r2, r3, r0, lsr #4
    lsrs r4, r0, #4
    subs r2, r1, r2
    itt lo
    movlo r4, #0
    movlo r2, r1
    add.w r3, r4, r3, lsr #1
    add.w r1, r3, r0, lsr #6
    lsrs r5, r3, #1
    subs r4, r2, r1
    add.w r1, r5, r0, lsr #6
    itt lo
    movlo r4, r2
    lsrlo r1, r3, #1
    subs.w lr, lr, #4
    lsr.w r0, r0, #8
    bne .Lloop
    b .Ltail
.org 84
.Ltail:
