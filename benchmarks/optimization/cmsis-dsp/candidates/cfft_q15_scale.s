.syntax unified
.thumb
.text
.Lscale:
    sub.w r4, r2, #30
    ldr r5, [r4]
    ldr r6, [r4, #4]
    sadd16 r5, r5, r5
    sadd16 r6, r6, r6
    str r5, [r4]
    str r6, [r4, #4]
    ldr r5, [r4, #8]
    ldr r6, [r4, #12]
    sadd16 r5, r5, r5
    sadd16 r6, r6, r6
    str r5, [r4, #8]
    str r6, [r4, #12]
    ldr r5, [r4, #16]
    ldr r6, [r4, #20]
    sadd16 r5, r5, r5
    sadd16 r6, r6, r6
    str r5, [r4, #16]
    str r6, [r4, #20]
    ldr r5, [r4, #24]
    ldr r6, [r4, #28]
    sadd16 r5, r5, r5
    sadd16 r6, r6, r6
    str r5, [r4, #24]
    str r6, [r4, #28]
    add.w r2, r2, #32
    subs r1, #4
    cmp r3, r1
    bne .Lscale
    b.n .Ltail
.org 170
.Ltail:
