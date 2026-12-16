.syntax unified
.thumb
.text
.Lloop:
    ldr.w r4, [r0], #8
    smlald r12, r3, r4, r4
    ldr r4, [r0, #-4]
    subs.w lr, lr, #1
    smlald r12, r3, r4, r4
    bne .Lloop
.org 26
