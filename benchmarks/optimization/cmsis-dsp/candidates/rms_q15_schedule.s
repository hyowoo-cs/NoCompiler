.syntax unified
.thumb
.text
.Lloop:
    ldr.w r2, [r5], #8
    smlald r0, r1, r2, r2
    ldr r2, [r5, #-4]
    subs r3, #1
    smlald r0, r1, r2, r2
    bne .Lloop
    nop
    nop
