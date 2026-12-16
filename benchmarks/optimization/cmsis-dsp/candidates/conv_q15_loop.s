@ arm_conv_q15: four packed terms at [0x80006f8, 0x800071a).
.syntax unified
.thumb
.text
.Lloop:
    ldr r1, [r6]
    ldr r0, [r4]
    smlaldx r7, r2, r1, r0
    ldr r0, [r6, #4]
    ldr r1, [r4, #-4]
    adds r6, #8
    subs r4, #8
    adds r5, #1
    smlaldx r7, r2, r0, r1
    blo .Lloop
    mov r0, r6
    mov r1, r4
    nop
    nop
