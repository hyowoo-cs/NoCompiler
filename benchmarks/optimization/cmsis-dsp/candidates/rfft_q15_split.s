.syntax unified
.thumb
.text
    str r4, [sp]
    ldr.w r5, [r11, r2, lsl #2]
    ldr.w r12, [r10, r3, lsl #2]
    ldr.w r0, [r11, r1, lsl #2]
    ldr.w r7, [r8, r3, lsl #2]
    smusd r4, r5, r12
    smlad r4, r0, r7, r4
    smusdx r0, r0, r7
    smladx r7, r5, r12, r0
    lsrs r0, r4, #16
    ldr r4, [sp]
    adds r2, #1
    b.n .Lstore
.org 52
.Lstore:
