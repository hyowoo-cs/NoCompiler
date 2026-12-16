.syntax unified
.thumb
.text
    ldr.w r5, [r11, r2, lsl #2]
    ldr.w r12, [r10, r3, lsl #2]
    ldr.w r0, [r11, r1, lsl #2]
    ldr.w r7, [r8, r3, lsl #2]
    smusd r2, r5, r12
    smlad r2, r0, r7, r2
    smusdx r0, r0, r7
    smladx r7, r5, r12, r0
    lsrs r0, r2, #16
    @ The forward and reverse indices add up to the half-length.
    sub.w r2, r9, r1
    adds r2, #1
    b.n .Lstore
.org 52
.Lstore:
