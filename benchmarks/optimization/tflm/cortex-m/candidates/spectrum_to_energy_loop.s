@ 0x80000bc..0x8000146 in the Cortex-M7 signal image.
.syntax unified
.thumb
.text
    ldr r5, [sp, #40]
    sub.w r8, r10, r1
    add.w r5, r5, r1, lsl #2
    add.w r6, r6, r1, lsl #2
.Lloop:
    ldr r0, [r6]
    ldr r1, [r6, #4]
    ldr r2, [r6, #8]
    smuad r0, r0, r0
    smuad r1, r1, r1
    smuad r2, r2, r2
    str r0, [r5]
    ldrsh.w r3, [r6, #12]
    strd r1, r2, [r5, #4]
    ldrsh.w r0, [r6, #14]
    adds r6, #16
    subs.w r8, r8, #4
    mul r0, r0, r0
    smlabb r0, r3, r3, r0
    str r0, [r5, #12]
    add.w r5, r5, #16
    bne .Lloop
    b .Lexit
.org 138
.Lexit:
