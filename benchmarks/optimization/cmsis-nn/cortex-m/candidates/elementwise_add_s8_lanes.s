.syntax unified
.thumb
.text
    sxtab16 r2, r1, r0, ror #8
    sxtab16 r8, r1, r0
    str r2, [sp, #48]
    uxth.w r5, r8
    ror.w r3, r6, #8
    ldr.w r12, [sp, #88]
    lsls r5, r4
    ldr r2, [sp, #8]
    lsl.w r5, r5, r11
    sxtb16 r3, r3
    sadd16 r0, r3, r2
    sxtab16 r6, r2, r6
    movs r1, #0
    mov.w r7, #1073741824
    smlal r7, r1, r5, r12
    str r0, [sp, #44]
    b.n .Lscale
.org 70
.Lscale:
