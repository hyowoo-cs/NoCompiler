@ Replace the paired-word activation clamp in arm_max_pool_s8.
.syntax unified
.thumb
.text
    add.w lr, r0, #2
    ldr.w r9, [sp, #96]
    uxtb r2, r11
    orr.w r2, r2, r2, lsl #8
    pkhbt r2, r2, r2, lsl #16
    uxtb.w r3, r9
    orr.w r3, r3, r3, lsl #8
    pkhbt r3, r3, r3, lsl #16
.Lpair:
    ldr.w r1, [r8]
    ldr.w r0, [r8, #4]
    ssub8 r4, r1, r2
    sel r1, r1, r2
    ssub8 r4, r0, r2
    sel r0, r0, r2
    ssub8 r4, r3, r1
    sel r1, r1, r3
    ssub8 r4, r3, r0
    sel r0, r0, r3
    str.w r1, [r8]
    str.w r0, [r8, #4]
    add.w r8, r8, #8
    sub.w lr, lr, #2
    cmp.w lr, #2
    bgt .Lpair
    b.w .Ltail
.org 274
.Ltail:
