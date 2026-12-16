.syntax unified
.thumb
.text
    add.w	r11, r11, #2
    ldrd	r9, r2, [r0, #4]
    ldr.w	r4, [r10, #4]
    ldr.w	r8, [r7, #4]
    lsl.w	r4, r4, r12
    umull	r2, r3, r8, r2
    mov.w	r8, #0
    umlal	r2, r3, r4, r9
    ldr	r1, [r0, #28]
    lsrs	r2, r1
    rsb.w	r5, r1, #32
    subs	r1, #32
    lsl.w	r5, r3, r5
    orr.w	r2, r2, r5
