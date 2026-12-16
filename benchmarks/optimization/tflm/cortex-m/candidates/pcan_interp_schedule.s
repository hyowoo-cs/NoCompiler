.syntax unified
.thumb
.text
    ldrsh	r0, [r5, #-8]
    bfc	r3, #10, #22
    muls	r0, r3, r0
    ldrsh	r1, [r5, #-10]
    asrs	r0, r0, #5
    add.w	r0, r0, r1, lsl #5
    muls	r0, r3, r0
    ldrh	r3, [r5, #-12]
    ldr	r1, [sp]
    add.w	r0, r0, #16384
    add.w	r0, r3, r0, lsr #15
