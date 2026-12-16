.syntax unified
.thumb
.text
    @ Each byte contains two signed 4-bit weights. Pack each byte's
    @ low and high nibbles into the two halfwords the MAC consumes.
    sbfx r2, r3, #4, #4
    sbfx r12, r3, #12, #4
    sbfx r5, r3, #0, #4
    pkhbt r2, r5, r2, lsl #16
    sbfx r5, r3, #8, #4
    pkhbt r12, r5, r12, lsl #16
    ldr.w r3, [lr]
    ldr.w r5, [lr, r4, lsl #1]

    ldrh.w r7, [r9, #2]
    sbfx r4, r7, #4, #4
    sbfx r1, r7, #12, #4
    sbfx r9, r7, #0, #4
    pkhbt r4, r9, r4, lsl #16
    sbfx r9, r7, #8, #4
    pkhbt r1, r9, r1, lsl #16
    b.n .Lproducts
.org 100
.Lproducts:
