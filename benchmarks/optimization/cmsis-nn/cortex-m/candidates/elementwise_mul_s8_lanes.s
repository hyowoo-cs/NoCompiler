.syntax unified
.thumb
.text
    sxtb16 r5, r7, ror #8
    sxtab16 r10, r0, r7, ror #8
    sxtab16 r7, r0, r7
    ldr r0, [sp, #20]
    sxtb16 r4, r6, ror #8
    sxtab16 r1, r0, r6, ror #8
    sxtab16 r6, r0, r6
    str r1, [sp, #32]
    b.n .Lproducts
.org 44
.Lproducts:
