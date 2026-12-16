.text
    ldp w7, w16, [x26, #8]
    madd w7, w27, w7, w2
    madd w7, w7, w16, w14
    ldr x16, [sp, #152]
    ldp w16, w3, [x16, #12]
    str w3, [sp, #128]
    madd w16, w1, w16, w17
    madd w16, w16, w3, w19
    ldr w3, [x26, #16]
    madd w7, w7, w3, w4
    ldr x3, [sp, #136]
    ldrsb w7, [x3, w7, sxtw]
    ldr x3, [sp, #144]
    ldrsb w16, [x3, w16, sxtw]
    ldr w3, [sp, #112]
    add w7, w7, w3
    madd w0, w7, w16, w0
    b .Lnext
.org 72
.Lnext:
