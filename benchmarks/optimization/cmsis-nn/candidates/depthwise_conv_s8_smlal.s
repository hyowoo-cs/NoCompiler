// arm_depthwise_conv_s8, four output channels in the inner depthwise loop.
.text
    sub x13, x17, x19
.Lloop:
    ldr s6, [x21]
    ldrsb w18, [x24, w3, sxtw]
    subs x13, x13, #1
    add x21, x21, x7
    add w3, w3, w15
    sshll v6.8h, v6.8b, #0
    add w18, w14, w18
    fmov s7, w18
    smlal v5.4s, v6.4h, v7.h[0]
    b.gt .Lloop
    b .-0x58
    nop
    nop
