// arm_depthwise_conv_3x3_s8 (CMSIS-NN v8.0.0, libcmsis-nn.so): the three 3x3 taps of the 4-channel loop,
// region [0x185f4, 0x186dc). The original sign-extends the 4 input and 4 kernel bytes of a tap with
// ldr w; dup; lsl; ins x2; ushl (by the rodata vector q6 = {24, 16, 0, 0}); ins d; ssra/sshr #24
// (16 instructions); here ldr s; sshll .8h; saddw (input + input_offset) / sshll .4s; mla (7).
// Same loads (4 bytes at the same addresses, same order), same accumulator v7, same branches.
    .text
    .p2align 2
dw3x3_taps:                                // 0x185f4
    tbnz    x26, #63, .Ltap2
    ldr     s18, [x17, x3]
    ldr     s19, [x4]
    sshll   v18.8h, v18.8b, #0
    sshll   v19.8h, v19.8b, #0
    saddw   v16.4s, v3.4s, v18.4h
    sshll   v17.4s, v19.4h, #0
    mla     v7.4s, v16.4s, v17.4s
.Ltap2:
    ldr     s18, [x6, x3]
    ldr     s19, [x4, x8]
    cmp     x26, x25
    sshll   v18.8h, v18.8b, #0
    sshll   v19.8h, v19.8b, #0
    saddw   v16.4s, v3.4s, v18.4h
    sshll   v17.4s, v19.4h, #0
    mla     v7.4s, v16.4s, v17.4s
    b.ge    .-0x54                         // 0x185e0
    ldr     s18, [x14, x3]
    ldr     s19, [x4, x21]
    sshll   v18.8h, v18.8b, #0
    sshll   v19.8h, v19.8b, #0
    saddw   v16.4s, v3.4s, v18.4h
    sshll   v17.4s, v19.4h, #0
    mla     v7.4s, v16.4s, v17.4s
    b       .-0x74                         // 0x185e0
    .rept 33                               // unreachable padding to 0x186dc
    nop
    .endr
