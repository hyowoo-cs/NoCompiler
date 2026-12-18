@ Reschedule the DSP loop body. The original back edge follows these 56 bytes.
.syntax unified
.thumb
.text
    ldr.w r3, [r6, r7, lsl #2]
    sxtb16 r4, r3, ror #8
    ldr.w r0, [r5, r7, lsl #2]
    sxtb16 r3, r3
    sxtab16 r1, lr, r0, ror #8
    sxtab16 r0, lr, r0
    smlad r4, r4, r1, r9
    smlad r9, r3, r0, r4
    ldr.w r3, [r11, r7, lsl #2]
    sxtb16 r4, r3, ror #8
    adds r7, #1
    smlad r1, r4, r1, r8
    sxtb16 r3, r3
    smlad r8, r3, r0, r1
    cmp r12, r7
