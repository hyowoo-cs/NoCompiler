@ Reschedule the DSP loop body. The original back edge follows these 56 bytes.
.syntax unified
.thumb
.text
    ldr.w r4, [r1, r7, lsl #2]
    ldr.w r3, [r0, r7, lsl #2]
    sxtab16 r5, lr, r3, ror #8
    sxtab16 r6, r11, r4, ror #8
    sxtab16 r4, r11, r4
    smlad r2, r6, r5, r2
    sxtab16 r3, lr, r3
    ldr.w r6, [r8, r7, lsl #2]
    adds r7, #1
    smlad r2, r4, r3, r2
    sxtab16 r4, r11, r6, ror #8
    cmp r12, r7
    sxtab16 r6, r11, r6
    smlad r5, r4, r5, r9
    smlad r9, r6, r3, r5
