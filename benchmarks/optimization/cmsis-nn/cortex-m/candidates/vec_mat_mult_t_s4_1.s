.syntax unified
.thumb
.text
subs r4, #1
mov r0, r1
ldrh r3, [r1, #2]!
add r0, r2
orr.w r3, r3, r3, lsl #8
ldrh r0, [r0, #2]
uxtb16 r3, r3
lsl.w r5, r3, #4
orr.w r0, r0, r0, lsl #8
uxtb16 r0, r0
sxtb16 r3, r3
lsl.w r6, r0, #4
sxtb16 r6, r6
ror.w r3, r3, #4
sxtb16 r8, r3
ror.w r6, r6, #4
sxtb16 r0, r0
sxtb16 r5, r5
sxtb16 r11, r6
ror.w r0, r0, #4
ldr r3, [r7, #4]!
ror.w r5, r5, #4
sxtb16 r9, r5
sxtb16 r0, r0
sxtab16 r5, r10, r3
sxtab16 r3, r10, r3, ror #8
smlad r6, r5, r9, lr
smlad lr, r3, r8, r6
smlad r6, r5, r11, r12
smlad r12, r3, r0, r6
