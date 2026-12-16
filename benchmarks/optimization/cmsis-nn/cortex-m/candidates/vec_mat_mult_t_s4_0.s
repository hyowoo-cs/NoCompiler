.syntax unified
.thumb
.text
mov r6, r1
add r6, r3
ldrh r5, [r1, #2]!
ldrh r6, [r6, #2]
subs r4, #1
orr.w r5, r5, r5, lsl #8
orr.w r6, r6, r6, lsl #8
uxtb16 r5, r5
lsl.w r0, r5, #4
sxtb16 r5, r5
sxtb16 r0, r0
ror.w r5, r5, #4
sxtb16 r12, r5
uxtb16 r6, r6
ldr r5, [r8, #4]!
ror.w r0, r0, #4
lsl.w r7, r6, #4
sxtb16 r7, r7
sxtb16 lr, r0
sxtb16 r6, r6
ror.w r7, r7, #4
ror.w r6, r6, #4
sxtab16 r0, r10, r5
sxtab16 r5, r10, r5, ror #8
smlad r2, r0, lr, r11
sxtb16 r7, r7
smlad r11, r5, r12, r2
sxtb16 r6, r6
smlad r0, r0, r7, r9
smlad r9, r5, r6, r0
