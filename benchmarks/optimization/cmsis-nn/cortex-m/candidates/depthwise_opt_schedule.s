.syntax unified
.thumb
.text
str.w r12, [sp, #256]
mov r1, r8
mov r0, lr
subs r7, #1
ldr.w lr, [r2, r11]
ror.w r4, lr, #8
ldr.w r12, [r6]
sxtb16 r4, r4
mov r8, r9
ldr r5, [r2]
sxtb16 r10, r5
ldr.w r9, [r6, r11, lsl #1]
sxtb16 r11, lr
ror.w r5, r5, #8
pkhtb r3, r9, r12, asr #16
sxtb16 r5, r5
mov lr, r0
pkhbt r0, r9, r12, lsl #16
ldr.w r12, [sp, #256]
mov r9, r8
mov r8, r1
pkhbt r1, r11, r10, lsl #16
smlad r8, r0, r1, r8
pkhbt r0, r5, r4, lsl #16
ldr r1, [sp, #240]
smlad r9, r3, r0, r9
ldr r0, [r6, #4]
ldr r1, [r6, r1]
pkhbt r3, r1, r0, lsl #16
pkhtb r0, r1, r0, asr #16
pkhtb r1, r10, r11, asr #16
smlad lr, r3, r1, lr
pkhtb r1, r4, r5, asr #16
ldr.w r11, [sp, #248]
smlad r12, r0, r1, r12
lsls r0, r7, #16
ldr r0, [sp, #252]
add r2, r0
ldr r0, [sp, #244]
add r6, r0
