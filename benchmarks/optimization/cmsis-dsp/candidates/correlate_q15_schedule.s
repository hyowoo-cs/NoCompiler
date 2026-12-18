.syntax unified
.thumb
.text
mov r10, r6
add.w r6, r6, r8, lsl #3
mov lr, r5
ldr r5, [sp, #52]
str r6, [sp, #60]
ldr.w r6, [r5, r8, lsl #3]
add.w r5, r5, r8, lsl #3
smlald r4, r0, r7, r6
str r5, [sp, #56]
add.w r8, r8, #1
strd r4, r0, [sp, #64]
ldr r0, [sp, #60]
ldr r7, [r0, #4]
ldr.w r5, [r0, #6]
ldr r0, [sp, #56]
smlald r9, r2, r7, r6
smlald r12, r11, lr, r6
ldr.w lr, [r0, #4]
smlald r1, r3, r5, r6
mov r6, r10
ldrd r4, r0, [sp, #64]
ldr.w r10, [sp, #48]
smlald r12, r11, r7, lr
cmp r10, r8
smlald r4, r0, r5, lr
strd r4, r0, [sp, #64]
ldrd r7, r4, [sp, #60]
ldr r0, [sp, #68]
ldr r5, [r7, #8]
ldr.w r7, [r7, #10]
smlald r9, r2, r5, lr
smlald r1, r3, r7, lr
