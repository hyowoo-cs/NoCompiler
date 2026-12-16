.syntax unified
.thumb
.text
adds r7, r5, r6
ldr r0, [r5, r6]
mov r3, lr
ldr.w r2, [lr, r6]
add.w r4, lr, r6
ldr r5, [sp, #44]
add.w lr, r5, r6
smlald r8, r10, r2, r0
ldr.w r12, [r5, r6]
adds r6, #8
smlald r9, r11, r12, r0
ldr r2, [r7, #4]
ldr r0, [r4, #4]
ldr r5, [sp, #40]
smlald r8, r10, r0, r2
ldr.w r7, [lr, #4]
mov lr, r3
ldr r3, [sp, #36]
smlald r9, r11, r7, r2
cmp r3, r6
