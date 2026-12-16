.syntax unified
.thumb
.text
ldr r3, [sp, #48]
ldr.w r12, [sp, #40]
ldr.w r9, [sp, #60]
ldr r1, [sp, #44]
ldr r2, [sp, #64]
smull r0, r7, r5, r1
smlal r0, r7, r4, r3
ldr r4, [r10, #16]!
smlal r0, r7, r8, r2
smlal r0, r7, r6, r9
smlal r0, r7, r4, r12
str.w r11, [sp, #52]
ldr r6, [sp, #56]
lsrs r0, r6
ldr.w r11, [sp, #36]
lsl.w r7, r7, r11
orrs r0, r7
str r0, [lr, #16]!
smull r7, r5, r5, r3
ldr.w r2, [r10, #4]
smlal r7, r5, r8, r9
mov r8, r1
smlal r7, r5, r4, r1
ldr r1, [sp, #64]
smlal r7, r5, r2, r12
smlal r7, r5, r0, r1
lsl.w r5, r5, r11
lsrs r7, r6
orrs r7, r5
str.w r7, [lr, #4]
smull r5, r4, r4, r3
ldr.w r6, [r10, #8]
smlal r5, r4, r2, r8
smlal r5, r4, r6, r12
smlal r5, r4, r0, r9
ldr.w r9, [sp, #56]
smlal r5, r4, r7, r1
lsr.w r0, r5, r9
lsl.w r5, r4, r11
mov r4, r6
orr.w r6, r5, r0
str.w r6, [lr, #8]
smull r0, r2, r2, r3
ldr.w r5, [r10, #12]
smlal r0, r2, r4, r8
ldr r3, [sp, #60]
smlal r0, r2, r5, r12
smlal r0, r2, r7, r3
smlal r0, r2, r6, r1
lsl.w r2, r2, r11
ldr.w r11, [sp, #52]
lsr.w r0, r0, r9
orr.w r8, r2, r0
str.w r8, [lr, #12]
subs.w r11, r11, #1
