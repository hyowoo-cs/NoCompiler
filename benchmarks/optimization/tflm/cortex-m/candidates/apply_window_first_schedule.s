.syntax unified
.thumb
.text
ldrsh r7, [r1, r5]
ldrsh r6, [r0, r5]
adds r4, r1, r5
muls r6, r7, r6
add.w r9, r9, #4
adds r7, r0, r5
asr.w r6, r6, r3
ssat r6, #16, r6
cmp r8, r9
strh.w r6, [r12, r5]
