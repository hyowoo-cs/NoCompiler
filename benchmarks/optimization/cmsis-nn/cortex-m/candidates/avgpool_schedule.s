.syntax unified
.thumb
.text
adds r6, r0, r5
ldr r3, [r11, #16]!
adds r5, #4
ldrsb.w lr, [r6, #3]
ldr.w r2, [r11, #4]
qadd r3, lr, r3
str.w r3, [r11]
ldrsb.w r3, [r6, #4]
qadd r2, r3, r2
ldr.w r3, [r11, #8]
str.w r2, [r11, #4]
ldrsb.w r2, [r6, #5]
qadd r2, r2, r3
ldr.w r3, [r11, #12]
str.w r2, [r11, #8]
ldrsb.w r2, [r6, #6]
add.w r6, r12, r5
qadd r2, r2, r3
str.w r2, [r11, #12]
adds r3, r6, #4
