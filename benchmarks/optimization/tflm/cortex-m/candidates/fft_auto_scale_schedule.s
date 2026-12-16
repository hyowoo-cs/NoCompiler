.syntax unified
.thumb
.text
    ldrh r7, [r6, #2]
    add.w r3, r11, r9, lsl #1
    lsls r7, r0
    strh r7, [r1, #2]
    ldrh r2, [r3, #2]
    add.w r7, r10, r9, lsl #1
