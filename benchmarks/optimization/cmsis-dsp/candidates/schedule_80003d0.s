@ Reschedule the loop body before the original back edge.
.syntax unified
.thumb
.text
    ldr r3, [r5]
    ldr r4, [r0, #4]
    subs r1, #4
    ldr r7, [r0]
    ldr.w r10, [r0, #8]
    smlald r11, r6, r3, r7
    ldr r3, [r5, #4]
    ldr.w r9, [r0, #12]
    add.w r0, r0, #16
    smlald r11, r6, r3, r4
    ldr r3, [r5, #8]
    smlald r11, r6, r3, r10
    ldr r3, [r5, #12]
    add.w r5, r5, #16
    smlald r11, r6, r3, r9
