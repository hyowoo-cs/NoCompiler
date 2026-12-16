@ Reschedule the loop body before the original back edge.
.syntax unified
.thumb
.text
    ldr r3, [r5]
    ldr r7, [r6]
    ldr.w r9, [r6, #12]
    smlald r0, r4, r3, r7
    ldr.w r11, [r6, #4]
    ldr r3, [r5, #4]
    subs r1, #4
    smlald r0, r4, r3, r11
    ldr r3, [r5, #8]
    ldr.w r10, [r6, #8]
    add.w r6, r6, #16
    smlald r0, r4, r3, r10
    ldr r3, [r5, #12]
    add.w r5, r5, #16
    smlald r0, r4, r3, r9
