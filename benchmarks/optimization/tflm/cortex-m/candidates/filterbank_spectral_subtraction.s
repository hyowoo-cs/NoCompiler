.syntax unified
.thumb
.text
    push.w {r4-r11, lr}
    mov r4, r0
    mov r5, r1
    mov r6, r2
    mov r7, r3
    ldr.w r8, [r4]
    cmp r8, #0
    ble .Ldone
    ldrd r9, r10, [r4, #24]
    ldrb.w r11, [r4, #32]
    mov.w lr, #0

    cmp r10, #32
    bhs .Lwide
    rsb.w r12, r10, #32
    b .Lnarrow_loop

@ Narrow a shifted 64-bit quantity to its low word.
.macro shift_pair lo, hi, tmp, wide
.if \wide
    lsr.w \lo, \hi, r10
.else
    lsr.w \lo, \lo, r10
    lsl.w \tmp, \hi, r12
    orrs \lo, \tmp
.endif
.endm

.macro channel_loop wide
.Lchannel\@:
    add.w r0, r4, #4
    tst.w lr, #1
    it ne
    addne r0, #12
    ldrd r0, r1, [r0]
    ldr r2, [r5]
    ldr r3, [r7]
    umull r1, r3, r3, r1
    lsl.w r2, r2, r9
    umlal r1, r3, r2, r0
    shift_pair r1, r3, r0, \wide

    cmp r1, r2
    mov r0, r1
    it hi
    movhi r0, r2
    cmp r11, #0
    it ne
    movne r1, r0
    subs r0, r2, r0
    str.w r1, [r7], #4
    lsr.w r0, r0, r9

    ldr.w r1, [r5], #4
    ldr r3, [r4, #12]
    umull r1, r3, r1, r3
    shift_pair r1, r3, r2, \wide
    cmp r0, r1
    it lo
    movlo r0, r1
    str.w r0, [r6], #4
    add.w lr, lr, #1
    cmp lr, r8
    bne .Lchannel\@
    b .Ldone
.endm

.Lwide:
    sub.w r10, r10, #32
    channel_loop 1
.Lnarrow_loop:
    channel_loop 0
.Ldone:
    pop.w {r4-r11, pc}
