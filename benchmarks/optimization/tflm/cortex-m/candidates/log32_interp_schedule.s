.syntax unified
.thumb
.text
.equ log_table_lo, 4650
.equ log_table_hi, 2048
    asrs	r2, r4, #9
    movw	r3, #log_table_lo
    movt	r3, #log_table_hi
    add.w	r5, r3, r2, lsl #1
    mov	r0, r4
    ldrh.w	r2, [r3, r2, lsl #1]
    bfc	r0, #9, #23
    ldrh	r3, [r5, #2]
    orr.w	r1, r2, r1, lsl #16
    subs	r3, r3, r2
    muls	r0, r3, r0
    add	r1, r4
    movw	r3, #45426
    mov.w	r2, #32768
    add.w	r0, r1, r0, asr #16
    movs	r1, #0
    umlal	r2, r1, r0, r3
    lsrs	r0, r2, #16
    orr.w	r0, r0, r1, lsl #16
    muls	r0, r6, r0
    add.w	r0, r0, #32768
    lsrs	r0, r0, #16
