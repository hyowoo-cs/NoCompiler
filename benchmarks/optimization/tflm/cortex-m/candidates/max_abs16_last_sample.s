.syntax unified
.thumb
.text
    ldrsh.w r6, [r2, #6]
    cmp r4, r3
    it gt
    movgt r5, r4
    sxth r4, r5
    mov r3, r4
