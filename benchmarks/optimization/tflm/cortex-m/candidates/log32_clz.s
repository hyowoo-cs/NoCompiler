.syntax unified
.thumb
.text
    clz r0, r0
    rsb.w r0, r0, #32
    subs r1, r0, #1
    mov.w r2, #0xffffffff
    lsls r2, r1
    nop.w
