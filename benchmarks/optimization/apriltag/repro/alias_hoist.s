// alias.c's inc with t->in, t->out, t->n loaded once (what `restrict` would allow).
    .text
    .globl inc_h
    .p2align 2
inc_h:
    ldr w8, [x0]
    cmp w8, #1
    b.lt .LH3
    ldp x9, x10, [x0, #8]
    sxtw x11, w8
    mov x8, xzr
.LH2:
    ldrb w12, [x9, x8]
    add w12, w12, #1
    strb w12, [x10, x8]
    add x8, x8, #1
    cmp x8, x11
    b.lt .LH2
.LH3:
    ret
    .size inc_h, .-inc_h
