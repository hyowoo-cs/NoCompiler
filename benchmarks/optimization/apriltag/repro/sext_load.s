// B4 reproducer: the same sign-extended 32-bit load written two ways.
    .text
    .globl ldr_sxtw
    .p2align 2
ldr_sxtw:
    ldr w8, [x0]
    sxtw x0, w8
    ret
    .size ldr_sxtw, .-ldr_sxtw
    .globl ldrsw_
    .p2align 2
ldrsw_:
    ldrsw x0, [x0]
    ret
    .size ldrsw_, .-ldrsw_
    .globl cmpw
    .p2align 2
cmpw:
    ldr w8, [x0]
    cmp w8, #1
    cset x0, lt
    ret
    .size cmpw, .-cmpw
    .globl cmpx
    .p2align 2
cmpx:
    ldrsw x8, [x0]
    cmp x8, #1
    cset x0, lt
    ret
    .size cmpx, .-cmpx
