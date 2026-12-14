    .text
    .globl search
    .p2align 2
    .type search,%function
search:
    ldr x8, [x0, #32]
    cbz x8, .Lsearch_120
    ldr w10, [x0, #40]
    ldrh w13, [x1]
    mov w9, wzr
    ldrh w12, [x1, #2]
    ldrh w11, [x1, #4]
    cbz w2, .Lsearch_6c
    subs w14, w10, w2
    b.eq .Lsearch_6c
    ldr w9, [x0, #44]
    mov w15, #-1
    sub w16, w14, #1
    mov w17, #1
    lsl w15, w15, w14
    lsl w16, w17, w16
    sub w13, w13, w9
    sub w12, w12, w9
    sub w11, w11, w9
    and w13, w13, w15
    and w12, w12, w15
    add w9, w9, w16
    and w11, w11, w15
    add w13, w13, w9
    add w12, w12, w9
    add w11, w11, w9
    mov w9, w14
.Lsearch_6c:
    sub w14, w10, #1
    cmp w14, w9
    b.ge .Lsearch_80
.Lsearch_78:
    mov x0, x8
    ret 
.Lsearch_80:
    and w13, w13, #0xffff
    and w12, w12, #0xffff
    and w11, w11, #0xffff
    mov w15, #1
.Lsearch_90:
    ldr x10, [x8]
    cbz x10, .Lsearch_78
    lsr w16, w13, w14
    lsl w17, w15, w14
    mov w18, #2
    bfxil w18, w16, #0, #1
    and w16, w16, #0x1
    tst w17, w12
    csel w16, w16, w18, eq
    tst w17, w11
    orr w18, w16, #0x4
    csel w16, w16, w18, eq
    ldr x0, [x10, w16, uxtw #3]
    cbz x0, .Lsearch_dc
    sub w14, w14, #1
    mov x8, x0
    cmp w14, w9
    b.ge .Lsearch_90
.Lsearch_d8:
    ret 
.Lsearch_dc:
    ldr x9, [x10]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #8]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #16]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #24]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #32]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #40]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #48]
    cbnz x9, .Lsearch_120
    ldr x9, [x10, #56]
    mov x0, x8
    cbz x9, .Lsearch_d8
.Lsearch_120:
    mov x0, xzr
    ret 
    .size search, .-search
