// Vectorize rows with the layer below the master buffer.
    .text
    .globl region
    .p2align 2
    .type region,%function
region:
    cmp w21, w23
    b.ge orig_0xedb74
    ldr x6, [x20, #272]
    madd w9, w21, w0, w22
    sub w2, w24, w22
.Lrow:
    add w1, w2, w9
    cmp w24, w22
    b.ge .Lnext
    sub w10, w9, w1
    cmp w10, #16
    b.ls .Lscalar
    cmp w9, w1
    b.lo .Lscalar
    // 48-bit pointers (user addresses), and the row's costmap_ and master cells W + 8 apart
    mov x14, #0x1000000000000
    cmp x6, x14
    b.hs .Lscalar
    cmp x19, x14
    b.hs .Lscalar
    // costmap_'s row below master's (by W + 8), else above it, else scalar
    add x12, x6, x10
    add x12, x12, #8
    cmp x12, x19
    b.hi .Lscalar
.Lbelow:
    // q = (W - 1) / 16 vector steps from the row start w13
    sub w12, w10, #1
    lsr w12, w12, #4
    mov w13, w1
    mov w11, #0
.Lvbelow:
    movi v2.16b, #1
    ldr q0, [x6, x1]
    ldr q1, [x19, x1]
    add v0.16b, v0.16b, v2.16b
    add v1.16b, v1.16b, v2.16b
    umax v0.16b, v0.16b, v1.16b
    sub v0.16b, v0.16b, v2.16b
    str q0, [x19, x1]
    add w1, w1, #16
    add w11, w11, #1
    sub w10, w9, w1
    cmp w10, #16
    b.hi .Lvbelow
.Lscalar:
.Lcell:
    ldr x6, [x20, #272]
    ldrb w10, [x6, w1, uxtw]
    mov w8, w1
    add w1, w1, #1
    cmp w10, #255
    b.eq .Lskip
    ldrb w7, [x19, x8]
    cmp w7, #255
    ccmp w10, w7, #2, ne
    b.ls .Lskip
    strb w10, [x19, x8]
.Lskip:
    cmp w9, w1
    b.ne .Lcell
.Lnext:
    add w21, w21, #1
    add w9, w9, w0
    cmp w23, w21
    b.ne .Lrow
    b orig_0xedb74
    .size region, .-region
