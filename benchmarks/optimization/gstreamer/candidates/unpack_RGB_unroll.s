// Unroll the 16-pixel C loop while keeping its ordered LD3/ST4 pairs.
.text
.globl region
.type region,%function
region:
    cmp x15, #32
    b.lo .Ltail
    // Bias by 16 so the subtraction also tests whether another pair fits.
    sub x15, x15, #16
.Lpair:
    ld3 {v1.16b, v2.16b, v3.16b}, [x13], #48
    st4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    ld3 {v1.16b, v2.16b, v3.16b}, [x13], #48
    st4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    subs x15, x15, #32
    b.hi .Lpair
    add x15, x15, #16
    cbz x15, orig_0xa4b08
.Ltail:
    ld3 {v1.16b, v2.16b, v3.16b}, [x13], #48
    subs x15, x15, #16
    st4 {v0.16b, v1.16b, v2.16b, v3.16b}, [x14], #64
    b orig_0xa4b08
.size region, .-region
