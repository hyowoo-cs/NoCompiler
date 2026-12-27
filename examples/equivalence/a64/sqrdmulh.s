// Q31 ties: (+1,-1)*2^30 -> (1,0). The .2s write clears the high half.
.text
.globl f
.type f,%function
f:
    mov w1, #1
    dup v0.4s, w1
    mov w1, #-1
    mov v0.s[1], w1
    mov w1, #0x40000000
    dup v1.4s, w1
    sqrdmulh v0.2s, v0.2s, v1.2s
    str q0, [x0]

    // Just below +0.5, just below -0.5, MIN*MIN, MIN*MAX.
    mov w1, #0x80000000
    dup v0.4s, w1
    dup v1.4s, w1
    mov w1, #1
    mov v0.s[0], w1
    mov w1, #-1
    mov v0.s[1], w1
    mov w1, #0x3fffffff
    mov v1.s[0], w1
    add w1, w1, #2
    mov v1.s[1], w1
    mov w1, #0x7fffffff
    mov v1.s[3], w1
    sqrdmulh v0.4s, v0.4s, v1.4s
    str q0, [x0, #16]
    ret
.size f, .-f
