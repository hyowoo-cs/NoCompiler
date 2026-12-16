# fp_mean_l.s:meanf as clang -O3 and -O2 compile CMSIS's arm_mean_f32: the remainder loop
# counting a register other than n (n kept for the division) and branching back to the exit block
# (`b 5f`, before it in the code), entered also from before the vector loop (n = 1)
# meanu2: unrolled twice, a scalar accumulator, the pointer one element ahead (`ldur [x12, #-4]`)
# meanv2: a .2s accumulator from a constant pool (+0, -0), merged (faddp) before the remainder
	.section .rodata.cst8,"aM",@progbits,8
	.p2align 3
.LM0:
	.word 0x00000000
	.word 0x80000000
	.text
	.globl meanu2
	.p2align 2
	.type meanu2,@function
meanu2:
    cbz   w1, 6f
    subs  w8, w1, #1
    b.eq  7f
    add   x10, x8, #1
    movi  d0, #0000000000000000
    and   x11, x10, #0x1fffffffe
    add   x12, x0, #4
    sub   w8, w1, w11
    mov   x13, x11
    add   x9, x0, x11, lsl #2
3:  ldur  s1, [x12, #-4]
    subs  x13, x13, #2
    fadd  s0, s0, s1
    ldr   s1, [x12], #8
    fadd  s0, s0, s1
    b.ne  3b
    cmp   x10, x11
    b.ne  8f
5:  ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
6:  movi  d0, #0000000000000000
    ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
7:  movi  d0, #0000000000000000
    mov   w8, w1
    mov   x9, x0
8:  ldr   s1, [x9], #4
    subs  w8, w8, #1
    fadd  s0, s0, s1
    b.ne  8b
    b     5b
	.size meanu2, .-meanu2

	.globl meanv2
	.p2align 2
	.type meanv2,@function
meanv2:
    cbz   w1, 6f
    subs  w8, w1, #1
    b.eq  7f
    add   x10, x8, #1
    adrp  x12, .LM0
    and   x11, x10, #0x1fffffffe
    sub   w8, w1, w11
    add   x9, x0, x11, lsl #2
    ldr   d0, [x12, :lo12:.LM0]
    mov   x12, x11
3:  ldr   d1, [x0], #8
    subs  x12, x12, #2
    fadd  v0.2s, v0.2s, v1.2s
    b.ne  3b
    faddp s0, v0.2s
    cmp   x10, x11
    b.ne  8f
5:  ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
6:  movi  d0, #0000000000000000
    ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
7:  movi  d0, #0000000000000000
    mov   w8, w1
    mov   x9, x0
8:  ldr   s1, [x9], #4
    subs  w8, w8, #1
    fadd  s0, s0, s1
    b.ne  8b
    b     5b
	.size meanv2, .-meanv2

# meanu2 with the second element's load one element too far (`ldr s1, [x12, #4]`)
	.globl meanu2bad
	.p2align 2
	.type meanu2bad,@function
meanu2bad:
    cbz   w1, 6f
    subs  w8, w1, #1
    b.eq  7f
    add   x10, x8, #1
    movi  d0, #0000000000000000
    and   x11, x10, #0x1fffffffe
    add   x12, x0, #4
    sub   w8, w1, w11
    mov   x13, x11
    add   x9, x0, x11, lsl #2
3:  ldur  s1, [x12, #-4]
    subs  x13, x13, #2
    fadd  s0, s0, s1
    ldr   s1, [x12, #4]
    add   x12, x12, #8
    fadd  s0, s0, s1
    b.ne  3b
    cmp   x10, x11
    b.ne  8f
5:  ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
6:  movi  d0, #0000000000000000
    ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
7:  movi  d0, #0000000000000000
    mov   w8, w1
    mov   x9, x0
8:  ldr   s1, [x9], #4
    subs  w8, w8, #1
    fadd  s0, s0, s1
    b.ne  8b
    b     5b
	.size meanu2bad, .-meanu2bad
