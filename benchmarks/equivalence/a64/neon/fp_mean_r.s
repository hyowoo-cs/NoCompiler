# fp_mean_l.s:meanf with the count n + 1 (a negative control)
	.text
	.globl meanbad
	.p2align 2
	.type meanbad,@function
meanbad:
    movi  d0, #0000000000000000
    cbz   w1, 3f
    mov   w8, w1
2:  ldr   s1, [x0], #4
    subs  w8, w8, #1
    fadd  s0, s0, s1
    b.ne  2b
3:  add   w9, w1, #1
    ucvtf s1, w9
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
	.size meanbad, .-meanbad
