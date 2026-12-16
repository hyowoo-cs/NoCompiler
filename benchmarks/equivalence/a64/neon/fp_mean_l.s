# CMSIS-DSP's arm_mean_f32 (clang -O2): the sum of n binary32 elements divided by n as binary32
# (`ucvtf s1, w1`); the loop counts down a copy of n (`mov w8, w1`)
	.text
	.globl meanf
	.p2align 2
	.type meanf,@function
meanf:
    movi  d0, #0000000000000000
    cbz   w1, 3f
    mov   w8, w1
2:  ldr   s1, [x0], #4
    subs  w8, w8, #1
    fadd  s0, s0, s1
    b.ne  2b
3:  ucvtf s1, w1
    fdiv  s0, s0, s1
    str   s0, [x2]
    ret
	.size meanf, .-meanf
