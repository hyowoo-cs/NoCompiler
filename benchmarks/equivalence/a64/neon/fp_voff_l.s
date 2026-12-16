# out[i] = x[i] + a (binary32, uint32_t count), one element per iteration (CMSIS-DSP's
# arm_offset_f32 at -O2, no vectorization); fp_voff_r.s: as clang vectorizes it.
	.text
	.globl offs
	.p2align 2
	.type offs,@function
offs:
    cbz  w2, 2f
1:  ldr  s1, [x0], #4
    subs w2, w2, #1
    fadd s1, s1, s0
    str  s1, [x1], #4
    b.ne 1b
2:  ret
	.size offs, .-offs
