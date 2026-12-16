# out[i] = a[i] + b[i] (binary32), a uint32_t count (cbz w3 / subs w3: a 32-bit counter); fp_vmap32_r.s
# as .2s and .4s vector loops counting elements.
	.text
	.globl adds
	.p2align 2
	.type adds,@function
adds:
    cbz  w3, 2f
1:  ldr  s0, [x0], #4
    ldr  s1, [x1], #4
    subs w3, w3, #1
    fadd s0, s0, s1
    str  s0, [x2], #4
    b.ne 1b
2:  ret
	.size adds, .-adds
