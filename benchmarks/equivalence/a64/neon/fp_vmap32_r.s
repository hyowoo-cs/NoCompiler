# fp_vmap32_l.s as vector loops (n a multiple of 2 / 4): addd .2s in d registers, addq .4s,
# addbad subtracting.
	.text
	.globl addd
	.p2align 2
	.type addd,@function
addd:
    cbz  x3, 2f
    mov  x8, x3
1:  ldr  d0, [x0], #8
    ldr  d1, [x1], #8
    subs x8, x8, #2
    fadd v0.2s, v0.2s, v1.2s
    str  d0, [x2], #8
    b.ne 1b
2:  ret
	.size addd, .-addd
	.globl addq
	.p2align 2
	.type addq,@function
addq:
    cbz  x3, 2f
    mov  x8, x3
1:  ldr  q0, [x0], #16
    ldr  q1, [x1], #16
    subs x8, x8, #4
    fadd v0.4s, v0.4s, v1.4s
    str  q0, [x2], #16
    b.ne 1b
2:  ret
	.size addq, .-addq
	.globl addbad
	.p2align 2
	.type addbad,@function
addbad:
    cbz  x3, 2f
    mov  x8, x3
1:  ldr  q0, [x0], #16
    ldr  q1, [x1], #16
    subs x8, x8, #4
    fsub v0.4s, v0.4s, v1.4s
    str  q0, [x2], #16
    b.ne 1b
2:  ret
	.size addbad, .-addbad
