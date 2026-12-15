# fp_lip_l.s's g on the perturbed argument x' = d1 (a wrapper: d0 := d1, then g's code).
	.text
	.globl g
	.p2align 2
	.type g,@function
g:
    fmov d0, d1
    fmov d2, #3.0
    fmul d1, d0, d0
    fmadd d0, d2, d0, d1
    ret
	.size g, .-g
