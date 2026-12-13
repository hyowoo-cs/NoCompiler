// A lane identity the path checker's normal forms do not reach, left as a goal (a hand-supplied
// goal, docs/implementation/relational-checker.md §9) and closed by bv_decide: 16-bit lanes times 4
// by one shift (shl4) or by two doublings (add2x2); add3 is wrong (times 3).
	.text
	.globl	shl4
	.p2align	2
shl4:
	shl	v0.8h, v0.8h, #2
	fmov	x0, d0
	ret

	.globl	add2x2
	.p2align	2
add2x2:
	add	v0.8h, v0.8h, v0.8h
	add	v0.8h, v0.8h, v0.8h
	fmov	x0, d0
	ret

	.globl	add3
	.p2align	2
add3:
	add	v1.8h, v0.8h, v0.8h
	add	v0.8h, v1.8h, v0.8h
	fmov	x0, d0
	ret
