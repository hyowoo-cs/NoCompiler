	// sum3: the region [sum3, sum3 + 8) adds b and c to a; the code after it doubles the sum
	.text
	.globl	sum3
	.p2align	2
	.type	sum3,%function
sum3:
	add	x0, x0, x1
	add	x0, x0, x2
	lsl	x0, x0, #1
	ret
	.size	sum3, .-sum3
