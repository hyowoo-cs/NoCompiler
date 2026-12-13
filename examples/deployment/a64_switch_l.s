	// switch (x) through a byte table of branch offsets (br x3): 10, 20, 30, 40, else 0
	.text
	.globl	f
	.p2align	2
	.type	f,@function
f:
	cmp	w0, #3
	b.hi	.Ldef
	adrp	x1, .Ltab
	add	x1, x1, :lo12:.Ltab
	ldrb	w2, [x1, w0, uxtw]
	adr	x3, .Lb0
	add	x3, x3, w2, uxtb #2
	br	x3
.Lb0:
	mov	x0, #10
	ret
.Lb1:
	mov	x0, #20
	ret
.Lb2:
	mov	x0, #30
	ret
.Lb3:
	mov	x0, #40
	ret
.Ldef:
	mov	x0, #0
	ret
	.size	f, .-f
	.section	.rodata
.Ltab:
	.byte	0, 2, 4, 6
