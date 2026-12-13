// uzp1/uzp2 of zip1/zip2 give the inputs back; ext #0 copies. `perm_wrong` picks trn2.
	.text
	.globl perm_zip
perm_zip:
	ldr q0, [x0]
	ldr q1, [x1]
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	uzp1 v4.16b, v2.16b, v3.16b
	uzp2 v7.16b, v2.16b, v3.16b
	trn1 v5.16b, v4.16b, v7.16b
	str q5, [x2]
	ret

	.globl perm_ext
perm_ext:
	ldr q0, [x0]
	ldr q1, [x1]
	ext v4.16b, v0.16b, v0.16b, #0
	ext v7.16b, v1.16b, v1.16b, #0
	trn1 v5.16b, v4.16b, v7.16b
	str q5, [x2]
	ret

	.globl perm_wrong
perm_wrong:
	ldr q0, [x0]
	ldr q1, [x1]
	ext v4.16b, v0.16b, v0.16b, #0
	ext v7.16b, v1.16b, v1.16b, #0
	trn2 v5.16b, v4.16b, v7.16b
	str q5, [x2]
	ret
