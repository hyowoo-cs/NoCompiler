// ld1 of one lane against a scalar load and ins; `lane_wrong` inserts into lane 2.
	.text
	.globl lane_ld1
lane_ld1:
	ldr q0, [x0]
	ld1 {v0.h}[3], [x1]
	ld1 {v0.b}[9], [x3]
	str q0, [x2]
	ret

	.globl lane_ins
lane_ins:
	ldr q0, [x0]
	ldrh w9, [x1]
	ins v0.h[3], w9
	ldrb w10, [x3]
	ins v0.b[9], w10
	str q0, [x2]
	ret

	.globl lane_wrong
lane_wrong:
	ldr q0, [x0]
	ldrh w9, [x1]
	ins v0.h[2], w9
	ldrb w10, [x3]
	ins v0.b[9], w10
	str q0, [x2]
	ret
