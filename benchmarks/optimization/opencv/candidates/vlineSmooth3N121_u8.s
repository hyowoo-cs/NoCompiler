// Candidate for cv::cpu_baseline::(anon)::vlineSmooth3N121<uint8_t, ufixedpoint16>
// (OpenCV 4.12.0 modules/imgproc/src/smooth.simd.hpp; GaussianBlur 3x3 8U, vertical pass).
// x0 = src (3 row pointers to uint16 fixed point u8.8), x3 = dst (uint8), w4 = len.
// dst[i] = sat8((s0[i] + 2*s1[i] + s2[i] + 512) >> 10)
//        = sat8((v + 128) >> 8) with v = uhadd(uhadd(s0, s2), s1)   (exact: each halving drops a bit
//          that cannot cross a rounding boundary), so the vector body stays in 16-bit lanes:
//          4 uhadd + 2 uqrshrn per 16 pixels instead of 4 ushll + 8 uaddw + 4 uqrshrn + 2 uqxtn.
// Same ABI, same loads/stores in the same order per iteration, same scalar tail as the original.
    .text
    .globl vline3
    .p2align 2
    .type vline3,%function
vline3:
    subs w9, w4, #16
    b.ge .Lvec
    mov w8, wzr
    b .Ltail
.Lvec:
    mov x10, xzr
    mov x8, xzr
.Lloop:
    ldp x12, x11, [x0]
    add x11, x11, x10
    add x12, x12, x10
    ldp q0, q1, [x11]
    ldr x11, [x0, #16]
    ldp q3, q4, [x12]
    add x11, x11, x10
    add x10, x10, #32
    ldp q6, q7, [x11]
    uhadd v3.8h, v3.8h, v6.8h
    uhadd v4.8h, v4.8h, v7.8h
    uhadd v3.8h, v3.8h, v0.8h
    uhadd v4.8h, v4.8h, v1.8h
    uqrshrn v1.8b, v3.8h, #8
    uqrshrn2 v1.16b, v4.8h, #8
    str q1, [x3, x8]
    add x8, x8, #16
    cmp x8, x9
    b.ls .Lloop
.Ltail:
    cmp w8, w4
    b.ge .Lret
    mov w8, w8
    mov w9, w4
.Lscalar:
    ldp x12, x10, [x0, #8]
    ldr x11, [x0]
    ldrh w11, [x11, x8, lsl #1]
    ldrh w10, [x10, x8, lsl #1]
    ldrh w12, [x12, x8, lsl #1]
    add w10, w11, w10
    add w10, w10, w12, lsl #1
    add w10, w10, #512
    lsr w10, w10, #10
    strb w10, [x3, x8]
    add x8, x8, #1
    cmp x9, x8
    b.ne .Lscalar
.Lret:
    ret
    .size vline3, .-vline3
