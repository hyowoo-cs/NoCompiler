// OcTreeBaseImpl<OcTreeNode,AbstractOccupancyOcTree>::computeRayKeys(const point3d& origin, const point3d& end,
// KeyRay& ray) const — candidate. Everything up to the DDA loop is the compiler's code (byte for byte). The
// compiler's loop keeps tMax[3], tDelta[3], step[3] and current_key[3] in stack arrays indexed by the axis
// `dim`, so every step goes store -> load through memory (tMax[dim] and the key are reloaded right after
// being stored). Here the loop holds them in registers (tMax d3/d1/d5, tDelta d16/d17/d18, step w13/w14/w15,
// key w16/w17/w18) and picks the axis with selects driven by the same two comparisons:
//   fcmp t0,t1 -> m = pl ? t1 : t0 ; fcmp m,t2 -> tMax[dim] = mi ? m : t2   (likewise tDelta/step/key)
// The FP operations are the compiler's, on the same values and in the same operand order: fcmp t0,t1;
// fcmp m,t2; fadd tDelta[dim], tMax[dim]; then the end test fcmp t1,t0; fcmp t2,m'; fcmp m'',length.
// The ray keys and ray.end_of_ray are stored exactly as before; the stack arrays (dead after the loop,
// below the entry sp) are no longer updated.
// DEPLOY version: the cold warning path (OCTOMAP_WARNING to std::cerr) is the original function's own block
// at +0x124, reached with the same frame (prologue identical); scripts/patch_link.py defines __nc_orig.
    .text
    .globl computeRayKeys
    .p2align 2
    .type computeRayKeys,%function
computeRayKeys:
    sub sp, sp, #112
    stp x29, x30, [sp, #80]
    stp x20, x19, [sp, #96]
    add x29, sp, #80
    ldr x12, [x3]
    mov x20, x1
    mov x19, x2
    str x12, [x3, #24]
    ldr s2, [x1]
    ldr d7, [x0, #56]
    ldr w11, [x0, #44]
    fcvt d3, s2
    fmul d0, d7, d3
    fcvtms w8, d0
    adds w15, w11, w8
    b.mi .LcomputeRayKeys_cut63b80
    lsl w8, w11, #1
    cmp w15, w8
    b.hs .LcomputeRayKeys_cut63b80
    ldr s4, [x20, #4]
    fcvt d1, s4
    fmul d0, d7, d1
    fcvtms w9, d0
    adds w14, w11, w9
    b.mi .LcomputeRayKeys_cut63b80
    cmp w14, w8
    b.hs .LcomputeRayKeys_cut63b80
    ldr s5, [x20, #8]
    fcvt d0, s5
    fmul d6, d7, d0
    fcvtms w9, d6
    adds w13, w11, w9
    b.mi .LcomputeRayKeys_cut63b80
    cmp w13, w8
    b.hs .LcomputeRayKeys_cut63b80
    ldr s6, [x19]
    fcvt d16, s6
    fmul d16, d7, d16
    fcvtms w9, d16
    adds w9, w11, w9
    b.mi .LcomputeRayKeys_cut63b80
    cmp w9, w8
    b.hs .LcomputeRayKeys_cut63b80
    ldr s16, [x19, #4]
    fcvt d17, s16
    fmul d17, d7, d17
    fcvtms w10, d17
    adds w10, w11, w10
    b.mi .LcomputeRayKeys_cut63b80
    cmp w10, w8
    b.hs .LcomputeRayKeys_cut63b80
    ldr s17, [x19, #8]
    fcvt d18, s17
    fmul d7, d7, d18
    fcvtms w16, d7
    adds w1, w11, w16
    b.mi .LcomputeRayKeys_cut63b80
    cmp w1, w8
    b.hs .LcomputeRayKeys_cut63b80
    and w16, w15, #0xffff
    and w8, w9, #0xffff
    and w17, w14, #0xffff
    cmp w16, w8
    and w18, w13, #0xffff
    and w9, w10, #0xffff
    and w10, w1, #0xffff
    b.ne .LcomputeRayKeys_1e8
    cmp w17, w9
    b.ne .LcomputeRayKeys_1e8
    cmp w18, w10
    b.ne .LcomputeRayKeys_1e8
.LcomputeRayKeys_11c:
    mov w0, #1
    b .LcomputeRayKeys_1d8
    mov w0, wzr
.LcomputeRayKeys_1d8:
    ldp x20, x19, [sp, #96]
    ldp x29, x30, [sp, #80]
    add sp, sp, #112
    ret 
.LcomputeRayKeys_1e8:
    fsub s4, s16, s4
    fsub s7, s6, s2
    strh w16, [x12]
    fsub s6, s17, s5
    strh w17, [x12, #2]
    strh w18, [x12, #4]
    add x12, x12, #6
    str x12, [x3, #24]
    fmul s2, s4, s4
    strh w16, [sp, #8]
    strh w17, [sp, #10]
    strh w18, [sp, #12]
    fmadd s2, s7, s7, s2
    fmadd s2, s6, s6, s2
    fsqrt s2, s2
    fdiv s7, s7, s2
    fdiv s5, s4, s2
    ldr d4, [x0, #48]
    fcmp s7, #0.0
    b.le .LcomputeRayKeys_244
    fmov d16, #1.00000000
    mov w16, #1
    b .LcomputeRayKeys_254
.LcomputeRayKeys_244:
    fcmp s7, #0.0
    b.pl .LcomputeRayKeys_2a0
    fmov d16, #-1.00000000
    mov w16, #-1
.LcomputeRayKeys_254:
    fmul d16, d4, d16
    fmov d17, #0.50000000
    and w15, w15, #0xffff
    sub w15, w15, w11
    stur w16, [x29, #-12]
    scvtf d18, w15
    fmul d16, d16, d17
    fadd d17, d18, d17
    fcvt s16, d16
    fmul d17, d4, d17
    fcvt d16, s16
    fadd d16, d17, d16
    fcvt d17, s7
    fabs s7, s7
    fsub d3, d16, d3
    fcvt d7, s7
    fdiv d3, d3, d17
    fdiv d7, d4, d7
    b .LcomputeRayKeys_2b0
.LcomputeRayKeys_2a0:
    mov x15, #9218868437227405311
    stur wzr, [x29, #-12]
    fmov d3, x15
    fmov d7, d3
.LcomputeRayKeys_2b0:
    fdiv s6, s6, s2
    fcmp s5, #0.0
    str d3, [sp, #40]
    str d7, [sp, #16]
    b.le .LcomputeRayKeys_2d0
    fmov d7, #1.00000000
    mov w15, #1
    b .LcomputeRayKeys_2dc
.LcomputeRayKeys_2d0:
    b.pl .LcomputeRayKeys_328
    fmov d7, #-1.00000000
    mov w15, #-1
.LcomputeRayKeys_2dc:
    fmul d7, d4, d7
    fmov d16, #0.50000000
    and w14, w14, #0xffff
    sub w14, w14, w11
    stur w15, [x29, #-8]
    scvtf d17, w14
    fmul d7, d7, d16
    fadd d16, d17, d16
    fcvt s7, d7
    fmul d16, d4, d16
    fcvt d7, s7
    fadd d7, d16, d7
    fcvt d16, s5
    fabs s5, s5
    fsub d1, d7, d1
    fcvt d5, s5
    fdiv d1, d1, d16
    fdiv d5, d4, d5
    b .LcomputeRayKeys_338
.LcomputeRayKeys_328:
    mov x14, #9218868437227405311
    stur wzr, [x29, #-8]
    fmov d1, x14
    fmov d5, d1
.LcomputeRayKeys_338:
    fcmp s6, #0.0
    str d1, [sp, #48]
    str d5, [sp, #24]
    b.le .LcomputeRayKeys_354
    fmov d5, #1.00000000
    mov w14, #1
    b .LcomputeRayKeys_360
.LcomputeRayKeys_354:
    b.pl .LcomputeRayKeys_3ac
    fmov d5, #-1.00000000
    mov w14, #-1
.LcomputeRayKeys_360:
    fmul d5, d4, d5
    fmov d7, #0.50000000
    and w13, w13, #0xffff
    sub w11, w13, w11
    stur w14, [x29, #-4]
    scvtf d16, w11
    fmul d5, d5, d7
    fadd d7, d16, d7
    fcvt s5, d5
    fmul d7, d4, d7
    fcvt d5, s5
    fadd d5, d7, d5
    fcvt d7, s6
    fsub d0, d5, d0
    fdiv d5, d0, d7
    fabs s0, s6
    fcvt d0, s0
    fdiv d4, d4, d0
    b .LcomputeRayKeys_3bc
.LcomputeRayKeys_3ac:
    mov x11, #9218868437227405311
    stur wzr, [x29, #-4]
    fmov d5, x11
    fmov d4, d5
.LcomputeRayKeys_3bc:
    fcvt d0, s2
    mov w11, #2
    sub x13, x29, #12
    add x14, sp, #8
    add x15, sp, #16
    add x16, sp, #40
    str d5, [sp, #56]
    str d4, [sp, #32]
    ldp d16, d17, [sp, #16]
    fmov d18, d4
    ldp w13, w14, [x29, #-12]
    ldur w15, [x29, #-4]
    ldrh w16, [sp, #8]
    ldrh w17, [sp, #10]
    ldrh w18, [sp, #12]
.Lstep:
    fcmp d3, d1
    fcsel d2, d1, d3, pl
    fcsel d7, d17, d16, pl
    csel w2, w14, w13, pl
    csel w4, w17, w16, pl
    cset w1, pl
    fcmp d2, d5
    fcsel d6, d2, d5, mi
    fcsel d7, d7, d18, mi
    csel w2, w2, w15, mi
    csel w4, w4, w18, mi
    csel w1, w1, w11, mi
    fadd d6, d7, d6
    add w4, w4, w2
    and w4, w4, #0xffff
    cmp w1, #1
    fcsel d3, d6, d3, lo
    fcsel d1, d6, d1, eq
    fcsel d5, d6, d5, hi
    csel w16, w4, w16, lo
    csel w17, w4, w17, eq
    csel w18, w4, w18, hi
    cmp w16, w8
    ccmp w17, w9, #0, eq
    ccmp w18, w10, #0, eq
    b.eq .LcomputeRayKeys_11c
    fcmp d1, d3
    fcsel d2, d1, d3, mi
    fcmp d5, d2
    fcsel d2, d5, d2, mi
    fcmp d2, d0
    b.gt .LcomputeRayKeys_11c
    strh w16, [x12]
    strh w17, [x12, #2]
    strh w18, [x12, #4]
    add x12, x12, #6
    str x12, [x3, #24]
    b .Lstep
.LcomputeRayKeys_cut63b80:
    b __nc_orig+0x124
    .size computeRayKeys, .-computeRayKeys
