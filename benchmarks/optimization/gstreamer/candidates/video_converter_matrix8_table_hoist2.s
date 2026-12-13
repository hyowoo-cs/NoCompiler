// video_converter_matrix8_table (hoist + early pointer advance): data->t_r, t_g, t_b loaded once before the loop (the original reloads them
// every pixel because its byte stores to p might alias data). Needs a separation precondition: the pixel row
// p[0 .. 4*width) does not overlap data->t_r..t_b (bytes [x0+232, x0+256)). Same pixel loads/stores, same order.
// The pointer is advanced right after the pixel loads instead of by the last store's post-index writeback, so
// the next pixel's loads do not wait for this pixel's table lookups (llvm-mca models the writeback as part
// of the store, which waits for its data). The pixel pointer is x1 itself (x11 = p + 3 is not needed), so the
// function fits the original's 112 bytes.
    .text
    .globl video_converter_matrix8_table
    .type video_converter_matrix8_table,%function
video_converter_matrix8_table:
    ldr w10, [x0, #192]
    cmp w10, #1
    b.lt .Lm8t_ret
    ldr x9, [x0, #256]
    lsl w10, w10, #2
    mov x8, xzr
    ldp x15, x16, [x0, #232]
    ldr x17, [x0, #248]
.Lm8t_loop:
    add x8, x8, #4
    ldrb w12, [x1, #1]
    ldrb w13, [x1, #2]
    cmp x8, x10
    ldrb w14, [x1, #3]
    add x1, x1, #4
    ldr x12, [x15, x12, lsl #3]
    ldr x13, [x16, x13, lsl #3]
    ldr x14, [x17, x14, lsl #3]
    add x12, x12, x9
    add x13, x13, x14
    add x12, x12, x13
    lsr x13, x12, #40
    lsr x14, x12, #24
    lsr x12, x12, #8
    sturb w13, [x1, #-3]
    sturb w14, [x1, #-2]
    sturb w12, [x1, #-1]
    b.lo .Lm8t_loop
.Lm8t_ret:
    ret
