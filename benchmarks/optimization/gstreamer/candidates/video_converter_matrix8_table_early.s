// video_converter_matrix8_table (early pointer advance only, no hoist; no precondition): the original with
// the pointer advanced right after the pixel loads instead of by the last store's post-index writeback.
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
    add x11, x1, #3
.Lm8t_loop:
    ldp x15, x16, [x0, #232]
    add x8, x8, #4
    ldurb w12, [x11, #-2]
    ldurb w13, [x11, #-1]
    cmp x8, x10
    ldrb w14, [x11]
    add x11, x11, #4
    ldr x17, [x0, #248]
    ldr x12, [x15, x12, lsl #3]
    ldr x13, [x16, x13, lsl #3]
    ldr x14, [x17, x14, lsl #3]
    add x12, x12, x9
    add x13, x13, x14
    add x12, x12, x13
    lsr x13, x12, #40
    lsr x14, x12, #24
    lsr x12, x12, #8
    sturb w13, [x11, #-6]
    sturb w14, [x11, #-5]
    sturb w12, [x11, #-4]
    b.lo .Lm8t_loop
.Lm8t_ret:
    ret
