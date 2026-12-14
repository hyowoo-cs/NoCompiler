    .text
    .globl getMaxChildLogOdds
    .p2align 2
    .type getMaxChildLogOdds,%function
getMaxChildLogOdds:
    ldr x8, [x0]
    cbz x8, .LgetMaxChildLogOdds_b0
    ldr x9, [x8]
    cbz x9, .LgetMaxChildLogOdds_bc
    ldr s0, [x9, #8]
    mov w9, #-8388609
    fmov s1, w9
    fmaxnm s0, s0, s1
    ldr x9, [x8, #8]
    cbz x9, .LgetMaxChildLogOdds_34
.LgetMaxChildLogOdds_28:
    ldr s1, [x9, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
.LgetMaxChildLogOdds_34:
    ldr x9, [x8, #16]
    cbz x9, .LgetMaxChildLogOdds_48
    ldr s1, [x9, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
.LgetMaxChildLogOdds_48:
    ldr x9, [x8, #24]
    cbz x9, .LgetMaxChildLogOdds_5c
    ldr s1, [x9, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
.LgetMaxChildLogOdds_5c:
    ldr x9, [x8, #32]
    cbz x9, .LgetMaxChildLogOdds_70
    ldr s1, [x9, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
.LgetMaxChildLogOdds_70:
    ldr x9, [x8, #40]
    cbz x9, .LgetMaxChildLogOdds_84
    ldr s1, [x9, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
.LgetMaxChildLogOdds_84:
    ldr x9, [x8, #48]
    cbz x9, .LgetMaxChildLogOdds_98
    ldr s1, [x9, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
.LgetMaxChildLogOdds_98:
    ldr x8, [x8, #56]
    cbz x8, .LgetMaxChildLogOdds_b8
    ldr s1, [x8, #8]
    fcmp s1, s0
    fcsel s0, s1, s0, gt
    ret 
.LgetMaxChildLogOdds_b0:
    mov w8, #-8388609
    fmov s0, w8
.LgetMaxChildLogOdds_b8:
    ret 
.LgetMaxChildLogOdds_bc:
    mov w9, #-8388609
    fmov s0, w9
    ldr x9, [x8, #8]
    cbnz x9, .LgetMaxChildLogOdds_28
    b .LgetMaxChildLogOdds_34
    .size getMaxChildLogOdds, .-getMaxChildLogOdds
