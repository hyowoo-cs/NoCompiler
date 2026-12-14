    .text
    .globl isNodeCollapsible
    .p2align 2
    .type isNodeCollapsible,%function
isNodeCollapsible:
    ldr x8, [x1]
    cbz x8, .LisNodeCollapsible_58
    ldr x9, [x8]
    cbz x9, .LisNodeCollapsible_58
    ldr x10, [x9]
    cbz x10, .LisNodeCollapsible_60
    ldr x11, [x10]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #8]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #16]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #24]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #32]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #40]
    cbnz x11, .LisNodeCollapsible_58
    ldr x11, [x10, #48]
    cbnz x11, .LisNodeCollapsible_58
    ldr x10, [x10, #56]
    cbz x10, .LisNodeCollapsible_60
.LisNodeCollapsible_58:
    mov w0, wzr
.LisNodeCollapsible_5c:
    ret 
.LisNodeCollapsible_60:
    mov w10, #8
    mov w0, #1
.LisNodeCollapsible_68:
    ldr x11, [x8, x10]
    cbz x11, .LisNodeCollapsible_58
    ldr x12, [x11]
    cbz x12, .LisNodeCollapsible_b8
    ldr x13, [x12]
    cbnz x13, .LisNodeCollapsible_58
    ldr x13, [x12, #8]
    cbnz x13, .LisNodeCollapsible_58
    ldr x13, [x12, #16]
    cbnz x13, .LisNodeCollapsible_58
    ldr x13, [x12, #24]
    cbnz x13, .LisNodeCollapsible_58
    ldr x13, [x12, #32]
    cbnz x13, .LisNodeCollapsible_58
    ldr x13, [x12, #40]
    cbnz x13, .LisNodeCollapsible_58
    ldr x13, [x12, #48]
    cbnz x13, .LisNodeCollapsible_58
    ldr x12, [x12, #56]
    cbnz x12, .LisNodeCollapsible_58
.LisNodeCollapsible_b8:
    ldr s0, [x9, #8]
    ldr s1, [x11, #8]
    fcmp s0, s1
    b.ne .LisNodeCollapsible_58
    add x10, x10, #8
    cmp x10, #64
    b.ne .LisNodeCollapsible_68
    b .LisNodeCollapsible_5c
    .size isNodeCollapsible, .-isNodeCollapsible
