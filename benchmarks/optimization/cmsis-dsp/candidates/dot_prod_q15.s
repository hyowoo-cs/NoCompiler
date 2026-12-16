.syntax unified
.thumb
.text
.global dot_prod_q15_candidate
.thumb_func
dot_prod_q15_candidate:
    push {r4, r5, r6, lr}
    mov.w r12, #0
    mov.w lr, #0
    lsrs r4, r2, #2
    beq .Ltail
.Lgroups:
    ldr r5, [r0]
    ldr r6, [r1]
    smlald r12, lr, r5, r6
    ldr r5, [r0, #4]
    ldr r6, [r1, #4]
    adds r0, #8
    adds r1, #8
    subs r4, #1
    smlald r12, lr, r5, r6
    bne .Lgroups
.Ltail:
    ands r2, r2, #3
    beq .Lstore
    ldrsh.w r4, [r0]
    ldrsh.w r5, [r1]
    cmp r2, #1
    smlalbb r12, lr, r5, r4
    beq .Lstore
    ldrsh.w r4, [r0, #2]
    ldrsh.w r5, [r1, #2]
    cmp r2, #2
    smlalbb r12, lr, r5, r4
    beq .Lstore
    ldrsh.w r0, [r0, #4]
    ldrsh.w r1, [r1, #4]
    smlalbb r12, lr, r1, r0
.Lstore:
    strd r12, lr, [r3]
    pop {r4, r5, r6, pc}
.size dot_prod_q15_candidate, .-dot_prod_q15_candidate
