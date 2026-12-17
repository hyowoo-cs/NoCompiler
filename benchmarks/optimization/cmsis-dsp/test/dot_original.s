@ CMSIS-DSP arm_dot_prod_q15.c, 9f64ba31591e527c505951943b4b95b0eb2f834b
@ Copyright (C) 2010-2021 ARM Limited or its affiliates. All rights reserved.
@ SPDX-License-Identifier: Apache-2.0
@ Disassembled Cortex-M7 baseline from build.sh, with local branch labels.
.syntax unified
.thumb
.text
.global arm_dot_prod_q15
.thumb_func
arm_dot_prod_q15:
    push {r4, r5, r6, lr}
    mov.w r12, #0
    mov.w lr, #0
    lsrs r4, r2, #2
    beq .L34
    nop
.L10:
    ldr r5, [r0]
    ldr r6, [r1]
    smlald r12, lr, r5, r6
    add.w r5, r0, #8
    add.w r6, r1, #8
    ldr r0, [r0, #4]
    ldr r1, [r1, #4]
    subs r4, #1
    smlald r12, lr, r0, r1
    mov r0, r5
    mov r1, r6
    bne .L10
    mov r1, r6
    mov r0, r5
.L34:
    ands r2, r2, #3
    beq .L66
    ldrsh.w r4, [r0]
    ldrsh.w r5, [r1]
    cmp r2, #1
    smlalbb r12, lr, r5, r4
    beq .L66
    ldrsh.w r4, [r0, #2]
    ldrsh.w r5, [r1, #2]
    cmp r2, #2
    smlalbb r12, lr, r5, r4
    beq .L66
    ldrsh.w r0, [r0, #4]
    ldrsh.w r1, [r1, #4]
    smlalbb r12, lr, r1, r0
.L66:
    strd r12, lr, [r3]
    pop {r4, r5, r6, pc}
.size arm_dot_prod_q15, .-arm_dot_prod_q15
