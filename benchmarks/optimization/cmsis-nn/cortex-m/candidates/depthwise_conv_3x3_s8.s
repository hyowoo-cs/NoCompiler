    .syntax unified
    .thumb
    .text
    .thumb_func
    .globl dwc
dwc:
    push.w {r4, r5, r6, r7, r8, r9, r10, r11, lr}  @ 8003a38
    sub sp, #292  @ 8003a3c
    ldr r7, [sp, #348]  @ 8003a3e
    ldr.w lr, [r3, #12]  @ 8003a40
    mov.w r12, #4294967295  @ 8003a44
    ldr r0, [r7, #12]  @ 8003a48
    cmp lr, r0  @ 8003a4a
    bne.w .L8004674  @ 8003a4c
    ldr r0, [r1, #20]  @ 8003a50
    cmp r0, #1  @ 8003a52
    bgt.w .L8004674  @ 8003a54
    mov r4, r1  @ 8003a58
    ldr r1, [sp, #332]  @ 8003a5a
    ldr r6, [r1, #8]  @ 8003a5c
    cmp r6, #3  @ 8003a5e
    bne.w .L8004674  @ 8003a60
    ldr r1, [r1, #4]  @ 8003a64
    cmp r1, #3  @ 8003a66
    bne.w .L8004674  @ 8003a68
    ldr r6, [r7, #4]  @ 8003a6c
    str r6, [sp, #24]  @ 8003a6e
    cmp r6, #1  @ 8003a70
    blt.w .L8004670  @ 8003a72
    ldr r7, [r7, #8]  @ 8003a76
    mov.w r12, #0  @ 8003a78
    cmp r7, #1  @ 8003a7c
    str r7, [sp, #68]  @ 8003a7e
    blt.w .L8004674  @ 8003a80
    ldrd r5, r7, [r3, #4]  @ 8003a84
    lsls r3, r7, #1  @ 8003a88
    rsbs r1, r0, #0  @ 8003a8a
    adds r3, #1  @ 8003a8c
    str r1, [sp, #40]  @ 8003a8e
    mul r10, lr, r3  @ 8003a90
    adds r3, r7, #1  @ 8003a94
    mul r9, lr, r3  @ 8003a96
    movs r3, #11  @ 8003a9a
    rsb.w r1, r0, #1  @ 8003a9c
    str r1, [sp, #16]  @ 8003aa0
    add.w r1, r7, r7, lsl #1  @ 8003aa2
    rsb.w r0, r0, #2  @ 8003aa6
    str r0, [sp, #12]  @ 8003aaa
    mul r0, lr, r3  @ 8003aac
    str r0, [sp, #136]  @ 8003ab0
    adds r0, r1, #2  @ 8003ab2
    adds r6, r1, #1  @ 8003ab4
    movs r1, #2  @ 8003ab6
    mul r0, lr, r0  @ 8003ab8
    str r7, [sp, #72]  @ 8003abc
    str r0, [sp, #216]  @ 8003abe
    add.w r0, r1, r7, lsl #1  @ 8003ac0
    mul r0, lr, r0  @ 8003ac4
    add.w r11, lr, lr, lsl #1  @ 8003ac8
    str r0, [sp, #212]  @ 8003acc
    adds r0, r7, #2  @ 8003ace
    mul r8, lr, r6  @ 8003ad0
    str r5, [sp, #20]  @ 8003ad4
    mul r0, lr, r0  @ 8003ad6
    str.w lr, [sp, #64]  @ 8003ada
    ldrd r2, r1, [r2]  @ 8003ade
    strd r2, r1, [sp, #184]  @ 8003ae2
    ldrd r6, r1, [r4]  @ 8003ae6
    str r1, [sp, #180]  @ 8003aea
    ldrd r1, r2, [r4, #12]  @ 8003aec
    str r0, [sp, #208]  @ 8003af0
    ldr r0, [r4, #24]  @ 8003af2
    ldrd r3, r4, [r4, #36]  @ 8003af4
    strd r4, r3, [sp, #172]  @ 8003af8
    sub.w r3, lr, #4  @ 8003afc
    str r3, [sp, #124]  @ 8003b00
    mul r3, lr, r7  @ 8003b02
    add.w r7, lr, lr, lsl #2  @ 8003b06
    str r3, [sp, #272]  @ 8003b0a
    rsbs r3, r0, #0  @ 8003b0c
    str r1, [sp, #60]  @ 8003b0e
    mul r1, r1, lr  @ 8003b10
    movs r4, #0  @ 8003b14
    add r5, r0  @ 8003b16
    str r5, [sp]  @ 8003b18
    str r7, [sp, #132]  @ 8003b1a
    lsls r7, r7, #1  @ 8003b1c
    str r7, [sp, #240]  @ 8003b1e
    str r1, [sp, #56]  @ 8003b20
    rsb r1, lr, lr, lsl #3  @ 8003b22
    str r1, [sp, #236]  @ 8003b26
    lsl.w r1, r11, #1  @ 8003b28
    str r1, [sp, #196]  @ 8003b2c
    str r0, [sp, #8]  @ 8003b2e
    strd r10, r8, [sp, #244]  @ 8003b30
    strd r9, r6, [sp, #116]  @ 8003b34
    str r2, [sp, #4]  @ 8003b38
    str.w r11, [sp, #280]  @ 8003b3a
    b .L8003b5c  @ 8003b3e
.L8003b40:
    ldr r4, [sp, #28]  @ 8003b40
    ldr r0, [sp, #24]  @ 8003b42
    adds r4, #1  @ 8003b44
    ldr r2, [sp, #4]  @ 8003b46
    cmp r4, r0  @ 8003b48
    ldr r3, [sp, #36]  @ 8003b4a
    ldr r0, [sp, #32]  @ 8003b4c
    add r3, r2  @ 8003b4e
    sub.w r0, r0, r2  @ 8003b50
    ldr.w r11, [sp, #280]  @ 8003b54
    beq.w .L8004670  @ 8003b58
.L8003b5c:
    bic.w r8, r0, r0, asr #31  @ 8003b5c
    str r0, [sp, #32]  @ 8003b60
    str.w r12, [sp, #192]  @ 8003b62
    mov r12, r2  @ 8003b66
    add.w r1, r8, r8, lsl #1  @ 8003b68
    ldr r7, [sp, #72]  @ 8003b6c
    adds r0, r1, #1  @ 8003b6e
    adds r2, r1, #2  @ 8003b70
    mul r1, lr, r0  @ 8003b72
    str r0, [sp, #288]  @ 8003b76
    mul r5, lr, r2  @ 8003b78
    str r1, [sp, #256]  @ 8003b7c
    mov r1, r3  @ 8003b7e
    add r3, r8  @ 8003b80
    ldr r0, [sp, #40]  @ 8003b82
    str r5, [sp, #224]  @ 8003b84
    mla r5, r7, r3, r0  @ 8003b86
    str r4, [sp, #28]  @ 8003b8a
    mul r0, r11, r8  @ 8003b8c
    ldr.w r8, [sp, #328]  @ 8003b90
    str r0, [sp, #252]  @ 8003b94
    mla r0, lr, r5, r8  @ 8003b96
    str r0, [sp, #100]  @ 8003b9a
    ldr r0, [sp, #12]  @ 8003b9c
    mla r0, r7, r3, r0  @ 8003b9e
    ldr r5, [sp, #336]  @ 8003ba2
    mla r2, lr, r2, r5  @ 8003ba4
    mla r0, lr, r0, r8  @ 8003ba8
    str r2, [sp, #52]  @ 8003bac
    str r0, [sp, #96]  @ 8003bae
    ldr r0, [sp, #288]  @ 8003bb0
    ldr r2, [sp, #8]  @ 8003bb2
    mla r0, lr, r0, r5  @ 8003bb4
    movs r5, #3  @ 8003bb8
    str r0, [sp, #48]  @ 8003bba
    ldr r0, [sp, #16]  @ 8003bbc
    mla r3, r7, r3, r0  @ 8003bbe
    ldr r0, [sp]  @ 8003bc2
    mls r0, r12, r4, r0  @ 8003bc4
    mls r2, r12, r4, r2  @ 8003bc8
    rsbs r4, r1, #0  @ 8003bcc
    mla r3, lr, r3, r8  @ 8003bce
    cmp r0, #3  @ 8003bd2
    str r3, [sp, #92]  @ 8003bd4
    bic.w r9, r4, r4, asr #31  @ 8003bd6
    it ge  @ 8003bda
    movge r0, r5  @ 8003bdc
    ldr r4, [sp, #272]  @ 8003bde
    add.w r3, r9, r1  @ 8003be0
    ldr r7, [sp, #20]  @ 8003be4
    str r1, [sp, #36]  @ 8003be6
    mla r3, r3, r4, r8  @ 8003be8
    ldr r4, [sp, #336]  @ 8003bec
    str r3, [sp, #44]  @ 8003bee
    ldr r3, [sp, #280]  @ 8003bf0
    subs r1, r7, r1  @ 8003bf2
    bic.w r2, r2, r2, asr #31  @ 8003bf4
    mla r3, r9, r3, r4  @ 8003bf8
    cmp r1, #3  @ 8003bfc
    str r3, [sp, #112]  @ 8003bfe
    sub.w r12, r0, r2  @ 8003c00
    it ge  @ 8003c04
    movge r1, r5  @ 8003c06
    subs r0, r2, r0  @ 8003c08
    str r0, [sp, #104]  @ 8003c0a
    str r1, [sp, #284]  @ 8003c0c
    and r1, r12, #3  @ 8003c0e
    ldr.w r12, [sp, #192]  @ 8003c12
    str r1, [sp, #108]  @ 8003c16
    add.w r0, r9, #1  @ 8003c18
    str r0, [sp, #88]  @ 8003c1c
    add.w r0, r9, #2  @ 8003c1e
    str r0, [sp, #80]  @ 8003c22
    str.w r9, [sp, #200]  @ 8003c24
    add.w r0, r9, #3  @ 8003c28
    str r0, [sp, #76]  @ 8003c2c
    movs r0, #0  @ 8003c2e
    str r0, [sp, #84]  @ 8003c30
    ldr r0, [sp, #40]  @ 8003c32
    str r0, [sp, #128]  @ 8003c34
    b .L8003c64  @ 8003c36
.L8003c38:
    ldr r0, [sp, #60]  @ 8003c38
    ldr r1, [sp, #128]  @ 8003c3a
    add r1, r0  @ 8003c3c
    str r1, [sp, #128]  @ 8003c3e
    ldr r2, [sp, #84]  @ 8003c40
    ldr r1, [sp, #56]  @ 8003c42
    ldr r0, [sp, #92]  @ 8003c44
    adds r2, #1  @ 8003c46
    add r0, r1  @ 8003c48
    str r0, [sp, #92]  @ 8003c4a
    ldr r0, [sp, #68]  @ 8003c4c
    ldr r6, [sp, #120]  @ 8003c4e
    cmp r2, r0  @ 8003c50
    ldr r0, [sp, #96]  @ 8003c52
    add r0, r1  @ 8003c54
    str r0, [sp, #96]  @ 8003c56
    ldr r0, [sp, #100]  @ 8003c58
    str r2, [sp, #84]  @ 8003c5a
    add r0, r1  @ 8003c5c
    str r0, [sp, #100]  @ 8003c5e
    beq.w .L8003b40  @ 8003c60
.L8003c64:
    cmp.w lr, #4  @ 8003c64
    bge.w .L8004298  @ 8003c68
    ldr r2, [sp, #344]  @ 8003c6c
    movs r0, #0  @ 8003c6e
    str r0, [sp, #220]  @ 8003c70
.L8003c72:
    ldr.w lr, [sp, #64]  @ 8003c72
    ldr r0, [sp, #220]  @ 8003c76
    cmp r0, lr  @ 8003c78
    bge .L8003c38  @ 8003c7a
    ldr r1, [sp, #128]  @ 8003c7c
    ldr r0, [sp, #44]  @ 8003c7e
    mov r3, r12  @ 8003c80
    ldr.w r9, [sp, #116]  @ 8003c82
    mla r0, r1, lr, r0  @ 8003c86
    ldr r6, [sp, #284]  @ 8003c8a
    str r0, [sp, #276]  @ 8003c8c
    ldr r0, [sp, #72]  @ 8003c8e
    subs r0, r0, r1  @ 8003c90
    str r0, [sp, #268]  @ 8003c92
    b .L8003d0e  @ 8003c94
    nop   @ 8003c96
.L8003c98:
    mov r11, r9  @ 8003c98
.L8003c9a:
    ldr r4, [sp, #220]  @ 8003c9a
    ldr r2, [sp, #184]  @ 8003c9c
    ldr r0, [sp, #188]  @ 8003c9e
    mov.w r3, #1073741824  @ 8003ca0
    movs r7, #0  @ 8003ca4
    mov r9, r11  @ 8003ca6
    ldr.w r0, [r0, r4, lsl #2]  @ 8003ca8
    ldr.w r2, [r2, r4, lsl #2]  @ 8003cac
    adds r4, #1  @ 8003cb0
    bic.w r1, r0, r0, asr #31  @ 8003cb2
    lsl.w r1, r5, r1  @ 8003cb6
    and.w r0, r0, r0, asr #31  @ 8003cba
    smlal r3, r7, r1, r2  @ 8003cbe
    rsbs r0, r0, #0  @ 8003cc2
    mov.w r2, #4294967295  @ 8003cc4
    lsls r2, r0  @ 8003cc8
    lsrs r1, r3, #31  @ 8003cca
    mvns r3, r2  @ 8003ccc
    orr.w r1, r1, r7, lsl #1  @ 8003cce
    ubfx r7, r7, #30, #1  @ 8003cd2
    asr.w r0, r1, r0  @ 8003cd6
    bics r1, r2  @ 8003cda
    add.w r2, r7, r3, lsr #1  @ 8003cdc
    ldr r3, [sp, #180]  @ 8003ce0
    add r0, r3  @ 8003ce2
    cmp r1, r2  @ 8003ce4
    it hi  @ 8003ce6
    addhi r0, #1  @ 8003ce8
    ldr r1, [sp, #176]  @ 8003cea
    cmp r0, r1  @ 8003cec
    it le  @ 8003cee
    movle r0, r1  @ 8003cf0
    ldr r1, [sp, #172]  @ 8003cf2
    cmp r0, r1  @ 8003cf4
    it ge  @ 8003cf6
    movge r0, r1  @ 8003cf8
    ldr r2, [sp, #288]  @ 8003cfa
    cmp r4, lr  @ 8003cfc
    ldr r1, [sp, #352]  @ 8003cfe
    add.w r12, r2, #1  @ 8003d00
    mov r3, r12  @ 8003d04
    str r4, [sp, #220]  @ 8003d06
    strb r0, [r1, r2]  @ 8003d08
    ldr r2, [sp, #204]  @ 8003d0a
    beq .L8003c38  @ 8003d0c
.L8003d0e:
    cbz r2, .L8003d18  @ 8003d0e
    ldr r5, [r2], #4  @ 8003d10
    b .L8003d1c  @ 8003d14
    nop   @ 8003d16
.L8003d18:
    movs r2, #0  @ 8003d18
    movs r5, #0  @ 8003d1a
.L8003d1c:
    ldr r0, [sp, #200]  @ 8003d1c
    str r2, [sp, #204]  @ 8003d1e
    cmp r0, r6  @ 8003d20
    str r3, [sp, #288]  @ 8003d22
    bge .L8003c98  @ 8003d24
    ldr r0, [sp, #128]  @ 8003d26
    ldr r1, [sp, #220]  @ 8003d28
    cmp r0, #0  @ 8003d2a
    ldr r0, [sp, #276]  @ 8003d2c
    add.w r10, r0, r1  @ 8003d2e
    ldr r0, [sp, #112]  @ 8003d32
    add.w r12, r0, r1  @ 8003d34
    ldr r0, [sp, #108]  @ 8003d38
    bmi .L8003d88  @ 8003d3a
    ldr r1, [sp, #268]  @ 8003d3c
    ldr.w r8, [sp, #280]  @ 8003d3e
    cmp r1, #2  @ 8003d42
    ble .L8003dc8  @ 8003d44
    cmp r0, #0  @ 8003d46
    beq .L8003e20  @ 8003d48
    ldrsb.w r1, [r10]  @ 8003d4a
    ldrsb.w r2, [r12]  @ 8003d4e
    ldr r4, [sp, #120]  @ 8003d52
    ldrsb.w r3, [r12, lr]  @ 8003d54
    add r1, r4  @ 8003d58
    ldrsb.w r6, [r10, lr, lsl #1]  @ 8003d5a
    mla r1, r1, r2, r5  @ 8003d5e
    ldrsb.w r2, [r10, lr]  @ 8003d62
    ldrsb.w r5, [r12, lr, lsl #1]  @ 8003d66
    ldr r7, [sp, #272]  @ 8003d6a
    add r2, r4  @ 8003d6c
    cmp r0, #1  @ 8003d6e
    mla r1, r2, r3, r1  @ 8003d70
    add.w r2, r4, r6  @ 8003d74
    mla r5, r2, r5, r1  @ 8003d78
    add r10, r7  @ 8003d7c
    add r12, r8  @ 8003d7e
    bne .L8003e30  @ 8003d80
    ldr r1, [sp, #88]  @ 8003d82
    b .L8003f28  @ 8003d84
    nop   @ 8003d86
.L8003d88:
    ldr r1, [sp, #268]  @ 8003d88
    ldr r6, [sp, #280]  @ 8003d8a
    cmp r1, #2  @ 8003d8c
    ble .L8003df8  @ 8003d8e
    cmp r0, #0  @ 8003d90
    beq.w .L8003e98  @ 8003d92
    ldrsb.w r1, [r10, lr]  @ 8003d96
    ldrsb.w r2, [r12, lr]  @ 8003d9a
    ldrsb.w r3, [r10, lr, lsl #1]  @ 8003d9e
    ldr r4, [sp, #120]  @ 8003da2
    add r1, r4  @ 8003da4
    ldrsb.w r7, [r12, lr, lsl #1]  @ 8003da6
    mla r1, r1, r2, r5  @ 8003daa
    adds r2, r4, r3  @ 8003dae
    mla r5, r2, r7, r1  @ 8003db0
    ldr r3, [sp, #272]  @ 8003db4
    cmp r0, #1  @ 8003db6
    add r10, r3  @ 8003db8
    add r12, r6  @ 8003dba
    bne.w .L8003ea8  @ 8003dbc
    ldr.w r8, [sp, #88]  @ 8003dc0
    b .L800414c  @ 8003dc4
    nop   @ 8003dc6
.L8003dc8:
    cbz r0, .L8003e28  @ 8003dc8
    ldrsb.w r1, [r10]  @ 8003dca
    ldrsb.w r2, [r12]  @ 8003dce
    ldrsb.w r3, [r10, lr]  @ 8003dd2
    ldr r4, [sp, #120]  @ 8003dd6
    add r1, r4  @ 8003dd8
    ldrsb.w r6, [r12, lr]  @ 8003dda
    mla r1, r1, r2, r5  @ 8003dde
    adds r2, r4, r3  @ 8003de2
    mla r5, r2, r6, r1  @ 8003de4
    ldr r7, [sp, #272]  @ 8003de8
    cmp r0, #1  @ 8003dea
    add r10, r7  @ 8003dec
    add r12, r8  @ 8003dee
    bne .L8003e68  @ 8003df0
    ldr.w r8, [sp, #88]  @ 8003df2
    b .L800406c  @ 8003df6
.L8003df8:
    cmp r0, #0  @ 8003df8
    beq .L8003ea0  @ 8003dfa
    ldrsb.w r1, [r10, lr]  @ 8003dfc
    ldrsb.w r2, [r12, lr]  @ 8003e00
    ldr r3, [sp, #120]  @ 8003e04
    cmp r0, #1  @ 8003e06
    add r1, r3  @ 8003e08
    ldr r4, [sp, #272]  @ 8003e0a
    mla r5, r1, r2, r5  @ 8003e0c
    add r10, r4  @ 8003e10
    add r12, r6  @ 8003e12
    bne .L8003ed8  @ 8003e14
    ldr r1, [sp, #88]  @ 8003e16
    b .L800421c  @ 8003e18
    nop   @ 8003e1a
    nop   @ 8003e1c
    nop   @ 8003e1e
.L8003e20:
    ldr r1, [sp, #200]  @ 8003e20
    b .L8003f2a  @ 8003e22
    nop   @ 8003e24
    nop   @ 8003e26
.L8003e28:
    ldr.w r8, [sp, #200]  @ 8003e28
    b .L800406e  @ 8003e2c
    nop   @ 8003e2e
.L8003e30:
    ldrsb.w r1, [r10]  @ 8003e30
    ldrsb.w r2, [r12]  @ 8003e34
    ldrsb.w r3, [r12, lr]  @ 8003e38
    ldrsb.w r6, [r10, lr, lsl #1]  @ 8003e3c
    add r1, r4  @ 8003e40
    cmp r0, #2  @ 8003e42
    mla r1, r1, r2, r5  @ 8003e44
    ldrsb.w r2, [r10, lr]  @ 8003e48
    ldrsb.w r5, [r12, lr, lsl #1]  @ 8003e4c
    add r10, r7  @ 8003e50
    add r2, r4  @ 8003e52
    add r12, r8  @ 8003e54
    mla r1, r2, r3, r1  @ 8003e56
    add.w r2, r4, r6  @ 8003e5a
    mla r5, r2, r5, r1  @ 8003e5e
    bne .L8003ef8  @ 8003e62
    ldr r1, [sp, #80]  @ 8003e64
    b .L8003f28  @ 8003e66
.L8003e68:
    ldrsb.w r1, [r10]  @ 8003e68
    ldrsb.w r2, [r12]  @ 8003e6c
    ldrsb.w r3, [r10, lr]  @ 8003e70
    ldrsb.w r6, [r12, lr]  @ 8003e74
    add r1, r4  @ 8003e78
    cmp r0, #2  @ 8003e7a
    mla r1, r1, r2, r5  @ 8003e7c
    add.w r2, r4, r3  @ 8003e80
    mla r5, r2, r6, r1  @ 8003e84
    add r10, r7  @ 8003e88
    add r12, r8  @ 8003e8a
    bne.w .L8004048  @ 8003e8c
    ldr.w r8, [sp, #80]  @ 8003e90
    b .L800406c  @ 8003e94
    nop   @ 8003e96
.L8003e98:
    ldr.w r8, [sp, #200]  @ 8003e98
    b .L800414c  @ 8003e9c
    nop   @ 8003e9e
.L8003ea0:
    ldr r1, [sp, #200]  @ 8003ea0
    b .L800421c  @ 8003ea2
    nop   @ 8003ea4
    nop   @ 8003ea6
.L8003ea8:
    ldrsb.w r1, [r10, lr]  @ 8003ea8
    ldrsb.w r8, [r12, lr]  @ 8003eac
    ldrsb.w r2, [r10, lr, lsl #1]  @ 8003eb0
    ldrsb.w r7, [r12, lr, lsl #1]  @ 8003eb4
    add r1, r4  @ 8003eb8
    cmp r0, #2  @ 8003eba
    mla r1, r1, r8, r5  @ 8003ebc
    add r2, r4  @ 8003ec0
    mla r5, r2, r7, r1  @ 8003ec2
    add r10, r3  @ 8003ec6
    add r12, r6  @ 8003ec8
    bne.w .L8004128  @ 8003eca
    ldr.w r8, [sp, #80]  @ 8003ece
    b .L800414c  @ 8003ed2
    nop   @ 8003ed4
    nop   @ 8003ed6
.L8003ed8:
    ldrsb.w r1, [r10, lr]  @ 8003ed8
    ldrsb.w r2, [r12, lr]  @ 8003edc
    cmp r0, #2  @ 8003ee0
    add r10, r4  @ 8003ee2
    add r1, r3  @ 8003ee4
    add r12, r6  @ 8003ee6
    mla r5, r1, r2, r5  @ 8003ee8
    bne.w .L8004208  @ 8003eec
    ldr r1, [sp, #80]  @ 8003ef0
    b .L800421c  @ 8003ef2
    nop   @ 8003ef4
    nop   @ 8003ef6
.L8003ef8:
    ldrsb.w r1, [r10]  @ 8003ef8
    ldrsb.w r2, [r12]  @ 8003efc
    ldrsb.w r3, [r12, lr]  @ 8003f00
    ldrsb.w r6, [r10, lr, lsl #1]  @ 8003f04
    add r1, r4  @ 8003f08
    mla r1, r1, r2, r5  @ 8003f0a
    ldrsb.w r2, [r10, lr]  @ 8003f0e
    ldrsb.w r5, [r12, lr, lsl #1]  @ 8003f12
    add r10, r7  @ 8003f16
    add r2, r4  @ 8003f18
    add r12, r8  @ 8003f1a
    mla r1, r2, r3, r1  @ 8003f1c
    adds r2, r4, r6  @ 8003f20
    mla r5, r2, r5, r1  @ 8003f22
    ldr r1, [sp, #76]  @ 8003f26
.L8003f28:
    ldr r6, [sp, #284]  @ 8003f28
.L8003f2a:
    ldr r0, [sp, #104]  @ 8003f2a
    cmn.w r0, #4  @ 8003f2c
    ldr.w r9, [sp, #272]  @ 8003f30
    ldrd r11, r8, [sp, #116]  @ 8003f34
    bhi.w .L8003c9a  @ 8003f38
    nop   @ 8003f3c
    nop   @ 8003f3e
.L8003f40:
    ldrsb.w r2, [r10]  @ 8003f40
    ldrsb.w r3, [r12]  @ 8003f44
    ldrsb.w r6, [r10, lr]  @ 8003f48
    ldrsb.w r7, [r12, lr]  @ 8003f4c
    add r2, r8  @ 8003f50
    ldr r0, [sp, #244]  @ 8003f52
    mla r2, r2, r3, r5  @ 8003f54
    add.w r3, r8, r6  @ 8003f58
    add.w r6, r12, lr  @ 8003f5c
    mla r2, r3, r7, r2  @ 8003f60
    ldrsb.w r3, [r10, lr, lsl #1]  @ 8003f64
    add.w r7, r6, lr  @ 8003f68
    ldrsb.w r6, [r6, lr]  @ 8003f6c
    ldrsb.w r5, [r10, r9]  @ 8003f70
    add r3, r8  @ 8003f74
    ldrsb.w r4, [r7, lr]  @ 8003f76
    mla r2, r3, r6, r2  @ 8003f7a
    add.w r3, r8, r5  @ 8003f7e
    add r7, lr  @ 8003f82
    mla r2, r3, r4, r2  @ 8003f84
    ldr r4, [sp, #208]  @ 8003f88
    ldrsb.w r3, [r10, r11]  @ 8003f8a
    add.w r6, r7, lr  @ 8003f8e
    ldrsb.w r7, [r7, lr]  @ 8003f92
    ldrsb.w r5, [r10, r4]  @ 8003f96
    add r3, r8  @ 8003f9a
    ldrsb.w r4, [r6, lr]  @ 8003f9c
    mla r2, r3, r7, r2  @ 8003fa0
    add.w r3, r8, r5  @ 8003fa4
    add.w r7, r6, lr  @ 8003fa8
    mla r2, r3, r4, r2  @ 8003fac
    ldrsb.w r3, [r10, r9, lsl #1]  @ 8003fb0
    add.w r6, r7, lr  @ 8003fb4
    ldrsb.w r7, [r7, lr]  @ 8003fb8
    ldrsb.w r5, [r10, r0]  @ 8003fbc
    add r3, r8  @ 8003fc0
    ldrsb.w r4, [r6, lr]  @ 8003fc2
    mla r2, r3, r7, r2  @ 8003fc6
    add.w r3, r8, r5  @ 8003fca
    add.w r7, r6, lr  @ 8003fce
    mla r2, r3, r4, r2  @ 8003fd2
    ldr r3, [sp, #212]  @ 8003fd6
    add.w r6, r9, r9, lsl #1  @ 8003fd8
    add.w r5, r7, lr  @ 8003fdc
    ldrsb.w r3, [r10, r3]  @ 8003fe0
    ldrsb.w r7, [r7, lr]  @ 8003fe4
    ldrsb.w r6, [r10, r6]  @ 8003fe8
    ldr r0, [sp, #248]  @ 8003fec
    add r3, r8  @ 8003fee
    ldr r4, [sp, #216]  @ 8003ff0
    mla r2, r3, r7, r2  @ 8003ff2
    ldrsb.w r3, [r5, lr]  @ 8003ff6
    add.w r7, r8, r6  @ 8003ffa
    add.w r6, r5, lr  @ 8003ffe
    mla r2, r7, r3, r2  @ 8004002
    ldrsb.w r3, [r10, r0]  @ 8004006
    add.w r7, r6, lr  @ 800400a
    ldrsb.w r6, [r6, lr]  @ 800400e
    add r3, r8  @ 8004012
    ldrsb.w r5, [r10, r4]  @ 8004014
    mla r2, r3, r6, r2  @ 8004018
    ldrsb.w r3, [r7, lr]  @ 800401c
    add.w r0, r10, r9  @ 8004020
    add.w r6, r8, r5  @ 8004024
    add r0, r9  @ 8004028
    mla r5, r6, r3, r2  @ 800402a
    ldr r6, [sp, #284]  @ 800402e
    add r0, r9  @ 8004030
    adds r1, #4  @ 8004032
    add.w r2, r7, lr  @ 8004034
    cmp r1, r6  @ 8004038
    add.w r10, r0, r9  @ 800403a
    add.w r12, r2, lr  @ 800403e
    blt.w .L8003f40  @ 8004042
    b .L8003c9a  @ 8004046
.L8004048:
    ldrsb.w r1, [r10]  @ 8004048
    ldrsb.w r2, [r12]  @ 800404c
    ldrsb.w r3, [r10, lr]  @ 8004050
    ldrsb.w r6, [r12, lr]  @ 8004054
    add r1, r4  @ 8004058
    add r10, r7  @ 800405a
    mla r1, r1, r2, r5  @ 800405c
    adds r2, r4, r3  @ 8004060
    mla r5, r2, r6, r1  @ 8004062
    add r12, r8  @ 8004066
    ldr.w r8, [sp, #76]  @ 8004068
.L800406c:
    ldr r6, [sp, #284]  @ 800406c
.L800406e:
    ldr r0, [sp, #104]  @ 800406e
    cmn.w r0, #4  @ 8004070
    ldr r1, [sp, #272]  @ 8004074
    ldrd r11, r4, [sp, #116]  @ 8004076
    bhi.w .L8003c9a  @ 800407a
    nop   @ 800407e
.L8004080:
    ldrsb.w r2, [r10]  @ 8004080
    ldrsb.w r3, [r12]  @ 8004084
    ldr r7, [sp, #280]  @ 8004088
    ldrsb.w r6, [r10, r1]  @ 800408a
    add r2, r4  @ 800408e
    ldr r0, [sp, #196]  @ 8004090
    mla r9, r2, r3, r5  @ 8004092
    ldrsb.w r3, [r10, lr]  @ 8004096
    ldrsb.w r2, [r12, lr]  @ 800409a
    ldrsb.w r5, [r12, r7]  @ 800409e
    add r3, r4  @ 80040a2
    add.w r8, r8, #4  @ 80040a4
    mla r2, r3, r2, r9  @ 80040a8
    adds r3, r4, r6  @ 80040ac
    mla r9, r3, r5, r2  @ 80040ae
    ldrsb.w r3, [r10, r11]  @ 80040b2
    ldrsb.w r2, [r12, lr, lsl #2]  @ 80040b6
    ldrsb.w r6, [r10, r1, lsl #1]  @ 80040ba
    add r3, r4  @ 80040be
    ldrsb.w r5, [r12, r0]  @ 80040c0
    ldr r0, [sp, #244]  @ 80040c4
    mla r2, r3, r2, r9  @ 80040c6
    adds r3, r4, r6  @ 80040ca
    add.w r6, r1, r1, lsl #1  @ 80040cc
    mla r9, r3, r5, r2  @ 80040d0
    ldrsb.w r3, [r10, r0]  @ 80040d4
    ldr r0, [sp, #236]  @ 80040d8
    add.w r5, lr, lr, lsl #3  @ 80040da
    add r3, r4  @ 80040de
    ldrsb.w r2, [r12, r0]  @ 80040e0
    ldrsb.w r0, [r12, r5]  @ 80040e4
    ldr r5, [sp, #248]  @ 80040e8
    mla r2, r3, r2, r9  @ 80040ea
    ldrsb.w r3, [r10, r6]  @ 80040ee
    ldrsb.w r6, [r10, r5]  @ 80040f2
    ldr r5, [sp, #240]  @ 80040f6
    add r3, r4  @ 80040f8
    ldrsb.w r5, [r12, r5]  @ 80040fa
    mla r2, r3, r0, r2  @ 80040fe
    adds r3, r4, r6  @ 8004102
    add.w r0, r10, r1  @ 8004104
    mla r5, r3, r5, r2  @ 8004108
    add.w r2, r12, r7  @ 800410c
    add r0, r1  @ 8004110
    add r2, r7  @ 8004112
    ldr r6, [sp, #284]  @ 8004114
    add r0, r1  @ 8004116
    add r2, r7  @ 8004118
    cmp r8, r6  @ 800411a
    add.w r10, r0, r1  @ 800411c
    add.w r12, r2, r7  @ 8004120
    blt .L8004080  @ 8004124
    b .L8003c9a  @ 8004126
.L8004128:
    ldrsb.w r1, [r10, lr]  @ 8004128
    ldrsb.w r2, [r12, lr]  @ 800412c
    ldrsb.w r0, [r10, lr, lsl #1]  @ 8004130
    ldrsb.w r7, [r12, lr, lsl #1]  @ 8004134
    add r1, r4  @ 8004138
    add r10, r3  @ 800413a
    mla r1, r1, r2, r5  @ 800413c
    adds r2, r4, r0  @ 8004140
    mla r5, r2, r7, r1  @ 8004142
    add r12, r6  @ 8004146
    ldr.w r8, [sp, #76]  @ 8004148
.L800414c:
    ldr r0, [sp, #104]  @ 800414c
    ldr r6, [sp, #284]  @ 800414e
    cmn.w r0, #4  @ 8004150
    ldr r4, [sp, #272]  @ 8004154
    ldrd r11, r1, [sp, #116]  @ 8004156
    bhi.w .L8003c9a  @ 800415a
    nop   @ 800415e
.L8004160:
    ldrsb.w r2, [r10, lr]  @ 8004160
    ldrsb.w r3, [r12, lr]  @ 8004164
    ldrsb.w r7, [r10, lr, lsl #1]  @ 8004168
    ldrsb.w r6, [r12, lr, lsl #1]  @ 800416c
    add r2, r1  @ 8004170
    ldr r0, [sp, #132]  @ 8004172
    mla r2, r2, r3, r5  @ 8004174
    adds r3, r1, r7  @ 8004178
    ldr r5, [sp, #208]  @ 800417a
    mla r2, r3, r6, r2  @ 800417c
    ldrsb.w r3, [r10, r11]  @ 8004180
    ldrsb.w r7, [r12, lr, lsl #2]  @ 8004184
    ldrsb.w r6, [r10, r5]  @ 8004188
    ldrsb.w r5, [r12, r0]  @ 800418c
    add r3, r1  @ 8004190
    ldr r0, [sp, #244]  @ 8004192
    mla r2, r3, r7, r2  @ 8004194
    adds r3, r1, r6  @ 8004198
    mla r2, r3, r5, r2  @ 800419a
    ldrsb.w r3, [r10, r0]  @ 800419e
    ldr r0, [sp, #236]  @ 80041a2
    add.w r8, r8, #4  @ 80041a4
    ldr r5, [sp, #212]  @ 80041a8
    add r3, r1  @ 80041aa
    ldrsb.w r7, [r12, r0]  @ 80041ac
    ldr r0, [sp, #248]  @ 80041b0
    ldrsb.w r6, [r10, r5]  @ 80041b2
    ldrsb.w r5, [r12, lr, lsl #3]  @ 80041b6
    mla r2, r3, r7, r2  @ 80041ba
    adds r3, r1, r6  @ 80041be
    mla r2, r3, r5, r2  @ 80041c0
    ldr r5, [sp, #216]  @ 80041c4
    ldrsb.w r3, [r10, r0]  @ 80041c6
    ldr r0, [sp, #240]  @ 80041ca
    ldrsb.w r6, [r10, r5]  @ 80041cc
    ldr r5, [sp, #136]  @ 80041d0
    ldrsb.w r7, [r12, r0]  @ 80041d2
    add r3, r1  @ 80041d6
    ldrsb.w r5, [r12, r5]  @ 80041d8
    add.w r0, r10, r4  @ 80041dc
    mla r2, r3, r7, r2  @ 80041e0
    adds r3, r1, r6  @ 80041e4
    mla r5, r3, r5, r2  @ 80041e6
    ldr r3, [sp, #280]  @ 80041ea
    add.w r2, r12, r3  @ 80041ec
    add r0, r4  @ 80041f0
    add r2, r3  @ 80041f2
    ldr r6, [sp, #284]  @ 80041f4
    add r0, r4  @ 80041f6
    add r2, r3  @ 80041f8
    cmp r8, r6  @ 80041fa
    add.w r10, r0, r4  @ 80041fc
    add.w r12, r2, r3  @ 8004200
    blt .L8004160  @ 8004204
    b .L8003c9a  @ 8004206
.L8004208:
    ldrsb.w r1, [r10, lr]  @ 8004208
    ldrsb.w r2, [r12, lr]  @ 800420c
    add r10, r4  @ 8004210
    add r12, r6  @ 8004212
    add r1, r3  @ 8004214
    mla r5, r1, r2, r5  @ 8004216
    ldr r1, [sp, #76]  @ 800421a
.L800421c:
    ldr r0, [sp, #104]  @ 800421c
    ldr r6, [sp, #284]  @ 800421e
    cmn.w r0, #4  @ 8004220
    ldr r4, [sp, #272]  @ 8004224
    ldrd r11, r8, [sp, #116]  @ 8004226
    bhi.w .L8003c9a  @ 800422a
    nop   @ 800422e
.L8004230:
    ldrsb.w r2, [r10, lr]  @ 8004230
    ldrsb.w r3, [r12, lr]  @ 8004234
    ldrsb.w r7, [r10, r11]  @ 8004238
    ldrsb.w r6, [r12, lr, lsl #2]  @ 800423c
    add r2, r8  @ 8004240
    ldr r0, [sp, #244]  @ 8004242
    mla r2, r2, r3, r5  @ 8004244
    add.w r3, r8, r7  @ 8004248
    mla r2, r3, r6, r2  @ 800424c
    ldrsb.w r3, [r10, r0]  @ 8004250
    ldr r0, [sp, #236]  @ 8004254
    adds r1, #4  @ 8004256
    add r3, r8  @ 8004258
    ldrsb.w r7, [r12, r0]  @ 800425a
    ldr r0, [sp, #248]  @ 800425e
    ldrsb.w r6, [r10, r0]  @ 8004260
    ldr r0, [sp, #240]  @ 8004264
    mla r2, r3, r7, r2  @ 8004266
    ldrsb.w r5, [r12, r0]  @ 800426a
    add.w r3, r8, r6  @ 800426e
    add.w r0, r10, r4  @ 8004272
    ldr r6, [sp, #284]  @ 8004276
    mla r5, r3, r5, r2  @ 8004278
    ldr r3, [sp, #280]  @ 800427c
    add.w r2, r12, r3  @ 800427e
    add r0, r4  @ 8004282
    add r2, r3  @ 8004284
    add r0, r4  @ 8004286
    add r2, r3  @ 8004288
    cmp r1, r6  @ 800428a
    add.w r10, r0, r4  @ 800428c
    add.w r12, r2, r3  @ 8004290
    blt .L8004230  @ 8004294
    b .L8003c9a  @ 8004296
.L8004298:
    pkhbt r4, r6, r6, lsl #16  @ 8004298
    ldr r0, [sp, #72]  @ 800429c
    ldr r1, [sp, #128]  @ 800429e
    str r4, [sp, #288]  @ 80042a0
    ldr r5, [sp, #336]  @ 80042a2
    subs r0, r0, r1  @ 80042a4
    ldr r2, [sp, #344]  @ 80042a6
    str r0, [sp, #264]  @ 80042a8
    movs r0, #0  @ 80042aa
    str r0, [sp, #220]  @ 80042ac
    ldr r0, [sp, #100]  @ 80042ae
    str r0, [sp, #268]  @ 80042b0
    ldr r0, [sp, #96]  @ 80042b2
    str r0, [sp, #260]  @ 80042b4
    ldr r0, [sp, #52]  @ 80042b6
    str r0, [sp, #228]  @ 80042b8
    ldr r0, [sp, #92]  @ 80042ba
    str r0, [sp, #276]  @ 80042bc
    ldr r0, [sp, #48]  @ 80042be
    str r0, [sp, #232]  @ 80042c0
    b .L80044a8  @ 80042c2
    nop   @ 80042c4
    nop   @ 80042c6
.L80042c8:
    ldr.w r10, [sp, #220]  @ 80042c8
    ldr r7, [sp, #184]  @ 80042cc
    ldr.w lr, [sp, #188]  @ 80042ce
    mov.w r3, #1073741824  @ 80042d2
    movs r5, #0  @ 80042d6
    ldr.w r0, [lr, r10, lsl #2]  @ 80042d8
    ldr.w r2, [r7, r10, lsl #2]  @ 80042dc
    bic.w r1, r0, r0, asr #31  @ 80042e0
    lsl.w r1, r12, r1  @ 80042e4
    mov.w r12, #4294967295  @ 80042e8
    smlal r3, r5, r1, r2  @ 80042ec
    and.w r0, r0, r0, asr #31  @ 80042f0
    rsbs r0, r0, #0  @ 80042f4
    lsrs r1, r3, #31  @ 80042f6
    orr.w r3, r1, r5, lsl #1  @ 80042f8
    orr r1, r10, #1  @ 80042fc
    lsl.w r4, r12, r0  @ 8004300
    str r3, [sp, #156]  @ 8004304
    asr.w r0, r3, r0  @ 8004306
    str r0, [sp, #164]  @ 800430a
    ldr.w r0, [lr, r1, lsl #2]  @ 800430c
    ldr.w r1, [r7, r1, lsl #2]  @ 8004310
    ubfx r2, r5, #30, #1  @ 8004314
    str r4, [sp, #148]  @ 8004318
    bic.w r5, r0, r0, asr #31  @ 800431a
    mvns r3, r4  @ 800431e
    lsl.w r5, r6, r5  @ 8004320
    mov.w r4, #1073741824  @ 8004324
    movs r6, #0  @ 8004328
    smlal r4, r6, r5, r1  @ 800432a
    and.w r0, r0, r0, asr #31  @ 800432e
    lsrs r1, r4, #31  @ 8004332
    rsbs r4, r0, #0  @ 8004334
    lsl.w r0, r12, r4  @ 8004336
    str r0, [sp, #144]  @ 800433a
    add.w r2, r2, r3, lsr #1  @ 800433c
    str r2, [sp, #160]  @ 8004340
    orr r2, r10, #2  @ 8004342
    orr.w r8, r1, r6, lsl #1  @ 8004346
    mvns r1, r0  @ 800434a
    ubfx r6, r6, #30, #1  @ 800434c
    ldr.w r3, [lr, r2, lsl #2]  @ 8004350
    add.w r0, r6, r1, lsr #1  @ 8004354
    orr r6, r10, #3  @ 8004358
    ldr.w r2, [r7, r2, lsl #2]  @ 800435c
    bic.w r1, r3, r3, asr #31  @ 8004360
    ldr.w r12, [lr, r6, lsl #2]  @ 8004364
    lsl.w r5, r9, r1  @ 8004368
    str r0, [sp, #152]  @ 800436c
    mov.w r1, #1073741824  @ 800436e
    movs r0, #0  @ 8004372
    smlal r1, r0, r5, r2  @ 8004374
    bic.w r2, r12, r12, asr #31  @ 8004378
    ldr.w r5, [r7, r6, lsl #2]  @ 800437c
    lsl.w r6, r11, r2  @ 8004380
    mov.w r11, #1073741824  @ 8004384
    movs r2, #0  @ 8004388
    smlal r11, r2, r6, r5  @ 800438a
    asr.w r7, r8, r4  @ 800438e
    str r7, [sp, #140]  @ 8004392
    ldr r7, [sp, #156]  @ 8004394
    and.w r3, r3, r3, asr #31  @ 8004396
    ldr r6, [sp, #148]  @ 800439a
    rsbs r3, r3, #0  @ 800439c
    bic.w r5, r7, r6  @ 800439e
    ldr r7, [sp, #160]  @ 80043a2
    mov.w r9, #4294967295  @ 80043a4
    cmp r5, r7  @ 80043a8
    lsl.w r5, r9, r3  @ 80043aa
    ldr r7, [sp, #144]  @ 80043ae
    lsr.w r1, r1, #31  @ 80043b0
    mvn.w r6, r5  @ 80043b4
    orr.w r1, r1, r0, lsl #1  @ 80043b8
    bic.w r7, r8, r7  @ 80043bc
    ubfx r0, r0, #30, #1  @ 80043c0
    bic.w r5, r1, r5  @ 80043c4
    add.w r8, r0, r6, lsr #1  @ 80043c8
    ldr r6, [sp, #180]  @ 80043cc
    ldr r0, [sp, #164]  @ 80043ce
    asr.w lr, r1, r3  @ 80043d0
    add r0, r6  @ 80043d4
    and.w r1, r12, r12, asr #31  @ 80043d6
    it hi  @ 80043da
    addhi r0, #1  @ 80043dc
    ldr r4, [sp, #152]  @ 80043de
    lsr.w r3, r11, #31  @ 80043e0
    cmp r7, r4  @ 80043e4
    rsb.w r7, r1, #0  @ 80043e6
    orr.w r3, r3, r2, lsl #1  @ 80043ea
    ldr r1, [sp, #140]  @ 80043ee
    lsl.w r4, r9, r7  @ 80043f0
    add r1, r6  @ 80043f4
    asr.w r7, r3, r7  @ 80043f6
    bic.w r3, r3, r4  @ 80043fa
    mvn.w r4, r4  @ 80043fe
    add.w r10, r10, #4  @ 8004402
    it hi  @ 8004406
    addhi r1, #1  @ 8004408
    cmp r5, r8  @ 800440a
    ldr.w r8, [sp, #352]  @ 800440c
    ubfx r5, r2, #30, #1  @ 8004410
    add.w r2, lr, r6  @ 8004414
    add.w r5, r5, r4, lsr #1  @ 8004418
    ldr r4, [sp, #288]  @ 800441c
    it hi  @ 800441e
    addhi r2, #1  @ 8004420
    cmp r3, r5  @ 8004422
    add.w r3, r7, r6  @ 8004424
    it hi  @ 8004428
    addhi r3, #1  @ 800442a
    ldr r6, [sp, #176]  @ 800442c
    cmp r0, r6  @ 800442e
    it le  @ 8004430
    movle r0, r6  @ 8004432
    ldr r5, [sp, #172]  @ 8004434
    cmp r0, r5  @ 8004436
    it ge  @ 8004438
    movge r0, r5  @ 800443a
    cmp r1, r6  @ 800443c
    it le  @ 800443e
    movle r1, r6  @ 8004440
    cmp r1, r5  @ 8004442
    it ge  @ 8004444
    movge r1, r5  @ 8004446
    cmp r2, r6  @ 8004448
    it le  @ 800444a
    movle r2, r6  @ 800444c
    ldr.w r12, [sp, #192]  @ 800444e
    add.w r7, r8, r12  @ 8004452
    cmp r2, r5  @ 8004456
    it ge  @ 8004458
    movge r2, r5  @ 800445a
    cmp r3, r6  @ 800445c
    strb r1, [r7, #1]  @ 800445e
    it le  @ 8004460
    movle r3, r6  @ 8004462
    strb r2, [r7, #2]  @ 8004464
    cmp r3, r5  @ 8004466
    it ge  @ 8004468
    movge r3, r5  @ 800446a
    strb.w r0, [r8, r12]  @ 800446c
    ldr r0, [sp, #232]  @ 8004470
    adds r0, #4  @ 8004472
    str r0, [sp, #232]  @ 8004474
    ldr r0, [sp, #276]  @ 8004476
    ldr r5, [sp, #168]  @ 8004478
    adds r0, #4  @ 800447a
    str r0, [sp, #276]  @ 800447c
    ldr r0, [sp, #228]  @ 800447e
    add.w r12, r12, #4  @ 8004480
    adds r0, #4  @ 8004484
    str r0, [sp, #228]  @ 8004486
    ldr r0, [sp, #260]  @ 8004488
    adds r5, #4  @ 800448a
    adds r0, #4  @ 800448c
    str r0, [sp, #260]  @ 800448e
    ldr r0, [sp, #124]  @ 8004490
    strb r3, [r7, #3]  @ 8004492
    cmp r10, r0  @ 8004494
    ldr r0, [sp, #268]  @ 8004496
    ldr r2, [sp, #204]  @ 8004498
    str.w r10, [sp, #220]  @ 800449a
    add.w r0, r0, #4  @ 800449e
    str r0, [sp, #268]  @ 80044a2
    bgt.w .L8003c72  @ 80044a4
.L80044a8:
    str.w r12, [sp, #192]  @ 80044a8
    cbz r2, .L80044c0  @ 80044ac
    ldrd r12, r6, [r2]  @ 80044ae
    ldrd r9, r11, [r2, #8]  @ 80044b2
    adds r2, #16  @ 80044b6
    b .L80044d0  @ 80044b8
    nop   @ 80044ba
    nop   @ 80044bc
    nop   @ 80044be
.L80044c0:
    mov.w r12, #0  @ 80044c0
    movs r6, #0  @ 80044c4
    mov.w r9, #0  @ 80044c6
    mov.w r11, #0  @ 80044ca
    movs r2, #0  @ 80044ce
.L80044d0:
    ldr r0, [sp, #200]  @ 80044d0
    ldr r1, [sp, #284]  @ 80044d2
    ldr.w lr, [sp, #272]  @ 80044d4
    cmp r0, r1  @ 80044d8
    str r2, [sp, #204]  @ 80044da
    str r5, [sp, #168]  @ 80044dc
    bge.w .L80042c8  @ 80044de
    ldr r0, [sp, #128]  @ 80044e2
    cmp r0, #0  @ 80044e4
    bmi .L80045a8  @ 80044e6
    mov.w r10, #0  @ 80044e8
    ldr.w r8, [sp, #200]  @ 80044ec
    b .L8004538  @ 80044f0
    nop   @ 80044f2
    nop   @ 80044f4
    nop   @ 80044f6
.L80044f8:
    ldr r0, [sp, #260]  @ 80044f8
    ldr.w r1, [r0, r10]  @ 80044fa
    ldr r0, [sp, #224]  @ 80044fe
    ldr r2, [r5, r0]  @ 8004500
    sxtab16 r0, r4, r1, ror #8  @ 8004502
    sxtb16 r7, r2, ror #8  @ 8004506
    smlabb r6, r0, r7, r12  @ 800450a
    sxtab16 r1, r4, r1  @ 800450e
    smlatt r11, r0, r7, r11  @ 8004512
    sxtb16 r2, r2  @ 8004516
    smlabb r3, r1, r2, r3  @ 800451a
    smlatt r9, r1, r2, r9  @ 800451e
    ldr r0, [sp, #272]  @ 8004522
.L8004524:
    add.w r8, r8, #1  @ 8004524
    ldr r1, [sp, #284]  @ 8004528
    cmp r8, r1  @ 800452a
    ldr r1, [sp, #280]  @ 800452c
    add r5, r1  @ 800452e
    add r10, r0  @ 8004530
    mov r12, r3  @ 8004532
    bge.w .L80042c8  @ 8004534
.L8004538:
    ldr r0, [sp, #268]  @ 8004538
    ldr.w r3, [r0, r10]  @ 800453a
    ldr r0, [sp, #252]  @ 800453e
    ldr r7, [r5, r0]  @ 8004540
    ldr r0, [sp, #288]  @ 8004542
    sxtab16 r4, r0, r3, ror #8  @ 8004544
    sxtb16 r2, r7, ror #8  @ 8004548
    ldr r1, [sp, #288]  @ 800454c
    sxtab16 r3, r1, r3  @ 800454e
    ldr r1, [sp, #276]  @ 8004552
    smlabb r0, r4, r2, r6  @ 8004554
    smlatt r11, r4, r2, r11  @ 8004558
    sxtb16 r4, r7  @ 800455c
    ldr.w r7, [r1, r10]  @ 8004560
    ldr r1, [sp, #256]  @ 8004564
    smlabb r6, r3, r4, r12  @ 8004566
    smlatt r9, r3, r4, r9  @ 800456a
    ldr.w lr, [r5, r1]  @ 800456e
    ldr r1, [sp, #288]  @ 8004572
    sxtab16 r1, r1, r7, ror #8  @ 8004574
    sxtb16 r2, lr, ror #8  @ 8004578
    ldr r4, [sp, #288]  @ 800457c
    smlabb r12, r1, r2, r0  @ 800457e
    smlatt r11, r1, r2, r11  @ 8004582
    sxtab16 r1, r4, r7  @ 8004586
    sxtb16 r2, lr  @ 800458a
    smlabb r3, r1, r2, r6  @ 800458e
    smlatt r9, r1, r2, r9  @ 8004592
    ldr r0, [sp, #264]  @ 8004596
    cmp r0, #3  @ 8004598
    bge .L80044f8  @ 800459a
    ldr r0, [sp, #272]  @ 800459c
    mov r6, r12  @ 800459e
    b .L8004524  @ 80045a0
    nop   @ 80045a2
    nop   @ 80045a4
    nop   @ 80045a6
.L80045a8:
    ldr r0, [sp, #264]  @ 80045a8
    cmp r0, #2  @ 80045aa
    ble .L8004628  @ 80045ac
    movs r5, #0  @ 80045ae
    movs r7, #0  @ 80045b0
    ldr.w r8, [sp, #200]  @ 80045b2
    nop   @ 80045b6
.L80045b8:
    ldr r0, [sp, #276]  @ 80045b8
    add.w r8, r8, #1  @ 80045ba
    ldr r1, [r0, r5]  @ 80045be
    ldr r0, [sp, #232]  @ 80045c0
    ldr r2, [r0, r7]  @ 80045c2
    ldr r0, [sp, #288]  @ 80045c4
    sxtab16 r4, r0, r1, ror #8  @ 80045c6
    sxtb16 r0, r2, ror #8  @ 80045ca
    smlabb lr, r4, r0, r6  @ 80045ce
    ldr r3, [sp, #288]  @ 80045d2
    smlatt r10, r4, r0, r11  @ 80045d4
    ldr r0, [sp, #260]  @ 80045d8
    sxtab16 r1, r3, r1  @ 80045da
    sxtb16 r2, r2  @ 80045de
    ldr r6, [r0, r5]  @ 80045e2
    ldr r0, [sp, #228]  @ 80045e4
    smlabb r12, r1, r2, r12  @ 80045e6
    ldr r4, [r0, r7]  @ 80045ea
    ldr r0, [sp, #288]  @ 80045ec
    sxtab16 r0, r0, r6, ror #8  @ 80045ee
    sxtb16 r3, r4, ror #8  @ 80045f2
    smlatt r1, r1, r2, r9  @ 80045f6
    smlabb r2, r0, r3, lr  @ 80045fa
    smlatt r11, r0, r3, r10  @ 80045fe
    ldr r0, [sp, #288]  @ 8004602
    sxtab16 r0, r0, r6  @ 8004604
    mov r6, r2  @ 8004608
    sxtb16 r2, r4  @ 800460a
    smlabb r12, r0, r2, r12  @ 800460e
    smlatt r9, r0, r2, r1  @ 8004612
    ldr r0, [sp, #284]  @ 8004616
    cmp r8, r0  @ 8004618
    ldr r0, [sp, #280]  @ 800461a
    add r7, r0  @ 800461c
    ldr r0, [sp, #272]  @ 800461e
    add r5, r0  @ 8004620
    blt .L80045b8  @ 8004622
    b .L80042c8  @ 8004624
    nop   @ 8004626
.L8004628:
    ldr r3, [sp, #276]  @ 8004628
.L800462a:
    ldr r5, [sp, #232]  @ 800462a
    ldr r7, [sp, #200]  @ 800462c
    ldr.w r10, [sp, #288]  @ hoisted: the packed input offset, loop-invariant
.L8004630:
    ldr r0, [r3]  @ 8004630
    ldr r1, [r5]  @ 8004632
    sxtab16 r2, r4, r0, ror #8  @ 8004634
    sxtb16 r4, r1, ror #8  @ 8004638
    smlabb r8, r2, r4, r6  @ 800463c
    sxtab16 r0, r10, r0
    sxtb16 r1, r1  @ 8004646
    smlabb r12, r0, r1, r12  @ 800464a
    adds r7, #1  @ 800464e
    smlatt r9, r0, r1, r9  @ 8004650
    ldr r0, [sp, #284]  @ 8004654
    smlatt r11, r2, r4, r11  @ 8004656
    cmp r7, r0  @ 800465a
    ldr r0, [sp, #280]  @ 800465c
    mov r6, r8  @ 800465e
    mov r4, r10
    add r5, r0  @ 8004662
    add r3, lr  @ 8004664
    blt .L8004630  @ 8004666
    b .L80042c8  @ 8004668
    nop   @ 800466a
    nop   @ 800466c
    nop   @ 800466e
.L8004670:
    mov.w r12, #0  @ 8004670
.L8004674:
    mov r0, r12  @ 8004674
    add sp, #292  @ 8004676
    pop.w {r4, r5, r6, r7, r8, r9, r10, r11, pc}  @ 8004678

