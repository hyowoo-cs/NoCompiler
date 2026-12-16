.syntax unified
.thumb
.text
.global __aeabi_ldivmod
.thumb_func
__aeabi_ldivmod:
    push {r4, lr}
    sub sp, #16
    add r4, sp, #8
    str r4, [sp]
    bl fixture_ldivmod
    ldrd r2, r3, [sp, #8]
    add sp, #16
    pop {r4, pc}
