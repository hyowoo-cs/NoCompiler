// Blocker reproducer (AArch64): a store through a pointer argument between saving and reloading the
// return address in the function's own frame. `nocompiler equiv check blockers/frame_alias.s
// blockers/frame_alias.s --target aarch64` (the function against itself) is rejected with
// "entry: left exploration failed": the checker cannot show that [x3+24, +8) misses the saved
// x29/x30 at [sp+80, +16), so the reloaded x30 (the return target) is unknown. Without the frame
// (no stp/ldp) the same store is accepted. OctoMap: computeRayKeys does `ray.reset()` (str x12, [x3, #24])
// after its prologue; every non-leaf function that writes through a pointer hits this.
    .text
    .globl f
    .type f,%function
f:
    sub sp, sp, #112
    stp x29, x30, [sp, #80]
    str x9, [x3, #24]
    ldp x29, x30, [sp, #80]
    add sp, sp, #112
    ret
    .size f, .-f
