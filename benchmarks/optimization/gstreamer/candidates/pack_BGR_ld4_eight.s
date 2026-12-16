.text
// Place blue directly in the first ST3 register.
.Lloop:
    ld4 {v16.8b, v17.8b, v18.8b, v19.8b}, [x14], #32
    adds x12, x12, #8
    fmov d19, d17
    fmov d20, d16
    st3 {v18.8b, v19.8b, v20.8b}, [x13], #24
    b.ne .Lloop
    .inst 0x17ffffbc // b 0xa4e14
    .org 0x20
