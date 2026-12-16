.text
// The nonzero-cell path has finished counting bits.
    cmp w0, #1
    mov w1, #2
    csel w0, w0, w1, eq
