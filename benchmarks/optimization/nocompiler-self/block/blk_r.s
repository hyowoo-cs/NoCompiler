// decEq's constructor test, bytes of candidates/decEq_tags.s at 0x4a7d8 (libncself.so), linked at 0x4a7d8:
// exits 0x4a978 (same constructor) and 0x4b010 (different).
    .text
    .globl f
    .type f, %function
f:
    .inst 0x37000074
    .inst 0x39401e88
    .inst 0x14000002
    .inst 0xd341fe88
    .inst 0x37000073
    .inst 0x39401e69
    .inst 0x14000002
    .inst 0xd341fe69
    .inst 0x5280020a
    .inst 0x71003d1f
    .inst 0x1a8a9108
    .inst 0x71003d3f
    .inst 0x1a8a9129
    .inst 0x6b09011f
    .inst 0x54004001
    .inst 0x14000059
    .size f, . - f
