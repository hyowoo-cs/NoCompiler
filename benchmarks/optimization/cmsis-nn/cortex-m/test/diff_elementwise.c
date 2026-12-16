#include <stdint.h>

#define ARGS_ADD const int8_t *, const int8_t *, int32_t, int32_t, int32_t, int32_t, int32_t,                  int32_t, int32_t, int8_t *, int32_t, int32_t, int32_t, int32_t, int32_t, int32_t
#define ARGS_MUL const int8_t *, const int8_t *, int32_t, int32_t, int8_t *, int32_t, int32_t,                  int32_t, int32_t, int32_t, int32_t
int add_o(ARGS_ADD);
int add_c(ARGS_ADD);
int mul_o(ARGS_MUL);
int mul_c(ARGS_MUL);

enum { Capacity = 264 };
static _Alignas(4) int8_t a[Capacity], b[Capacity], original[Capacity], candidate[Capacity];
static uint32_t seed = 12345;

static uint32_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

void _start(void)
{
    int failed = 0;
    for (unsigned trial = 0; trial < 4000 && !failed; ++trial) {
        int n = trial % 257;
        unsigned alignment = 4 + (trial & 3);
        int aoff = (int8_t)next(), boff = (int8_t)next(), outoff = (int8_t)next();
        int ashift = -(int)(next() % 12), bshift = -(int)(next() % 12);
        int shift = -(int)(next() % 12), left = next() % 16;
        int amult = next() >> 1, bmult = next() >> 1, mult = next() >> 1;
        int low = -1 - (int)(next() % 128), high = next() % 128;
        for (unsigned i = 0; i < Capacity; ++i) {
            a[i] = (int8_t)next();
            b[i] = (int8_t)next();
            original[i] = candidate[i] = 0x5a;
        }
        failed = add_o(a + alignment, b + alignment, aoff, amult, ashift, boff, bmult, bshift,
                       left, original + alignment, outoff, mult, shift, low, high, n);
        failed |= add_c(a + alignment, b + alignment, aoff, amult, ashift, boff, bmult, bshift,
                        left, candidate + alignment, outoff, mult, shift, low, high, n);
        for (unsigned i = 0; i < Capacity; ++i)
            failed |= original[i] != candidate[i];

        failed |= mul_o(a + alignment, b + alignment, aoff, boff, original + alignment,
                        outoff, mult, shift, low, high, n);
        failed |= mul_c(a + alignment, b + alignment, aoff, boff, candidate + alignment,
                        outoff, mult, shift, low, high, n);
        for (unsigned i = 0; i < Capacity; ++i)
            failed |= original[i] != candidate[i];
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
