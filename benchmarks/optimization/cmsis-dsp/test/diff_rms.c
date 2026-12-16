#include <stdint.h>

void rms_o(const int16_t *, uint32_t, int16_t *);
void rms_c(const int16_t *, uint32_t, int16_t *);

static _Alignas(4) int16_t input[260];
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
        unsigned offset = trial & 1, count = 1 + trial % 257;
        for (unsigned i = 0; i < 260; ++i)
            input[i] = trial % 5 == 0 ? INT16_MIN : trial % 5 == 1 ? 0 : (int16_t)next();
        int16_t a = -1, b = -1;
        rms_o(input + offset, count, &a);
        rms_c(input + offset, count, &b);
        failed |= a != b;
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
