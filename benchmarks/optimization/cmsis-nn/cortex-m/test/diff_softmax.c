#include <stdbool.h>
#include <stdint.h>

void soft_o(const int8_t *, int32_t, int32_t, int32_t, int32_t, int32_t, bool, void *);
void soft_c(const int8_t *, int32_t, int32_t, int32_t, int32_t, int32_t, bool, void *);

enum { Capacity = 6 * 130 + 8 };
static _Alignas(4) int8_t input[Capacity];
static uint16_t original[Capacity], candidate[Capacity];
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
        int32_t rows = trial % 7;
        int32_t size = 1 + trial % 130;
        int32_t mult = (next() >> 2) + 0x20000000;
        int32_t shift = 19 + next() % 8;
        int32_t diff = -1 - (int32_t)(next() % 255);
        bool wide = trial & 1;
        unsigned offset = trial % 4;
        for (unsigned i = 0; i < Capacity; ++i) {
            input[i] = (int8_t)next();
            original[i] = candidate[i] = 0x5a5a;
        }
        soft_o(input + offset, rows, size, mult, shift, diff, wide, original + 1);
        soft_c(input + offset, rows, size, mult, shift, diff, wide, candidate + 1);
        for (unsigned i = 0; i < Capacity; ++i)
            failed |= original[i] != candidate[i];
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
