#include <stdint.h>

void mult_o(const int16_t *, const int16_t *, int16_t *, uint32_t);
void mult_c(const int16_t *, const int16_t *, int16_t *, uint32_t);
void power_o(const int16_t *, uint32_t, int64_t *);
void power_c(const int16_t *, uint32_t, int64_t *);

enum { Capacity = 260 };
static _Alignas(4) int16_t a[Capacity], b[Capacity], original[Capacity], candidate[Capacity];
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
        unsigned size = trial % 257;
        unsigned offset = 1 + (trial & 1);
        for (unsigned i = 0; i < Capacity; ++i) {
            a[i] = i % 3 ? (int16_t)next() : INT16_MIN;
            b[i] = i % 5 ? (int16_t)next() : INT16_MIN;
            original[i] = candidate[i] = 0x5a5a;
        }
        mult_o(a + offset, b + offset, original + offset, size);
        mult_c(a + offset, b + offset, candidate + offset, size);
        for (unsigned i = 0; i < Capacity; ++i)
            failed |= original[i] != candidate[i];

        int64_t p = 0, q = 0;
        power_o(a + offset, size, &p);
        power_c(a + offset, size, &q);
        failed |= p != q;
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
