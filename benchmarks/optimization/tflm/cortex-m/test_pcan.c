#include <stdint.h>

void pcan_o(const int16_t *, int32_t, const uint32_t *, uint32_t *, int);
void pcan_c(const int16_t *, int32_t, const uint32_t *, uint32_t *, int);

enum { Channels = 48, LutSize = 128 };
static int16_t lut[LutSize];
static uint32_t noise[Channels], original[Channels], candidate[Channels];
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
        int n = (int)(trial % Channels) - 1;
        for (unsigned i = 0; i < LutSize; ++i)
            lut[i] = (int16_t)next();
        for (unsigned i = 0; i < Channels; ++i) {
            noise[i] = i % 4 == 0 ? trial % 3 : next() >> (trial % 32);
            original[i] = candidate[i] = next();
        }
        int32_t shift = trial % 64;
        pcan_o(lut, shift, noise, original, n);
        pcan_c(lut, shift, noise, candidate, n);
        for (unsigned i = 0; i < Channels; ++i)
            failed |= original[i] != candidate[i];
    }

    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
