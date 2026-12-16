#include <stdint.h>

int16_t maxabs_o(const int16_t *, int);
int16_t maxabs_c(const int16_t *, int);
int scale_o(const int16_t *, int, int16_t *);
int scale_c(const int16_t *, int, int16_t *);

static _Alignas(4) int16_t signal[260];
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
    for (unsigned trial = 0; trial < 4000; ++trial) {
        int size = (int)(trial % 260) - 2;
        unsigned offset = trial & 1;
        int16_t orig[260], candidate[260];
        for (unsigned i = 0; i < 260; ++i) {
            if (trial % 8 == 0) {
                signal[i] = 0;
            } else if (trial % 8 == 1) {
                signal[i] = i % 3 == 0 ? INT16_MIN : -(int16_t)(i + 1);
            } else {
                signal[i] = (int16_t)next();
            }
            orig[i] = candidate[i] = 0x5a5a;
        }
        failed |= maxabs_o(signal + offset, size) != maxabs_c(signal + offset, size);
        failed |= scale_o(signal + offset, size, orig + 1) != scale_c(signal + offset, size, candidate + 1);
        for (unsigned i = 0; i < 260; ++i)
            failed |= orig[i] != candidate[i];
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
