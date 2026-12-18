#include <stdint.h>

struct complex_q15 {
    int16_t real;
    int16_t imag;
};

void energy_o(const struct complex_q15 *, int, int, int, uint32_t *);
void energy_c(const struct complex_q15 *, int, int, int, uint32_t *);
void window_o(const int16_t *, const int16_t *, int, int, int16_t *);
void window_c(const int16_t *, const int16_t *, int, int, int16_t *);

static struct complex_q15 spectrum[260];
static int16_t signal[260], coefficients[260];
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
        const int size = trial % 259;
        const int start = (int)(next() % 320) - 32;
        const int end = (int)(next() % 320) - 32;
        const int shift = next() % 32;
        uint32_t e1[260], e2[260];
        int16_t w1[260], w2[260];
        for (unsigned i = 0; i < 260; ++i) {
            spectrum[i].real = trial % 8 == 0 ? INT16_MIN : (int16_t)next();
            spectrum[i].imag = trial % 8 == 0 ? INT16_MIN : (int16_t)next();
            signal[i] = (int16_t)next();
            coefficients[i] = (int16_t)next();
            e1[i] = e2[i] = 0xdeadbeef;
            w1[i] = w2[i] = 0x5a5a;
        }
        energy_o(spectrum, start, end, size, e1 + 1);
        energy_c(spectrum, start, end, size, e2 + 1);
        window_o(signal, coefficients, size, shift, w1 + 1);
        window_c(signal, coefficients, size, shift, w2 + 1);
        for (unsigned i = 0; i < 260; ++i)
            failed |= e1[i] != e2[i] || w1[i] != w2[i];
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
