#include <stdint.h>

enum { MaxSize = 256 };

struct complex_q15 {
    int16_t real;
    int16_t imaginary;
};

struct fft_plan {
    int32_t size;
    int32_t inverse;
    int32_t factors[64];
    struct complex_q15 twiddles[MaxSize];
};

void fft_o(struct complex_q15 *, const struct complex_q15 *, unsigned, int,
           int32_t *, struct fft_plan *);
void fft_c(struct complex_q15 *, const struct complex_q15 *, unsigned, int,
           int32_t *, struct fft_plan *);

static struct fft_plan plan;
static _Alignas(4) struct complex_q15 input[MaxSize * 3], orig[MaxSize + 2], candidate[MaxSize + 2];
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
        unsigned size = 2u << (trial % 8);
        unsigned stride = 1 + next() % 3;
        plan.size = size;
        plan.inverse = (trial >> 3) & 1;
        int k = 0;
        for (unsigned n = size; n > 1;) {
            const int radix = n % 4 == 0 ? 4 : 2;
            n >>= radix == 4 ? 2 : 1;
            plan.factors[k++] = radix;
            plan.factors[k++] = n;
        }
        for (unsigned i = 0; i < size; ++i) {
            plan.twiddles[i].real = (int16_t)next();
            plan.twiddles[i].imaginary = (int16_t)next();
        }
        for (unsigned i = 0; i < size * stride; ++i) {
            input[i].real = (int16_t)next();
            input[i].imaginary = (int16_t)next();
        }
        for (unsigned i = 0; i < MaxSize + 2; ++i) {
            orig[i] = (struct complex_q15){0x5a5a, 0x3c3c};
            candidate[i] = orig[i];
        }
        fft_o(orig + 1, input, 1, stride, plan.factors, &plan);
        fft_c(candidate + 1, input, 1, stride, plan.factors, &plan);
        for (unsigned i = 0; i < MaxSize + 2; ++i)
            failed |= orig[i].real != candidate[i].real ||
                      orig[i].imaginary != candidate[i].imaginary;
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
