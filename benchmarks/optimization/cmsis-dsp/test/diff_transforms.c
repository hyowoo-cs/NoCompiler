#include <stdint.h>

struct cfft { uint16_t length; const int16_t *twiddle; const uint16_t *reversal; uint16_t reverse_len; };
struct rfft {
    uint32_t length;
    uint8_t inverse, reversal;
    uint32_t modifier;
    const int16_t *a, *b;
    const struct cfft *complex;
};
void cfft_o(const struct cfft *, int16_t *, uint8_t, uint8_t);
void cfft_c(const struct cfft *, int16_t *, uint8_t, uint8_t);
void rfft_o(const struct rfft *, int16_t *, int16_t *);
void rfft_c(const struct rfft *, int16_t *, int16_t *);

enum { MaxComplex = 256, Capacity = 4 * MaxComplex + 8 };
static _Alignas(4) int16_t signal_o[Capacity], signal_c[Capacity], output_o[Capacity], output_c[Capacity];
static _Alignas(4) int16_t twiddle[2 * MaxComplex], table_a[2 * MaxComplex], table_b[2 * MaxComplex];
static uint32_t seed = 12345;

static uint32_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static void coefficients(unsigned length, unsigned shift)
{
    // Q15 rotations by 2 pi / {16,32,64,128,256}.
    static const int16_t cos_step[] = {30274, 32138, 32610, 32729, 32758};
    static const int16_t sin_step[] = {12540, 6393, 3212, 1608, 804};
    int32_t x = 32767, y = 0, c = cos_step[shift], s = sin_step[shift];
    for (unsigned i = 0; i < length; ++i) {
        twiddle[2 * i] = (int16_t)x;
        twiddle[2 * i + 1] = (int16_t)y;
        table_a[2 * i] = (int16_t)((32767 - y) >> 1);
        table_a[2 * i + 1] = (int16_t)(-x >> 1);
        table_b[2 * i] = (int16_t)((32767 + y) >> 1);
        table_b[2 * i + 1] = (int16_t)(x >> 1);
        int32_t xn = (x * c - y * s + 16384) >> 15;
        y = (x * s + y * c + 16384) >> 15;
        x = xn;
    }
}

void _start(void)
{
    int failed = 0;
    for (unsigned trial = 0; trial < 4000 && !failed; ++trial) {
        unsigned size_shift = trial % 5, length = 16 << size_shift;
        unsigned inverse = trial & 1, offset = 2 + (trial & 1);
        coefficients(length, size_shift);
        struct cfft complex = { length, twiddle, 0, 0 };
        struct rfft real = { 2 * length, inverse, 0, 1, table_a, table_b, &complex };
        for (unsigned i = 0; i < Capacity; ++i)
            signal_o[i] = signal_c[i] = (int16_t)next();
        cfft_o(&complex, signal_o + offset, inverse, 0);
        cfft_c(&complex, signal_c + offset, inverse, 0);
        for (unsigned i = 0; i < Capacity; ++i) {
            failed |= signal_o[i] != signal_c[i];
            signal_o[i] = signal_c[i] = (int16_t)next();
            output_o[i] = output_c[i] = 0x5a5a;
        }
        rfft_o(&real, signal_o + offset, output_o + offset);
        rfft_c(&real, signal_c + offset, output_c + offset);
        for (unsigned i = 0; i < Capacity; ++i) {
            failed |= signal_o[i] != signal_c[i];
            failed |= output_o[i] != output_c[i];
        }
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
