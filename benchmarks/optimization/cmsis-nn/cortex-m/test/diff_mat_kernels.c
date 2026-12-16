#include <stdint.h>

#define ROW_ARGS const int8_t *, const int16_t *, uint16_t, const int32_t *, const int32_t *,                  int32_t, int16_t, int16_t, int32_t, int32_t, const int32_t *, int32_t, int8_t *
#define S4_ARGS const int8_t *, const int16_t *, uint16_t, const int32_t *, const int32_t *,                 int32_t, int32_t, int32_t, int32_t, const int32_t *, int8_t *
#define VEC_ARGS const int8_t *, const int8_t *, const int32_t *, int8_t *, \
                 int32_t, int32_t, int32_t, int32_t, int32_t, int32_t, int32_t, int32_t
int vec_o(VEC_ARGS);
int vec_c(VEC_ARGS);
int8_t *row_o(ROW_ARGS);
int8_t *row_c(ROW_ARGS);
int8_t *s4_o(S4_ARGS);
int8_t *s4_c(S4_ARGS);

enum { MaxColumns = 68, MaxChannels = 15, OutputSize = 64 };
static _Alignas(4) int8_t a[MaxChannels * MaxColumns];
static int8_t activations[MaxColumns];
static _Alignas(4) int16_t b[2 * MaxColumns];
static int32_t shifts[MaxChannels], mult[MaxChannels], bias[MaxChannels];
static int8_t original[OutputSize], candidate[OutputSize];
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
        int32_t cols = 1 + trial % 64;
        int32_t aligned = (cols + 3) & ~3;
        uint16_t channels = 1 + next() % MaxChannels;
        int32_t stride = channels + (next() % 5);
        int32_t offset = (int8_t)next();
        int16_t low = -1 - (int16_t)(next() % 128), high = next() % 128;
        const int32_t *bias_ptr = (trial & 1) ? bias : 0;
        for (unsigned i = 0; i < 2 * MaxColumns; ++i)
            b[i] = (int16_t)((int)(next() % 511) - 255);
        for (unsigned i = 0; i < MaxColumns; ++i)
            activations[i] = (int8_t)next();
        for (unsigned i = 0; i < MaxChannels * MaxColumns; ++i)
            a[i] = (int8_t)next();
        for (unsigned i = 0; i < MaxChannels; ++i) {
            shifts[i] = -(int32_t)(next() % 10);
            mult[i] = next() >> 1;
            bias[i] = (int16_t)next();
        }
        for (unsigned i = 0; i < OutputSize; ++i)
            original[i] = candidate[i] = 0x5a;

        int8_t *out_o = row_o(a, b, channels, shifts, mult, offset, low, high, cols, aligned,
                             bias_ptr, stride, original + 1);
        int8_t *out_c = row_c(a, b, channels, shifts, mult, offset, low, high, cols, aligned,
                             bias_ptr, stride, candidate + 1);
        failed |= out_o - original != out_c - candidate;
        for (unsigned i = 0; i < OutputSize; ++i) {
            failed |= original[i] != candidate[i];
            original[i] = candidate[i] = 0x5a;
        }

        out_o = s4_o(a, b, channels, shifts, mult, offset, low, high, cols, bias_ptr, original + 1);
        out_c = s4_c(a, b, channels, shifts, mult, offset, low, high, cols, bias_ptr, candidate + 1);
        failed |= out_o - original != out_c - candidate;
        for (unsigned i = 0; i < OutputSize; ++i) {
            failed |= original[i] != candidate[i];
            original[i] = candidate[i] = 0x5a;
        }

        failed |= vec_o(activations, a, bias_ptr, original + 1, offset, offset, mult[0], shifts[0],
                        cols, channels, low, high) != 0;
        failed |= vec_c(activations, a, bias_ptr, candidate + 1, offset, offset, mult[0], shifts[0],
                        cols, channels, low, high) != 0;
        for (unsigned i = 0; i < OutputSize; ++i)
            failed |= original[i] != candidate[i];
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
