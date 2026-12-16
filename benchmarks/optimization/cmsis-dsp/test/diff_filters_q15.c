#include <stdint.h>

struct fir_instance {
    uint16_t taps;
    int16_t *state;
    const int16_t *coeffs;
};
struct biquad_instance {
    int8_t stages;
    int16_t *state;
    const int16_t *coeffs;
    int8_t post_shift;
};

void fir_o(const struct fir_instance *, const int16_t *, int16_t *, uint32_t);
void fir_c(const struct fir_instance *, const int16_t *, int16_t *, uint32_t);
void biquad_o(const struct biquad_instance *, const int16_t *, int16_t *, uint32_t);
void biquad_c(const struct biquad_instance *, const int16_t *, int16_t *, uint32_t);

static int16_t sin_block[128], taps[64], sections[18];
static int16_t state_o[192], state_c[192], result_o[130], result_c[130];
static uint32_t seed = 12345;

static uint32_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static int compare(void)
{
    int failed = 0;
    for (unsigned i = 0; i < 130; ++i)
        failed |= result_o[i] != result_c[i];
    for (unsigned i = 0; i < 192; ++i)
        failed |= state_o[i] != state_c[i];
    return failed;
}

static void reset(void)
{
    for (unsigned i = 0; i < 130; ++i)
        result_o[i] = result_c[i] = 0x5a5a;
    for (unsigned i = 0; i < 192; ++i)
        state_o[i] = state_c[i] = 0;
}

void _start(void)
{
    int failed = 0;
    for (unsigned trial = 0; trial < 4000; ++trial) {
        uint32_t size = trial % 128 + 1;
        unsigned tap_count = 4 + 2 * (next() % 31);
        int stages = next() % 3 + 1;
        int post_shift = next() % 4;
        for (unsigned i = 0; i < size; ++i)
            sin_block[i] = (int16_t)next();
        for (unsigned i = 0; i < tap_count; ++i)
            taps[i] = (int16_t)next();
        for (unsigned i = 0; i < sizeof sections / sizeof sections[0]; ++i)
            sections[i] = i % 6 == 1 ? 0 : (int16_t)next() / 8;

        reset();
        const struct fir_instance fo = {tap_count, state_o, taps};
        const struct fir_instance fc = {tap_count, state_c, taps};
        fir_o(&fo, sin_block, result_o + 1, size);
        fir_c(&fc, sin_block, result_c + 1, size);
        failed |= compare();

        reset();
        const struct biquad_instance bo = {stages, state_o, sections, post_shift};
        const struct biquad_instance bc = {stages, state_c, sections, post_shift};
        biquad_o(&bo, sin_block, result_o + 1, size);
        biquad_c(&bc, sin_block, result_c + 1, size);
        failed |= compare();
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
