#include <stdint.h>

struct decimate { uint8_t factor; uint16_t taps; const int16_t *coeffs; int16_t *state; };
struct interpolate { uint8_t factor; uint16_t phase_len; const int16_t *coeffs; int16_t *state; };
struct fir31 { uint16_t taps; int32_t *state; const int32_t *coeffs; };
struct biquad { uint32_t stages; int32_t *state; const int32_t *coeffs; uint8_t post_shift; };

void corr_o(const int16_t *, uint32_t, const int16_t *, uint32_t, int16_t *);
void corr_c(const int16_t *, uint32_t, const int16_t *, uint32_t, int16_t *);
void dec_o(const struct decimate *, const int16_t *, int16_t *, uint32_t);
void dec_c(const struct decimate *, const int16_t *, int16_t *, uint32_t);
void interp_o(const struct interpolate *, const int16_t *, int16_t *, uint32_t);
void interp_c(const struct interpolate *, const int16_t *, int16_t *, uint32_t);
void fir_o(const struct fir31 *, const int32_t *, int32_t *, uint32_t);
void fir_c(const struct fir31 *, const int32_t *, int32_t *, uint32_t);
void bq_o(const struct biquad *, const int32_t *, int32_t *, uint32_t);
void bq_c(const struct biquad *, const int32_t *, int32_t *, uint32_t);

enum { MaxSamples = 64, MaxState = 100, MaxOutput = 128 };
static int16_t input15[MaxSamples], other15[MaxSamples], output15_o[MaxOutput], output15_c[MaxOutput];
static int16_t state15_o[MaxState], state15_c[MaxState];
static int32_t input31[MaxSamples], coeff31[20], output31_o[MaxOutput], output31_c[MaxOutput];
static int32_t state31_o[MaxState], state31_c[MaxState];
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
        unsigned n = 1 + trial % MaxSamples, m = 1 + next() % MaxSamples;
        for (unsigned i = 0; i < MaxSamples; ++i) {
            input15[i] = (int16_t)next();
            other15[i] = (int16_t)next();
            input31[i] = (int32_t)next() >> 4;
        }
        for (unsigned i = 0; i < 20; ++i)
            coeff31[i] = (int32_t)next() >> 5;
        for (unsigned i = 0; i < MaxOutput; ++i) {
            output15_o[i] = output15_c[i] = 0;
            output31_o[i] = output31_c[i] = 0x5a5a;
        }
        for (unsigned i = 0; i < MaxState; ++i) {
            state15_o[i] = state15_c[i] = (int16_t)next();
            state31_o[i] = state31_c[i] = (int32_t)next() >> 4;
        }

        corr_o(input15, n, other15, m, output15_o);
        corr_c(input15, n, other15, m, output15_c);
        for (unsigned i = 0; i < MaxOutput; ++i) {
            failed |= output15_o[i] != output15_c[i];
            output15_o[i] = output15_c[i] = 0x5a5a;
        }

        unsigned factor = 1u << (trial % 4);
        unsigned dec_samples = (n & ~(factor - 1));
        struct decimate canonical = { factor, 1 + next() % 29, other15, state15_o };
        struct decimate variant = { factor, canonical.taps, other15, state15_c };
        dec_o(&canonical, input15, output15_o, dec_samples);
        dec_c(&variant, input15, output15_c, dec_samples);
        for (unsigned i = 0; i < MaxOutput; ++i)
            failed |= output15_o[i] != output15_c[i];
        for (unsigned i = 0; i < MaxState; ++i)
            failed |= state15_o[i] != state15_c[i];

#ifndef PROVED_FILTERS_ONLY
        unsigned interpolation = 2 + trial % 3;
        struct interpolate into = { interpolation, 1 + next() % 16, other15, state15_o };
        struct interpolate intc = { interpolation, into.phase_len, other15, state15_c };
        interp_o(&into, input15, output15_o, (n >> 1));
        interp_c(&intc, input15, output15_c, (n >> 1));
        for (unsigned i = 0; i < MaxOutput; ++i)
            failed |= output15_o[i] != output15_c[i];
        for (unsigned i = 0; i < MaxState; ++i)
            failed |= state15_o[i] != state15_c[i];

#ifndef SKIP_FIR_Q31
        struct fir31 firo = { 1 + next() % 20, state31_o, coeff31 };
        struct fir31 firc = { firo.taps, state31_c, coeff31 };
        fir_o(&firo, input31, output31_o, n);
        fir_c(&firc, input31, output31_c, n);
        for (unsigned i = 0; i < MaxOutput; ++i)
            failed |= output31_o[i] != output31_c[i];
        for (unsigned i = 0; i < MaxState; ++i)
            failed |= state31_o[i] != state31_c[i];
#endif

#endif

        struct biquad bqo = { 1 + trial % 4, state31_o, coeff31, trial % 4 };
        struct biquad bqc = { bqo.stages, state31_c, coeff31, bqo.post_shift };
        bq_o(&bqo, input31, output31_o, n);
        bq_c(&bqc, input31, output31_c, n);
        for (unsigned i = 0; i < MaxOutput; ++i)
            failed |= output31_o[i] != output31_c[i];
        for (unsigned i = 0; i < MaxState; ++i)
            failed |= state31_o[i] != state31_c[i];
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
