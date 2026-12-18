#include <stdint.h>

struct filter_config {
    int32_t channels;
    const int16_t *frequency, *offset, *width, *weight, *unweight;
};

struct spectral_config {
    int32_t channels;
    uint32_t smoothing, other, floor, alt_smoothing, alt_other, shift, spectral_shift;
    _Bool clamp;
};

void spectral_o(const struct spectral_config *, const uint32_t *, uint32_t *, uint32_t *);
void spectral_c(const struct spectral_config *, const uint32_t *, uint32_t *, uint32_t *);
void acc_o(const struct filter_config *, const uint32_t *, uint64_t *);
void acc_c(const struct filter_config *, const uint32_t *, uint64_t *);
void sqrt_o(const uint64_t *, int, int, uint32_t *);
void sqrt_c(const uint64_t *, int, int, uint32_t *);
uint32_t log_o(uint32_t, uint32_t);
uint32_t log_c(uint32_t, uint32_t);

enum { MaxChannels = 40, MaxBins = 128 };
static int16_t frequency[MaxChannels], offset[MaxChannels], width[MaxChannels];
static int16_t weight[MaxBins], unweight[MaxBins];
static uint32_t energy[MaxBins], sqrt_original[MaxChannels], sqrt_candidate[MaxChannels];
static uint32_t noise_original[MaxChannels], noise_candidate[MaxChannels];
static uint64_t original[MaxChannels], candidate[MaxChannels];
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
#ifndef FILTERBANK_LOG_ONLY
        int channels = (int)(trial % MaxChannels) - 1;
#ifndef FILTERBANK_SQRT_ONLY
        struct filter_config config = { channels, frequency, offset, width, weight, unweight };
        for (unsigned i = 0; i < MaxBins; ++i) {
            energy[i] = next();
            weight[i] = (int16_t)next();
            unweight[i] = (int16_t)next();
        }
        for (unsigned i = 0; i < MaxChannels; ++i) {
            frequency[i] = next() % 64;
            offset[i] = next() % 64;
            width[i] = (int)(next() % 66) - 1;
            original[i] = candidate[i] = 0x5a5a;
            sqrt_original[i] = sqrt_candidate[i] = 0x5a5a;
            noise_original[i] = noise_candidate[i] = next();
        }
        acc_o(&config, energy, original);
        acc_c(&config, energy, candidate);
        for (unsigned i = 0; i < MaxChannels; ++i)
            failed |= original[i] != candidate[i];

#else
        for (unsigned i = 0; i < MaxChannels; ++i) {
            const uint64_t high = next();
            original[i] = (high << 32) | next();
            sqrt_original[i] = sqrt_candidate[i] = 0x5a5a;
        }
#endif

        int shift = trial % 32;
        sqrt_o(original, channels + 1, shift, sqrt_original);
        sqrt_c(original, channels + 1, shift, sqrt_candidate);
        for (unsigned i = 0; i < MaxChannels; ++i)
            failed |= sqrt_original[i] != sqrt_candidate[i];

#ifndef FILTERBANK_SQRT_ONLY
        struct spectral_config spectral = {
            channels + 1, next(), next(), next(), next(), next(), trial % 32, trial % 64, trial & 1,
        };
        spectral_o(&spectral, energy, sqrt_original, noise_original);
        spectral_c(&spectral, energy, sqrt_candidate, noise_candidate);
        for (unsigned i = 0; i < MaxChannels; ++i) {
            failed |= sqrt_original[i] != sqrt_candidate[i];
            failed |= noise_original[i] != noise_candidate[i];
        }

#endif
#endif

#ifndef FILTERBANK_SQRT_ONLY
        uint32_t x = next();
        if (trial % 2 == 0)
            x = 1u << (trial % 32);
        uint32_t scale = next();
        failed |= log_o(x, scale) != log_c(x, scale);
#endif
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
