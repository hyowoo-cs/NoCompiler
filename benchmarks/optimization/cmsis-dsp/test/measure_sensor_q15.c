#include <stdint.h>

struct fir { uint16_t taps; int16_t *state; const int16_t *coeffs; };
struct time32 { int32_t seconds, nanoseconds; };
struct result { uint64_t time; int64_t energy, correlation; };

void fir_o(const struct fir *, const int16_t *, int16_t *, uint32_t);
void fir_c(const struct fir *, const int16_t *, int16_t *, uint32_t);
void power_o(const int16_t *, uint32_t, int64_t *);
void power_c(const int16_t *, uint32_t, int64_t *);
void dot_o(const int16_t *, const int16_t *, uint32_t, int64_t *);
void dot_c(const int16_t *, const int16_t *, uint32_t, int64_t *);

enum { Samples = 128, Taps = 16, Trials = 12, Frames = 2000 };
static const int16_t smooth[Taps] = {
    512, 768, 1024, 1536, 2048, 2816, 3584, 4096,
    4096, 3584, 2816, 2048, 1536, 1024, 768, 512,
};
static _Alignas(4) int16_t input[Samples], filtered[Samples], reference[Samples], state[Samples + Taps - 1];
static struct result results[Trials][2];

static uint64_t monotonic(void)
{
    struct time32 time;
    register int clock __asm__("r0") = 1; // CLOCK_MONOTONIC
    register struct time32 *dest __asm__("r1") = &time;
    register int syscall __asm__("r7") = 263;
    __asm__ volatile("svc 0" : "+r"(clock) : "r"(dest), "r"(syscall) : "memory");
    if (clock != 0)
        __builtin_trap();
    return (uint64_t)time.seconds * 1000000000u + (uint32_t)time.nanoseconds;
}

static struct result measure(unsigned patched)
{
    void (*fir)(const struct fir *, const int16_t *, int16_t *, uint32_t) = patched ? fir_c : fir_o;
    void (*power)(const int16_t *, uint32_t, int64_t *) = patched ? power_c : power_o;
    void (*dot)(const int16_t *, const int16_t *, uint32_t, int64_t *) = patched ? dot_c : dot_o;
    const struct fir config = { Taps, state, smooth };
    for (unsigned i = 0; i < Samples + Taps - 1; ++i)
        state[i] = 0;
    int64_t energy_sum = 0, correlation_sum = 0;
    uint64_t start = monotonic();
    for (unsigned i = 0; i < Frames; ++i) {
        int64_t energy, correlation;
        fir(&config, input, filtered, Samples);
        power(filtered, Samples, &energy);
        dot(filtered, reference, Samples, &correlation);
        energy_sum += energy;
        correlation_sum += correlation;
    }
    return (struct result){ monotonic() - start, energy_sum, correlation_sum };
}

void _start(void)
{
    for (unsigned i = 0; i < Samples; ++i) {
        int amplitude = (int)(i & 31) - 16;
        input[i] = (int16_t)(amplitude * 1000 + ((int)(i & 3) - 2) * 220);
        reference[i] = (int16_t)(((int)((i + 4) & 31) - 16) * 800);
    }
    (void)measure(0);
    (void)measure(1);
    int failed = 0;
    for (unsigned i = 0; i < Trials; ++i) {
        unsigned first = i & 1;
        results[i][first] = measure(first);
        results[i][first ^ 1] = measure(first ^ 1);
        failed |= results[i][0].energy != results[i][1].energy;
        failed |= results[i][0].correlation != results[i][1].correlation;
    }
    register int fd __asm__("r0") = 1;
    register void *buf __asm__("r1") = results;
    register unsigned length __asm__("r2") = sizeof(results);
    register int syscall __asm__("r7") = 4;
    __asm__ volatile("svc 0" : "+r"(fd) : "r"(buf), "r"(length), "r"(syscall) : "memory");
    fd = failed;
    syscall = 1;
    __asm__ volatile("svc 0" : : "r"(fd), "r"(syscall) : "memory");
    __builtin_unreachable();
}
