#include <stdint.h>

void arm_dot_prod_q15(const int16_t *, const int16_t *, uint32_t, int64_t *);
void dot_prod_q15_candidate(const int16_t *, const int16_t *, uint32_t, int64_t *);

static int16_t a[1030];
static int16_t b[1030];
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
        uint32_t count = trial < 16 ? trial : next() % 1025;
        const unsigned offset_a = trial & 1;
        const unsigned offset_b = (trial >> 1) & 1;
        for (unsigned i = 0; i < count + 1; ++i) {
            a[i] = trial % 16 == 0 ? INT16_MIN : (int16_t)next();
            b[i] = trial % 16 == 0 ? INT16_MIN : (int16_t)next();
        }
        int64_t orig[3] = {1, 0, 2};
        int64_t candidate[3] = {1, -1, 2};
        arm_dot_prod_q15(a + offset_a, b + offset_b, count, orig + 1);
        dot_prod_q15_candidate(a + offset_a, b + offset_b, count, candidate + 1);
        failed |= orig[1] != candidate[1] || orig[0] != 1 || candidate[0] != 1 ||
                  orig[2] != 2 || candidate[2] != 2;
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
