#include <stdint.h>

struct dims { int32_t n, h, w, c; };
struct pool_params {
    int32_t stride_w, stride_h, padding_w, padding_h, min, max;
};

int pool_o(const void *, const struct pool_params *, const struct dims *, const int8_t *,
           const struct dims *, const struct dims *, int8_t *);
int pool_c(const void *, const struct pool_params *, const struct dims *, const int8_t *,
           const struct dims *, const struct dims *, int8_t *);

enum { Capacity = 2 * 7 * 7 * 37 + 12 };
static _Alignas(4) int8_t input[Capacity], original[Capacity], candidate[Capacity];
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
        struct dims src = { 1 + trial % 2, 3 + next() % 5, 3 + next() % 5, 1 + next() % 37 };
        struct dims filter = { 1, 1 + next() % 3, 1 + next() % 3, 1 };
        struct pool_params p = { 1 + next() % 2, 1 + next() % 2, 0, 0, 0, 0 };
        p.padding_w = filter.w == 3 && (trial & 4);
        p.padding_h = filter.h == 3 && (trial & 8);
        int8_t lo = (int8_t)next(), hi = (int8_t)next();
        p.min = lo < hi ? lo : hi;
        p.max = lo < hi ? hi : lo;
        int out_h = src.h + 2 * p.padding_h - filter.h;
        int out_w = src.w + 2 * p.padding_w - filter.w;
        struct dims dst = { src.n, (out_h >> (p.stride_h - 1)) + 1,
                            (out_w >> (p.stride_w - 1)) + 1, src.c };
        unsigned offset = trial % 4 + 4;
        for (unsigned i = 0; i < Capacity; ++i) {
            input[i] = (int8_t)next();
            original[i] = candidate[i] = 0x5a;
        }
        failed = pool_o(0, &p, &src, input + offset, &filter, &dst, original + offset) != 0;
        failed |= pool_c(0, &p, &src, input + offset, &filter, &dst, candidate + offset) != 0;
        for (unsigned i = 0; i < Capacity; ++i)
            failed |= original[i] != candidate[i];
    }

    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
