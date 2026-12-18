#include <stdint.h>

struct dims { int32_t n, h, w, c; };
struct context { void *buf; int32_t size; };
struct pool_params {
    int32_t stride_w, stride_h, padding_w, padding_h, min, max;
};
struct dw_params {
    int32_t input_offset, output_offset, chmult, stride_w, stride_h, padding_w, padding_h;
    int32_t dilation_w, dilation_h, min, max;
};
struct quant { int32_t *mult, *shift; };

#define AVG_ARGS const struct context *, const struct pool_params *, const struct dims *,                  const int8_t *, const struct dims *, const struct dims *, int8_t *
#define DW_ARGS const struct context *, const struct dw_params *, const struct quant *,                 const struct dims *, const int8_t *, const struct dims *, const int8_t *,                 const struct dims *, const int32_t *, const struct dims *, int8_t *
int avg_o(AVG_ARGS);
int avg_c(AVG_ARGS);
int dw_o(DW_ARGS);
int dw_c(DW_ARGS);

enum { Channels = 37, Capacity = 7 * 7 * Channels + 8 };
static _Alignas(4) int8_t input[Capacity], original[Capacity], candidate[Capacity];
static _Alignas(4) int8_t weights[3 * 3 * Channels + 4];
static int32_t scratch_o[3 * 3 * Channels], scratch_c[3 * 3 * Channels];
static int32_t mult[Channels], shift[Channels], bias[Channels];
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
    struct context ctx_o = { scratch_o, sizeof(scratch_o) }, ctx_c = { scratch_c, sizeof(scratch_c) };
    for (unsigned trial = 0; trial < 4000 && !failed; ++trial) {
        struct dims src = { 1, 3 + next() % 5, 3 + next() % 5, 1 + next() % Channels };
        struct dims filter = { 1, 1 + next() % 3, 1 + next() % 3, src.c };
        struct pool_params pool = { 1 + next() % 2, 1 + next() % 2, 0, 0, 0, 0 };
        pool.padding_w = filter.w == 3 && (trial & 4);
        pool.padding_h = filter.h == 3 && (trial & 8);
        pool.min = -1 - (int32_t)(next() % 128);
        pool.max = next() % 128;
        int out_h = src.h + 2 * pool.padding_h - filter.h;
        int out_w = src.w + 2 * pool.padding_w - filter.w;
        struct dims dst = { 1, (out_h >> (pool.stride_h - 1)) + 1,
                            (out_w >> (pool.stride_w - 1)) + 1, src.c };
        for (unsigned i = 0; i < Capacity; ++i) {
            input[i] = (int8_t)next();
            original[i] = candidate[i] = 0x5a;
        }
        failed = avg_o(&ctx_o, &pool, &src, input, &filter, &dst, original) != 0;
        failed |= avg_c(&ctx_c, &pool, &src, input, &filter, &dst, candidate) != 0;
        for (unsigned i = 0; i < Capacity; ++i) {
            failed |= original[i] != candidate[i];
            original[i] = candidate[i] = 0x5a;
        }

        struct dw_params dw = { (int8_t)next(), (int8_t)next(), 1, pool.stride_w, pool.stride_h,
                                pool.padding_w, pool.padding_h, 1, 1, pool.min, pool.max };
        struct quant q = { mult, shift };
        struct dims bias_dims = { 1, 1, 1, src.c };
        for (unsigned i = 0; i < sizeof(weights); ++i)
            weights[i] = (int8_t)next();
        for (unsigned i = 0; i < Channels; ++i) {
            mult[i] = next() >> 1;
            shift[i] = -(int32_t)(next() % 12);
            bias[i] = (int16_t)next();
        }
        const int32_t *b = (trial & 1) ? bias : 0;
        failed |= dw_o(&ctx_o, &dw, &q, &src, input, &filter, weights, &bias_dims, b, &dst, original) != 0;
        failed |= dw_c(&ctx_c, &dw, &q, &src, input, &filter, weights, &bias_dims, b, &dst, candidate) != 0;
        for (unsigned i = 0; i < Capacity; ++i)
            failed |= original[i] != candidate[i];
    }
    register int status __asm__("r0") = failed;
    register int syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
