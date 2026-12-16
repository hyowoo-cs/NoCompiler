#include <stdint.h>

#define VEC_ARGS const int8_t *, const int8_t *, const int32_t *, const int32_t *, int8_t *, \
                 int, int, int, int, int, int, int, int, int, int
int vec_o(VEC_ARGS);
int vec_c(VEC_ARGS);

static int8_t lhs[128], rhs[128 * 17];
static int32_t kernel_sum[17], bias[17];
static uint32_t rng = 12345;

static uint32_t next(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

void _start(void)
{
    int failed = 0;
    for (unsigned trial = 0; trial < 4000; ++trial) {
        const int cols = next() % 128 + 1;
        const int rows = next() % 17 + 1;
        const int lhs_offset = (int)(next() % 256) - 127;
        const int rhs_offset = trial & 1 ? (int)(next() % 256) - 127 : 0;
        const int8_t dst_offset = (int8_t)next();
        const int multiplier = 0x40000000 + (next() & 0x3fffffff);
        const int shift = -(int)(next() % 20);
        const int stride = next() % 3 + 1;
        int8_t orig[64], candidate[64];
        for (int i = 0; i < cols; ++i)
            lhs[i] = (int8_t)next();
        for (int r = 0; r < rows; ++r) {
            int32_t sum = 0;
            for (int c = 0; c < cols; ++c) {
                rhs[r * cols + c] = (int8_t)next();
                sum += rhs[r * cols + c] + rhs_offset;
            }
            kernel_sum[r] = sum;
            bias[r] = (int)(next() % 65536) - 32768;
        }
        for (unsigned i = 0; i < sizeof orig; ++i)
            orig[i] = candidate[i] = 0x5a;
        const int32_t *b = trial & 2 ? bias : 0;
        const int32_t *s = trial & 4 ? kernel_sum : 0;
        failed |= vec_o(lhs, rhs, s, b, orig + 1, lhs_offset, dst_offset, multiplier,
                        shift, cols, rows, -128, 127, stride, rhs_offset) !=
                  vec_c(lhs, rhs, s, b, candidate + 1, lhs_offset, dst_offset, multiplier,
                        shift, cols, rows, -128, 127, stride, rhs_offset);
        for (unsigned i = 0; i < sizeof orig; ++i)
            failed |= orig[i] != candidate[i];
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
