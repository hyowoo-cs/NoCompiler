#include <stdint.h>

struct matrix {
    uint16_t rows;
    uint16_t columns;
    int16_t *data;
};

int mat_o(const struct matrix *, const struct matrix *, struct matrix *, int16_t *);
int mat_c(const struct matrix *, const struct matrix *, struct matrix *, int16_t *);
void conv_o(const int16_t *, uint32_t, const int16_t *, uint32_t, int16_t *);
void conv_c(const int16_t *, uint32_t, const int16_t *, uint32_t, int16_t *);

static int16_t a[320], b[320], scratch_o[320], scratch_c[320];
static int16_t out_o[194], out_c[194];
static uint32_t seed = 12345;

static unsigned next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static void reset_output(void)
{
    for (unsigned i = 0; i < sizeof out_o / sizeof out_o[0]; ++i)
        out_o[i] = out_c[i] = 0x5a5a;
}

static int outputs_differ(void)
{
    int different = 0;
    for (unsigned i = 0; i < sizeof out_o / sizeof out_o[0]; ++i)
        different |= out_o[i] != out_c[i];
    return different;
}

void _start(void)
{
    int failed = 0;
    for (unsigned trial = 0; trial < 4000; ++trial) {
        for (unsigned i = 0; i < 320; ++i) {
            a[i] = (int16_t)next();
            b[i] = (int16_t)next();
            scratch_o[i] = scratch_c[i] = 0x5a5a;
        }
        const unsigned rows = next() % 9 + 1;
        const unsigned columns = next() % 9 + 1;
        const unsigned common = next() % 33 + 1;
        const struct matrix left = {rows, common, a};
        const struct matrix right = {common, columns, b};
        struct matrix result_o = {rows, columns, out_o + 1};
        struct matrix result_c = {rows, columns, out_c + 1};
        reset_output();
        failed |= mat_o(&left, &right, &result_o, scratch_o) !=
                  mat_c(&left, &right, &result_c, scratch_c);
        failed |= outputs_differ();
        for (unsigned i = 0; i < 320; ++i)
            failed |= scratch_o[i] != scratch_c[i];

        const unsigned a_len = next() % 96 + 1;
        const unsigned b_len = next() % 96 + 1;
        reset_output();
        conv_o(a, a_len, b, b_len, out_o + 1);
        conv_c(a, a_len, b, b_len, out_c + 1);
        failed |= outputs_differ();
    }
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
