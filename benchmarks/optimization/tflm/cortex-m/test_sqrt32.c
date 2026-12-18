#include <stdint.h>

uint16_t sqrt_o(uint32_t);
uint16_t sqrt_c(uint32_t);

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
    int failed = sqrt_o(0) != sqrt_c(0);
    for (uint32_t root = 1; root <= UINT16_MAX; ++root) {
        uint32_t square = root * root;
        uint32_t round_up = square + root;
        const uint32_t cases[] = {square - 1, square, square + 1, round_up, round_up + 1, next()};
        for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; ++i)
            failed |= sqrt_o(cases[i]) != sqrt_c(cases[i]);
    }
    failed |= sqrt_o(UINT32_MAX) != sqrt_c(UINT32_MAX);
    register long status __asm__("r0") = failed;
    register long syscall __asm__("r7") = 1;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
