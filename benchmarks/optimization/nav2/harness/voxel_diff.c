#include <stdint.h>

unsigned column_o(unsigned unknown, unsigned marked, unsigned ignored, unsigned ut, unsigned mt);
unsigned column_c(unsigned unknown, unsigned marked, unsigned ignored, unsigned ut, unsigned mt);
unsigned state_o(unsigned masked);
unsigned state_c(unsigned masked);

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
    unsigned failed = 0;
    for (unsigned i = 0; i < 100000; ++i) {
        const uint32_t marked = (next() & next() & 0xffff) >> (i & 7);
        const uint32_t unknown = (next() & 0xffff) & ~marked;
        const unsigned marked_threshold = i % 17;
        const unsigned unknown_threshold = (i / 17) % 17;
        failed |= column_o(unknown, marked, 0, unknown_threshold, marked_threshold) !=
                  column_c(unknown, marked, 0, unknown_threshold, marked_threshold);
        for (unsigned z = 0; z < 16; ++z) {
            const uint32_t masked = ((marked << 16) | marked | unknown) & (0x10001u << z);
            failed |= state_o(masked) != state_c(masked);
        }
    }
    register unsigned status __asm__("x0") = failed;
    register long syscall __asm__("x8") = 93;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
