#include <stdint.h>

unsigned column_o(unsigned unknown, unsigned marked, unsigned ignored, unsigned ut, unsigned mt);
unsigned column_c(unsigned unknown, unsigned marked, unsigned ignored, unsigned ut, unsigned mt);
unsigned state_o(unsigned masked);
unsigned state_c(unsigned masked);

extern const uint16_t columns[];
extern const uint16_t columns_end[];

#ifndef MARKED_THRESHOLD
#define MARKED_THRESHOLD 0
#endif
#ifndef UNKNOWN_THRESHOLD
#define UNKNOWN_THRESHOLD 15
#endif

void _start(void)
{
    unsigned failed = 0;
    for (const uint16_t *cell = columns; cell < columns_end; ++cell) {
        const uint32_t marked = *cell;
        const uint32_t unknown = marked ^ 0xffff;
        failed |= column_o(unknown, marked, 0, UNKNOWN_THRESHOLD, MARKED_THRESHOLD) !=
                  column_c(unknown, marked, 0, UNKNOWN_THRESHOLD, MARKED_THRESHOLD);
        const uint32_t voxel = (marked << 16) | (marked | unknown);
        for (unsigned z = 0; z < 16; ++z) {
            const uint32_t masked = voxel & (0x10001u << z);
            failed |= state_o(masked) != state_c(masked);
        }
    }
    register unsigned status __asm__("x0") = failed;
    register long syscall __asm__("x8") = 93;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
