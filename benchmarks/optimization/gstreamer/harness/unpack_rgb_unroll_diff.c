#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

void original(const uint8_t *, uint8_t *, unsigned);
void candidate(const uint8_t *, uint8_t *, unsigned);

int main(void) {
    uint8_t source[8192], left[11008], right[11008];
    uint32_t seed = 0x6414ac92;
    for (unsigned i = 0; i < sizeof source; ++i) {
        seed = seed * 1664525u + 1013904223u;
        source[i] = seed >> 24;
    }
    for (unsigned width = 16; width <= 2560; width += 16) {
        for (unsigned offset = 0; offset < 16; ++offset) {
            memset(left, 0x5a, sizeof left);
            memset(right, 0x5a, sizeof right);
            original(source + offset, left + offset, width);
            candidate(source + offset, right + offset, width);
            assert(memcmp(left, right, sizeof left) == 0);
        }
    }
    puts("2560 matching RGB unpack rows");
}
