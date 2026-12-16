#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

void original(uint32_t cost, uint32_t old, unsigned char *map, unsigned index);
void candidate(uint32_t cost, uint32_t old, unsigned char *map, unsigned index);

int main(void) {
    unsigned char left[41], right[41];
    for (unsigned cost = 0; cost <= 255; ++cost) {
        for (unsigned old = 0; old < 255; ++old) {
            memset(left, old, sizeof left);
            memset(right, old, sizeof right);
            const unsigned index = (cost + old) % sizeof left;
            original(cost, old, left, index);
            candidate(cost, old, right, index);
            assert(memcmp(left, right, sizeof left) == 0);
        }
    }
    puts("65280 matching inflation stores");
}
