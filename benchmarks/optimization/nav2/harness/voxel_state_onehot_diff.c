#include <assert.h>
#include <stdint.h>
#include <stdio.h>

unsigned original(uint32_t column, uint32_t mask);
unsigned candidate(uint32_t column, uint32_t mask);

int main(void)
{
    for (unsigned z = 0; z < 32; ++z) {
        uint32_t mask = UINT32_C(0x10001) << z;
        for (uint32_t value = 0; value < 65536; ++value) {
            uint32_t column = value | ((uint32_t)~value << 16);
            assert(original(column, mask) == candidate(column, mask));
            assert(original(column, UINT32_MAX) == candidate(column, UINT32_MAX));
        }
        for (unsigned pattern = 0; pattern < 4; ++pattern) {
            uint32_t column = pattern & 1 ? (UINT32_C(1) << z) : 0;
            if (pattern & 2)
                column |= (UINT32_C(0x10000) << z);
            assert(original(column, mask) == candidate(column, mask));
        }
    }
    puts("4194432 voxel classifications match");
}
