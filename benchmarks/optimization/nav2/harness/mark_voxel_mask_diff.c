#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

uint64_t original(unsigned shift, int32_t index);
uint64_t candidate(unsigned shift, int32_t index);

int main(void) {
    for (unsigned shift = 0; shift < 256; ++shift) {
        for (int32_t index = -256; index < 256; ++index) {
            assert(original(shift, index) == candidate(shift, index));
        }
    }
    puts("131072 matching shifted voxel masks");
}
