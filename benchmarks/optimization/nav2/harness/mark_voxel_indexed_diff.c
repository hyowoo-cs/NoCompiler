#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

unsigned original(unsigned shift, unsigned threshold, int32_t index, uint32_t *column);
unsigned candidate(unsigned shift, unsigned threshold, int32_t index, uint32_t *column);

int main(void)
{
    uint32_t rng = 3719;
    unsigned checked = 0;
    int32_t indices[] = {INT32_MIN, -257, -1, 0, 1, 257, INT32_MAX};
    for (unsigned shift = 0; shift < 32; ++shift) {
        for (unsigned threshold = 0; threshold <= 16; ++threshold) {
            for (unsigned sample = 0; sample < 64; ++sample) {
                rng = rng * 1664525u + 1013904223u;
                for (unsigned i = 0; i < sizeof(indices) / sizeof(indices[0]); ++i) {
                    uint32_t left[3] = {0xff1234aa, rng, 0xabcdef01}, right[3];
                    memcpy(right, left, sizeof(left));
                    unsigned a = original(shift, threshold, indices[i], left + 1);
                    unsigned b = candidate(shift, threshold, indices[i], right + 1);
                    assert(a == b && memcmp(left, right, sizeof(left)) == 0);
                    ++checked;
                }
            }
        }
    }
    printf("%u matching voxel stores and threshold outcomes\n", checked);
}
