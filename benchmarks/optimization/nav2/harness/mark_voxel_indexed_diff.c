#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

unsigned original(unsigned shift, unsigned threshold, int32_t index, uint32_t *column);
unsigned candidate(unsigned shift, unsigned threshold, int32_t index, uint32_t *column);

int main(int argc, char **argv)
{
    (void)argv;
    uint32_t rng = 3719;
    unsigned checked = 0;
    int32_t indices[] = {INT32_MIN, -257, -1, 0, 1, 257, INT32_MAX};
    unsigned thresholds[] = {
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        31, 255, 65535, 65536, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff,
    };
    const unsigned threshold_count = argc > 1 ? sizeof(thresholds) / sizeof(thresholds[0]) : 17;
    for (unsigned shift = 0; shift < 32; ++shift) {
        for (unsigned k = 0; k < threshold_count; ++k) {
            unsigned threshold = thresholds[k];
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
