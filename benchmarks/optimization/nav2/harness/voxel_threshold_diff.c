#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

typedef unsigned Threshold(unsigned column, unsigned threshold);
extern Threshold original, candidate;

int main(int argc, char **argv) {
    (void)argv;
    static const uint32_t wide_thresholds[] = {
        31, 255, 65535, 65536, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff,
    };
    const unsigned wide_count = argc > 1 ? sizeof(wide_thresholds) / sizeof(wide_thresholds[0]) : 0;
    unsigned tested = 0;
    for (unsigned column = 0; column <= 0xffff; ++column) {
        for (unsigned threshold = 0; threshold <= 17; ++threshold) {
            assert(original(column, threshold) == candidate(column, threshold));
        }
        for (unsigned i = 0; i < wide_count; ++i) {
            assert(original(column, wide_thresholds[i]) == candidate(column, wide_thresholds[i]));
            ++tested;
        }
    }
    if (wide_count)
        printf("%u matching thresholds\n", 1179648 + tested);
    else
        puts("1179648 matching marked thresholds");
}
