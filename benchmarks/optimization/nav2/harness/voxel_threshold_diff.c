#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

typedef unsigned Threshold(unsigned column, unsigned threshold);
extern Threshold original, candidate;

int main(void) {
#ifdef TEST_WIDE_THRESHOLDS
    static const uint32_t wide_thresholds[] = {
        31, 255, 65535, 65536, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff,
    };
    unsigned tested = 0;
#endif
    for (unsigned column = 0; column <= 0xffff; ++column) {
        for (unsigned threshold = 0; threshold <= 17; ++threshold) {
            assert(original(column, threshold) == candidate(column, threshold));
        }
#ifdef TEST_WIDE_THRESHOLDS
        for (unsigned i = 0; i < sizeof(wide_thresholds) / sizeof(wide_thresholds[0]); ++i) {
            assert(original(column, wide_thresholds[i]) == candidate(column, wide_thresholds[i]));
            ++tested;
        }
#endif
    }
#ifdef TEST_WIDE_THRESHOLDS
    printf("%u matching column thresholds\n", 1179648 + tested);
#else
    puts("1179648 matching marked thresholds");
#endif
}
