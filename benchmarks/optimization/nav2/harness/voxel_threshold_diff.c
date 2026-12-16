#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

typedef unsigned Threshold(unsigned column, unsigned threshold);
extern Threshold original, candidate;

int main(void) {
    for (unsigned column = 0; column <= 0xffff; ++column) {
        for (unsigned threshold = 0; threshold <= 17; ++threshold) {
            assert(original(column, threshold) == candidate(column, threshold));
        }
    }
    puts("1179648 matching marked thresholds");
}
