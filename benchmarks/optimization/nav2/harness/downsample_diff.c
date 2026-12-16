#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

typedef unsigned Reduction(unsigned accumulator, unsigned cost);
extern Reduction original_min, original_max, candidate_min, candidate_max;

int main(void) {
    uint32_t random = 0x9465fa03;
    for (unsigned acc = 0; acc <= 255; ++acc) {
        for (unsigned cost = 0; cost <= 255; ++cost) {
            random = random * 1664525u + 1013904223u;
            const unsigned result = (random & 0xffffff00u) | cost;
            assert(original_min(acc, result) == candidate_min(acc, result));
            assert(original_max(acc, result) == candidate_max(acc, result));
        }
    }
    puts("131072 matching cost reductions");
}
