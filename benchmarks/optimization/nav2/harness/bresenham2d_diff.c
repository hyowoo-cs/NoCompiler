#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint32_t Ray(uint32_t, uint32_t, uint32_t, uint32_t,
                     int32_t, unsigned char *, uint32_t, uint32_t, int32_t);
extern Ray original_x, candidate_x, original_y, candidate_y;

static uint32_t state = 0x56ae1891;
static uint32_t next_random(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

int main(void) {
    enum { Side = 256 };
    static unsigned char original[Side * Side], candidate[Side * Side];
    for (unsigned trial = 0; trial < 10000; ++trial) {
        const uint32_t major = 1 + next_random() % 120;
        const uint32_t minor = next_random() % (major + 1);
        const uint32_t steps = 1 + next_random() % major;
        const int32_t sx = next_random() & 1 ? -1 : 1;
        const int32_t sy = next_random() & 1 ? -Side : Side;
        memset(original, 255, sizeof original);
        memset(candidate, 255, sizeof candidate);
        const uint32_t start = Side * (Side / 2) + Side / 2;
        const uint32_t error = major / 2;
        uint32_t left, right;
        if (trial & 1) {
            left = original_x(start, error, 0, steps, sy, original, major, minor, sx);
            right = candidate_x(start, error, 0, steps, sy, candidate, major, minor, sx);
        } else {
            left = original_y(start, error, 0, steps, sy, original, minor, major, sx);
            right = candidate_y(start, error, 0, steps, sy, candidate, minor, major, sx);
        }
        assert(left == right);
        assert(memcmp(original, candidate, sizeof original) == 0);
    }
    puts("10000 matching Bresenham rays");
}
