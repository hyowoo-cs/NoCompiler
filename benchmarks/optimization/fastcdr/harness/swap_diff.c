#undef NDEBUG
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef unsigned char Byte;

extern Byte *original_i16(Byte *, Byte *, size_t);
extern Byte *candidate_i16(Byte *, Byte *, size_t);
extern Byte *original_i32(Byte *, Byte *, size_t);
extern Byte *candidate_i32(Byte *, Byte *, size_t);
extern Byte *original_read_i16(Byte *, Byte *, size_t);
extern Byte *candidate_read_i16(Byte *, Byte *, size_t);
extern Byte *original_read_i32(Byte *, Byte *, size_t);
extern Byte *candidate_read_i32(Byte *, Byte *, size_t);

static uint32_t random_bits = 0x18357be1;
static Byte next_byte(void) {
    random_bits ^= random_bits << 13;
    random_bits ^= random_bits >> 17;
    random_bits ^= random_bits << 5;
    return (Byte)random_bits;
}

int main(void) {
    const struct {
        size_t width;
        int reading;
        Byte *(*original)(Byte *, Byte *, size_t);
        Byte *(*candidate)(Byte *, Byte *, size_t);
    } cases[] = {
        {2, 0, original_i16, candidate_i16},
        {4, 0, original_i32, candidate_i32},
        {2, 1, original_read_i16, candidate_read_i16},
        {4, 1, original_read_i32, candidate_read_i32},
    };
    for (size_t c = 0; c < sizeof cases / sizeof cases[0]; ++c) {
        for (size_t trial = 0; trial < 2000; ++trial) {
            Byte left[8192], right[8192];
            const size_t elements = 1 + trial % 512;
            const size_t source = 1024 + (trial / 3) % 16;
            const size_t destination = trial % 2 ? 4096 + trial % 16 : source - 8 + trial % 17;
            for (size_t i = 0; i < sizeof left; ++i) left[i] = next_byte();
            memcpy(right, left, sizeof left);
            const size_t bytes = elements * cases[c].width;
            const size_t cursor = cases[c].reading ? source : destination;
            assert(cases[c].original(left + destination, left + source, bytes) == left + cursor + bytes);
            assert(cases[c].candidate(right + destination, right + source, bytes) == right + cursor + bytes);
            assert(memcmp(left, right, sizeof left) == 0);
        }
    }
    puts("Fast-CDR byte swapping: 8000 matching cases");
}
