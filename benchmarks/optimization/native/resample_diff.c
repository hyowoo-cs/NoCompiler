// The signed source offset is the upper half of a wrapping 16.16 position.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    long pad;
    int n, gap[3];
    unsigned char *dst;
    long skip[3];
    unsigned char *src;
    unsigned char rest[568];
    uint32_t start, step;
} Executor;

void _backup_video_orc_resample_h_2tap_1u8_lq(Executor *);
void indexed(Executor *);

int main(void) {
    unsigned char input[65537], a[1026], b[1026];
    for (size_t i = 0; i < sizeof input; ++i)
        input[i] = rand();
    Executor ex = {.src = input + 32768};
    for (int i = 0; i < 10000; ++i) {
        ex.n = i % 1026 - 1;
        ex.start = (uint32_t)rand() * 2 + (i & 1);
        ex.step = (uint32_t)rand() * 2 + (i & 1);
        memset(a, 0xa5, sizeof a);
        memset(b, 0xa5, sizeof b);
        ex.dst = a + 1;
        _backup_video_orc_resample_h_2tap_1u8_lq(&ex);
        ex.dst = b + 1;
        indexed(&ex);
        if (memcmp(a, b, sizeof a)) {
            fprintf(stderr, "resample mismatch at case %d\n", i);
            return 1;
        }
    }
    puts("resample passed 10000 cases");
}
