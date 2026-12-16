#include <gst/base/gstbytereader.h>
#include <stdint.h>
#include <stdio.h>

static uint32_t state = 0x73d18c9f;
static uint32_t next_random(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

int main(void) {
    guint8 data[8192];
    uint32_t digest = 2166136261u;
    for (unsigned trial = 0; trial < 10000; ++trial) {
        unsigned size = 1 + next_random() % sizeof data;
        unsigned offset = next_random() % size;
        unsigned count = 1 + next_random() % (size - offset);
        unsigned position = next_random() % size;
        GstByteReader reader = GST_BYTE_READER_INIT(data, size);
        for (unsigned i = 0; i < size; ++i)
            data[i] = trial % 3 == 0 ? next_random() & 3 : next_random() & 255;
        if (trial % 4 != 0 && position + 3 < size) {
            data[position] = 0;
            data[position + 1] = 0;
            data[position + 2] = 1;
            data[position + 3] = 0x65;
        }
        unsigned result = gst_byte_reader_masked_scan_uint32(
            &reader, 0xffffff00, 0x00000100, offset, count);
        digest = (digest ^ result) * 16777619u;
    }
    printf("10000 scans: %08x\n", digest);
}
