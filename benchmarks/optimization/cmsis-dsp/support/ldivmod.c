#include <stdint.h>

int64_t fixture_ldivmod(int64_t dividend, int64_t divisor, int64_t *remainder)
{
    uint64_t numer = dividend < 0 ? 0 - (uint64_t)dividend : (uint64_t)dividend;
    uint64_t denom = divisor < 0 ? 0 - (uint64_t)divisor : (uint64_t)divisor;
    uint64_t quot = 0, rem = 0;
    for (unsigned i = 0; i < 64; ++i) {
        rem = (rem << 1) | (numer >> 63);
        numer <<= 1;
        quot <<= 1;
        if (rem >= denom) {
            rem -= denom;
            quot |= 1;
        }
    }
    *remainder = (int64_t)(dividend < 0 ? 0 - rem : rem);
    return (int64_t)((dividend < 0) != (divisor < 0) ? 0 - quot : quot);
}
