/* Integer multiply by element (the AArch64 extension layer's MUL/MLA/MLS, S/UMULL, S/UMLAL,
   S/UMLSL by element): scalar C, compiled with general registers only (mulelem_scalar.s), against
   the hand-written by-element NEON of mulelem_lane.s (crates/nocompiler-rel/tests/a64.sh). Each
   function reads exactly the coefficients its NEON version loads. */
#include <stdint.h>

/* mul/mls .8h by h[0], h[1] */
void mix2(int16_t *restrict d, const int16_t *restrict a, const int16_t *restrict c,
          const int16_t *restrict k) {
    for (int i = 0; i < 8; i++) d[i] = (int16_t)(a[i] * k[0] - c[i] * k[1]);
}

/* mla .4h by h[0] (the 64-bit form) */
void mla16(uint16_t *restrict d, const uint16_t *restrict a, const uint16_t *restrict k) {
    for (int i = 0; i < 4; i++) d[i] = (uint16_t)(d[i] + a[i] * k[0]);
}

/* mla .4s by s[0] */
void mla32(uint32_t *restrict d, const uint32_t *restrict a, const uint32_t *restrict k) {
    for (int i = 0; i < 4; i++) d[i] += a[i] * k[0];
}

/* umlal/umlal2/umlsl/umlsl2 .4s from .h by h[0], h[1] */
void wmix(uint32_t *restrict d, const uint16_t *restrict a, const uint16_t *restrict c,
          const uint16_t *restrict k) {
    for (int i = 0; i < 8; i++) d[i] += (uint32_t)a[i] * k[0] - (uint32_t)c[i] * k[1];
}

/* smlal/smlal2 .4s from .h by h[0] */
void swmix16(int32_t *restrict d, const int16_t *restrict a, const int16_t *restrict k) {
    for (int i = 0; i < 8; i++) d[i] += (int32_t)a[i] * k[0];
}

/* smull/smull2/smlsl/smlsl2 .2d from .s by s[1], s[0] */
void swmix(int64_t *restrict d, const int32_t *restrict a, const int32_t *restrict c,
           const int32_t *restrict k) {
    for (int i = 0; i < 4; i++) d[i] = (int64_t)a[i] * k[1] - (int64_t)c[i] * k[0];
}
