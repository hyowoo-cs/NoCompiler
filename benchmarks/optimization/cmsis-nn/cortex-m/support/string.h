/* Freestanding subset for the Cortex-M CMSIS-NN image (build.sh). */
#ifndef CMSIS_M_STRING_H
#define CMSIS_M_STRING_H
#include <stddef.h>
#ifdef __cplusplus
extern "C" {
#endif
void *memcpy(void *d, const void *s, size_t n);
void *memmove(void *d, const void *s, size_t n);
void *memset(void *d, int c, size_t n);
#ifdef __cplusplus
}
#endif
#endif
