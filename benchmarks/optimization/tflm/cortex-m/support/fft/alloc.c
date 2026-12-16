#include <stdlib.h>

/* Scratch storage for the single-threaded freestanding fixture. */
static _Alignas(8) unsigned char scratch[2048];

void *malloc(size_t size)
{
    return size <= sizeof scratch ? scratch : 0;
}

void free(void *p)
{
    (void)p;
}
