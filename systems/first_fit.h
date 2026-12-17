/* Two versions of address-ordered first-fit. The optional directory changes
 * search cost only. Each eligible bit represents a word containing a start,
 * including starts that continue into the next word. Releases trust callers. */
#ifndef FF_H
#define FF_H
#include <stdint.h>
#include <stddef.h>

typedef struct {
    uint64_t *bits;
    unsigned n;
} ff_pool;

typedef struct {
    ff_pool plain;
    uint64_t root[3];
    uint64_t *map;
    unsigned leaves;
} indexed_pool;

size_t ff_words(unsigned width, int indexed);
void ff_init(ff_pool *p, uint64_t *mem, unsigned width);
uint32_t ff_take(ff_pool *p, unsigned k);
void ff_drop(ff_pool *p, unsigned a, unsigned k);
void indexed_init(indexed_pool *p, uint64_t *mem, unsigned width);
uint32_t indexed_take(indexed_pool *p, unsigned k);
void indexed_drop(indexed_pool *p, unsigned a, unsigned k);
#endif
