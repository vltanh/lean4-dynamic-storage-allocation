#include "first_fit.h"
#include <assert.h>
#include <string.h>

#define ONE UINT64_C(1)
size_t ff_words(unsigned width, int indexed) {
    unsigned n = (width+63)/64;
    return n + 1 + (indexed ? 3*((n+63)/64) : 0);
}

void ff_init(ff_pool *p, uint64_t *mem, unsigned width) {
    p->bits = mem;
    p->n = (width+63)/64;
    for (unsigned j = 0; j < p->n; ++j) mem[j] = UINT64_MAX;
    if (width%64) mem[p->n-1] = (ONE << (width%64))-1;
    mem[p->n] = 0; /* guard for cross-word requests */
}

static inline uint64_t choices(const uint64_t *w, unsigned k) {
    uint64_t x = w[0];
    if (k > 1) x &= (w[0] >> 1) | (w[1] << 63);
    if (k > 2) x &= (w[0] >> 2) | (w[1] << 62);
    return x;
}

static inline void flip(uint64_t *bits, unsigned a, unsigned k) {
    unsigned w = a/64, b = a%64;
    uint64_t mask = (ONE << k)-1;
    bits[w] ^= mask << b;
    if (b+k > 64) bits[w+1] ^= mask >> (64-b);
}

uint32_t ff_take(ff_pool *p, unsigned k) {
    for (unsigned i = 0; i < p->n; ++i) {
        uint64_t x = choices(p->bits+i,k);
        if (x) {
            unsigned a = i*64 + (unsigned)__builtin_ctzll(x);
            flip(p->bits,a,k);
            return a;
        }
    }
    return UINT32_MAX;
}

void ff_drop(ff_pool *p, unsigned a, unsigned k) { flip(p->bits,a,k); }

static void update(indexed_pool *p, unsigned i) {
    for (unsigned d = 0; d < 3; ++d) {
        unsigned j = i/64;
        uint64_t *w = &p->map[d*p->leaves+j];
        if (choices(p->plain.bits+i,d+1)) *w |= ONE << (i%64);
        else *w &= ~(ONE << (i%64));
        if (*w) p->root[d] |= ONE << j;
        else p->root[d] &= ~(ONE << j);
    }
}

void indexed_init(indexed_pool *p, uint64_t *mem, unsigned width) {
    ff_init(&p->plain,mem,width);
    p->leaves = (p->plain.n+63)/64;
    assert(p->leaves <= 64);
    p->map = mem + p->plain.n+1;
    memset(p->map,0,3*p->leaves*sizeof(uint64_t));
    memset(p->root,0,sizeof p->root);
    for (unsigned i = 0; i < p->plain.n; ++i) update(p,i);
}

static void change(indexed_pool *p, unsigned a, unsigned k) {
    flip(p->plain.bits,a,k);
    update(p,a/64);
    if (a >= 64 && a%64 < 2) update(p,a/64-1);
    if (a%64+k > 64) update(p,a/64+1);
}

uint32_t indexed_take(indexed_pool *p, unsigned k) {
    unsigned d = k-1;
    if (!p->root[d]) return UINT32_MAX;
    unsigned j = (unsigned)__builtin_ctzll(p->root[d]);
    unsigned i = 64*j + (unsigned)__builtin_ctzll(p->map[d*p->leaves+j]);
    uint64_t mask = choices(p->plain.bits+i,k);
    assert(mask);
    unsigned a = 64*i + (unsigned)__builtin_ctzll(mask);
    change(p,a,k);
    return a;
}

void indexed_drop(indexed_pool *p, unsigned a, unsigned k) { change(p,a,k); }
