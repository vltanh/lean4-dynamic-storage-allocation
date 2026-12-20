/* Include the implementation here to check the packed internal transition
 * against a direct set-membership test, including unreachable safe boards. */
#include "tri.c"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned long states, required, operations;

static int legal(uint64_t s) {
    for (unsigned i = 0; i < 27; ++i)
        if ((s & forbidden[i]) == forbidden[i]) return 0;
    return 1;
}

static void visit(unsigned left, unsigned v, uint64_t s, uint64_t used) {
    ++states;
    for (unsigned k = 1; k <= 3; ++k) {
        uint64_t expected = 0;
        for (unsigned j = 0; j+k <= 17; ++j) {
            uint64_t b = BIT(j + 17*(k-1));
            uint64_t interval = (BIT(k)-1) << j;
            if (!(b & allowed) || (interval & used) || !legal(s | b)) continue;
            expected |= BIT(j);
            if (j >= left && v+k <= 11) visit(j+k, v+k, s|b, used|interval);
        }
        assert(options(s + v*LOAD, k) == expected);
        assert(options((s + v*LOAD) | DEDICATED, k) == expected);
        if (v < 10 - (unsigned)(k == 3)) {
            ++required;
            assert(expected);
        }
    }
}

static uint32_t seed = 219073;
static uint32_t draw(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static void test_pool(unsigned m) {
    tri_pool p;
    unsigned width = tri_capacity(m);
    assert(m <= width && 5*width <= 9*m);
    size_t n = TRI_WORDS(m);
    uint64_t *scratch = n ? malloc(n*sizeof(*scratch)) : NULL;
    if (n) assert(scratch && !tri_init(&p, m, scratch, n-1));
    assert(tri_init(&p, m, scratch, n));
    assert(!tri_free(&p, TRI_NONE, 1) && tri_size(&p, TRI_NONE) == 0);
    assert(tri_alloc(&p, 0) == TRI_NONE && tri_alloc(&p, 4) == TRI_NONE);
    unsigned char *shadow = calloc(width, 1);
    unsigned *ids = malloc(m*sizeof(*ids));
    assert(ids && shadow);
    unsigned v = 0, count = 0;
    for (unsigned phase = 1; phase <= 4; ++phase) {
        unsigned limit = phase < 4 ? m/phase : 6000;
        for (unsigned step = 0; step < limit || count; ++step) {
            if (step < limit && (phase < 4 || (!count || (v < m && draw()%100 < 56)))) {
                unsigned k = phase < 4 ? phase : 1 + draw()%(m-v < 3 ? m-v : 3);
                unsigned a = tri_alloc(&p,k);
                assert(a < width && a+k <= width && tri_size(&p,a) == k);
                assert(!tri_free(&p,a,1+k%3));
                for (unsigned j = 0; j < k; ++j) {
                    assert(!shadow[a+j]);
                    if (j) assert(!tri_size(&p,a+j) && !tri_free(&p,a+j,1));
                    shadow[a+j] = j ? 255 : k;
                }
                ids[count++] = a;
                v += k;
            } else {
                unsigned i = draw()%count, a = ids[i], k = shadow[a];
                ids[i] = ids[--count];
                assert(tri_size(&p,a) == k && tri_free(&p,a,k));
                assert(!tri_free(&p,a,k) && !tri_size(&p,a));
                for (unsigned j = 0; j < k; ++j) shadow[a+j] = 0;
                v -= k;
            }
            assert(p.live == v && v <= m);
            if (v == m) assert(tri_alloc(&p,1) == TRI_NONE);
            ++operations;
        }
        assert(!v && !p.live);
        for (unsigned j = 0; j < width; ++j) assert(!shadow[j]);
    }
    free(scratch);
    free(shadow);
    free(ids);
}

int main(void) {
    assert(!tri_capacity(0) && !tri_capacity(TRI_MAX_BUDGET+1));
    assert(!tri_init(NULL, 30, NULL, 0));
    assert(!tri_init(&(tri_pool){0}, 31, NULL, 1));
    visit(0,0,0,0);
    for (unsigned m = 1; m <= 300; ++m) test_pool(m);
    unsigned large[] = {1919,1920,1921,1950,1951,2700,36000,TRI_MAX_BUDGET};
    for (size_t i = 0; i < sizeof large / sizeof *large; ++i) test_pool(large[i]);
    printf("%lu boards, %lu required extensions, %lu pool operations\n",
           states, required, operations);
    printf("control %zu bytes, policy %zu bytes\n", sizeof(tri_pool), tri_policy_bytes());
}
