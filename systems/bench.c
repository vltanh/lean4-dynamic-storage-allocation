/* Read a balanced trace of (signed granule count, object id). Report timings
 * only for policies serving the entire trace. No payload touches in replay. */
#define _POSIX_C_SOURCE 200809L
#include "tri.h"
#include "first_fit.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { int k; unsigned id; } event;
static event *trace;
static unsigned n, ids, m;
static uint32_t *addr, *expected;
static volatile uint64_t sink;

static void read_trace(void) {
    unsigned v = 0, id, cap = 0;
    int k;
    while (scanf("%d %u",&k,&id) == 2) {
        assert(k && k >= -3 && k <= 3 && id < 10000000u);
        if (id >= ids) ids = id + 1;
        if (n == cap) {
            cap = cap ? cap*2 : 2048;
            trace = realloc(trace,cap*sizeof(*trace));
            assert(trace);
        }
        trace[n++] = (event){k,id};
        if (k < 0) assert(v >= (unsigned)-k);
        v += k;
        if (v > m) m = v;
    }
    assert(feof(stdin) && m && !v && tri_capacity(m));
    addr = malloc(ids*sizeof(*addr));
    expected = malloc(n*sizeof(*expected));
    assert(addr && expected);
}

enum { SCAN, INDEX, TRI, COUNT };
typedef struct {
    ff_pool f;
    indexed_pool i;
    tri_pool p;
    uint64_t *mem;
    unsigned width;
    size_t cost;
} run;

static void init(run *r, int which) {
    if (which == TRI) {
        assert(tri_init(&r->p,m,r->mem,TRI_WORDS(m)));
    } else if (which == SCAN) ff_init(&r->f,r->mem,r->width);
    else indexed_init(&r->i,r->mem,r->width);
}

/* All allocators see the same ordered requests. The independent shadow
 * records every live interval before any timing starts. */
static uint32_t check_trace(run *r, int which, unsigned stop) {
    init(r,which);
    unsigned h = 0, v = 0;
    unsigned char *shadow = calloc(r->width,1);
    unsigned char *length = calloc(ids,1);
    assert(shadow && length);
    for (unsigned j = 0; j < n; ++j) {
        unsigned id = trace[j].id, k = (unsigned)abs(trace[j].k);
        if (trace[j].k > 0) {
            assert(!length[id]);
            unsigned a = which == TRI ? tri_alloc(&r->p,k) :
                         which == INDEX ? indexed_take(&r->i,k) : ff_take(&r->f,k);
            if (a == TRI_NONE) {
                assert(stop && which != TRI);
                h = TRI_NONE;
                break;
            }
            assert(a < r->width && a+k <= r->width);
            for (unsigned z = a; z < a+k; ++z) {
                assert(!shadow[z]);
                shadow[z] = 1;
            }
            if (which == SCAN) expected[j] = a;
            if (which == INDEX) assert(expected[j] == a);
            addr[id] = a;
            length[id] = (unsigned char)k;
            v += k;
            if (a+k > h) h = a+k;
        } else {
            assert(length[id] == k);
            unsigned a = addr[id];
            if (which == TRI) assert(tri_free(&r->p,a,k));
            else if (which == INDEX) indexed_drop(&r->i,a,k);
            else ff_drop(&r->f,a,k);
            memset(shadow+a,0,k);
            length[id] = 0;
            v -= k;
        }
        assert(which != TRI || r->p.live == v);
    }
    assert(!v || h == TRI_NONE);
    free(length);
    free(shadow);
    return h;
}

static uint64_t ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}

/* Each iteration starts and ends empty. Pay for the same handle array,
 * trace traversal and checksum on every path. No initialization in timing. */
static uint64_t measure(run *r, int which, unsigned rounds) {
    uint64_t sum = 0;
    uint64_t start = ns();
    for (unsigned q = 0; q < rounds; ++q) {
        for (unsigned j = 0; j < n; ++j) {
            int k = trace[j].k;
            unsigned id = trace[j].id;
            if (k > 0) {
                unsigned a = which == TRI ? tri_alloc(&r->p,k) :
                             which == INDEX ? indexed_take(&r->i,k) : ff_take(&r->f,k);
                addr[id] = a;
                sum += a;
            } else {
                unsigned a = addr[id];
                if (which == TRI) {
                    if (!tri_free(&r->p,a,(unsigned)-k)) abort();
                } else if (which == INDEX) indexed_drop(&r->i,a,(unsigned)-k);
                else ff_drop(&r->f,a,(unsigned)-k);
            }
        }
    }
    uint64_t elapsed = ns()-start;
    sink ^= sum;
    return elapsed;
}

int main(int argc, char **argv) {
    read_trace();
    unsigned width = tri_capacity(m);
    unsigned target = argc > 1 ? (unsigned)strtoul(argv[1],NULL,10) : 0;
    unsigned rounds = target ? (target-1)/n+1 : 0;
    run r[COUNT] = {0};
    /* At most 3M addresses suffice for first-fit. Each run of occupied
     * granules blocks at most two preceding starts of a triple. */
    unsigned bound = 3*m;
    size_t maxwords = ff_words(bound,1);
    if (maxwords < TRI_WORDS(m)) maxwords = TRI_WORDS(m);
    for (int w = 0; w < COUNT; ++w) {
        r[w].mem = calloc(maxwords,sizeof(uint64_t));
        assert(r[w].mem);
    }
    r[SCAN].width = bound;
    unsigned ff = check_trace(&r[SCAN],SCAN,0);
    unsigned same = width > ff ? width : ff;
    assert(same <= 64u*64u*64u);
    for (int w = 0; w < COUNT; ++w) {
        r[w].width = width;
        unsigned h = check_trace(&r[w],w,1);
        if (w != TRI) {
            assert(h == (ff <= width ? ff : TRI_NONE));
            r[w].width = same;
            assert(check_trace(&r[w],w,0) == ff);
            r[w].cost = (w == SCAN ? sizeof(ff_pool) : sizeof(indexed_pool))
                       + 8*ff_words(same,w == INDEX);
        } else r[w].cost = sizeof(tri_pool) + 8*TRI_WORDS(m);
    }
    printf("%u %u %u %u %zu %zu %zu %zu %u\n",m,n,ff,width,
           r[SCAN].cost,r[INDEX].cost,r[TRI].cost,tri_policy_bytes(),rounds);
    if (rounds) {
        for (int w = 0; w < COUNT; ++w) measure(&r[w],w,rounds);
        for (int s = 0; s < 15; ++s) {
            uint64_t times[COUNT];
            for (int j = 0; j < COUNT; ++j) {
                int w = (s+j)%COUNT;
                times[w] = measure(&r[w],w,rounds);
            }
            printf("%llu %llu %llu\n",(unsigned long long)times[0],
                   (unsigned long long)times[1],(unsigned long long)times[2]);
        }
    }
    for (int w = 0; w < COUNT; ++w) free(r[w].mem);
    free(trace);
    free(addr);
    free(expected);
}
