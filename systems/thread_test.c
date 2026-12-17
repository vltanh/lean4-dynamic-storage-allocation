/* Optional integration smoke test. The application owns synchronization. */
#include "tri.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>

enum { THREADS = 4, COUNT = 100000, M = 31 };
static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static tri_pool p;
static unsigned char payload[2*M];

static void *worker(void *arg) {
    unsigned char tag = *(unsigned char *)arg;
    for (unsigned j = 0; j < COUNT; ++j) {
        unsigned k = (j+tag)%3 + 1;
        assert(!pthread_mutex_lock(&gate));
        unsigned a = tri_alloc(&p,k);
        assert(a != TRI_NONE && a+k <= tri_capacity(M));
        assert(!pthread_mutex_unlock(&gate));
        for (unsigned z = a; z < a+k; ++z) payload[z] = tag;
        assert(!pthread_mutex_lock(&gate));
        for (unsigned z = a; z < a+k; ++z) assert(payload[z] == tag);
        assert(tri_size(&p,a) == k && tri_free(&p,a,k));
        assert(!pthread_mutex_unlock(&gate));
    }
    return NULL;
}

int main(void) {
    pthread_t thread[THREADS];
    unsigned char tag[THREADS];
    uint64_t words[TRI_WORDS(M)];
    assert(tri_init(&p,M,words,TRI_WORDS(M)));
    for (unsigned i = 0; i < THREADS; ++i) {
        tag[i] = i+1;
        assert(!pthread_create(thread+i,NULL,worker,tag+i));
    }
    for (unsigned i = 0; i < THREADS; ++i) assert(!pthread_join(thread[i],NULL));
    assert(!p.live);
    puts("Serialized four-thread smoke test passed");
}
