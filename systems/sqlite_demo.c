/* Single-threaded SQLite allocator overlay and workload. Run in a fresh
 * process. Standard output is a replay trace: signed length, object ID.
 * Do not use this process-global example in a multithreaded application. */
#define _POSIX_C_SOURCE 200809L
#include "tri.h"
#include <time.h>
#include <sqlite3.h>
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GRANULE = 64, LIMIT = 3*GRANULE };
static sqlite3_mem_methods base;
static tri_pool pool;
static unsigned char *arena;
static size_t bytes;
static unsigned peak, calls[4], failures;
static int recording;

static int inside(const void *p) {
    /* The demo targets a flat address space with integer byte addresses. */
    return (uintptr_t)p - (uintptr_t)arena < bytes;
}

static unsigned index_of(const void *p) {
    uintptr_t off = (uintptr_t)p - (uintptr_t)arena;
    assert(off % GRANULE == 0);
    return (unsigned)(off / GRANULE);
}

static int round_up(int n) {
    if (n <= 0) return 0;
    return n <= LIMIT ? GRANULE * ((n+GRANULE-1)/GRANULE) : base.xRoundup(n);
}

static void *take(int n) {
    if (n <= 0) return NULL;
    if (n > LIMIT) {
        ++calls[0];
        return base.xMalloc(n);
    }
    unsigned k = (unsigned)round_up(n)/GRANULE;
    uint32_t a = tri_alloc(&pool,k);
    if (a == TRI_NONE) {
        ++failures;
        return NULL;
    }
    ++calls[k];
    if (pool.live > peak) peak = pool.live;
    if (recording) printf("%u %u\n", k, a);
    return arena + GRANULE*a;
}

static int size_of(void *p) {
    if (!p) return 0;
    return inside(p) ? (int)tri_size(&pool,index_of(p))*GRANULE : base.xSize(p);
}

static void drop(void *p) {
    if (!p) return;
    if (!inside(p)) {
        base.xFree(p);
        return;
    }
    unsigned a = index_of(p), k = tri_size(&pool,a);
    if (!tri_free(&pool,a,k)) abort();
    if (recording) printf("-%u %u\n", k, a);
}

static void *resize(void *p, int n) {
    if (!p) return take(n);
    if (n <= 0) { drop(p); return NULL; }
    if (!inside(p) && n > LIMIT) return base.xRealloc(p,n);
    int old = size_of(p);
    if (inside(p) && round_up(n) == old) return p;
    void *q = take(n);
    if (q) {
        memcpy(q, p, (size_t)(n < old ? n : old));
        drop(p);
    }
    return q;
}

static void check(int rc) {
    if (rc != SQLITE_OK) {
        fprintf(stderr, "SQLite error %d (%s), pool refusals %u\n",
                rc, sqlite3_errstr(rc), failures);
        exit(1);
    }
}

static void sql(sqlite3 *db, const char *s) {
    check(sqlite3_exec(db,s,NULL,NULL,NULL));
}

static void query(sqlite3 *db, const char *s, int result) {
    sqlite3_stmt *stmt = NULL;
    check(sqlite3_prepare_v2(db,s,-1,&stmt,NULL));
    if (sqlite3_step(stmt) != SQLITE_ROW || sqlite3_column_int(stmt,0) != result ||
        sqlite3_step(stmt) != SQLITE_DONE) abort();
    check(sqlite3_finalize(stmt));
}

/* An indexed, in-memory table. Optionally keep a varying set of prepared
 * statements active, replacing one of 128 handles at each step. */
static void run(int cache) {
    sqlite3 *db = NULL;
    check(sqlite3_open(":memory:", &db));
    sql(db, "CREATE TABLE t(id INTEGER PRIMARY KEY, val INTEGER);"
            "WITH RECURSIVE c(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM c WHERE i<4096)"
            " INSERT INTO t SELECT i, i%64 FROM c;"
            "CREATE INDEX byval ON t(val);");
    query(db, "SELECT sum(val) FROM t", 129024);
    if (cache) {
        static const char *const queries[] = {
            "SELECT val FROM t WHERE id=?1",
            "SELECT count(*) FROM t WHERE val=?1%64",
            "SELECT sum(val) FROM t WHERE id BETWEEN ?1 AND ?1+7"
        };
        sqlite3_stmt *slot[128] = {0};
        for (int i = 0; i < 2048; ++i) {
            unsigned j = (unsigned)(53*i) % 128;
            check(sqlite3_finalize(slot[j]));
            slot[j] = NULL;
            check(sqlite3_prepare_v2(db,queries[i%3],-1,&slot[j],NULL));
            int x = 1+(i*37)%4089, sum = 0;
            for (int b = 0; b < 8; ++b) sum += (x+b)%64;
            int expect = i%3 == 0 ? x%64 : i%3 == 1 ? 64 : sum;
            check(sqlite3_bind_int(slot[j],1,x));
            if (sqlite3_step(slot[j]) != SQLITE_ROW ||
                sqlite3_column_int(slot[j],0) != expect ||
                sqlite3_step(slot[j]) != SQLITE_DONE) abort();
            check(sqlite3_reset(slot[j]));
        }
        for (int i = 0; i < 128; ++i) check(sqlite3_finalize(slot[i]));
    }
    sql(db, "BEGIN; UPDATE t SET val=val+1 WHERE id%2=0; COMMIT;");
    query(db, "SELECT sum(val) FROM t", 131072);
    sql(db, "DELETE FROM t WHERE id%2=0;");
    query(db, "SELECT count(*) FROM t", 2048);
    query(db, "SELECT sum(val) FROM t", 65536);
    check(sqlite3_close(db));
}

static uint64_t ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if ((argc != 3 && argc != 4) || (strcmp(argv[1],"table") && strcmp(argv[1],"cache"))) {
        fprintf(stderr, "Usage: sqlite_demo table|cache BUDGET [stock|pool]\n");
        return 2;
    }
    recording = argc == 3;
    int stock = !recording && !strcmp(argv[3],"stock");
    if (!recording && !stock && strcmp(argv[3],"pool")) return 2;
    long budget = strtol(argv[2],NULL,10);
    if (budget < 1 || budget > TRI_MAX_BUDGET) return 2;
    unsigned m = (unsigned)budget;
    bytes = (size_t)tri_capacity(m)*GRANULE;
    arena = aligned_alloc(GRANULE,bytes);
    uint64_t *scratch = malloc(TRI_WORDS(m)*sizeof(*scratch));
    if (!arena || !tri_init(&pool,m,scratch,TRI_WORDS(m))) return 1;
    check(sqlite3_config(SQLITE_CONFIG_GETMALLOC,&base));
    sqlite3_mem_methods overlay = base;
    overlay.xMalloc = take;
    overlay.xFree = drop;
    overlay.xRealloc = resize;
    overlay.xRoundup = round_up;
    overlay.xSize = size_of;
    if (!stock) check(sqlite3_config(SQLITE_CONFIG_MALLOC,&overlay));
    check(sqlite3_initialize());
    int cache = !strcmp(argv[1],"cache");
    if (recording) run(cache);
    else {
        run(cache);
        uint64_t start = ns();
        for (int i = 0; i < 5; ++i) run(cache);
        printf("%llu\n",(unsigned long long)(ns()-start));
    }
    check(sqlite3_shutdown());
    check(sqlite3_config(SQLITE_CONFIG_MALLOC,&base));
    fprintf(stderr, "SQLite %s %s omit_lookaside=%d budget=%u peak=%u "
            "units=%u pairs=%u triples=%u large_allocs=%u refusals=%u live=%u\n",
            sqlite3_libversion(), argv[1], sqlite3_compileoption_used("OMIT_LOOKASIDE"),
            m, peak, calls[1], calls[2], calls[3], calls[0], failures, pool.live);
    free(scratch);
    free(arena);
    return failures || pool.live || fflush(stdout) || ferror(stdout);
}
