#ifndef TRI_H
#define TRI_H
#include <stddef.h>
#include <stdint.h>

/* Units are granules. Serialize calls to each pool, including size queries.
 * Keep the control block, scratch words and payload arena disjoint and live.
 * The public API returns indices, so zero is a valid allocation.
 * No heap, payload access, lock or callback is required by the pool. */
#define TRI_MAX_BUDGET (30u * 4097u)
#define TRI_NONE UINT32_MAX
#define TRI_WORDS(m) (3u * (((m)-1u)/30u) + 2u * ((((m)-1u)/30u + 63u)/64u))

typedef struct {
    uint64_t *words;
    uint64_t root[2], tail[3];
    uint32_t budget, live, groups, leaves;
} tri_pool;

/* Zero for an unsupported budget. Capacity counts payload only. */
uint32_t tri_capacity(uint32_t budget);
size_t tri_policy_bytes(void);
/* Return 1 on success. The caller supplies TRI_WORDS(budget) scratch words.
 * NULL scratch is allowed for budgets 1..30. */
int tri_init(tri_pool *p, uint32_t budget, uint64_t *words, size_t count);
/* Return TRI_NONE without changing the pool for invalid or over-budget sizes. */
uint32_t tri_alloc(tri_pool *p, uint32_t length);
/* Size in granules, zero unless start currently names a live block. */
uint32_t tri_size(const tri_pool *p, uint32_t start);
/* Reject an invalid start or mismatched size and return zero. A stale index
 * reused by a later block of the same size is indistinguishable. */
int tri_free(tri_pool *p, uint32_t start, uint32_t length);
#endif
