#include "tri.h"
#include "policy.inc"

#define BIT(i) (UINT64_C(1) << (i))
#define LOW17 (BIT(17) - 1)
#define LOAD BIT(56)
#define DEDICATED BIT(63)
#define WIDTH 54u

static unsigned first(uint64_t x) { return (unsigned)__builtin_ctzll(x); }
static unsigned load(uint64_t x) { return (unsigned)(x >> 56) & 15u; }

size_t tri_policy_bytes(void) {
    return sizeof allowed + sizeof forbidden + sizeof tails;
}

uint32_t tri_capacity(uint32_t m) {
    if (!m || m > TRI_MAX_BUDGET) return 0;
    unsigned q = (m-1)/30;
    /* Every tail ends in an allowed unit start. */
    return WIDTH*q + 64u - (unsigned)__builtin_clzll(tails[m-30*q-1][0]);
}

/* The scratch array holds 3 words per group, then two directories of leaves.
 * Directory 0 serves sizes 1 and 2 (equal thresholds), directory 1 serves 3.
 * The high bits of each word cache its load. Word 0 also owns the last slot. */
static uint64_t *leaves(tri_pool *p, unsigned d) {
    return p->words + 3*p->groups + d*p->leaves;
}

int tri_init(tri_pool *p, uint32_t m, uint64_t *words, size_t count) {
    if (!p || !tri_capacity(m) || count < TRI_WORDS(m) || (m > 30 && !words))
        return 0;
    *p = (tri_pool){.words = words, .budget = m, .groups = (m-1)/30};
    p->leaves = (p->groups+63)/64;
    for (unsigned j = 0; j < 3*p->groups; ++j) words[j] = 0;
    for (unsigned i = 0; i < p->leaves; ++i) {
        unsigned n = p->groups - 64*i;
        uint64_t mask = n >= 64 ? UINT64_MAX : BIT(n)-1;
        for (unsigned d = 0; d < 2; ++d) {
            leaves(p,d)[i] = mask;
            p->root[d] |= BIT(i);
        }
    }
    return 1;
}

static void refresh(tri_pool *p, unsigned g) {
    uint64_t *a = p->words + 3*g;
    unsigned low = load(a[0]);
    if (load(a[1]) < low) low = load(a[1]);
    if (load(a[2]) < low) low = load(a[2]);
    unsigned i = g/64;
    for (unsigned d = 0; d < 2; ++d) {
        int eligible = d ? (low < 9 || !(a[0] & DEDICATED)) : low < 10;
        uint64_t *leaf = leaves(p,d) + i;
        if (eligible) *leaf |= BIT(g%64);
        else *leaf &= ~BIT(g%64);
        if (*leaf) p->root[d] |= BIT(i);
        else p->root[d] &= ~BIT(i);
    }
}

static uint64_t busy(uint64_t a, uint64_t b, uint64_t c) {
    return a | b | c | ((b | c) << 1) | (c << 2);
}

static uint64_t available(uint64_t mask, uint64_t used, unsigned k) {
    uint64_t hit = used;
    if (k >= 2) hit |= used >> 1;
    if (k == 3) hit |= used >> 2;
    return mask & ~hit;
}

/* Clear a target precisely when it is the sole missing member of a row. */
static uint64_t options(uint64_t x, unsigned k) {
    uint64_t used = busy(x & LOW17, (x >> 17) & LOW17, (x >> 34) & LOW17);
    uint64_t free_starts = available((allowed >> (17*(k-1))) & LOW17, used, k);
    /* Each forbidden row has both a unit and a longer block and costs
     * at least four positions. The exhaustive test also checks this shortcut. */
    if (load(x) + k < 4 || !(x & (k == 1 ? (allowed & ~LOW17) : LOW17)))
        return free_starts;
    uint64_t blocked = 0;
    for (unsigned i = 0; i < 27; ++i) {
        uint64_t missing = forbidden[i] & ~x;
        blocked |= (missing & (missing-1)) ? 0 : missing;
    }
    return free_starts & ~(blocked >> (17*(k-1)));
}

uint32_t tri_alloc(tri_pool *p, uint32_t k) {
    if (!k || k > 3 || k > p->budget - p->live) return TRI_NONE;
    unsigned d = k == 3;
    if (!p->root[d]) {
        unsigned r = p->budget - 30*p->groups;
        uint64_t *t = p->tail;
        uint64_t ok = available(tails[r-1][k-1], busy(t[0],t[1],t[2]), k);
        if (!ok) return TRI_NONE; /* unreachable by the threshold sum */
        unsigned j = first(ok);
        t[k-1] |= BIT(j);
        p->live += k;
        return WIDTH*p->groups + j;
    }
    unsigned i = first(p->root[d]);
    unsigned g = 64*i + first(leaves(p,d)[i]);
    uint64_t *a = p->words + 3*g;
    unsigned offset;
    if (d && !(a[0] & DEDICATED)) {
        a[0] |= DEDICATED;
        offset = 51;
    } else {
        unsigned c = 0;
        while (c < 3 && load(a[c]) >= 10-d) ++c;
        if (c == 3) return TRI_NONE;
        uint64_t ok = options(a[c], k);
        if (!ok) return TRI_NONE; /* impossible by the cell lemma */
        unsigned j = first(ok);
        a[c] = (a[c] | BIT(j + 17*(k-1))) + k*LOAD;
        offset = 17*c + j;
    }
    /* A cell still below both thresholds keeps both bits set. */
    if (load(a[2]) >= 9) refresh(p,g);
    p->live += k;
    return WIDTH*g + offset;
}

uint32_t tri_size(const tri_pool *p, uint32_t start) {
    unsigned g = start/WIDTH, off = start%WIDTH;
    if (g > p->groups) return 0;
    if (g == p->groups) {
        for (unsigned k = 1; k <= 3; ++k)
            if (p->tail[k-1] & BIT(off)) return k;
        return 0;
    }
    const uint64_t *a = p->words + 3*g;
    if (off >= 51) return off == 51 && (a[0] & DEDICATED) ? 3 : 0;
    uint64_t x = a[off/17] >> (off%17);
    return x & 1 ? 1 : x & BIT(17) ? 2 : x & BIT(34) ? 3 : 0;
}

int tri_free(tri_pool *p, uint32_t start, uint32_t k) {
    if (!k || k > 3) return 0;
    unsigned g = start/WIDTH, off = start%WIDTH;
    if (g > p->groups) return 0;
    if (g == p->groups) {
        if (!(p->tail[k-1] & BIT(off))) return 0;
        p->tail[k-1] &= ~BIT(off);
    } else {
        uint64_t *a = p->words + 3*g;
        if (off >= 51) {
            if (k != 3 || off != 51 || !(a[0] & DEDICATED)) return 0;
            a[0] &= ~DEDICATED;
        } else {
            uint64_t flag = BIT(off%17 + 17*(k-1));
            uint64_t *x = a + off/17;
            if (!(*x & flag)) return 0;
            *x = (*x & ~flag) - k*LOAD;
        }
        /* An earlier allocation can only have cleared a bit if all three
         * cells reached at least nine. Refresh after a possible crossing. */
        if (load(a[2]) >= 9 || off/17 == 2) refresh(p,g);
    }
    p->live -= k;
    return 1;
}
