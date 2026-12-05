/* SPDX-License-Identifier: MIT */
/*
 * slack_envelope_ps_passenger_n24.c
 * =================================
 * OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 + OP-K4-PASSENGER-FACTORED-ENVELOPE-V2
 * Bit-Parallel C11/OpenMP Exact Solver & Single-Pass Dual-Prime CRT Verifier
 *
 * Computes exact terms and OEIS standard b-files through n = 24 for the
 * interval transversal matroid T_n on all nonempty subintervals [a, d] of {1..n}:
 *   1) OEIS-41517-CB191B-1 (offset 1): P(1..N) — cut-connected bases of T_n
 *   2) OEIS-41517-CB191B-2 (offset 1): S(1..N) — Dulmage-Mendelsohn irreducible bases
 *   3) OEIS-20240-715895-2 (offset 0): B(0..N) — all bases of T_n
 *   4) Endpoint-Dilation Duality     : C(1..N-1) — all circuits of T_n
 *      via C(n) = sum_{k=2..n} (n - k + 1) * S(k + 1)
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#define MOD_PRIME_1 18446744073709551557ULL /* 2^64 - 59 */
#define MOD_PRIME_2 18446744073709551533ULL /* 2^64 - 83 */

typedef struct {
    uint64_t w0;
    uint64_t w1;
    uint64_t w2;
} u192_t;

typedef struct {
    uint64_t r1;
    uint64_t r2;
} mod2_t;

static inline u192_t u192_zero(void) {
    u192_t z = {0ULL, 0ULL, 0ULL};
    return z;
}

static inline u192_t u192_from_u64(uint64_t v) {
    u192_t r = {v, 0ULL, 0ULL};
    return r;
}

static inline bool u192_is_zero(u192_t a) {
    return (a.w0 | a.w1 | a.w2) == 0ULL;
}

static inline void u192_add_inplace(u192_t *dst, u192_t src) {
    uint64_t s0 = dst->w0 + src.w0;
    uint64_t c0 = (s0 < dst->w0) ? 1ULL : 0ULL;
    uint64_t s1 = dst->w1 + src.w1;
    uint64_t c1 = (s1 < dst->w1) ? 1ULL : 0ULL;
    s1 += c0;
    if (s1 < c0) c1 += 1ULL;
    uint64_t s2 = dst->w2 + src.w2;
    uint64_t c2 = (s2 < dst->w2) ? 1ULL : 0ULL;
    s2 += c1;
    if (s2 < c1) c2 += 1ULL;
    if (__builtin_expect(c2 != 0ULL, 0)) {
        fprintf(stderr, "FATAL: u192_t addition overflow!\n");
        abort();
    }
    dst->w0 = s0;
    dst->w1 = s1;
    dst->w2 = s2;
}

static inline u192_t u192_sub_exact(u192_t a, u192_t b) {
    uint64_t b0 = (a.w0 < b.w0) ? 1ULL : 0ULL;
    uint64_t d0 = a.w0 - b.w0;
    uint64_t b1 = (a.w1 < b.w1) ? 1ULL : 0ULL;
    uint64_t t1 = a.w1 - b.w1;
    if (t1 < b0) b1 += 1ULL;
    uint64_t d1 = t1 - b0;
    uint64_t b2 = (a.w2 < b.w2) ? 1ULL : 0ULL;
    uint64_t t2 = a.w2 - b.w2;
    if (t2 < b1) b2 += 1ULL;
    uint64_t d2 = t2 - b1;
    if (__builtin_expect(b2 != 0ULL, 0)) {
        fprintf(stderr, "FATAL: u192_t subtraction underflow!\n");
        abort();
    }
    u192_t res = {d0, d1, d2};
    return res;
}

static void u64_mul_wide(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
#ifdef __SIZEOF_INT128__
    __uint128_t p = (__uint128_t)a * (__uint128_t)b;
    *lo = (uint64_t)p;
    *hi = (uint64_t)(p >> 64);
#else
    uint64_t a_lo = a & 0xFFFFFFFFULL, a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL, b_hi = b >> 32;
    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;
    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    *lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    *hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
#endif
}

static u192_t u192_mul_exact(u192_t a, u192_t b) {
    uint64_t limbs[6] = {0, 0, 0, 0, 0, 0};
    uint64_t av[3] = {a.w0, a.w1, a.w2};
    uint64_t bv[3] = {b.w0, b.w1, b.w2};
    for (int i = 0; i < 3; ++i) {
        if (av[i] == 0ULL) continue;
        for (int j = 0; j < 3; ++j) {
            if (bv[j] == 0ULL) continue;
            uint64_t lo, hi;
            u64_mul_wide(av[i], bv[j], &lo, &hi);
            int k = i + j;
            uint64_t s = limbs[k] + lo;
            uint64_t c = (s < limbs[k]) ? 1ULL : 0ULL;
            limbs[k] = s;
            k++;
            uint64_t s2 = limbs[k] + hi;
            uint64_t c2 = (s2 < limbs[k]) ? 1ULL : 0ULL;
            s2 += c;
            if (s2 < c) c2 += 1ULL;
            limbs[k] = s2;
            k++;
            while (c2 != 0ULL && k < 6) {
                uint64_t sn = limbs[k] + c2;
                c2 = (sn < limbs[k]) ? 1ULL : 0ULL;
                limbs[k] = sn;
                k++;
            }
        }
    }
    if (limbs[3] != 0ULL || limbs[4] != 0ULL || limbs[5] != 0ULL) {
        fprintf(stderr, "FATAL: u192_t multiplication overflow!\n");
        abort();
    }
    u192_t out = {limbs[0], limbs[1], limbs[2]};
    return out;
}

static uint64_t u192_mod_u64(u192_t a, uint64_t m) {
#ifdef __SIZEOF_INT128__
    uint64_t r = a.w2 % m;
    r = (uint64_t)((((__uint128_t)r << 64) | a.w1) % m);
    r = (uint64_t)((((__uint128_t)r << 64) | a.w0) % m);
    return r;
#else
    uint64_t words[3] = {a.w2, a.w1, a.w0};
    uint64_t rem = 0ULL;
    for (int w = 0; w < 3; ++w) {
        uint64_t cur = words[w];
        for (int b = 63; b >= 0; --b) {
            uint64_t bit = (cur >> b) & 1ULL;
            if (rem >= m - rem) {
                rem = rem - (m - rem) + bit;
                if (rem >= m) rem -= m;
            } else {
                rem = (rem << 1) + bit;
                if (rem >= m) rem -= m;
            }
        }
    }
    return rem;
#endif
}

static inline uint64_t mod_add_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= m - b) ? (a - (m - b)) : (a + b);
}

static inline uint64_t mod_sub_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= b) ? (a - b) : (m - (b - a));
}

static inline uint64_t mod_mul_u64(uint64_t a, uint64_t b, uint64_t m) {
#ifdef __SIZEOF_INT128__
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % (__uint128_t)m);
#else
    uint64_t res = 0ULL;
    a %= m;
    while (b > 0ULL) {
        if (b & 1ULL) res = mod_add_u64(res, a, m);
        a = mod_add_u64(a, a, m);
        b >>= 1;
    }
    return res;
#endif
}

static inline mod2_t mod2_add(mod2_t a, mod2_t b) {
    mod2_t r = {
        mod_add_u64(a.r1, b.r1, MOD_PRIME_1),
        mod_add_u64(a.r2, b.r2, MOD_PRIME_2)
    };
    return r;
}

#ifdef __SIZEOF_INT128__
typedef __uint128_t u128c_t;
static inline bool u128c_is_zero(u128c_t x) { return x == (u128c_t)0; }
static inline void u128c_add_inplace(u128c_t *dst, u128c_t src) {
    u128c_t s = *dst + src;
    if (__builtin_expect(s < *dst, 0)) {
        fprintf(stderr, "FATAL: u128c_t overflow!\n");
        abort();
    }
    *dst = s;
}
static inline u192_t u128c_to_u192(u128c_t x) {
    u192_t r = {(uint64_t)x, (uint64_t)(x >> 64), 0ULL};
    return r;
}
static inline u128c_t u192_to_u128c(u192_t x) {
    if (__builtin_expect(x.w2 != 0ULL, 0)) {
        fprintf(stderr, "FATAL: u192 exceeds u128c!\n");
        abort();
    }
    return ((u128c_t)x.w1 << 64) | (u128c_t)x.w0;
}
#else
typedef u192_t u128c_t;
static inline bool u128c_is_zero(u128c_t x) { return u192_is_zero(x); }
static inline void u128c_add_inplace(u128c_t *dst, u128c_t src) { u192_add_inplace(dst, src); }
static inline u192_t u128c_to_u192(u128c_t x) { return x; }
static inline u128c_t u192_to_u128c(u192_t x) { return x; }
#endif

static void u192_to_str(u192_t a, char *buf, size_t buf_sz) {
    if (u192_is_zero(a)) {
        snprintf(buf, buf_sz, "0");
        return;
    }
    char rev[80];
    int pos = 0;
    uint32_t d[6] = {
        (uint32_t)(a.w0 & 0xFFFFFFFFULL), (uint32_t)(a.w0 >> 32),
        (uint32_t)(a.w1 & 0xFFFFFFFFULL), (uint32_t)(a.w1 >> 32),
        (uint32_t)(a.w2 & 0xFFFFFFFFULL), (uint32_t)(a.w2 >> 32)
    };
    while (true) {
        bool any = false;
        for (int i = 0; i < 6; ++i) {
            if (d[i] != 0U) { any = true; break; }
        }
        if (!any) break;
        uint64_t rem = 0ULL;
        for (int i = 5; i >= 0; --i) {
            uint64_t cur = (rem << 32) | d[i];
            d[i] = (uint32_t)(cur / 10ULL);
            rem = cur % 10ULL;
        }
        rev[pos++] = (char)('0' + rem);
    }
    if ((size_t)(pos + 1) > buf_sz) {
        fprintf(stderr, "FATAL: buffer too small in u192_to_str\n");
        abort();
    }
    for (int i = 0; i < pos; ++i) buf[i] = rev[pos - 1 - i];
    buf[pos] = '\0';
}

static inline int popcnt32(uint32_t x) {
    return __builtin_popcount(x);
}

/* =========================================================================
 * Touched-Slot Hash Tables
 * ========================================================================= */
typedef struct {
    uint64_t *keys;
    u192_t   *vals;
    uint32_t *touched;
    uint8_t  *used;
    uint32_t  mask;
    uint32_t  count;
    uint32_t  cap;
} hmap192_t;

static void hmap192_init(hmap192_t *m, uint32_t pow2_cap) {
    m->cap = pow2_cap;
    m->mask = pow2_cap - 1U;
    m->count = 0U;
    m->keys = (uint64_t *)malloc((size_t)pow2_cap * sizeof(uint64_t));
    m->vals = (u192_t *)malloc((size_t)pow2_cap * sizeof(u192_t));
    m->touched = (uint32_t *)malloc((size_t)pow2_cap * sizeof(uint32_t));
    m->used = (uint8_t *)calloc((size_t)pow2_cap, sizeof(uint8_t));
    if (!m->keys || !m->vals || !m->touched || !m->used) {
        fprintf(stderr, "FATAL: OOM in hmap192_init(%u)\n", pow2_cap);
        abort();
    }
}

static void hmap192_free(hmap192_t *m) {
    free(m->keys);
    free(m->vals);
    free(m->touched);
    free(m->used);
}

static inline void hmap192_clear(hmap192_t *m) {
    for (uint32_t i = 0; i < m->count; ++i) m->used[m->touched[i]] = 0U;
    m->count = 0U;
}

static void hmap192_grow(hmap192_t *m) {
    uint32_t new_cap = m->cap * 2U;
    hmap192_t nm;
    hmap192_init(&nm, new_cap);
    for (uint32_t i = 0; i < m->count; ++i) {
        uint32_t sl = m->touched[i];
        uint64_t k = m->keys[sl];
        u192_t v = m->vals[sl];
        uint64_t h = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
        h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
        uint32_t idx = (uint32_t)(h ^ (h >> 31)) & nm.mask;
        while (nm.used[idx]) idx = (idx + 1U) & nm.mask;
        nm.used[idx] = 1U;
        nm.keys[idx] = k;
        nm.vals[idx] = v;
        nm.touched[nm.count++] = idx;
    }
    hmap192_free(m);
    *m = nm;
}

static inline void hmap192_add(hmap192_t *m, uint64_t k, u192_t v) {
    if (__builtin_expect(m->count * 10U >= m->cap * 7U, 0)) hmap192_grow(m);
    uint64_t h = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
    uint32_t idx = (uint32_t)(h ^ (h >> 31)) & m->mask;
    while (m->used[idx]) {
        if (m->keys[idx] == k) {
            u192_add_inplace(&m->vals[idx], v);
            return;
        }
        idx = (idx + 1U) & m->mask;
    }
    m->used[idx] = 1U;
    m->keys[idx] = k;
    m->vals[idx] = v;
    m->touched[m->count++] = idx;
}

typedef struct {
    uint64_t *keys;
    uint32_t *vec_idx;
    uint32_t *touched;
    uint8_t  *used;
    u128c_t  *pool;
    uint32_t  r_dim;
    uint32_t  cap;
    uint32_t  mask;
    uint32_t  count;
    uint32_t  pool_elem_cap;
} vhmap128_t;

static void vhmap128_init(vhmap128_t *m, uint32_t pow2_cap, uint32_t pool_vecs, uint32_t r_dim) {
    m->cap = pow2_cap;
    m->mask = pow2_cap - 1U;
    m->count = 0U;
    m->r_dim = r_dim;
    m->pool_elem_cap = pool_vecs * r_dim;
    m->keys = (uint64_t *)malloc((size_t)pow2_cap * sizeof(uint64_t));
    m->vec_idx = (uint32_t *)malloc((size_t)pow2_cap * sizeof(uint32_t));
    m->touched = (uint32_t *)malloc((size_t)pow2_cap * sizeof(uint32_t));
    m->used = (uint8_t *)calloc((size_t)pow2_cap, sizeof(uint8_t));
    m->pool = (u128c_t *)malloc((size_t)m->pool_elem_cap * sizeof(u128c_t));
    if (!m->keys || !m->vec_idx || !m->touched || !m->used || !m->pool) {
        fprintf(stderr, "FATAL: OOM in vhmap128_init\n");
        abort();
    }
}

static void vhmap128_free(vhmap128_t *m) {
    free(m->keys);
    free(m->vec_idx);
    free(m->touched);
    free(m->used);
    free(m->pool);
}

static inline void vhmap128_reset_dim(vhmap128_t *m, uint32_t new_r_dim) {
    for (uint32_t i = 0; i < m->count; ++i) m->used[m->touched[i]] = 0U;
    m->count = 0U;
    m->r_dim = new_r_dim;
}

static void vhmap128_grow(vhmap128_t *m) {
    uint32_t cur_max_vecs = m->pool_elem_cap / m->r_dim;
    uint32_t new_cap = (m->count * 10U >= m->cap * 7U) ? (m->cap * 2U) : m->cap;
    uint32_t new_vecs = (m->count >= cur_max_vecs) ? (cur_max_vecs * 2U + 64U) : cur_max_vecs;
    vhmap128_t nm;
    vhmap128_init(&nm, new_cap, new_vecs, m->r_dim);
    memcpy(nm.pool, m->pool, (size_t)m->count * (size_t)m->r_dim * sizeof(u128c_t));
    nm.count = m->count;
    for (uint32_t i = 0; i < m->count; ++i) {
        uint32_t sl = m->touched[i];
        uint64_t k = m->keys[sl];
        uint32_t vid = m->vec_idx[sl];
        uint64_t h = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
        h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
        uint32_t idx = (uint32_t)(h ^ (h >> 31)) & nm.mask;
        while (nm.used[idx]) idx = (idx + 1U) & nm.mask;
        nm.used[idx] = 1U;
        nm.keys[idx] = k;
        nm.vec_idx[idx] = vid;
        nm.touched[i] = idx;
    }
    vhmap128_free(m);
    *m = nm;
}

static inline void vhmap128_add_single(vhmap128_t *m, uint64_t k, uint32_t s1_idx, u128c_t w) {
    if (__builtin_expect(s1_idx >= m->r_dim, 0)) {
        fprintf(stderr, "FATAL: s1_idx %u >= r_dim %u!\n", s1_idx, m->r_dim);
        abort();
    }
    uint32_t max_vecs = m->pool_elem_cap / m->r_dim;
    if (__builtin_expect(m->count * 10U >= m->cap * 7U || m->count >= max_vecs, 0)) {
        vhmap128_grow(m);
    }
    uint64_t h = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
    uint32_t idx = (uint32_t)(h ^ (h >> 31)) & m->mask;
    while (m->used[idx]) {
        if (m->keys[idx] == k) {
            u128c_t *vec = &m->pool[(size_t)m->vec_idx[idx] * m->r_dim];
            u128c_add_inplace(&vec[s1_idx], w);
            return;
        }
        idx = (idx + 1U) & m->mask;
    }
    uint32_t vid = m->count++;
    m->used[idx] = 1U;
    m->keys[idx] = k;
    m->vec_idx[idx] = vid;
    m->touched[vid] = idx;
    u128c_t *vec = &m->pool[(size_t)vid * m->r_dim];
    memset(vec, 0, (size_t)m->r_dim * sizeof(u128c_t));
    vec[s1_idx] = w;
}

static inline void vhmap128_add_vec(vhmap128_t *m, uint64_t k, const u128c_t *src) {
    uint32_t max_vecs = m->pool_elem_cap / m->r_dim;
    if (__builtin_expect(m->count * 10U >= m->cap * 7U || m->count >= max_vecs, 0)) {
        vhmap128_grow(m);
    }
    uint64_t h = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
    uint32_t idx = (uint32_t)(h ^ (h >> 31)) & m->mask;
    while (m->used[idx]) {
        if (m->keys[idx] == k) {
            u128c_t *dst = &m->pool[(size_t)m->vec_idx[idx] * m->r_dim];
            for (uint32_t j = 1; j < m->r_dim; ++j) {
                if (!u128c_is_zero(src[j])) {
                    u128c_add_inplace(&dst[j], src[j]);
                }
            }
            return;
        }
        idx = (idx + 1U) & m->mask;
    }
    uint32_t vid = m->count++;
    m->used[idx] = 1U;
    m->keys[idx] = k;
    m->vec_idx[idx] = vid;
    m->touched[vid] = idx;
    u128c_t *dst = &m->pool[(size_t)vid * m->r_dim];
    memcpy(dst, src, (size_t)m->r_dim * sizeof(u128c_t));
}

/* Single-pass Paired Dual-Prime CRT Hash Table (MurmurHash3 mixer) */
typedef struct {
    uint64_t *keys;
    mod2_t   *vals;
    uint32_t *touched;
    uint8_t  *used;
    uint32_t  mask;
    uint32_t  count;
    uint32_t  cap;
} hmapmod2_t;

static void hmapmod2_init(hmapmod2_t *m, uint32_t pow2_cap) {
    m->cap = pow2_cap;
    m->mask = pow2_cap - 1U;
    m->count = 0U;
    m->keys = (uint64_t *)malloc((size_t)pow2_cap * sizeof(uint64_t));
    m->vals = (mod2_t *)malloc((size_t)pow2_cap * sizeof(mod2_t));
    m->touched = (uint32_t *)malloc((size_t)pow2_cap * sizeof(uint32_t));
    m->used = (uint8_t *)calloc((size_t)pow2_cap, sizeof(uint8_t));
    if (!m->keys || !m->vals || !m->touched || !m->used) {
        fprintf(stderr, "FATAL: OOM in hmapmod2_init(%u)\n", pow2_cap);
        abort();
    }
}

static void hmapmod2_free(hmapmod2_t *m) {
    free(m->keys);
    free(m->vals);
    free(m->touched);
    free(m->used);
}

static inline void hmapmod2_clear(hmapmod2_t *m) {
    for (uint32_t i = 0; i < m->count; ++i) m->used[m->touched[i]] = 0U;
    m->count = 0U;
}

static inline uint32_t murmur3_slot(uint64_t k, uint32_t mask) {
    k ^= k >> 33;
    k *= 0xff51afd7ed558ccdULL;
    k ^= k >> 33;
    k *= 0xc4ceb9fe1a85ec53ULL;
    k ^= k >> 33;
    return (uint32_t)k & mask;
}

static void hmapmod2_grow(hmapmod2_t *m) {
    uint32_t new_cap = m->cap * 2U;
    hmapmod2_t nm;
    hmapmod2_init(&nm, new_cap);
    for (uint32_t i = 0; i < m->count; ++i) {
        uint32_t sl = m->touched[i];
        uint64_t k = m->keys[sl];
        mod2_t v = m->vals[sl];
        uint32_t idx = murmur3_slot(k, nm.mask);
        while (nm.used[idx]) idx = (idx + 1U) & nm.mask;
        nm.used[idx] = 1U;
        nm.keys[idx] = k;
        nm.vals[idx] = v;
        nm.touched[nm.count++] = idx;
    }
    hmapmod2_free(m);
    *m = nm;
}

static inline void hmapmod2_add(hmapmod2_t *m, uint64_t k, mod2_t v) {
    if ((v.r1 | v.r2) == 0ULL) return;
    if (__builtin_expect(m->count * 10U >= m->cap * 7U, 0)) hmapmod2_grow(m);
    uint32_t idx = murmur3_slot(k, m->mask);
    while (m->used[idx]) {
        if (m->keys[idx] == k) {
            m->vals[idx] = mod2_add(m->vals[idx], v);
            return;
        }
        idx = (idx + 1U) & m->mask;
    }
    m->used[idx] = 1U;
    m->keys[idx] = k;
    m->vals[idx] = v;
    m->touched[m->count++] = idx;
}

/* =========================================================================
 * PRIMARY EXACT SOLVERS
 * ========================================================================= */
static void solve_bp_dense(
    int max_n,
    u192_t *out_b,
    u192_t *out_p,
    uint64_t *out_peak_keys
) {
    out_b[0] = u192_from_u64(1ULL);
    out_b[1] = u192_from_u64(1ULL);
    *out_peak_keys = 2ULL;

    u192_t *dense = (u192_t *)calloc(2U, sizeof(u192_t));
    dense[0] = u192_from_u64(1ULL);
    dense[1] = u192_from_u64(1ULL);

    for (int r = 2; r <= max_n; ++r) {
        uint32_t old_len = 1U << (r - 1);
        uint32_t drop_mask = (1U << (r - 2)) - 1U;

        if (r == max_n) {
            int n_chunks = 64;
            if ((uint32_t)n_chunks > old_len) n_chunks = (int)old_len;
            u192_t csums[64];
            uint64_t cpeaks[64];
            for (int c = 0; c < n_chunks; ++c) {
                csums[c] = u192_zero();
                cpeaks[c] = 0ULL;
            }

            #pragma omp parallel
            {
                hmap192_t cur, nxt;
                hmap192_init(&cur, 1U << 16);
                hmap192_init(&nxt, 1U << 16);

                #pragma omp for schedule(dynamic, 1)
                for (int c = 0; c < n_chunks; ++c) {
                    uint32_t beg = (uint32_t)(((uint64_t)c * old_len) / (uint64_t)n_chunks);
                    uint32_t end = (uint32_t)(((uint64_t)(c + 1) * old_len) / (uint64_t)n_chunks);
                    hmap192_clear(&cur);
                    for (uint32_t idx = beg; idx < end; ++idx) {
                        u192_t ways = dense[idx];
                        if (u192_is_zero(ways)) continue;
                        uint32_t old_last = idx >> (r - 2);
                        uint32_t old_drops = idx & drop_mask;
                        int old_e1 = (int)old_last + popcnt32(old_drops);
                        int m1 = old_e1 + 1;
                        if (m1 <= r) {
                            uint64_t k = ((uint64_t)old_drops << 7) | ((uint64_t)old_last << 6) | (uint64_t)m1;
                            hmap192_add(&cur, k, ways);
                        }
                    }
                    if (cur.count > cpeaks[c]) cpeaks[c] = cur.count;

                    for (int u = 2; u < r; ++u) {
                        int rem_old = r - 1 - u;
                        uint32_t low_mask = (1U << rem_old) - 1U;
                        int max_mu = r + 1 - u;
                        hmap192_clear(&nxt);
                        for (uint32_t i = 0; i < cur.count; ++i) {
                            uint32_t sl = cur.touched[i];
                            uint64_t k = cur.keys[sl];
                            u192_t ways = cur.vals[sl];
                            int m_prev = (int)(k & 0x3FU);
                            uint32_t old_last = (uint32_t)((k >> 6) & 1ULL);
                            uint32_t next_drops = (uint32_t)(k >> 7) & low_mask;
                            int old_eu = (int)old_last + popcnt32(next_drops);
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_mu && (old_eu + 1 - mu) >= 0) {
                                    uint64_t nk = ((uint64_t)next_drops << 7) | ((uint64_t)old_last << 6) | (uint64_t)mu;
                                    hmap192_add(&nxt, nk, ways);
                                }
                            }
                        }
                        hmap192_t tmp = cur; cur = nxt; nxt = tmp;
                        if (cur.count > cpeaks[c]) cpeaks[c] = cur.count;
                    }
                    u192_t lsum = u192_zero();
                    for (uint32_t i = 0; i < cur.count; ++i) {
                        uint32_t sl = cur.touched[i];
                        int m_prev = (int)(cur.keys[sl] & 0x3FU);
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mr = m_prev - eps;
                            if (mr >= 0 && mr <= 1) u192_add_inplace(&lsum, cur.vals[sl]);
                        }
                    }
                    csums[c] = lsum;
                }
                hmap192_free(&cur);
                hmap192_free(&nxt);
            }
            u192_t tot = u192_zero();
            uint64_t sp = 0ULL;
            for (int c = 0; c < n_chunks; ++c) {
                u192_add_inplace(&tot, csums[c]);
                sp += cpeaks[c];
            }
            if (sp > *out_peak_keys) *out_peak_keys = sp;
            out_b[r] = tot;
            free(dense);
            dense = NULL;
        } else {
            uint32_t new_len = 1U << r;
            u192_t *next_dense = (u192_t *)calloc(new_len, sizeof(u192_t));

            if (r < 5) {
                hmap192_t cur, nxt;
                hmap192_init(&cur, 1024U);
                hmap192_init(&nxt, 1024U);
                for (uint32_t idx = 0; idx < old_len; ++idx) {
                    u192_t ways = dense[idx];
                    uint32_t old_last = idx >> (r - 2);
                    uint32_t old_drops = idx & drop_mask;
                    int old_e1 = (int)old_last + popcnt32(old_drops);
                    int max_m1 = (old_e1 + 1 < r) ? (old_e1 + 1) : r;
                    for (int m1 = 0; m1 <= max_m1; ++m1) {
                        int new_e1 = old_e1 + 1 - m1;
                        uint64_t top = ((uint64_t)new_e1 << (r - 2)) | old_drops;
                        uint64_t k = (top << 7) | ((uint64_t)old_last << 6) | (uint64_t)m1;
                        hmap192_add(&cur, k, ways);
                    }
                }
                if (cur.count > *out_peak_keys) *out_peak_keys = cur.count;

                for (int u = 2; u < r; ++u) {
                    int rem_old = r - 1 - u;
                    uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                    int max_mu = r + 1 - u;
                    hmap192_clear(&nxt);
                    for (uint32_t i = 0; i < cur.count; ++i) {
                        uint32_t sl = cur.touched[i];
                        uint64_t k = cur.keys[sl];
                        u192_t ways = cur.vals[sl];
                        int m_prev = (int)(k & 0x3FU);
                        uint32_t old_last = (uint32_t)((k >> 6) & 1ULL);
                        uint64_t top = k >> 7;
                        uint32_t next_drops = (uint32_t)(top & low_mask);
                        uint64_t new_pref = top >> (rem_old + 1);
                        int new_e1_top = (int)(new_pref >> (u - 2));
                        uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (u - 2)) - 1ULL));
                        int cur_new_e = new_e1_top - popcnt32(nd_so_far);
                        int old_eu = (int)old_last + popcnt32(next_drops);
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_mu) {
                                int cand = old_eu + 1 - mu;
                                if (cand >= 0) {
                                    int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                    int nd = cur_new_e - new_eu;
                                    uint64_t np = (new_pref << 1) | (uint64_t)nd;
                                    uint64_t ntop = (np << rem_old) | next_drops;
                                    uint64_t nk = (ntop << 7) | ((uint64_t)old_last << 6) | (uint64_t)mu;
                                    hmap192_add(&nxt, nk, ways);
                                }
                            }
                        }
                    }
                    hmap192_t tmp = cur; cur = nxt; nxt = tmp;
                    if (cur.count > *out_peak_keys) *out_peak_keys = cur.count;
                }
                for (uint32_t i = 0; i < cur.count; ++i) {
                    uint32_t sl = cur.touched[i];
                    uint64_t k = cur.keys[sl];
                    u192_t ways = cur.vals[sl];
                    int m_prev = (int)(k & 0x3FU);
                    uint64_t new_pref = k >> 7;
                    int new_e1_top = (int)(new_pref >> (r - 2));
                    uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (r - 2)) - 1ULL));
                    int cur_new_e = new_e1_top - popcnt32(nd_so_far);
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mr = m_prev - eps;
                        if (mr >= 0 && mr <= 1) {
                            int cand = 1 - mr;
                            int new_er = (cand < cur_new_e) ? cand : cur_new_e;
                            int nd = cur_new_e - new_er;
                            uint32_t fdrops = (nd_so_far << 1) | (uint32_t)nd;
                            uint32_t didx = ((uint32_t)new_er << (r - 1)) | fdrops;
                            u192_add_inplace(&next_dense[didx], ways);
                        }
                    }
                }
                hmap192_free(&cur);
                hmap192_free(&nxt);
            } else {
                int num_buckets = (r + 1) * 4;
                uint64_t *bpeaks = (uint64_t *)calloc((size_t)num_buckets, sizeof(uint64_t));
                int rem_u3 = r - 4;
                uint32_t low_mask_u3 = (1U << rem_u3) - 1U;

                #pragma omp parallel
                {
                    hmap192_t cur, nxt;
                    uint32_t init_cap = (r >= 18) ? (1U << 19) : (1U << 14);
                    hmap192_init(&cur, init_cap);
                    hmap192_init(&nxt, init_cap);

                    #pragma omp for schedule(dynamic, 1)
                    for (int b_id = 0; b_id < num_buckets; ++b_id) {
                        int target_new_e1 = b_id >> 2;
                        int target_d1 = (b_id >> 1) & 1;
                        int target_d2 = b_id & 1;
                        int target_new_e2 = target_new_e1 - target_d1;
                        int target_new_e3 = target_new_e2 - target_d2;
                        if (target_new_e3 < 0) continue;

                        hmap192_clear(&cur);
                        uint64_t np_u3 = ((uint64_t)target_new_e1 << 2) |
                                         ((uint64_t)target_d1 << 1) | (uint64_t)target_d2;

                        for (uint32_t idx = 0; idx < old_len; ++idx) {
                            u192_t ways = dense[idx];
                            if (u192_is_zero(ways)) continue;
                            uint32_t old_last = idx >> (r - 2);
                            uint32_t old_drops = idx & drop_mask;
                            int old_e1 = (int)old_last + popcnt32(old_drops);
                            int m1 = old_e1 + 1 - target_new_e1;
                            if (m1 < 0 || m1 > r) continue;

                            int old_e2 = old_e1 - (int)((old_drops >> (r - 3)) & 1U);
                            int old_e3 = old_e2 - (int)((old_drops >> (r - 4)) & 1U);
                            uint32_t next_old_u3 = old_drops & low_mask_u3;

                            for (int eps2 = 0; eps2 <= 1; ++eps2) {
                                int m2 = m1 - eps2;
                                if (m2 < 0 || m2 > r - 1) continue;
                                int cand2 = old_e2 + 1 - m2;
                                if (cand2 < 0) continue;
                                int new_e2 = (cand2 < target_new_e1) ? cand2 : target_new_e1;
                                if (new_e2 != target_new_e2) continue;

                                for (int eps3 = 0; eps3 <= 1; ++eps3) {
                                    int m3 = m2 - eps3;
                                    if (m3 < 0 || m3 > r - 2) continue;
                                    int cand3 = old_e3 + 1 - m3;
                                    if (cand3 < 0) continue;
                                    int new_e3 = (cand3 < new_e2) ? cand3 : new_e2;
                                    if (new_e3 != target_new_e3) continue;

                                    uint64_t top = (np_u3 << rem_u3) | next_old_u3;
                                    uint64_t k = (top << 7) | ((uint64_t)old_last << 6) | (uint64_t)m3;
                                    hmap192_add(&cur, k, ways);
                                }
                            }
                        }

                        if (cur.count == 0U) continue;
                        uint64_t lpeak = cur.count;

                        for (int u = 4; u < r; ++u) {
                            int rem_old = r - 1 - u;
                            uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                            int max_mu = r + 1 - u;
                            hmap192_clear(&nxt);
                            for (uint32_t i = 0; i < cur.count; ++i) {
                                uint32_t sl = cur.touched[i];
                                uint64_t k = cur.keys[sl];
                                u192_t ways = cur.vals[sl];
                                int m_prev = (int)(k & 0x3FU);
                                uint32_t old_last = (uint32_t)((k >> 6) & 1ULL);
                                uint64_t top = k >> 7;
                                uint32_t next_drops = (uint32_t)(top & low_mask);
                                uint64_t new_pref = top >> (rem_old + 1);
                                int new_e1_top = (int)(new_pref >> (u - 2));
                                uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (u - 2)) - 1ULL));
                                int cur_new_e = new_e1_top - popcnt32(nd_so_far);
                                int old_eu = (int)old_last + popcnt32(next_drops);
                                for (int eps = 0; eps <= 1; ++eps) {
                                    int mu = m_prev - eps;
                                    if (mu >= 0 && mu <= max_mu) {
                                        int cand = old_eu + 1 - mu;
                                        if (cand >= 0) {
                                            int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                            int nd = cur_new_e - new_eu;
                                            uint64_t np = (new_pref << 1) | (uint64_t)nd;
                                            uint64_t ntop = (np << rem_old) | next_drops;
                                            uint64_t nk = (ntop << 7) | ((uint64_t)old_last << 6) | (uint64_t)mu;
                                            hmap192_add(&nxt, nk, ways);
                                        }
                                    }
                                }
                            }
                            hmap192_t tmp = cur; cur = nxt; nxt = tmp;
                            if (cur.count > lpeak) lpeak = cur.count;
                        }
                        bpeaks[b_id] = lpeak;

                        for (uint32_t i = 0; i < cur.count; ++i) {
                            uint32_t sl = cur.touched[i];
                            uint64_t k = cur.keys[sl];
                            u192_t ways = cur.vals[sl];
                            int m_prev = (int)(k & 0x3FU);
                            uint64_t new_pref = k >> 7;
                            int new_e1_top = (int)(new_pref >> (r - 2));
                            uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (r - 2)) - 1ULL));
                            int cur_new_e = new_e1_top - popcnt32(nd_so_far);
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mr = m_prev - eps;
                                if (mr >= 0 && mr <= 1) {
                                    int cand = 1 - mr;
                                    int new_er = (cand < cur_new_e) ? cand : cur_new_e;
                                    int nd = cur_new_e - new_er;
                                    uint32_t fdrops = (nd_so_far << 1) | (uint32_t)nd;
                                    uint32_t didx = ((uint32_t)new_er << (r - 1)) | fdrops;
                                    u192_add_inplace(&next_dense[didx], ways);
                                }
                            }
                        }
                    }
                    hmap192_free(&cur);
                    hmap192_free(&nxt);
                }

                uint64_t sp = 0ULL;
                for (int b = 0; b < num_buckets; ++b) sp += bpeaks[b];
                if (sp > *out_peak_keys) *out_peak_keys = sp;
                free(bpeaks);
            }

            out_b[r] = next_dense[0];
            free(dense);
            dense = next_dense;
        }
    }

    if (dense != NULL) free(dense);

    for (int n = 1; n <= max_n; ++n) {
        u192_t conv = u192_zero();
        for (int k = 1; k < n; ++k) {
            u192_add_inplace(&conv, u192_mul_exact(out_p[k], out_b[n - k]));
        }
        out_p[n] = u192_sub_exact(out_b[n], conv);
    }
}

static void solve_s_passenger(
    int max_n,
    u192_t *out_s,
    uint64_t *out_peak_passenger_keys
) {
    out_s[1] = u192_from_u64(1ULL);
    if (max_n >= 2) out_s[2] = u192_zero();
    *out_peak_passenger_keys = 2ULL;
    if (max_n <= 2) return;

    int prev_r = 2;
    uint32_t prev_drops_cnt = 1U;
    u128c_t *table = (u128c_t *)calloc((size_t)(prev_r + 1) * prev_drops_cnt, sizeof(u128c_t));
    table[1 * 1 + 0] = u192_to_u128c(u192_from_u64(1ULL));
    table[2 * 1 + 0] = u192_to_u128c(u192_from_u64(1ULL));

    for (int r = 3; r <= max_n; ++r) {
        int n_chunks = 64;
        if ((uint32_t)n_chunks > prev_drops_cnt) n_chunks = (int)prev_drops_cnt;
        u192_t fin_sums[64];
        for (int c = 0; c < n_chunks; ++c) fin_sums[c] = u192_zero();

        #pragma omp parallel
        {
            hmap192_t cfin, nfin;
            hmap192_init(&cfin, 1U << 15);
            hmap192_init(&nfin, 1U << 15);

            #pragma omp for schedule(dynamic, 1)
            for (int c = 0; c < n_chunks; ++c) {
                uint32_t beg = (uint32_t)(((uint64_t)c * prev_drops_cnt) / (uint64_t)n_chunks);
                uint32_t end = (uint32_t)(((uint64_t)(c + 1) * prev_drops_cnt) / (uint64_t)n_chunks);
                hmap192_clear(&cfin);

                for (uint32_t od = beg; od < end; ++od) {
                    int old_e2 = 1 + popcnt32(od);
                    int max_s1 = (old_e2 + 1 <= prev_r) ? (old_e2 + 1) : prev_r;
                    for (int old_s1 = 1; old_s1 <= max_s1; ++old_s1) {
                        u128c_t w128 = table[(size_t)old_s1 * prev_drops_cnt + od];
                        if (u128c_is_zero(w128)) continue;
                        u192_t ways = u128c_to_u192(w128);
                        int m1_fin = old_s1 + 1;
                        if (m1_fin <= r - 1) {
                            for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                int m2 = m1_fin - eps1;
                                if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                    uint64_t kf = ((uint64_t)od << 5) | (uint64_t)m2;
                                    hmap192_add(&cfin, kf, ways);
                                }
                            }
                        }
                    }
                }

                for (int u = 3; u < r; ++u) {
                    int rem_old = r - 1 - u;
                    uint32_t low_mask = (1U << rem_old) - 1U;
                    int max_mu = r - u;
                    hmap192_clear(&nfin);
                    for (uint32_t i = 0; i < cfin.count; ++i) {
                        uint32_t sl = cfin.touched[i];
                        uint64_t kf = cfin.keys[sl];
                        u192_t ways = cfin.vals[sl];
                        int m_prev = (int)(kf & 0x1FU);
                        uint32_t next_od = (uint32_t)(kf >> 5) & low_mask;
                        int old_eu = 1 + popcnt32(next_od);
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_mu && mu <= old_eu) {
                                uint64_t nk = ((uint64_t)next_od << 5) | (uint64_t)mu;
                                hmap192_add(&nfin, nk, ways);
                            }
                        }
                    }
                    hmap192_t tmp = cfin; cfin = nfin; nfin = tmp;
                }

                u192_t lsum = u192_zero();
                for (uint32_t i = 0; i < cfin.count; ++i) {
                    u192_add_inplace(&lsum, cfin.vals[cfin.touched[i]]);
                }
                fin_sums[c] = lsum;
            }
            hmap192_free(&cfin);
            hmap192_free(&nfin);
        }

        u192_t s_r = u192_zero();
        for (int c = 0; c < n_chunks; ++c) u192_add_inplace(&s_r, fin_sums[c]);
        out_s[r] = s_r;

        if (r < max_n) {
            uint32_t next_drops_cnt = 1U << (r - 2);
            u128c_t *next_table = (u128c_t *)calloc((size_t)(r + 1) * next_drops_cnt, sizeof(u128c_t));

            if (r < 6) {
                uint32_t r_dim = (uint32_t)(r + 1);
                vhmap128_t cur, nxt;
                vhmap128_init(&cur, 512U, 256U, r_dim);
                vhmap128_init(&nxt, 512U, 256U, r_dim);

                for (uint32_t od = 0; od < prev_drops_cnt; ++od) {
                    int old_e2 = 1 + popcnt32(od);
                    for (int old_s1 = 1; old_s1 <= prev_r; ++old_s1) {
                        u128c_t ways = table[(size_t)old_s1 * prev_drops_cnt + od];
                        if (u128c_is_zero(ways)) continue;
                        int max_m1 = (old_s1 < r - 1) ? old_s1 : (r - 1);
                        for (int m1 = 0; m1 <= max_m1; ++m1) {
                            int new_s1 = old_s1 + 1 - m1;
                            for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                int m2 = m1 - eps1;
                                if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                    int new_e2 = old_e2 + 1 - m2;
                                    uint64_t top = ((uint64_t)new_e2 << (r - 3)) | od;
                                    uint64_t ks = (top << 5) | (uint64_t)m2;
                                    vhmap128_add_single(&cur, ks, (uint32_t)new_s1, ways);
                                }
                            }
                        }
                    }
                }
                if (cur.count > *out_peak_passenger_keys) *out_peak_passenger_keys = cur.count;

                for (int u = 3; u < r; ++u) {
                    int rem_old = r - 1 - u;
                    uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                    int max_mu = r - u;
                    vhmap128_reset_dim(&nxt, r_dim);
                    for (uint32_t i = 0; i < cur.count; ++i) {
                        uint32_t sl = cur.touched[i];
                        uint64_t ks = cur.keys[sl];
                        const u128c_t *vec = &cur.pool[(size_t)cur.vec_idx[sl] * r_dim];
                        int m_prev = (int)(ks & 0x1FU);
                        uint64_t top = ks >> 5;
                        uint32_t next_od = (uint32_t)(top & low_mask);
                        uint64_t new_pref = top >> (rem_old + 1);
                        int new_e2_top = (int)(new_pref >> (u - 3));
                        uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (u - 3)) - 1ULL));
                        int cur_new_e = new_e2_top - popcnt32(nd_so_far);
                        int old_eu = 1 + popcnt32(next_od);
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_mu && mu <= old_eu) {
                                int cand = old_eu + 1 - mu;
                                int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                int nd = cur_new_e - new_eu;
                                uint64_t np = (new_pref << 1) | (uint64_t)nd;
                                uint64_t ntop = (np << rem_old) | next_od;
                                uint64_t nk = (ntop << 5) | (uint64_t)mu;
                                vhmap128_add_vec(&nxt, nk, vec);
                            }
                        }
                    }
                    vhmap128_t tmp = cur; cur = nxt; nxt = tmp;
                    if (cur.count > *out_peak_passenger_keys) *out_peak_passenger_keys = cur.count;
                }

                for (uint32_t i = 0; i < cur.count; ++i) {
                    uint32_t sl = cur.touched[i];
                    uint64_t new_pref = cur.keys[sl] >> 5;
                    const u128c_t *vec = &cur.pool[(size_t)cur.vec_idx[sl] * r_dim];
                    int new_e2_top = (int)(new_pref >> (r - 3));
                    uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (r - 3)) - 1ULL));
                    int cur_new_e = new_e2_top - popcnt32(nd_so_far);
                    int nd = cur_new_e - 1;
                    uint32_t fdrops = (nd_so_far << 1) | (uint32_t)nd;
                    for (uint32_t s1_v = 1U; s1_v < r_dim && s1_v <= (uint32_t)r; ++s1_v) {
                        if (!u128c_is_zero(vec[s1_v])) {
                            u128c_add_inplace(&next_table[(size_t)s1_v * next_drops_cnt + fdrops], vec[s1_v]);
                        }
                    }
                }
                vhmap128_free(&cur);
                vhmap128_free(&nxt);
            } else {
                int num_buckets = (r + 1) * 4;
                uint64_t *b_peaks = (uint64_t *)calloc((size_t)num_buckets, sizeof(uint64_t));
                int rem_u4 = r - 5;
                uint32_t low_mask_u4 = (1U << rem_u4) - 1U;

                #pragma omp parallel
                {
                    vhmap128_t cur, nxt;
                    uint32_t init_cap = (r >= 18) ? (1U << 17) : (1U << 13);
                    uint32_t init_vecs = (r >= 18) ? (1U << 16) : (1U << 12);
                    vhmap128_init(&cur, init_cap, init_vecs, (uint32_t)(r + 2));
                    vhmap128_init(&nxt, init_cap, init_vecs, (uint32_t)(r + 2));

                    #pragma omp for schedule(dynamic, 1)
                    for (int b_id = 0; b_id < num_buckets; ++b_id) {
                        int target_e2 = b_id >> 2;
                        int target_d3 = (b_id >> 1) & 1;
                        int target_d4 = b_id & 1;
                        if (target_e2 < 1 || target_e2 > r - 1) continue;
                        int target_e3 = target_e2 - target_d3;
                        int target_e4 = target_e3 - target_d4;
                        if (target_e4 < 1) continue;

                        uint32_t tight_dim = (uint32_t)(target_e2 + 2);
                        if (tight_dim > (uint32_t)(r + 1)) tight_dim = (uint32_t)(r + 1);

                        vhmap128_reset_dim(&cur, tight_dim);
                        uint64_t np_u4 = ((uint64_t)target_e2 << 2) |
                                         ((uint64_t)target_d3 << 1) | (uint64_t)target_d4;

                        for (uint32_t od = 0; od < prev_drops_cnt; ++od) {
                            int old_e2 = 1 + popcnt32(od);
                            int m2 = old_e2 + 1 - target_e2;
                            if (m2 < 0 || m2 > r - 2 || m2 > old_e2) continue;

                            int old_e3 = old_e2 - (int)((od >> (r - 4)) & 1U);
                            int old_e4 = old_e3 - (int)((od >> (r - 5)) & 1U);
                            uint32_t next_od_u4 = od & low_mask_u4;

                            u128c_t vec_m2[32];
                            bool any_s1 = false;
                            memset(vec_m2, 0, (size_t)tight_dim * sizeof(u128c_t));
                            int max_old_s1 = (old_e2 + 1 <= prev_r) ? (old_e2 + 1) : prev_r;
                            for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                int m1 = m2 + eps1;
                                if (m1 < 0 || m1 > r - 1) continue;
                                int min_old_s1 = (m1 > 1) ? m1 : 1;
                                for (int old_s1 = min_old_s1; old_s1 <= max_old_s1; ++old_s1) {
                                    u128c_t w = table[(size_t)old_s1 * prev_drops_cnt + od];
                                    if (!u128c_is_zero(w)) {
                                        uint32_t new_s1 = (uint32_t)(old_s1 + 1 - m1);
                                        if (__builtin_expect(new_s1 >= tight_dim, 0)) {
                                            fprintf(stderr, "FATAL: tight_dim violated!\n");
                                            abort();
                                        }
                                        u128c_add_inplace(&vec_m2[new_s1], w);
                                        any_s1 = true;
                                    }
                                }
                            }
                            if (!any_s1) continue;

                            for (int eps3 = 0; eps3 <= 1; ++eps3) {
                                int m3 = m2 - eps3;
                                if (m3 < 0 || m3 > r - 3 || m3 > old_e3) continue;
                                int cand3 = old_e3 + 1 - m3;
                                int new_e3 = (cand3 < target_e2) ? cand3 : target_e2;
                                if (new_e3 != target_e3) continue;

                                for (int eps4 = 0; eps4 <= 1; ++eps4) {
                                    int m4 = m3 - eps4;
                                    if (m4 < 0 || m4 > r - 4 || m4 > old_e4) continue;
                                    int cand4 = old_e4 + 1 - m4;
                                    int new_e4 = (cand4 < new_e3) ? cand4 : new_e3;
                                    if (new_e4 != target_e4) continue;

                                    uint64_t top = (np_u4 << rem_u4) | next_od_u4;
                                    uint64_t ks = (top << 5) | (uint64_t)m4;
                                    vhmap128_add_vec(&cur, ks, vec_m2);
                                }
                            }
                        }

                        if (cur.count == 0U) continue;
                        uint64_t lpeak = cur.count;

                        for (int u = 5; u < r; ++u) {
                            int rem_old = r - 1 - u;
                            uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                            int max_mu = r - u;
                            vhmap128_reset_dim(&nxt, tight_dim);
                            for (uint32_t i = 0; i < cur.count; ++i) {
                                uint32_t sl = cur.touched[i];
                                uint64_t ks = cur.keys[sl];
                                const u128c_t *vec = &cur.pool[(size_t)cur.vec_idx[sl] * tight_dim];
                                int m_prev = (int)(ks & 0x1FU);
                                uint64_t top = ks >> 5;
                                uint32_t next_od = (uint32_t)(top & low_mask);
                                uint64_t new_pref = top >> (rem_old + 1);
                                int new_e2_top = (int)(new_pref >> (u - 3));
                                uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (u - 3)) - 1ULL));
                                int cur_new_e = new_e2_top - popcnt32(nd_so_far);
                                int old_eu = 1 + popcnt32(next_od);
                                for (int eps = 0; eps <= 1; ++eps) {
                                    int mu = m_prev - eps;
                                    if (mu >= 0 && mu <= max_mu && mu <= old_eu) {
                                        int cand = old_eu + 1 - mu;
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int nd = cur_new_e - new_eu;
                                        uint64_t np = (new_pref << 1) | (uint64_t)nd;
                                        uint64_t ntop = (np << rem_old) | next_od;
                                        uint64_t nk = (ntop << 5) | (uint64_t)mu;
                                        vhmap128_add_vec(&nxt, nk, vec);
                                    }
                                }
                            }
                            vhmap128_t tmp = cur; cur = nxt; nxt = tmp;
                            if (cur.count > lpeak) lpeak = cur.count;
                        }
                        b_peaks[b_id] = lpeak;

                        for (uint32_t i = 0; i < cur.count; ++i) {
                            uint32_t sl = cur.touched[i];
                            uint64_t new_pref = cur.keys[sl] >> 5;
                            const u128c_t *vec = &cur.pool[(size_t)cur.vec_idx[sl] * tight_dim];
                            int new_e2_top = (int)(new_pref >> (r - 3));
                            uint32_t nd_so_far = (uint32_t)(new_pref & ((1ULL << (r - 3)) - 1ULL));
                            int cur_new_e = new_e2_top - popcnt32(nd_so_far);
                            int nd = cur_new_e - 1;
                            uint32_t fdrops = (nd_so_far << 1) | (uint32_t)nd;
                            for (uint32_t s1_v = 1U; s1_v < tight_dim; ++s1_v) {
                                if (!u128c_is_zero(vec[s1_v])) {
                                    u128c_add_inplace(&next_table[(size_t)s1_v * next_drops_cnt + fdrops], vec[s1_v]);
                                }
                            }
                        }
                    }

                    vhmap128_free(&cur);
                    vhmap128_free(&nxt);
                }

                uint64_t sum_p = 0ULL;
                for (int b = 0; b < num_buckets; ++b) sum_p += b_peaks[b];
                if (sum_p > *out_peak_passenger_keys) *out_peak_passenger_keys = sum_p;
                free(b_peaks);
            }

            free(table);
            table = next_table;
            prev_r = r;
            prev_drops_cnt = next_drops_cnt;
        } else {
            free(table);
            table = NULL;
        }
    }
}

/* =========================================================================
 * SINGLE-PASS PAIRED DUAL-PRIME UNFACTORED CRT ENGINE (MOD1 & MOD2 AT ONCE)
 * ========================================================================= */
typedef struct {
    uint32_t st;
    mod2_t   ways;
} mod2_state_t;

static void crt_solve_bp_mod2(
    int max_n,
    mod2_t *out_b_mod,
    mod2_t *out_p_mod
) {
    mod2_t one = {1ULL, 1ULL};
    mod2_t zero = {0ULL, 0ULL};
    out_b_mod[0] = one;
    out_b_mod[1] = one;

    size_t n_states = 2U;
    mod2_state_t *states = (mod2_state_t *)malloc(n_states * sizeof(mod2_state_t));
    states[0].st = 0U; states[0].ways = one;
    states[1].st = 1U; states[1].ways = one;

    for (int r = 2; r <= max_n; ++r) {
        uint32_t mask_old = (1U << (r - 2)) - 1U;
        if (r == max_n) {
            int n_chunks = 64;
            if ((size_t)n_chunks > n_states) n_chunks = (int)n_states;
            mod2_t csums[64];
            for (int c = 0; c < n_chunks; ++c) csums[c] = zero;

            #pragma omp parallel
            {
                hmapmod2_t cur, nxt;
                hmapmod2_init(&cur, 1U << 16);
                hmapmod2_init(&nxt, 1U << 16);

                #pragma omp for schedule(dynamic, 1)
                for (int c = 0; c < n_chunks; ++c) {
                    size_t beg = ((size_t)c * n_states) / (size_t)n_chunks;
                    size_t end = ((size_t)(c + 1) * n_states) / (size_t)n_chunks;
                    hmapmod2_clear(&cur);
                    for (size_t i = beg; i < end; ++i) {
                        uint32_t st = states[i].st;
                        uint32_t oe1 = st >> (r - 2);
                        uint32_t od = st & mask_old;
                        uint32_t m1 = oe1 + 1U;
                        if ((int)m1 <= r) {
                            uint64_t k = ((uint64_t)od << 10) | ((uint64_t)oe1 << 5) | m1;
                            hmapmod2_add(&cur, k, states[i].ways);
                        }
                    }
                    for (int u = 2; u < r; ++u) {
                        int rem_old = r - 1 - u;
                        uint32_t low_mask = (1U << rem_old) - 1U;
                        int max_mu = r + 1 - u;
                        hmapmod2_clear(&nxt);
                        for (uint32_t i = 0; i < cur.count; ++i) {
                            uint32_t sl = cur.touched[i];
                            uint64_t k = cur.keys[sl];
                            mod2_t w = cur.vals[sl];
                            int m_prev = (int)(k & 0x1FU);
                            int coe = (int)((k >> 5) & 0x1FU);
                            uint32_t od = (uint32_t)(k >> 10);
                            int oeu = coe - (int)((od >> rem_old) & 1U);
                            uint32_t nod = od & low_mask;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_mu && (oeu + 1 - mu) >= 0) {
                                    uint64_t nk = ((uint64_t)nod << 10) | ((uint64_t)oeu << 5) | (uint64_t)mu;
                                    hmapmod2_add(&nxt, nk, w);
                                }
                            }
                        }
                        hmapmod2_t tmp = cur; cur = nxt; nxt = tmp;
                    }
                    mod2_t ls = zero;
                    for (uint32_t i = 0; i < cur.count; ++i) {
                        uint32_t sl = cur.touched[i];
                        int m_prev = (int)(cur.keys[sl] & 0x1FU);
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mr = m_prev - eps;
                            if (mr >= 0 && mr <= 1) ls = mod2_add(ls, cur.vals[sl]);
                        }
                    }
                    csums[c] = ls;
                }
                hmapmod2_free(&cur);
                hmapmod2_free(&nxt);
            }
            mod2_t tot = zero;
            for (int c = 0; c < n_chunks; ++c) tot = mod2_add(tot, csums[c]);
            out_b_mod[r] = tot;
            free(states);
            states = NULL;
        } else if (r < 5) {
            hmapmod2_t cur, nxt, out_map;
            hmapmod2_init(&cur, 1024U);
            hmapmod2_init(&nxt, 1024U);
            hmapmod2_init(&out_map, 1024U);
            for (size_t i = 0; i < n_states; ++i) {
                uint32_t st = states[i].st;
                int oe1 = (int)(st >> (r - 2));
                uint32_t od = st & mask_old;
                int max_m1 = (oe1 + 1 < r) ? (oe1 + 1) : r;
                for (int m1 = 0; m1 <= max_m1; ++m1) {
                    int ne1 = oe1 + 1 - m1;
                    uint64_t top = ((uint64_t)ne1 << (r - 2)) | od;
                    uint64_t k = (top << 15) | ((uint64_t)ne1 << 10) | ((uint64_t)oe1 << 5) | (uint64_t)m1;
                    hmapmod2_add(&cur, k, states[i].ways);
                }
            }
            for (int u = 2; u < r; ++u) {
                int rem_old = r - 1 - u;
                uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                uint64_t old_mask = (1ULL << (rem_old + 1)) - 1ULL;
                int max_mu = r + 1 - u;
                hmapmod2_clear(&nxt);
                for (uint32_t i = 0; i < cur.count; ++i) {
                    uint32_t sl = cur.touched[i];
                    uint64_t k = cur.keys[sl];
                    mod2_t w = cur.vals[sl];
                    int m_prev = (int)(k & 0x1FU);
                    int coe = (int)((k >> 5) & 0x1FU);
                    int cne = (int)((k >> 10) & 0x1FU);
                    uint64_t top = k >> 15;
                    uint64_t od = top & old_mask;
                    uint64_t npref = top >> (rem_old + 1);
                    int oeu = coe - (int)((od >> rem_old) & 1ULL);
                    uint64_t nod = od & low_mask;
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mu = m_prev - eps;
                        if (mu >= 0 && mu <= max_mu) {
                            int cand = oeu + 1 - mu;
                            if (cand >= 0) {
                                int neu = (cand < cne) ? cand : cne;
                                int nd = cne - neu;
                                uint64_t ntop = (((npref << 1) | (uint64_t)nd) << rem_old) | nod;
                                uint64_t nk = (ntop << 15) | ((uint64_t)neu << 10) | ((uint64_t)oeu << 5) | (uint64_t)mu;
                                hmapmod2_add(&nxt, nk, w);
                            }
                        }
                    }
                }
                hmapmod2_t tmp = cur; cur = nxt; nxt = tmp;
            }
            mod2_t br = zero;
            for (uint32_t i = 0; i < cur.count; ++i) {
                uint32_t sl = cur.touched[i];
                uint64_t k = cur.keys[sl];
                mod2_t w = cur.vals[sl];
                int m_prev = (int)(k & 0x1FU);
                int cne = (int)((k >> 10) & 0x1FU);
                uint64_t npref = k >> 15;
                for (int eps = 0; eps <= 1; ++eps) {
                    int mr = m_prev - eps;
                    if (mr >= 0 && mr <= 1) {
                        int cand = 1 - mr;
                        int ner = (cand < cne) ? cand : cne;
                        uint64_t fst = (npref << 1) | (uint64_t)(cne - ner);
                        hmapmod2_add(&out_map, fst, w);
                        if ((fst >> (r - 1)) == 0ULL) br = mod2_add(br, w);
                    }
                }
            }
            out_b_mod[r] = br;
            free(states);
            n_states = out_map.count;
            states = (mod2_state_t *)malloc(n_states * sizeof(mod2_state_t));
            for (uint32_t i = 0; i < out_map.count; ++i) {
                uint32_t sl = out_map.touched[i];
                states[i].st = (uint32_t)out_map.keys[sl];
                states[i].ways = out_map.vals[sl];
            }
            hmapmod2_free(&cur); hmapmod2_free(&nxt); hmapmod2_free(&out_map);
        } else {
            int num_buckets = (r + 1) * 4;
            mod2_state_t **b_outs = (mod2_state_t **)calloc((size_t)num_buckets, sizeof(mod2_state_t *));
            size_t *b_sizes = (size_t *)calloc((size_t)num_buckets, sizeof(size_t));
            mod2_t *b_sums = (mod2_t *)calloc((size_t)num_buckets, sizeof(mod2_t));
            int rem_u3 = r - 4;
            uint64_t low_mask_u3 = (1ULL << rem_u3) - 1ULL;

            #pragma omp parallel
            {
                hmapmod2_t cur, nxt, out_map;
                uint32_t icap = (r >= 18) ? (1U << 19) : (1U << 14);
                hmapmod2_init(&cur, icap);
                hmapmod2_init(&nxt, icap);
                hmapmod2_init(&out_map, (r >= 18) ? (1U << 16) : (1U << 12));

                #pragma omp for schedule(dynamic, 1)
                for (int b_id = 0; b_id < num_buckets; ++b_id) {
                    int te1 = b_id >> 2;
                    int td1 = (b_id >> 1) & 1;
                    int td2 = b_id & 1;
                    int te2 = te1 - td1;
                    int te3 = te2 - td2;
                    if (te3 < 0) continue;

                    hmapmod2_clear(&cur);
                    uint64_t np_u3 = ((uint64_t)te1 << 2) | ((uint64_t)td1 << 1) | (uint64_t)td2;
                    for (size_t i = 0; i < n_states; ++i) {
                        uint32_t st = states[i].st;
                        int oe1 = (int)(st >> (r - 2));
                        int m1 = oe1 + 1 - te1;
                        if (m1 < 0 || m1 > r) continue;
                        uint32_t od = st & mask_old;
                        int oe2 = oe1 - (int)((od >> (r - 3)) & 1U);
                        int oe3 = oe2 - (int)((od >> (r - 4)) & 1U);
                        uint64_t nod = od & low_mask_u3;
                        for (int eps2 = 0; eps2 <= 1; ++eps2) {
                            int m2 = m1 - eps2;
                            if (m2 < 0 || m2 > r - 1) continue;
                            int c2 = oe2 + 1 - m2;
                            if (c2 < 0 || ((c2 < te1) ? c2 : te1) != te2) continue;
                            for (int eps3 = 0; eps3 <= 1; ++eps3) {
                                int m3 = m2 - eps3;
                                if (m3 < 0 || m3 > r - 2) continue;
                                int c3 = oe3 + 1 - m3;
                                if (c3 < 0 || ((c3 < te2) ? c3 : te2) != te3) continue;
                                uint64_t top = (np_u3 << rem_u3) | nod;
                                uint64_t k = (top << 15) | ((uint64_t)te3 << 10) | ((uint64_t)oe3 << 5) | (uint64_t)m3;
                                hmapmod2_add(&cur, k, states[i].ways);
                            }
                        }
                    }
                    if (cur.count == 0U) continue;

                    for (int u = 4; u < r; ++u) {
                        int rem_old = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old + 1)) - 1ULL;
                        int max_mu = r + 1 - u;
                        hmapmod2_clear(&nxt);
                        for (uint32_t i = 0; i < cur.count; ++i) {
                            uint32_t sl = cur.touched[i];
                            uint64_t k = cur.keys[sl];
                            mod2_t w = cur.vals[sl];
                            int m_prev = (int)(k & 0x1FU);
                            int coe = (int)((k >> 5) & 0x1FU);
                            int cne = (int)((k >> 10) & 0x1FU);
                            uint64_t top = k >> 15;
                            uint64_t od = top & old_mask;
                            uint64_t npref = top >> (rem_old + 1);
                            int oeu = coe - (int)((od >> rem_old) & 1ULL);
                            uint64_t nod = od & low_mask;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_mu) {
                                    int cand = oeu + 1 - mu;
                                    if (cand >= 0) {
                                        int neu = (cand < cne) ? cand : cne;
                                        int nd = cne - neu;
                                        uint64_t ntop = (((npref << 1) | (uint64_t)nd) << rem_old) | nod;
                                        uint64_t nk = (ntop << 15) | ((uint64_t)neu << 10) | ((uint64_t)oeu << 5) | (uint64_t)mu;
                                        hmapmod2_add(&nxt, nk, w);
                                    }
                                }
                            }
                        }
                        hmapmod2_t tmp = cur; cur = nxt; nxt = tmp;
                    }

                    hmapmod2_clear(&out_map);
                    mod2_t lbr = zero;
                    for (uint32_t i = 0; i < cur.count; ++i) {
                        uint32_t sl = cur.touched[i];
                        uint64_t k = cur.keys[sl];
                        mod2_t w = cur.vals[sl];
                        int m_prev = (int)(k & 0x1FU);
                        int cne = (int)((k >> 10) & 0x1FU);
                        uint64_t npref = k >> 15;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mr = m_prev - eps;
                            if (mr >= 0 && mr <= 1) {
                                int cand = 1 - mr;
                                int ner = (cand < cne) ? cand : cne;
                                uint64_t fst = (npref << 1) | (uint64_t)(cne - ner);
                                hmapmod2_add(&out_map, fst, w);
                                if ((fst >> (r - 1)) == 0ULL) lbr = mod2_add(lbr, w);
                            }
                        }
                    }
                    b_sums[b_id] = lbr;
                    b_sizes[b_id] = out_map.count;
                    if (out_map.count > 0U) {
                        mod2_state_t *arr = (mod2_state_t *)malloc(out_map.count * sizeof(mod2_state_t));
                        for (uint32_t i = 0; i < out_map.count; ++i) {
                            uint32_t sl = out_map.touched[i];
                            arr[i].st = (uint32_t)out_map.keys[sl];
                            arr[i].ways = out_map.vals[sl];
                        }
                        b_outs[b_id] = arr;
                    }
                }
                hmapmod2_free(&cur); hmapmod2_free(&nxt); hmapmod2_free(&out_map);
            }

            free(states);
            mod2_t br = zero;
            size_t tot_out = 0U;
            for (int b = 0; b < num_buckets; ++b) {
                br = mod2_add(br, b_sums[b]);
                tot_out += b_sizes[b];
            }
            if (tot_out > (1ULL << r)) {
                fprintf(stderr, "FATAL: CRT B state count > 2^r at r=%d\n", r);
                abort();
            }
            out_b_mod[r] = br;
            n_states = tot_out;
            states = (mod2_state_t *)malloc(n_states * sizeof(mod2_state_t));
            size_t pos = 0U;
            for (int b = 0; b < num_buckets; ++b) {
                if (b_sizes[b] > 0U) {
                    memcpy(&states[pos], b_outs[b], b_sizes[b] * sizeof(mod2_state_t));
                    pos += b_sizes[b];
                    free(b_outs[b]);
                }
            }
            free(b_outs); free(b_sizes); free(b_sums);
        }
    }
    if (states) free(states);

    for (int n = 1; n <= max_n; ++n) {
        mod2_t conv = zero;
        for (int k = 1; k < n; ++k) {
            mod2_t p = {
                mod_mul_u64(out_p_mod[k].r1, out_b_mod[n - k].r1, MOD_PRIME_1),
                mod_mul_u64(out_p_mod[k].r2, out_b_mod[n - k].r2, MOD_PRIME_2)
            };
            conv = mod2_add(conv, p);
        }
        out_p_mod[n].r1 = mod_sub_u64(out_b_mod[n].r1, conv.r1, MOD_PRIME_1);
        out_p_mod[n].r2 = mod_sub_u64(out_b_mod[n].r2, conv.r2, MOD_PRIME_2);
    }
}

static void crt_solve_s_mod2(int max_n, mod2_t *out_s_mod, uint64_t *out_unfactored_peak) {
    mod2_t one = {1ULL, 1ULL};
    mod2_t zero = {0ULL, 0ULL};
    out_s_mod[1] = one;
    if (max_n >= 2) out_s_mod[2] = zero;
    *out_unfactored_peak = 2ULL;
    if (max_n <= 2) return;

    size_t n_states = 2U;
    mod2_state_t *states = (mod2_state_t *)malloc(n_states * sizeof(mod2_state_t));
    states[0].st = (1U << 5) | 1U; states[0].ways = one;
    states[1].st = (2U << 5) | 1U; states[1].ways = one;

    for (int r = 3; r <= max_n; ++r) {
        uint32_t mask_old = (1U << (r - 3)) - 1U;
        int n_chunks = 64;
        if ((size_t)n_chunks > n_states) n_chunks = (int)n_states;
        mod2_t fsums[64];
        for (int c = 0; c < n_chunks; ++c) fsums[c] = zero;

        #pragma omp parallel
        {
            hmapmod2_t cfin, nfin;
            hmapmod2_init(&cfin, 1U << 16);
            hmapmod2_init(&nfin, 1U << 16);

            #pragma omp for schedule(dynamic, 1)
            for (int c = 0; c < n_chunks; ++c) {
                size_t beg = ((size_t)c * n_states) / (size_t)n_chunks;
                size_t end = ((size_t)(c + 1) * n_states) / (size_t)n_chunks;
                hmapmod2_clear(&cfin);
                for (size_t i = beg; i < end; ++i) {
                    uint32_t st = states[i].st;
                    uint32_t od = st & mask_old;
                    uint32_t hdr = st >> (r - 3);
                    int oe2 = (int)(hdr & 0x1FU);
                    int os1 = (int)(hdr >> 5);
                    int m1f = os1 + 1;
                    if (m1f <= r - 1) {
                        for (int eps1 = 0; eps1 <= 1; ++eps1) {
                            int m2 = m1f - eps1;
                            if (m2 >= 0 && m2 <= r - 2 && m2 <= oe2) {
                                uint64_t kf = ((uint64_t)od << 10) | ((uint64_t)oe2 << 5) | (uint64_t)m2;
                                hmapmod2_add(&cfin, kf, states[i].ways);
                            }
                        }
                    }
                }
                for (int u = 3; u < r; ++u) {
                    int rem_old = r - 1 - u;
                    uint32_t low_mask = (1U << rem_old) - 1U;
                    int max_mu = r - u;
                    hmapmod2_clear(&nfin);
                    for (uint32_t i = 0; i < cfin.count; ++i) {
                        uint32_t sl = cfin.touched[i];
                        uint64_t kf = cfin.keys[sl];
                        mod2_t w = cfin.vals[sl];
                        int m_prev = (int)(kf & 0x1FU);
                        int coe = (int)((kf >> 5) & 0x1FU);
                        uint32_t od = (uint32_t)(kf >> 10);
                        int oeu = coe - (int)((od >> rem_old) & 1U);
                        uint32_t nod = od & low_mask;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_mu && mu <= oeu) {
                                uint64_t nk = ((uint64_t)nod << 10) | ((uint64_t)oeu << 5) | (uint64_t)mu;
                                hmapmod2_add(&nfin, nk, w);
                            }
                        }
                    }
                    hmapmod2_t tmp = cfin; cfin = nfin; nfin = tmp;
                }
                mod2_t ls = zero;
                for (uint32_t i = 0; i < cfin.count; ++i) {
                    ls = mod2_add(ls, cfin.vals[cfin.touched[i]]);
                }
                fsums[c] = ls;
            }
            hmapmod2_free(&cfin); hmapmod2_free(&nfin);
        }

        mod2_t sr = zero;
        for (int c = 0; c < n_chunks; ++c) sr = mod2_add(sr, fsums[c]);
        out_s_mod[r] = sr;

        if (r < max_n) {
            if (r < 6) {
                hmapmod2_t cstr, nstr, out_map;
                hmapmod2_init(&cstr, 1024U);
                hmapmod2_init(&nstr, 1024U);
                hmapmod2_init(&out_map, 1024U);
                for (size_t i = 0; i < n_states; ++i) {
                    uint32_t st = states[i].st;
                    uint32_t od = st & mask_old;
                    uint32_t hdr = st >> (r - 3);
                    int oe2 = (int)(hdr & 0x1FU);
                    int os1 = (int)(hdr >> 5);
                    int max_m1 = (os1 < r - 1) ? os1 : (r - 1);
                    for (int m1 = 0; m1 <= max_m1; ++m1) {
                        int ns1 = os1 + 1 - m1;
                        for (int eps1 = 0; eps1 <= 1; ++eps1) {
                            int m2 = m1 - eps1;
                            if (m2 >= 0 && m2 <= r - 2 && m2 <= oe2) {
                                int ne2 = oe2 + 1 - m2;
                                uint64_t top = ((((uint64_t)ns1 << 5) | (uint64_t)ne2) << (r - 3)) | od;
                                uint64_t ks = (top << 15) | ((uint64_t)ne2 << 10) | ((uint64_t)oe2 << 5) | (uint64_t)m2;
                                hmapmod2_add(&cstr, ks, states[i].ways);
                            }
                        }
                    }
                }
                if (cstr.count > *out_unfactored_peak) *out_unfactored_peak = cstr.count;
                for (int u = 3; u < r; ++u) {
                    int rem_old = r - 1 - u;
                    uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                    uint64_t old_mask = (1ULL << (rem_old + 1)) - 1ULL;
                    int max_mu = r - u;
                    hmapmod2_clear(&nstr);
                    for (uint32_t i = 0; i < cstr.count; ++i) {
                        uint32_t sl = cstr.touched[i];
                        uint64_t ks = cstr.keys[sl];
                        mod2_t w = cstr.vals[sl];
                        int m_prev = (int)(ks & 0x1FU);
                        int coe = (int)((ks >> 5) & 0x1FU);
                        int cne = (int)((ks >> 10) & 0x1FU);
                        uint64_t top = ks >> 15;
                        uint64_t od = top & old_mask;
                        uint64_t npref = top >> (rem_old + 1);
                        int oeu = coe - (int)((od >> rem_old) & 1ULL);
                        uint64_t nod = od & low_mask;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_mu && mu <= oeu) {
                                int cand = oeu + 1 - mu;
                                int neu = (cand < cne) ? cand : cne;
                                int nd = cne - neu;
                                uint64_t ntop = (((npref << 1) | (uint64_t)nd) << rem_old) | nod;
                                uint64_t nk = (ntop << 15) | ((uint64_t)neu << 10) | ((uint64_t)oeu << 5) | (uint64_t)mu;
                                hmapmod2_add(&nstr, nk, w);
                            }
                        }
                    }
                    hmapmod2_t tmp = cstr; cstr = nstr; nstr = tmp;
                    if (cstr.count > *out_unfactored_peak) *out_unfactored_peak = cstr.count;
                }
                for (uint32_t i = 0; i < cstr.count; ++i) {
                    uint32_t sl = cstr.touched[i];
                    uint64_t ks = cstr.keys[sl];
                    int cne = (int)((ks >> 10) & 0x1FU);
                    uint64_t npref = ks >> 15;
                    uint64_t fst = (npref << 1) | (uint64_t)(cne - 1);
                    hmapmod2_add(&out_map, fst, cstr.vals[sl]);
                }
                free(states);
                n_states = out_map.count;
                states = (mod2_state_t *)malloc(n_states * sizeof(mod2_state_t));
                for (uint32_t i = 0; i < out_map.count; ++i) {
                    uint32_t sl = out_map.touched[i];
                    states[i].st = (uint32_t)out_map.keys[sl];
                    states[i].ways = out_map.vals[sl];
                }
                hmapmod2_free(&cstr); hmapmod2_free(&nstr); hmapmod2_free(&out_map);
            } else {
                int stride_e2 = r + 1;
                int num_buckets = (r + 1) * stride_e2;
                mod2_state_t **b_outs = (mod2_state_t **)calloc((size_t)num_buckets, sizeof(mod2_state_t *));
                size_t *b_sizes = (size_t *)calloc((size_t)num_buckets, sizeof(size_t));
                uint64_t *b_peaks = (uint64_t *)calloc((size_t)num_buckets, sizeof(uint64_t));

                #pragma omp parallel
                {
                    hmapmod2_t cstr, nstr, out_map;
                    uint32_t icap = (r >= 18) ? (1U << 18) : (1U << 13);
                    hmapmod2_init(&cstr, icap);
                    hmapmod2_init(&nstr, icap);
                    hmapmod2_init(&out_map, (r >= 18) ? (1U << 16) : (1U << 12));

                    #pragma omp for schedule(dynamic, 1)
                    for (int b_id = 0; b_id < num_buckets; ++b_id) {
                        int ts1 = b_id / stride_e2;
                        int te2 = b_id % stride_e2;
                        if (ts1 < 1 || te2 < 1 || ts1 > te2 + 1) continue;

                        hmapmod2_clear(&cstr);
                        uint64_t hdr_new = ((uint64_t)ts1 << 5) | (uint64_t)te2;
                        for (size_t i = 0; i < n_states; ++i) {
                            uint32_t st = states[i].st;
                            uint32_t hdr = st >> (r - 3);
                            int oe2 = (int)(hdr & 0x1FU);
                            int m2 = oe2 + 1 - te2;
                            if (m2 < 0 || m2 > r - 2 || m2 > oe2) continue;
                            int os1 = (int)(hdr >> 5);
                            int m1 = os1 + 1 - ts1;
                            if (m1 < 0 || m1 > r - 1 || m1 > os1) continue;
                            int diff = m1 - m2;
                            if (diff != 0 && diff != 1) continue;
                            uint32_t od = st & mask_old;
                            uint64_t top = (hdr_new << (r - 3)) | od;
                            uint64_t ks = (top << 15) | ((uint64_t)te2 << 10) | ((uint64_t)oe2 << 5) | (uint64_t)m2;
                            hmapmod2_add(&cstr, ks, states[i].ways);
                        }
                        if (cstr.count == 0U) continue;
                        uint64_t lpeak = cstr.count;

                        for (int u = 3; u < r; ++u) {
                            int rem_old = r - 1 - u;
                            uint64_t low_mask = (1ULL << rem_old) - 1ULL;
                            uint64_t old_mask = (1ULL << (rem_old + 1)) - 1ULL;
                            int max_mu = r - u;
                            hmapmod2_clear(&nstr);
                            for (uint32_t i = 0; i < cstr.count; ++i) {
                                uint32_t sl = cstr.touched[i];
                                uint64_t ks = cstr.keys[sl];
                                mod2_t w = cstr.vals[sl];
                                int m_prev = (int)(ks & 0x1FU);
                                int coe = (int)((ks >> 5) & 0x1FU);
                                int cne = (int)((ks >> 10) & 0x1FU);
                                uint64_t top = ks >> 15;
                                uint64_t od = top & old_mask;
                                uint64_t npref = top >> (rem_old + 1);
                                int oeu = coe - (int)((od >> rem_old) & 1ULL);
                                uint64_t nod = od & low_mask;
                                for (int eps = 0; eps <= 1; ++eps) {
                                    int mu = m_prev - eps;
                                    if (mu >= 0 && mu <= max_mu && mu <= oeu) {
                                        int cand = oeu + 1 - mu;
                                        int neu = (cand < cne) ? cand : cne;
                                        int nd = cne - neu;
                                        uint64_t ntop = (((npref << 1) | (uint64_t)nd) << rem_old) | nod;
                                        uint64_t nk = (ntop << 15) | ((uint64_t)neu << 10) | ((uint64_t)oeu << 5) | (uint64_t)mu;
                                        hmapmod2_add(&nstr, nk, w);
                                    }
                                }
                            }
                            hmapmod2_t tmp = cstr; cstr = nstr; nstr = tmp;
                            if (cstr.count > lpeak) lpeak = cstr.count;
                        }
                        b_peaks[b_id] = lpeak;

                        hmapmod2_clear(&out_map);
                        for (uint32_t i = 0; i < cstr.count; ++i) {
                            uint32_t sl = cstr.touched[i];
                            uint64_t ks = cstr.keys[sl];
                            int cne = (int)((ks >> 10) & 0x1FU);
                            uint64_t npref = ks >> 15;
                            uint64_t fst = (npref << 1) | (uint64_t)(cne - 1);
                            hmapmod2_add(&out_map, fst, cstr.vals[sl]);
                        }
                        b_sizes[b_id] = out_map.count;
                        if (out_map.count > 0U) {
                            mod2_state_t *arr = (mod2_state_t *)malloc(out_map.count * sizeof(mod2_state_t));
                            for (uint32_t i = 0; i < out_map.count; ++i) {
                                uint32_t sl = out_map.touched[i];
                                arr[i].st = (uint32_t)out_map.keys[sl];
                                arr[i].ways = out_map.vals[sl];
                            }
                            b_outs[b_id] = arr;
                        }
                    }
                    hmapmod2_free(&cstr); hmapmod2_free(&nstr); hmapmod2_free(&out_map);
                }

                free(states);
                size_t tot_out = 0U;
                uint64_t sp = 0ULL;
                for (int b = 0; b < num_buckets; ++b) {
                    tot_out += b_sizes[b];
                    sp += b_peaks[b];
                }
                if (sp > *out_unfactored_peak) *out_unfactored_peak = sp;
                uint64_t expected_a045623 = (uint64_t)(r + 2) * (1ULL << (r - 3));
                if (tot_out > expected_a045623) {
                    fprintf(stderr, "FATAL: CRT S state count > A045623 at r=%d\n", r);
                    abort();
                }
                n_states = tot_out;
                states = (mod2_state_t *)malloc(n_states * sizeof(mod2_state_t));
                size_t pos = 0U;
                for (int b = 0; b < num_buckets; ++b) {
                    if (b_sizes[b] > 0U) {
                        memcpy(&states[pos], b_outs[b], b_sizes[b] * sizeof(mod2_state_t));
                        pos += b_sizes[b];
                        free(b_outs[b]);
                    }
                }
                free(b_outs); free(b_sizes); free(b_peaks);
            }
        } else {
            free(states);
            states = NULL;
        }
    }
}

static void write_oeis_bfile_offset(
    const char *path,
    const char *header1,
    const char *header2,
    int start_n,
    int end_n,
    const u192_t *seq
) {
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        fprintf(stderr, "FATAL: cannot open %s for writing\n", path);
        abort();
    }
    fprintf(fp, "# %s\n", header1);
    fprintf(fp, "# %s\n", header2);
    fprintf(fp, "# Generated by OP-K4-PASSENGER-FACTORED-ENVELOPE-V2 (tools/slack_envelope_ps_passenger_n24.c)\n");
    char dec[80];
    for (int n = start_n; n <= end_n; ++n) {
        u192_to_str(seq[n], dec, sizeof(dec));
        fprintf(fp, "%d %s\n", n, dec);
    }
    fclose(fp);
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    int max_n = 24;
    bool verify_crt = false;
    const char *bfile_dir = NULL;
    const char *json_out = NULL;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--max-n") == 0 && i + 1 < argc) {
            max_n = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--verify-crt") == 0) {
            verify_crt = true;
        } else if (strcmp(argv[i], "--bfile-dir") == 0 && i + 1 < argc) {
            bfile_dir = argv[++i];
        } else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) {
            json_out = argv[++i];
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    if (max_n < 2 || max_n > 25) {
        fprintf(stderr, "Invalid --max-n %d (supported: 2..25)\n", max_n);
        return 2;
    }

    double t_start = wall_sec();
    u192_t b_seq[32], p_seq[32], s_seq[32], c_seq[32];
    memset(b_seq, 0, sizeof(b_seq));
    memset(p_seq, 0, sizeof(p_seq));
    memset(s_seq, 0, sizeof(s_seq));
    memset(c_seq, 0, sizeof(c_seq));

    uint64_t peak_bp = 0ULL, peak_s_pass = 0ULL, peak_s_unfact = 0ULL;

    double t0 = wall_sec();
    solve_bp_dense(max_n, b_seq, p_seq, &peak_bp);
    double dt_bp = wall_sec() - t0;

    t0 = wall_sec();
    solve_s_passenger(max_n, s_seq, &peak_s_pass);
    double dt_s = wall_sec() - t0;

    c_seq[1] = u192_zero();
    for (int n = 2; n <= max_n - 1; ++n) {
        u192_t acc = u192_zero();
        for (int k = 2; k <= n; ++k) {
            u192_t mult = u192_from_u64((uint64_t)(n - k + 1));
            u192_add_inplace(&acc, u192_mul_exact(mult, s_seq[k + 1]));
        }
        c_seq[n] = acc;
    }

    /* Verify second-difference identity C(n+2) + C(n) == 2*C(n+1) + S(n+3) for all n = 1..max_n-3 */
    for (int n = 1; n <= max_n - 3; ++n) {
        u192_t lhs = c_seq[n + 2];
        u192_add_inplace(&lhs, c_seq[n]);
        u192_t rhs = c_seq[n + 1];
        u192_add_inplace(&rhs, c_seq[n + 1]);
        u192_add_inplace(&rhs, s_seq[n + 3]);
        if (lhs.w0 != rhs.w0 || lhs.w1 != rhs.w1 || lhs.w2 != rhs.w2) {
            fprintf(stderr, "FATAL: Second-difference circuit identity failed at n=%d!\n", n);
            return 1;
        }
    }

    double dt_crt = 0.0;
    if (verify_crt) {
        t0 = wall_sec();
        mod2_t bm[32], pm[32], sm[32];
        memset(bm, 0, sizeof(bm));
        memset(pm, 0, sizeof(pm));
        memset(sm, 0, sizeof(sm));
        crt_solve_bp_mod2(max_n, bm, pm);
        crt_solve_s_mod2(max_n, sm, &peak_s_unfact);
        for (int n = 1; n <= max_n; ++n) {
            if (u192_mod_u64(b_seq[n], MOD_PRIME_1) != bm[n].r1 ||
                u192_mod_u64(b_seq[n], MOD_PRIME_2) != bm[n].r2) {
                fprintf(stderr, "FATAL: CRT B(%d) mismatch!\n", n);
                return 1;
            }
            if (u192_mod_u64(p_seq[n], MOD_PRIME_1) != pm[n].r1 ||
                u192_mod_u64(p_seq[n], MOD_PRIME_2) != pm[n].r2) {
                fprintf(stderr, "FATAL: CRT P(%d) mismatch!\n", n);
                return 1;
            }
            if (u192_mod_u64(s_seq[n], MOD_PRIME_1) != sm[n].r1 ||
                u192_mod_u64(s_seq[n], MOD_PRIME_2) != sm[n].r2) {
                fprintf(stderr, "FATAL: CRT S(%d) mismatch!\n", n);
                return 1;
            }
        }
        dt_crt = wall_sec() - t0;
    }

    if (max_n >= 22) {
        char p22[80], s22[80], b22[80];
        u192_to_str(p_seq[22], p22, sizeof(p22));
        u192_to_str(s_seq[22], s22, sizeof(s22));
        u192_to_str(b_seq[22], b22, sizeof(b22));
        if (strcmp(p22, "15479239680017123939138624777382") != 0 ||
            strcmp(s22, "896070706999801743246753358017") != 0 ||
            strcmp(b22, "15898513738622219628955096449861") != 0) {
            fprintf(stderr, "FATAL: n=22 golden anchor mismatch!\n");
            return 1;
        }
    }

    if (bfile_dir != NULL) {
        char path_buf[1024];
        char h1[256];

        snprintf(path_buf, sizeof(path_buf), "%s/b_OEIS_41517_CB191B_1.txt", bfile_dir);
        snprintf(h1, sizeof(h1), "OEIS-41517-CB191B-1 b-file draft (offset 1, n = 1..%d)", max_n);
        write_oeis_bfile_offset(
            path_buf, h1,
            "Number of cut-connected (straddle-complete) bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}",
            1, max_n, p_seq
        );

        snprintf(path_buf, sizeof(path_buf), "%s/b_OEIS_41517_CB191B_2.txt", bfile_dir);
        snprintf(h1, sizeof(h1), "OEIS-41517-CB191B-2 b-file draft (offset 1, n = 1..%d)", max_n);
        write_oeis_bfile_offset(
            path_buf, h1,
            "Number of Dulmage-Mendelsohn irreducible (proper-tight-free) bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}",
            1, max_n, s_seq
        );

        snprintf(path_buf, sizeof(path_buf), "%s/b_OEIS_20240_715895_2.txt", bfile_dir);
        snprintf(h1, sizeof(h1), "OEIS-20240-715895-2 b-file draft (offset 0, n = 0..%d)", max_n);
        write_oeis_bfile_offset(
            path_buf, h1,
            "Number of bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}",
            0, max_n, b_seq
        );

        snprintf(path_buf, sizeof(path_buf), "%s/b_OEIS_CIRCUITS_TN.txt", bfile_dir);
        snprintf(h1, sizeof(h1), "Interval Transversal Matroid Circuits C(n) b-file draft (offset 1, n = 1..%d)", max_n - 1);
        write_oeis_bfile_offset(
            path_buf, h1,
            "Number of circuits in the transversal matroid of all nonempty subintervals [a, d] of {1..n}",
            1, max_n - 1, c_seq
        );
    }

    double total_sec = wall_sec() - t_start;
    int omp_threads = 1;
#ifdef _OPENMP
    omp_threads = omp_get_max_threads();
#endif

    FILE *out = stdout;
    if (json_out != NULL) {
        out = fopen(json_out, "wb");
        if (!out) {
            fprintf(stderr, "FATAL: cannot open %s\n", json_out);
            return 1;
        }
    }

    double key_reduction_ratio = (peak_s_pass > 0ULL && peak_s_unfact > 0ULL)
        ? ((double)peak_s_unfact / (double)peak_s_pass) : 0.0;

    fprintf(out, "{\n");
    fprintf(out, "  \"status\": \"PASS\",\n");
    fprintf(out, "  \"operators\": [\n");
    fprintf(out, "    \"OP-K4-SLACK-ENVELOPE-AUTOMATON-V1\",\n");
    fprintf(out, "    \"OP-K4-PASSENGER-FACTORED-ENVELOPE-V2\"\n");
    fprintf(out, "  ],\n");
    fprintf(out, "  \"max_n\": %d,\n", max_n);
    fprintf(out, "  \"dual_prime_crt_verified\": %s,\n", verify_crt ? "true" : "false");
    fprintf(out, "  \"crt_primes\": [\"18446744073709551557\", \"18446744073709551533\"],\n");
    fprintf(out, "  \"openmp_max_threads\": %d,\n", omp_threads);
    fprintf(out, "  \"timings_sec\": {\n");
    fprintf(out, "    \"bp_dense_popcount\": %.6f,\n", dt_bp);
    fprintf(out, "    \"s_passenger_factored\": %.6f,\n", dt_s);
    fprintf(out, "    \"paired_dual_prime_unfactored_crt\": %.6f,\n", dt_crt);
    fprintf(out, "    \"total\": %.6f\n", total_sec);
    fprintf(out, "  },\n");
    fprintf(out, "  \"peak_intermediate_keys\": {\n");
    fprintf(out, "    \"bp_dense_popcount\": %" PRIu64 ",\n", peak_bp);
    fprintf(out, "    \"s_passenger_factored\": %" PRIu64 ",\n", peak_s_pass);
    fprintf(out, "    \"s_unfactored_crt\": %" PRIu64 ",\n", peak_s_unfact);
    fprintf(out, "    \"s_key_reduction_ratio\": %.4f\n", key_reduction_ratio);
    fprintf(out, "  },\n");

    char dec[80];
    fprintf(out, "  \"B_0_to_max_n\": [\n");
    for (int n = 0; n <= max_n; ++n) {
        u192_to_str(b_seq[n], dec, sizeof(dec));
        fprintf(out, "    \"%s\"%s\n", dec, (n < max_n) ? "," : "");
    }
    fprintf(out, "  ],\n");

    fprintf(out, "  \"P_1_to_max_n\": [\n");
    for (int n = 1; n <= max_n; ++n) {
        u192_to_str(p_seq[n], dec, sizeof(dec));
        fprintf(out, "    \"%s\"%s\n", dec, (n < max_n) ? "," : "");
    }
    fprintf(out, "  ],\n");

    fprintf(out, "  \"S_1_to_max_n\": [\n");
    for (int n = 1; n <= max_n; ++n) {
        u192_to_str(s_seq[n], dec, sizeof(dec));
        fprintf(out, "    \"%s\"%s\n", dec, (n < max_n) ? "," : "");
    }
    fprintf(out, "  ],\n");

    fprintf(out, "  \"C_1_to_max_n_minus_1\": [\n");
    for (int n = 1; n <= max_n - 1; ++n) {
        u192_to_str(c_seq[n], dec, sizeof(dec));
        fprintf(out, "    \"%s\"%s\n", dec, (n < max_n - 1) ? "," : "");
    }
    fprintf(out, "  ]\n");
    fprintf(out, "}\n");

    if (json_out != NULL) fclose(out);
    return 0;
}
