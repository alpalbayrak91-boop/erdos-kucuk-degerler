/*
 * SPDX-License-Identifier: MIT
 * 2^r Prefix-Minimum Slack-Envelope & A045623 Split-Origin Automaton
 * C11 + OpenMP 16-Shard Touched-Slot Exact Solver for Interval Transversal Matroids:
 *   B(n): bases of the transversal matroid of all nonempty subintervals [a, d] of {1..n}
 *   P(n): cut-connected (straddle-complete) bases (OEIS-41517-CB191B-1)
 *   S(n): Dulmage-Mendelsohn irreducible (proper-tight-free) bases (OEIS-41517-CB191B-2)
 *
 * Uses exact unsigned __int128 arithmetic with explicit overflow abort guards
 * and 16-shard touched-slot open-addressed hash tables (zero dense-table full scans,
 * <=6.25% peak resize overhead, lock-batched OpenMP parallelism).
 */

#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

typedef unsigned __int128 u128;
static const uint64_t EMPTY_KEY = UINT64_MAX;
static const u128 U128_MAX = ~(u128)0;

#define N_SHARDS 16
#define SHARD_MASK (N_SHARDS - 1)
#define BATCH_CAP 512

static inline u128 add_u128_checked(u128 a, u128 b) {
    if (a > U128_MAX - b) {
        fprintf(stderr, "FATAL: u128 addition overflow detected!\n");
        abort();
    }
    return a + b;
}

static inline u128 mul_u128_checked(u128 a, u128 b) {
    if (a != 0 && b > U128_MAX / a) {
        fprintf(stderr, "FATAL: u128 multiplication overflow detected!\n");
        abort();
    }
    return a * b;
}

static void u128_to_str(u128 v, char *buf, size_t buflen) {
    char tmp[64];
    int pos = 0;
    if (v == 0) {
        tmp[pos++] = '0';
    } else {
        while (v > 0) {
            tmp[pos++] = (char)('0' + (unsigned)(v % 10));
            v /= 10;
        }
    }
    if ((size_t)pos + 1 > buflen) {
        fprintf(stderr, "FATAL: buffer too small for u128_to_str\n");
        abort();
    }
    for (int i = 0; i < pos; ++i) {
        buf[i] = tmp[pos - 1 - i];
    }
    buf[pos] = '\0';
}

static inline uint64_t hash64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

typedef struct {
    uint64_t *keys;
    u128 *vals;
    uint32_t *touched;
    size_t cap;
    size_t mask;
    size_t count;
#ifdef _OPENMP
    omp_lock_t lock;
#endif
} ShardHT;

typedef struct {
    ShardHT shards[N_SHARDS];
} ShardedHT;

typedef struct {
    uint64_t k;
    u128 v;
} KV;

typedef struct {
    KV buf[N_SHARDS][BATCH_CAP];
    size_t len[N_SHARDS];
} ThreadBatch;

static void shard_init(ShardHT *ht, size_t cap) {
    ht->cap = cap;
    ht->mask = cap - 1;
    ht->count = 0;
    ht->keys = (uint64_t *)malloc(cap * sizeof(uint64_t));
    ht->vals = (u128 *)malloc(cap * sizeof(u128));
    ht->touched = (uint32_t *)malloc(cap * sizeof(uint32_t));
    if (!ht->keys || !ht->vals || !ht->touched) {
        fprintf(stderr, "FATAL: OOM allocating ShardHT cap=%zu\n", cap);
        abort();
    }
    memset(ht->keys, 0xFF, cap * sizeof(uint64_t));
#ifdef _OPENMP
    omp_init_lock(&ht->lock);
#endif
}

static void shard_free(ShardHT *ht) {
    free(ht->keys);
    free(ht->vals);
    free(ht->touched);
    ht->keys = NULL;
    ht->vals = NULL;
    ht->touched = NULL;
    ht->cap = 0;
    ht->count = 0;
#ifdef _OPENMP
    omp_destroy_lock(&ht->lock);
#endif
}

static void shard_clear_touched(ShardHT *ht) {
    for (size_t i = 0; i < ht->count; ++i) {
        ht->keys[ht->touched[i]] = EMPTY_KEY;
    }
    ht->count = 0;
}

static void shard_grow(ShardHT *ht) {
    size_t new_cap = ht->cap * 2;
    uint64_t *nkeys = (uint64_t *)malloc(new_cap * sizeof(uint64_t));
    u128 *nvals = (u128 *)malloc(new_cap * sizeof(u128));
    uint32_t *ntouched = (uint32_t *)malloc(new_cap * sizeof(uint32_t));
    if (!nkeys || !nvals || !ntouched) {
        fprintf(stderr, "FATAL: OOM growing ShardHT new_cap=%zu\n", new_cap);
        abort();
    }
    memset(nkeys, 0xFF, new_cap * sizeof(uint64_t));
    size_t nmask = new_cap - 1;
    size_t ncount = 0;
    for (size_t i = 0; i < ht->count; ++i) {
        uint32_t idx = ht->touched[i];
        uint64_t k = ht->keys[idx];
        u128 v = ht->vals[idx];
        size_t pos = (size_t)(hash64(k) & nmask);
        while (nkeys[pos] != EMPTY_KEY) {
            pos = (pos + 1) & nmask;
        }
        nkeys[pos] = k;
        nvals[pos] = v;
        ntouched[ncount++] = (uint32_t)pos;
    }
    free(ht->keys);
    free(ht->vals);
    free(ht->touched);
    ht->keys = nkeys;
    ht->vals = nvals;
    ht->touched = ntouched;
    ht->cap = new_cap;
    ht->mask = nmask;
    ht->count = ncount;
}

static inline void shard_add_unlocked(ShardHT *ht, uint64_t k, u128 v) {
    if ((ht->count + 1) * 10 >= ht->cap * 7) {
        shard_grow(ht);
    }
    size_t pos = (size_t)(hash64(k) & ht->mask);
    while (1) {
        uint64_t cur = ht->keys[pos];
        if (cur == k) {
            ht->vals[pos] = add_u128_checked(ht->vals[pos], v);
            return;
        }
        if (cur == EMPTY_KEY) {
            ht->keys[pos] = k;
            ht->vals[pos] = v;
            ht->touched[ht->count++] = (uint32_t)pos;
            return;
        }
        pos = (pos + 1) & ht->mask;
    }
}

static void sht_init(ShardedHT *sht, size_t per_shard_cap) {
    for (int s = 0; s < N_SHARDS; ++s) {
        shard_init(&sht->shards[s], per_shard_cap);
    }
}

static void sht_free(ShardedHT *sht) {
    for (int s = 0; s < N_SHARDS; ++s) {
        shard_free(&sht->shards[s]);
    }
}

static void sht_clear_touched(ShardedHT *sht) {
    #pragma omp parallel for schedule(static)
    for (int s = 0; s < N_SHARDS; ++s) {
        shard_clear_touched(&sht->shards[s]);
    }
}

static size_t sht_count(const ShardedHT *sht) {
    size_t tot = 0;
    for (int s = 0; s < N_SHARDS; ++s) {
        tot += sht->shards[s].count;
    }
    return tot;
}

static inline void sht_add_single(ShardedHT *sht, uint64_t k, u128 v) {
    size_t s = (size_t)((hash64(k) >> 56) & SHARD_MASK);
    shard_add_unlocked(&sht->shards[s], k, v);
}

static inline void batch_flush_shard(ShardedHT *sht, ThreadBatch *tb, int s) {
    size_t n = tb->len[s];
    if (n == 0) return;
    ShardHT *sh = &sht->shards[s];
#ifdef _OPENMP
    omp_set_lock(&sh->lock);
#endif
    for (size_t i = 0; i < n; ++i) {
        shard_add_unlocked(sh, tb->buf[s][i].k, tb->buf[s][i].v);
    }
#ifdef _OPENMP
    omp_unset_lock(&sh->lock);
#endif
    tb->len[s] = 0;
}

static inline void batch_add(ShardedHT *sht, ThreadBatch *tb, uint64_t k, u128 v) {
    int s = (int)((hash64(k) >> 56) & SHARD_MASK);
    size_t idx = tb->len[s];
    tb->buf[s][idx].k = k;
    tb->buf[s][idx].v = v;
    tb->len[s] = idx + 1;
    if (idx + 1 == BATCH_CAP) {
        batch_flush_shard(sht, tb, s);
    }
}

static inline void batch_flush_all(ShardedHT *sht, ThreadBatch *tb) {
    for (int s = 0; s < N_SHARDS; ++s) {
        batch_flush_shard(sht, tb, s);
    }
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void solve_b_and_p(int max_n, u128 *b_out, u128 *p_out, size_t *peak_inner_states) {
    double t0 = now_sec();
    b_out[0] = 1;
    b_out[1] = 1;

    ShardedHT states, cur, nxt;
    sht_init(&states, 1ULL << 10);
    sht_init(&cur, 1ULL << 12);
    sht_init(&nxt, 1ULL << 12);

    sht_add_single(&states, 0ULL, 1);
    sht_add_single(&states, 1ULL, 1);
    *peak_inner_states = 2;

    for (int r = 2; r <= max_n; ++r) {
        double tr0 = now_sec();
        sht_clear_touched(&cur);
        uint64_t mask_old = (1ULL << (r - 2)) - 1ULL;

        #pragma omp parallel
        {
            ThreadBatch *tb = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
            #pragma omp for schedule(dynamic, 1)
            for (int s = 0; s < N_SHARDS; ++s) {
                const ShardHT *sh = &states.shards[s];
                for (size_t i = 0; i < sh->count; ++i) {
                    uint32_t idx = sh->touched[i];
                    uint64_t st = sh->keys[idx];
                    u128 ways = sh->vals[idx];
                    uint64_t old_e1 = st >> (r - 2);
                    uint64_t old_drops = st & mask_old;

                    if (r == max_n) {
                        uint64_t m1 = old_e1 + 1;
                        if (m1 <= (uint64_t)r) {
                            uint64_t k = (old_drops << 10) | (old_e1 << 5) | m1;
                            batch_add(&cur, tb, k, ways);
                        }
                    } else {
                        uint64_t max_m1 = (old_e1 + 1 < (uint64_t)r) ? (old_e1 + 1) : (uint64_t)r;
                        for (uint64_t m1 = 0; m1 <= max_m1; ++m1) {
                            uint64_t new_e1 = old_e1 + 1 - m1;
                            uint64_t top = (new_e1 << (r - 2)) | old_drops;
                            uint64_t k = (top << 15) | (new_e1 << 10) | (old_e1 << 5) | m1;
                            batch_add(&cur, tb, k, ways);
                        }
                    }
                }
            }
            batch_flush_all(&cur, tb);
            free(tb);
        }
        size_t cc = sht_count(&cur);
        if (cc > *peak_inner_states) *peak_inner_states = cc;

        for (int u = 2; u < r; ++u) {
            int rem_old_bits = r - 1 - u;
            uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
            uint64_t max_m_u = (uint64_t)(r + 1 - u);
            uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
            sht_clear_touched(&nxt);

            #pragma omp parallel
            {
                ThreadBatch *tb = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
                #pragma omp for schedule(dynamic, 1)
                for (int s = 0; s < N_SHARDS; ++s) {
                    const ShardHT *sh = &cur.shards[s];
                    if (r == max_n) {
                        for (size_t i = 0; i < sh->count; ++i) {
                            uint32_t idx = sh->touched[i];
                            uint64_t k = sh->keys[idx];
                            u128 ways = sh->vals[idx];
                            uint64_t m_prev = k & 0x1FULL;
                            uint64_t cur_old_e = (k >> 5) & 0x1FULL;
                            uint64_t old_drops = k >> 10;
                            uint64_t drop_bit = (old_drops >> rem_old_bits) & 1ULL;
                            uint64_t next_old_drops = old_drops & low_mask;
                            uint64_t old_eu = cur_old_e - drop_bit;

                            for (uint64_t eps = 0; eps <= 1; ++eps) {
                                if (m_prev < eps) continue;
                                uint64_t mu = m_prev - eps;
                                if (mu <= max_m_u && old_eu + 1 >= mu) {
                                    uint64_t nk = (next_old_drops << 10) | (old_eu << 5) | mu;
                                    batch_add(&nxt, tb, nk, ways);
                                }
                            }
                        }
                    } else {
                        for (size_t i = 0; i < sh->count; ++i) {
                            uint32_t idx = sh->touched[i];
                            uint64_t k = sh->keys[idx];
                            u128 ways = sh->vals[idx];
                            uint64_t m_prev = k & 0x1FULL;
                            uint64_t cur_old_e = (k >> 5) & 0x1FULL;
                            uint64_t cur_new_e = (k >> 10) & 0x1FULL;
                            uint64_t top = k >> 15;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            uint64_t drop_bit = (old_drops >> rem_old_bits) & 1ULL;
                            uint64_t next_old_drops = old_drops & low_mask;
                            uint64_t old_eu = cur_old_e - drop_bit;

                            for (uint64_t eps = 0; eps <= 1; ++eps) {
                                if (m_prev < eps) continue;
                                uint64_t mu = m_prev - eps;
                                if (mu <= max_m_u && old_eu + 1 >= mu) {
                                    uint64_t cand = old_eu + 1 - mu;
                                    uint64_t new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                    uint64_t new_drop = cur_new_e - new_eu;
                                    uint64_t next_prefix = (new_prefix << 1) | new_drop;
                                    uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                    uint64_t nk = (next_top << 15) | (new_eu << 10) | (old_eu << 5) | mu;
                                    batch_add(&nxt, tb, nk, ways);
                                }
                            }
                        }
                    }
                }
                batch_flush_all(&nxt, tb);
                free(tb);
            }
            ShardedHT tmp = cur; cur = nxt; nxt = tmp;
            cc = sht_count(&cur);
            if (cc > *peak_inner_states) *peak_inner_states = cc;
        }

        u128 b_r = 0;
        if (r == max_n) {
            for (int s = 0; s < N_SHARDS; ++s) {
                const ShardHT *sh = &cur.shards[s];
                for (size_t i = 0; i < sh->count; ++i) {
                    uint32_t idx = sh->touched[i];
                    uint64_t k = sh->keys[idx];
                    u128 ways = sh->vals[idx];
                    uint64_t m_prev = k & 0x1FULL;
                    for (uint64_t eps = 0; eps <= 1; ++eps) {
                        if (m_prev < eps) continue;
                        uint64_t mr = m_prev - eps;
                        if (mr <= 1) {
                            b_r = add_u128_checked(b_r, ways);
                        }
                    }
                }
            }
            b_out[r] = b_r;
        } else {
            sht_clear_touched(&states);
            u128 shard_b[N_SHARDS] = {0};
            #pragma omp parallel
            {
                ThreadBatch *tb = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
                #pragma omp for schedule(dynamic, 1)
                for (int s = 0; s < N_SHARDS; ++s) {
                    const ShardHT *sh = &cur.shards[s];
                    u128 loc_b = 0;
                    for (size_t i = 0; i < sh->count; ++i) {
                        uint32_t idx = sh->touched[i];
                        uint64_t k = sh->keys[idx];
                        u128 ways = sh->vals[idx];
                        uint64_t m_prev = k & 0x1FULL;
                        uint64_t cur_new_e = (k >> 10) & 0x1FULL;
                        uint64_t new_prefix = k >> 15;
                        for (uint64_t eps = 0; eps <= 1; ++eps) {
                            if (m_prev < eps) continue;
                            uint64_t mr = m_prev - eps;
                            if (mr <= 1) {
                                uint64_t cand = 1 - mr;
                                uint64_t new_er = (cand < cur_new_e) ? cand : cur_new_e;
                                uint64_t new_drop = cur_new_e - new_er;
                                uint64_t final_st = (new_prefix << 1) | new_drop;
                                batch_add(&states, tb, final_st, ways);
                                if ((final_st >> (r - 1)) == 0) {
                                    loc_b = add_u128_checked(loc_b, ways);
                                }
                            }
                        }
                    }
                    shard_b[s] = loc_b;
                }
                batch_flush_all(&states, tb);
                free(tb);
            }
            for (int s = 0; s < N_SHARDS; ++s) {
                b_r = add_u128_checked(b_r, shard_b[s]);
            }
            b_out[r] = b_r;
        }
        char bbuf[64];
        u128_to_str(b_r, bbuf, sizeof(bbuf));
        fprintf(stderr, "[B/P] r=%2d states=%zu peak_inner=%zu B(r)=%s (%.3fs)\n",
                r, (r == max_n ? 0UL : sht_count(&states)), *peak_inner_states, bbuf, now_sec() - tr0);
    }

    p_out[0] = 0;
    for (int n = 1; n <= max_n; ++n) {
        u128 sub = 0;
        for (int k = 1; k < n; ++k) {
            sub = add_u128_checked(sub, mul_u128_checked(p_out[k], b_out[n - k]));
        }
        if (b_out[n] < sub) {
            fprintf(stderr, "FATAL: P(%d) underflow!\n", n);
            abort();
        }
        p_out[n] = b_out[n] - sub;
    }

    sht_free(&states);
    sht_free(&cur);
    sht_free(&nxt);
    fprintf(stderr, "[B/P] total elapsed: %.3fs\n", now_sec() - t0);
}

static void solve_s(int max_n, u128 *s_out, size_t *peak_inner_states) {
    double t0 = now_sec();
    s_out[0] = 0;
    if (max_n >= 1) s_out[1] = 1;
    if (max_n >= 2) s_out[2] = 0;

    ShardedHT states, cur_fin, nxt_fin, cur_str, nxt_str;
    sht_init(&states, 1ULL << 10);
    sht_init(&cur_fin, 1ULL << 10);
    sht_init(&nxt_fin, 1ULL << 10);
    sht_init(&cur_str, 1ULL << 12);
    sht_init(&nxt_str, 1ULL << 12);

    sht_add_single(&states, (1ULL << 5) | 1ULL, 1);
    sht_add_single(&states, (2ULL << 5) | 1ULL, 1);
    *peak_inner_states = 2;

    for (int r = 3; r <= max_n; ++r) {
        double tr0 = now_sec();
        uint64_t mask_old = (1ULL << (r - 3)) - 1ULL;
        sht_clear_touched(&cur_fin);
        sht_clear_touched(&cur_str);

        #pragma omp parallel
        {
            ThreadBatch *tbf = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
            ThreadBatch *tbs = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
            #pragma omp for schedule(dynamic, 1)
            for (int s = 0; s < N_SHARDS; ++s) {
                const ShardHT *sh = &states.shards[s];
                for (size_t i = 0; i < sh->count; ++i) {
                    uint32_t idx = sh->touched[i];
                    uint64_t st = sh->keys[idx];
                    u128 ways = sh->vals[idx];
                    uint64_t old_drops = st & mask_old;
                    uint64_t hdr = st >> (r - 3);
                    uint64_t old_e2 = hdr & 0x1FULL;
                    uint64_t old_s1 = hdr >> 5;

                    uint64_t m1_fin = old_s1 + 1;
                    if (m1_fin <= (uint64_t)(r - 1)) {
                        for (uint64_t eps1 = 0; eps1 <= 1; ++eps1) {
                            if (m1_fin < eps1) continue;
                            uint64_t m2 = m1_fin - eps1;
                            if (m2 <= (uint64_t)(r - 2) && m2 <= old_e2) {
                                uint64_t kf = (old_drops << 10) | (old_e2 << 5) | m2;
                                batch_add(&cur_fin, tbf, kf, ways);
                            }
                        }
                    }

                    if (r < max_n) {
                        uint64_t max_m1 = (old_s1 < (uint64_t)(r - 1)) ? old_s1 : (uint64_t)(r - 1);
                        for (uint64_t m1 = 0; m1 <= max_m1; ++m1) {
                            uint64_t new_s1 = old_s1 + 1 - m1;
                            for (uint64_t eps1 = 0; eps1 <= 1; ++eps1) {
                                if (m1 < eps1) continue;
                                uint64_t m2 = m1 - eps1;
                                if (m2 <= (uint64_t)(r - 2) && m2 <= old_e2) {
                                    uint64_t new_e2 = old_e2 + 1 - m2;
                                    uint64_t top = (((new_s1 << 5) | new_e2) << (r - 3)) | old_drops;
                                    uint64_t ks = (top << 15) | (new_e2 << 10) | (old_e2 << 5) | m2;
                                    batch_add(&cur_str, tbs, ks, ways);
                                }
                            }
                        }
                    }
                }
            }
            batch_flush_all(&cur_fin, tbf);
            batch_flush_all(&cur_str, tbs);
            free(tbf);
            free(tbs);
        }
        size_t cs = sht_count(&cur_str);
        size_t cf = sht_count(&cur_fin);
        if (cs > *peak_inner_states) *peak_inner_states = cs;
        if (cf > *peak_inner_states) *peak_inner_states = cf;

        for (int u = 3; u < r; ++u) {
            int rem_old_bits = r - 1 - u;
            uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
            uint64_t max_m_u = (uint64_t)(r - u);
            uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;

            sht_clear_touched(&nxt_fin);
            #pragma omp parallel
            {
                ThreadBatch *tbf = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
                #pragma omp for schedule(dynamic, 1)
                for (int s = 0; s < N_SHARDS; ++s) {
                    const ShardHT *sh = &cur_fin.shards[s];
                    for (size_t i = 0; i < sh->count; ++i) {
                        uint32_t idx = sh->touched[i];
                        uint64_t kf = sh->keys[idx];
                        u128 ways = sh->vals[idx];
                        uint64_t m_prev = kf & 0x1FULL;
                        uint64_t cur_old_e = (kf >> 5) & 0x1FULL;
                        uint64_t old_drops = kf >> 10;
                        uint64_t drop_bit = (old_drops >> rem_old_bits) & 1ULL;
                        uint64_t next_old_drops = old_drops & low_mask;
                        uint64_t old_eu = cur_old_e - drop_bit;

                        for (uint64_t eps = 0; eps <= 1; ++eps) {
                            if (m_prev < eps) continue;
                            uint64_t mu = m_prev - eps;
                            if (mu <= max_m_u && mu <= old_eu) {
                                uint64_t nk = (next_old_drops << 10) | (old_eu << 5) | mu;
                                batch_add(&nxt_fin, tbf, nk, ways);
                            }
                        }
                    }
                }
                batch_flush_all(&nxt_fin, tbf);
                free(tbf);
            }
            ShardedHT tmpf = cur_fin; cur_fin = nxt_fin; nxt_fin = tmpf;

            if (r < max_n) {
                sht_clear_touched(&nxt_str);
                #pragma omp parallel
                {
                    ThreadBatch *tbs = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
                    #pragma omp for schedule(dynamic, 1)
                    for (int s = 0; s < N_SHARDS; ++s) {
                        const ShardHT *sh = &cur_str.shards[s];
                        for (size_t i = 0; i < sh->count; ++i) {
                            uint32_t idx = sh->touched[i];
                            uint64_t ks = sh->keys[idx];
                            u128 ways = sh->vals[idx];
                            uint64_t m_prev = ks & 0x1FULL;
                            uint64_t cur_old_e = (ks >> 5) & 0x1FULL;
                            uint64_t cur_new_e = (ks >> 10) & 0x1FULL;
                            uint64_t top = ks >> 15;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            uint64_t drop_bit = (old_drops >> rem_old_bits) & 1ULL;
                            uint64_t next_old_drops = old_drops & low_mask;
                            uint64_t old_eu = cur_old_e - drop_bit;

                            for (uint64_t eps = 0; eps <= 1; ++eps) {
                                if (m_prev < eps) continue;
                                uint64_t mu = m_prev - eps;
                                if (mu <= max_m_u && mu <= old_eu) {
                                    uint64_t cand = old_eu + 1 - mu;
                                    uint64_t new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                    uint64_t new_drop = cur_new_e - new_eu;
                                    uint64_t next_prefix = (new_prefix << 1) | new_drop;
                                    uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                    uint64_t nk = (next_top << 15) | (new_eu << 10) | (old_eu << 5) | mu;
                                    batch_add(&nxt_str, tbs, nk, ways);
                                }
                            }
                        }
                    }
                    batch_flush_all(&nxt_str, tbs);
                    free(tbs);
                }
                ShardedHT tmps = cur_str; cur_str = nxt_str; nxt_str = tmps;
                cs = sht_count(&cur_str);
                if (cs > *peak_inner_states) *peak_inner_states = cs;
            }
        }

        u128 s_r = 0;
        for (int s = 0; s < N_SHARDS; ++s) {
            const ShardHT *sh = &cur_fin.shards[s];
            for (size_t i = 0; i < sh->count; ++i) {
                s_r = add_u128_checked(s_r, sh->vals[sh->touched[i]]);
            }
        }
        s_out[r] = s_r;

        if (r < max_n) {
            sht_clear_touched(&states);
            #pragma omp parallel
            {
                ThreadBatch *tb = (ThreadBatch *)calloc(1, sizeof(ThreadBatch));
                #pragma omp for schedule(dynamic, 1)
                for (int s = 0; s < N_SHARDS; ++s) {
                    const ShardHT *sh = &cur_str.shards[s];
                    for (size_t i = 0; i < sh->count; ++i) {
                        uint32_t idx = sh->touched[i];
                        uint64_t ks = sh->keys[idx];
                        u128 ways = sh->vals[idx];
                        uint64_t cur_new_e = (ks >> 10) & 0x1FULL;
                        uint64_t new_prefix = ks >> 15;
                        uint64_t new_drop = cur_new_e - 1;
                        uint64_t final_st = (new_prefix << 1) | new_drop;
                        batch_add(&states, tb, final_st, ways);
                    }
                }
                batch_flush_all(&states, tb);
                free(tb);
            }
        }
        char sbuf[64];
        u128_to_str(s_r, sbuf, sizeof(sbuf));
        fprintf(stderr, "[S]   r=%2d states=%zu peak_inner=%zu S(r)=%s (%.3fs)\n",
                r, (r == max_n ? 0UL : sht_count(&states)), *peak_inner_states, sbuf, now_sec() - tr0);
    }

    sht_free(&states);
    sht_free(&cur_fin);
    sht_free(&nxt_fin);
    sht_free(&cur_str);
    sht_free(&nxt_str);
    fprintf(stderr, "[S]   total elapsed: %.3fs\n", now_sec() - t0);
}

int main(int argc, char **argv) {
    int max_p = 22;
    int max_s = 22;
    if (argc >= 2) max_p = atoi(argv[1]);
    if (argc >= 3) max_s = atoi(argv[2]);
    if (max_p < 0 || max_p > 24 || max_s < 0 || max_s > 24) {
        fprintf(stderr, "Usage: %s [max_p: 0..24] [max_s: 0..24]\n", argv[0]);
        return 2;
    }

    u128 b_out[32] = {0}, p_out[32] = {0}, s_out[32] = {0};
    size_t peak_p = 0, peak_s = 0;

    if (max_p >= 2) solve_b_and_p(max_p, b_out, p_out, &peak_p);
    if (max_s >= 2) solve_s(max_s, s_out, &peak_s);

    printf("{\n  \"max_p\": %d,\n  \"max_s\": %d,\n  \"peak_inner_p\": %zu,\n  \"peak_inner_s\": %zu,\n",
           max_p, max_s, peak_p, peak_s);
    char buf[64];
    printf("  \"B\": [");
    for (int i = 1; i <= max_p; ++i) {
        u128_to_str(b_out[i], buf, sizeof(buf));
        printf("%s%s", buf, (i == max_p ? "" : ", "));
    }
    printf("],\n  \"P\": [");
    for (int i = 1; i <= max_p; ++i) {
        u128_to_str(p_out[i], buf, sizeof(buf));
        printf("%s%s", buf, (i == max_p ? "" : ", "));
    }
    printf("],\n  \"S\": [");
    for (int i = 1; i <= max_s; ++i) {
        u128_to_str(s_out[i], buf, sizeof(buf));
        printf("%s%s", buf, (i == max_s ? "" : ", "));
    }
    printf("]\n}\n");
    return 0;
}
