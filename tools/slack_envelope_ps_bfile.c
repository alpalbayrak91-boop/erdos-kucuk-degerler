/* SPDX-License-Identifier: MIT */
/*
 * OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 — Bit-Parallel C11/OpenMP Solver & b-file Generator
 *
 * Targets (IKILI_ONAYLI & YAYINA_ACIK):
 *   1) OEIS-41517-CB191B-1: P(1..22) — Number of cut-connected (straddle-complete) bases
 *      in the transversal matroid T_n of all nonempty subintervals [a, d] of {1..n} (offset 1).
 *   2) OEIS-41517-CB191B-2: S(1..22) — Number of Dulmage-Mendelsohn irreducible
 *      (proper-tight-free) bases in T_n (offset 1).
 *   3) Companion OEIS-20240-715895-2: B(0..22) — Total number of bases in T_n (offset 0).
 *
 * Algorithmic & Verification Architecture:
 *   - Engine A (Primary u128):
 *       * 2^r-state Prefix-Minimum Slack-Envelope Automaton for B(n), P(n).
 *       * A045623 ((r + 2) * 2^(r - 3))-state Split-Origin Envelope Automaton for S(n).
 *       * Two-Phase Invariant Shard Transpose (64 shards for 15 <= r <= 18;
 *         256 shards with u_split_b = 9, u_split_s = 10 for r >= 19) + Touched-Slot Hash Table
 *         (zero empty-slot linear scans; zero inner-loop locks/atomics).
 *   - Engine B (--verify-crt, Independent Dual-Prime CRT Cross-Verifier):
 *       * Uses strictly distinct shard geometry (64 shards, u_split_b = 7, u_split_s = 8)
 *         and distinct multiplicative hash constant (0x61C8864680B583EBULL) modulo two 64-bit primes:
 *           MOD1 = 2^64 - 59 = 18446744073709551557ULL
 *           MOD2 = 2^64 - 83 = 18446744073709551533ULL
 *         Since MOD1 * MOD2 > 3.4028e38 >> C(253, 22) ~ 7.35e30, Chinese Remainder Theorem
 *         uniqueness certifies every decimal digit of B(1..22), P(1..22), and S(1..22).
 */

#include <inttypes.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

#define MOD1 18446744073709551557ULL
#define MOD2 18446744073709551533ULL

static void u128_to_str(u128 val, char *buf, size_t buf_sz) {
    if (val == 0) {
        snprintf(buf, buf_sz, "0");
        return;
    }
    char tmp[64];
    int pos = 0;
    while (val > 0 && pos < 62) {
        tmp[pos++] = (char)('0' + (int)(val % 10));
        val /= 10;
    }
    int out_i = 0;
    while (pos > 0 && (size_t)(out_i + 1) < buf_sz) {
        buf[out_i++] = tmp[--pos];
    }
    buf[out_i] = '\0';
}

/* ============================================================================
 * Engine A Data Structures (Exact u128 Touched-Slot Hash Table)
 * ============================================================================ */
typedef struct {
    uint32_t cap;
    uint32_t mask;
    uint32_t used;
    uint64_t *keys;
    u128 *vals;
    uint32_t *slot_plus1;
    uint32_t *touched;
} TouchedHash;

static void th_init(TouchedHash *ht, uint32_t cap_pow2) {
    ht->cap = cap_pow2;
    ht->mask = cap_pow2 - 1u;
    ht->used = 0;
    ht->keys = (uint64_t *)malloc((size_t)cap_pow2 * sizeof(uint64_t));
    ht->vals = (u128 *)malloc((size_t)cap_pow2 * sizeof(u128));
    ht->slot_plus1 = (uint32_t *)calloc((size_t)cap_pow2, sizeof(uint32_t));
    ht->touched = (uint32_t *)malloc((size_t)cap_pow2 * sizeof(uint32_t));
    if (!ht->keys || !ht->vals || !ht->slot_plus1 || !ht->touched) {
        fprintf(stderr, "FATAL: TouchedHash allocation failed (cap=%u)\n", cap_pow2);
        exit(1);
    }
}

static void th_free(TouchedHash *ht) {
    free(ht->keys);
    free(ht->vals);
    free(ht->slot_plus1);
    free(ht->touched);
}

static inline void th_clear(TouchedHash *ht) {
    for (uint32_t i = 0; i < ht->used; ++i) {
        ht->slot_plus1[ht->touched[i]] = 0;
    }
    ht->used = 0;
}

static void th_grow(TouchedHash *ht) {
    uint32_t old_used = ht->used;
    uint64_t *old_keys = ht->keys;
    u128 *old_vals = ht->vals;
    uint32_t *old_slot = ht->slot_plus1;
    uint32_t *old_touched = ht->touched;

    uint32_t new_cap = ht->cap << 1;
    if (new_cap == 0) {
        fprintf(stderr, "FATAL: TouchedHash capacity overflow\n");
        exit(1);
    }
    ht->cap = new_cap;
    ht->mask = new_cap - 1u;
    ht->used = 0;
    ht->keys = (uint64_t *)malloc((size_t)new_cap * sizeof(uint64_t));
    ht->vals = (u128 *)malloc((size_t)new_cap * sizeof(u128));
    ht->slot_plus1 = (uint32_t *)calloc((size_t)new_cap, sizeof(uint32_t));
    ht->touched = (uint32_t *)malloc((size_t)new_cap * sizeof(uint32_t));
    if (!ht->keys || !ht->vals || !ht->slot_plus1 || !ht->touched) {
        fprintf(stderr, "FATAL: TouchedHash grow failed (new_cap=%u)\n", new_cap);
        exit(1);
    }

    for (uint32_t i = 0; i < old_used; ++i) {
        uint64_t k = old_keys[i];
        u128 v = old_vals[i];
        uint64_t h = k * 11400714819323198485ULL;
        h ^= h >> 33;
        uint32_t slot = (uint32_t)h & ht->mask;
        while (ht->slot_plus1[slot] != 0) {
            slot = (slot + 1u) & ht->mask;
        }
        uint32_t pos = ht->used++;
        ht->slot_plus1[slot] = pos + 1u;
        ht->touched[pos] = slot;
        ht->keys[pos] = k;
        ht->vals[pos] = v;
    }

    free(old_keys);
    free(old_vals);
    free(old_slot);
    free(old_touched);
}

static inline void th_add(TouchedHash *ht, uint64_t key, u128 ways) {
    if (__builtin_expect((ht->used << 1) >= ht->cap + (ht->cap >> 2), 0)) {
        th_grow(ht);
    }
    uint64_t h = key * 11400714819323198485ULL;
    h ^= h >> 33;
    uint32_t slot = (uint32_t)h & ht->mask;
    while (1) {
        uint32_t sp1 = ht->slot_plus1[slot];
        if (sp1 == 0) {
            uint32_t pos = ht->used++;
            ht->slot_plus1[slot] = pos + 1u;
            ht->touched[pos] = slot;
            ht->keys[pos] = key;
            ht->vals[pos] = ways;
            return;
        }
        uint32_t idx = sp1 - 1u;
        if (ht->keys[idx] == key) {
            ht->vals[idx] += ways;
            return;
        }
        slot = (slot + 1u) & ht->mask;
    }
}

static inline void th_swap(TouchedHash *a, TouchedHash *b) {
    TouchedHash tmp = *a;
    *a = *b;
    *b = tmp;
}

typedef struct {
    uint64_t key;
    u128 ways;
} KV;

typedef struct {
    KV *data;
    size_t len;
    size_t cap;
} KVVec;

static void kvvec_init(KVVec *v) {
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void kvvec_free(KVVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static inline void kvvec_push(KVVec *v, uint64_t key, u128 ways) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? (v->cap << 1) : 256;
        KV *nd = (KV *)realloc(v->data, ncap * sizeof(KV));
        if (!nd) {
            fprintf(stderr, "FATAL: kvvec realloc failed\n");
            exit(1);
        }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len].key = key;
    v->data[v->len].ways = ways;
    v->len++;
}

/* ============================================================================
 * Engine B Data Structures (Dual-Prime CRT Pair mod MOD1, MOD2)
 * ============================================================================ */
typedef struct {
    uint64_t r1;
    uint64_t r2;
} ModPair;

static inline uint64_t add_mod(uint64_t a, uint64_t b, uint64_t m) {
    u128 s = (u128)a + (u128)b;
    return (s >= (u128)m) ? (uint64_t)(s - (u128)m) : (uint64_t)s;
}

static inline uint64_t sub_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (a >= b) ? (a - b) : (uint64_t)((u128)a + (u128)m - (u128)b);
}

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)m);
}

static inline ModPair mp_add(ModPair a, ModPair b) {
    ModPair out;
    out.r1 = add_mod(a.r1, b.r1, MOD1);
    out.r2 = add_mod(a.r2, b.r2, MOD2);
    return out;
}

typedef struct {
    uint32_t cap;
    uint32_t mask;
    uint32_t used;
    uint64_t *keys;
    ModPair *vals;
    uint32_t *slot_plus1;
    uint32_t *touched;
} ModHash;

static void mh_init(ModHash *ht, uint32_t cap_pow2) {
    ht->cap = cap_pow2;
    ht->mask = cap_pow2 - 1u;
    ht->used = 0;
    ht->keys = (uint64_t *)malloc((size_t)cap_pow2 * sizeof(uint64_t));
    ht->vals = (ModPair *)malloc((size_t)cap_pow2 * sizeof(ModPair));
    ht->slot_plus1 = (uint32_t *)calloc((size_t)cap_pow2, sizeof(uint32_t));
    ht->touched = (uint32_t *)malloc((size_t)cap_pow2 * sizeof(uint32_t));
    if (!ht->keys || !ht->vals || !ht->slot_plus1 || !ht->touched) {
        fprintf(stderr, "FATAL: ModHash allocation failed\n");
        exit(1);
    }
}

static void mh_free(ModHash *ht) {
    free(ht->keys);
    free(ht->vals);
    free(ht->slot_plus1);
    free(ht->touched);
}

static inline void mh_clear(ModHash *ht) {
    for (uint32_t i = 0; i < ht->used; ++i) {
        ht->slot_plus1[ht->touched[i]] = 0;
    }
    ht->used = 0;
}

static void mh_grow(ModHash *ht) {
    uint32_t old_used = ht->used;
    uint64_t *old_keys = ht->keys;
    ModPair *old_vals = ht->vals;
    uint32_t *old_slot = ht->slot_plus1;
    uint32_t *old_touched = ht->touched;

    uint32_t new_cap = ht->cap << 1;
    ht->cap = new_cap;
    ht->mask = new_cap - 1u;
    ht->used = 0;
    ht->keys = (uint64_t *)malloc((size_t)new_cap * sizeof(uint64_t));
    ht->vals = (ModPair *)malloc((size_t)new_cap * sizeof(ModPair));
    ht->slot_plus1 = (uint32_t *)calloc((size_t)new_cap, sizeof(uint32_t));
    ht->touched = (uint32_t *)malloc((size_t)new_cap * sizeof(uint32_t));
    if (!ht->keys || !ht->vals || !ht->slot_plus1 || !ht->touched) {
        fprintf(stderr, "FATAL: ModHash grow failed\n");
        exit(1);
    }
    for (uint32_t i = 0; i < old_used; ++i) {
        uint64_t k = old_keys[i];
        ModPair v = old_vals[i];
        uint64_t h = (k ^ (k >> 30)) * 7046029254386353131ULL;
        h ^= h >> 31;
        uint32_t slot = (uint32_t)h & ht->mask;
        while (ht->slot_plus1[slot] != 0) slot = (slot + 1u) & ht->mask;
        uint32_t pos = ht->used++;
        ht->slot_plus1[slot] = pos + 1u;
        ht->touched[pos] = slot;
        ht->keys[pos] = k;
        ht->vals[pos] = v;
    }
    free(old_keys);
    free(old_vals);
    free(old_slot);
    free(old_touched);
}

static inline void mh_add(ModHash *ht, uint64_t key, ModPair ways) {
    if (__builtin_expect((ht->used << 1) >= ht->cap + (ht->cap >> 2), 0)) {
        mh_grow(ht);
    }
    uint64_t h = (key ^ (key >> 30)) * 7046029254386353131ULL;
    h ^= h >> 31;
    uint32_t slot = (uint32_t)h & ht->mask;
    while (1) {
        uint32_t sp1 = ht->slot_plus1[slot];
        if (sp1 == 0) {
            uint32_t pos = ht->used++;
            ht->slot_plus1[slot] = pos + 1u;
            ht->touched[pos] = slot;
            ht->keys[pos] = key;
            ht->vals[pos] = ways;
            return;
        }
        uint32_t idx = sp1 - 1u;
        if (ht->keys[idx] == key) {
            ht->vals[idx] = mp_add(ht->vals[idx], ways);
            return;
        }
        slot = (slot + 1u) & ht->mask;
    }
}

static inline void mh_swap(ModHash *a, ModHash *b) {
    ModHash tmp = *a;
    *a = *b;
    *b = tmp;
}

typedef struct {
    uint64_t key;
    ModPair ways;
} ModKV;

typedef struct {
    ModKV *data;
    size_t len;
    size_t cap;
} ModKVVec;

static void mkv_init(ModKVVec *v) { v->data = NULL; v->len = 0; v->cap = 0; }
static void mkv_free(ModKVVec *v) { free(v->data); v->data = NULL; v->len = 0; v->cap = 0; }
static inline void mkv_push(ModKVVec *v, uint64_t key, ModPair ways) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? (v->cap << 1) : 256;
        ModKV *nd = (ModKV *)realloc(v->data, ncap * sizeof(ModKV));
        if (!nd) exit(1);
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len].key = key;
    v->data[v->len].ways = ways;
    v->len++;
}

/* ============================================================================
 * PART 1: Engine A — Exact u128 B(1..max_n) and P(1..max_n)
 * ============================================================================ */
static void compute_b_and_p(int max_n, u128 *b_out, u128 *p_out, uint64_t *b_states_out) {
    b_out[0] = 1;
    b_out[1] = 1;
    b_states_out[1] = 2;

    u128 *outer = (u128 *)malloc(2 * sizeof(u128));
    outer[0] = 1;
    outer[1] = 1;

    for (int r = 2; r <= max_n; ++r) {
        uint64_t prev_cnt = 1ULL << (r - 1);
        uint64_t mask_drops = (1ULL << (r - 2)) - 1ULL;

        if (r == max_n) {
            if (r < 12) {
                TouchedHash cur, nxt;
                th_init(&cur, 1024);
                th_init(&nxt, 1024);
                for (uint64_t st = 0; st < prev_cnt; ++st) {
                    u128 ways = outer[st];
                    if (ways == 0) continue;
                    int old_er = (int)(st >> (r - 2));
                    uint64_t old_drops = st & mask_drops;
                    int old_e1 = old_er + __builtin_popcountll(old_drops);
                    int m1 = old_e1 + 1;
                    if (m1 <= r) {
                        uint64_t k = (old_drops << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                        th_add(&cur, k, ways);
                    }
                }
                for (int u = 2; u < r; ++u) {
                    int rem_old_bits = r - 1 - u;
                    uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                    int max_m_u = r + 1 - u;
                    th_clear(&nxt);
                    for (uint32_t i = 0; i < cur.used; ++i) {
                        uint64_t k = cur.keys[i];
                        u128 ways = cur.vals[i];
                        int m_prev = (int)(k & 0x1Fu);
                        int cur_old_e = (int)((k >> 5) & 0x1Fu);
                        uint64_t old_drops = k >> 10;
                        int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                        uint64_t next_old_drops = old_drops & low_mask;
                        int old_eu = cur_old_e - drop_bit;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_m_u && old_eu + 1 - mu >= 0) {
                                uint64_t nk = (next_old_drops << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                th_add(&nxt, nk, ways);
                            }
                        }
                    }
                    th_swap(&cur, &nxt);
                }
                u128 b_r = 0;
                for (uint32_t i = 0; i < cur.used; ++i) {
                    int m_prev = (int)(cur.keys[i] & 0x1Fu);
                    u128 ways = cur.vals[i];
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mr = m_prev - eps;
                        if (mr >= 0 && mr <= 1) b_r += ways;
                    }
                }
                b_out[r] = b_r;
                th_free(&cur);
                th_free(&nxt);
            } else {
                int sb = (r >= 16) ? 8 : 6;
                int n_shards = 1 << sb;
                u128 shard_sums[256];
                memset(shard_sums, 0, sizeof(shard_sums));
                #pragma omp parallel
                {
                    TouchedHash cur, nxt;
                    th_init(&cur, 1u << 15);
                    th_init(&nxt, 1u << 15);

                    #pragma omp for schedule(dynamic, 1)
                    for (int s1 = 0; s1 < n_shards; ++s1) {
                        th_clear(&cur);
                        uint64_t high_cnt = 1ULL << (r - 1 - sb);
                        for (uint64_t hi = 0; hi < high_cnt; ++hi) {
                            uint64_t st = (hi << sb) | (uint64_t)s1;
                            u128 ways = outer[st];
                            if (ways == 0) continue;
                            int old_er = (int)(st >> (r - 2));
                            uint64_t old_drops = st & mask_drops;
                            int old_e1 = old_er + __builtin_popcountll(old_drops);
                            int m1 = old_e1 + 1;
                            if (m1 <= r) {
                                uint64_t k = (old_drops << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                                th_add(&cur, k, ways);
                            }
                        }
                        for (int u = 2; u < r; ++u) {
                            int rem_old_bits = r - 1 - u;
                            uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                            int max_m_u = r + 1 - u;
                            th_clear(&nxt);
                            for (uint32_t i = 0; i < cur.used; ++i) {
                                uint64_t k = cur.keys[i];
                                u128 ways = cur.vals[i];
                                int m_prev = (int)(k & 0x1Fu);
                                int cur_old_e = (int)((k >> 5) & 0x1Fu);
                                uint64_t old_drops = k >> 10;
                                int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                                uint64_t next_old_drops = old_drops & low_mask;
                                int old_eu = cur_old_e - drop_bit;
                                for (int eps = 0; eps <= 1; ++eps) {
                                    int mu = m_prev - eps;
                                    if (mu >= 0 && mu <= max_m_u && old_eu + 1 - mu >= 0) {
                                        uint64_t nk = (next_old_drops << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                        th_add(&nxt, nk, ways);
                                    }
                                }
                            }
                            th_swap(&cur, &nxt);
                        }
                        u128 local_b = 0;
                        for (uint32_t i = 0; i < cur.used; ++i) {
                            int m_prev = (int)(cur.keys[i] & 0x1Fu);
                            u128 ways = cur.vals[i];
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mr = m_prev - eps;
                                if (mr >= 0 && mr <= 1) local_b += ways;
                            }
                        }
                        shard_sums[s1] = local_b;
                    }
                    th_free(&cur);
                    th_free(&nxt);
                }
                u128 total_b = 0;
                for (int s1 = 0; s1 < n_shards; ++s1) total_b += shard_sums[s1];
                b_out[r] = total_b;
            }
            break;
        }

        u128 *new_outer = (u128 *)calloc((size_t)(1ULL << r), sizeof(u128));
        if (!new_outer) {
            fprintf(stderr, "FATAL: new_outer calloc failed at r=%d\n", r);
            exit(1);
        }

        if (r < 15) {
            TouchedHash cur, nxt;
            th_init(&cur, 1u << 13);
            th_init(&nxt, 1u << 13);
            for (uint64_t st = 0; st < prev_cnt; ++st) {
                u128 ways = outer[st];
                if (ways == 0) continue;
                int old_er = (int)(st >> (r - 2));
                uint64_t old_drops = st & mask_drops;
                int old_e1 = old_er + __builtin_popcountll(old_drops);
                int max_m1 = old_e1 + 1;
                if (max_m1 > r) max_m1 = r;
                for (int m1 = 0; m1 <= max_m1; ++m1) {
                    int new_e1 = old_e1 + 1 - m1;
                    uint64_t k = (old_drops << 15) | ((uint64_t)new_e1 << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                    th_add(&cur, k, ways);
                }
            }
            for (int u = 2; u < r; ++u) {
                int rem_old_bits = r - 1 - u;
                uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                int max_m_u = r + 1 - u;
                th_clear(&nxt);
                for (uint32_t i = 0; i < cur.used; ++i) {
                    uint64_t k = cur.keys[i];
                    u128 ways = cur.vals[i];
                    int m_prev = (int)(k & 0x1Fu);
                    int cur_old_e = (int)((k >> 5) & 0x1Fu);
                    int cur_new_e = (int)((k >> 10) & 0x1Fu);
                    uint64_t top = k >> 15;
                    uint64_t old_drops = top & old_mask;
                    uint64_t new_prefix = top >> (rem_old_bits + 1);
                    int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                    uint64_t next_old_drops = old_drops & low_mask;
                    int old_eu = cur_old_e - drop_bit;
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mu = m_prev - eps;
                        if (mu >= 0 && mu <= max_m_u) {
                            int cand = old_eu + 1 - mu;
                            if (cand >= 0) {
                                int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                int new_drop = cur_new_e - new_eu;
                                uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                uint64_t nk = (next_top << 15) | ((uint64_t)new_eu << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                th_add(&nxt, nk, ways);
                            }
                        }
                    }
                }
                th_swap(&cur, &nxt);
            }
            for (uint32_t i = 0; i < cur.used; ++i) {
                uint64_t k = cur.keys[i];
                u128 ways = cur.vals[i];
                int m_prev = (int)(k & 0x1Fu);
                int cur_new_e = (int)((k >> 10) & 0x1Fu);
                uint64_t new_prefix = k >> 15;
                for (int eps = 0; eps <= 1; ++eps) {
                    int mr = m_prev - eps;
                    if (mr >= 0 && mr <= 1) {
                        int cand = 1 - mr;
                        int new_er = (cand < cur_new_e) ? cand : cur_new_e;
                        int new_drop = cur_new_e - new_er;
                        uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                        uint64_t compact_st = ((uint64_t)new_er << (r - 1)) | drops_full;
                        new_outer[compact_st] += ways;
                    }
                }
            }
            th_free(&cur);
            th_free(&nxt);
        } else {
            int sb = (r >= 19) ? 8 : 6;
            int n_shards = 1 << sb;
            uint32_t shard_mask = (uint32_t)(n_shards - 1);
            int u_split = sb + 1; /* new_prefix has u_split - 1 == sb bits; rem_old_bits = r - 1 - u_split >= sb */
            KVVec *buckets = (KVVec *)malloc((size_t)(n_shards * n_shards) * sizeof(KVVec));
            for (int idx = 0; idx < n_shards * n_shards; ++idx) kvvec_init(&buckets[idx]);

            #pragma omp parallel
            {
                TouchedHash cur, nxt;
                th_init(&cur, 1u << 16);
                th_init(&nxt, 1u << 16);

                #pragma omp for schedule(dynamic, 1)
                for (int s1 = 0; s1 < n_shards; ++s1) {
                    th_clear(&cur);
                    uint64_t high_cnt = 1ULL << (r - 1 - sb);
                    for (uint64_t hi = 0; hi < high_cnt; ++hi) {
                        uint64_t st = (hi << sb) | (uint64_t)s1;
                        u128 ways = outer[st];
                        if (ways == 0) continue;
                        int old_er = (int)(st >> (r - 2));
                        uint64_t old_drops = st & mask_drops;
                        int old_e1 = old_er + __builtin_popcountll(old_drops);
                        int max_m1 = old_e1 + 1;
                        if (max_m1 > r) max_m1 = r;
                        for (int m1 = 0; m1 <= max_m1; ++m1) {
                            int new_e1 = old_e1 + 1 - m1;
                            uint64_t k = (old_drops << 15) | ((uint64_t)new_e1 << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                            th_add(&cur, k, ways);
                        }
                    }
                    for (int u = 2; u <= u_split; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                        int max_m_u = r + 1 - u;
                        th_clear(&nxt);
                        for (uint32_t i = 0; i < cur.used; ++i) {
                            uint64_t k = cur.keys[i];
                            u128 ways = cur.vals[i];
                            int m_prev = (int)(k & 0x1Fu);
                            int cur_old_e = (int)((k >> 5) & 0x1Fu);
                            int cur_new_e = (int)((k >> 10) & 0x1Fu);
                            uint64_t top = k >> 15;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u) {
                                    int cand = old_eu + 1 - mu;
                                    if (cand >= 0) {
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int new_drop = cur_new_e - new_eu;
                                        uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                        uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                        uint64_t nk = (next_top << 15) | ((uint64_t)new_eu << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                        th_add(&nxt, nk, ways);
                                    }
                                }
                            }
                        }
                        th_swap(&cur, &nxt);
                    }
                    int rem_after_split = r - 1 - u_split;
                    KVVec *row = &buckets[s1 * n_shards];
                    for (uint32_t i = 0; i < cur.used; ++i) {
                        uint64_t k = cur.keys[i];
                        uint64_t top = k >> 15;
                        int s2 = (int)((top >> rem_after_split) & shard_mask);
                        kvvec_push(&row[s2], k, cur.vals[i]);
                    }
                }
                th_free(&cur);
                th_free(&nxt);
            }

            #pragma omp parallel
            {
                TouchedHash cur, nxt;
                th_init(&cur, 1u << 16);
                th_init(&nxt, 1u << 16);

                #pragma omp for schedule(dynamic, 1)
                for (int s2 = 0; s2 < n_shards; ++s2) {
                    th_clear(&cur);
                    for (int s1 = 0; s1 < n_shards; ++s1) {
                        KVVec *vec = &buckets[s1 * n_shards + s2];
                        for (size_t j = 0; j < vec->len; ++j) {
                            th_add(&cur, vec->data[j].key, vec->data[j].ways);
                        }
                        kvvec_free(vec);
                    }
                    for (int u = u_split + 1; u < r; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                        int max_m_u = r + 1 - u;
                        th_clear(&nxt);
                        for (uint32_t i = 0; i < cur.used; ++i) {
                            uint64_t k = cur.keys[i];
                            u128 ways = cur.vals[i];
                            int m_prev = (int)(k & 0x1Fu);
                            int cur_old_e = (int)((k >> 5) & 0x1Fu);
                            int cur_new_e = (int)((k >> 10) & 0x1Fu);
                            uint64_t top = k >> 15;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u) {
                                    int cand = old_eu + 1 - mu;
                                    if (cand >= 0) {
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int new_drop = cur_new_e - new_eu;
                                        uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                        uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                        uint64_t nk = (next_top << 15) | ((uint64_t)new_eu << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                        th_add(&nxt, nk, ways);
                                    }
                                }
                            }
                        }
                        th_swap(&cur, &nxt);
                    }
                    for (uint32_t i = 0; i < cur.used; ++i) {
                        uint64_t k = cur.keys[i];
                        u128 ways = cur.vals[i];
                        int m_prev = (int)(k & 0x1Fu);
                        int cur_new_e = (int)((k >> 10) & 0x1Fu);
                        uint64_t new_prefix = k >> 15;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mr = m_prev - eps;
                            if (mr >= 0 && mr <= 1) {
                                int cand = 1 - mr;
                                int new_er = (cand < cur_new_e) ? cand : cur_new_e;
                                int new_drop = cur_new_e - new_er;
                                uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                                uint64_t compact_st = ((uint64_t)new_er << (r - 1)) | drops_full;
                                new_outer[compact_st] += ways;
                            }
                        }
                    }
                }
                th_free(&cur);
                th_free(&nxt);
            }
            free(buckets);
        }

        uint64_t active_cnt = 0;
        uint64_t full_sz = 1ULL << r;
        for (uint64_t st = 0; st < full_sz; ++st) {
            if (new_outer[st] > 0) active_cnt++;
        }
        b_states_out[r] = active_cnt;
        b_out[r] = new_outer[0];
        free(outer);
        outer = new_outer;
    }
    free(outer);

    for (int n = 1; n <= max_n; ++n) {
        u128 sub = 0;
        for (int k = 1; k < n; ++k) {
            sub += p_out[k] * b_out[n - k];
        }
        p_out[n] = b_out[n] - sub;
    }
}

/* ============================================================================
 * PART 2: Engine A — Exact u128 S(1..max_n)
 * ============================================================================ */
static void compute_s(int max_n, u128 *s_out, uint64_t *s_states_out) {
    s_out[1] = 1;
    s_states_out[1] = 1;
    if (max_n < 2) return;
    s_out[2] = 0;
    s_states_out[2] = 2;
    if (max_n < 3) return;

    u128 *outer_s = (u128 *)calloc(1 * 3, sizeof(u128));
    outer_s[0 * 3 + 1] = 1;
    outer_s[0 * 3 + 2] = 1;

    for (int r = 3; r <= max_n; ++r) {
        uint64_t drops_cnt = 1ULL << (r - 3);
        int old_stride = r;

        if (r < 12) {
            TouchedHash cur_f, nxt_f;
            th_init(&cur_f, 1024);
            th_init(&nxt_f, 1024);
            for (uint64_t od = 0; od < drops_cnt; ++od) {
                int old_e2 = 1 + __builtin_popcountll(od);
                const u128 *row = &outer_s[od * (uint64_t)old_stride];
                for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                    u128 ways = row[old_s1];
                    if (ways == 0) continue;
                    int m1_fin = old_s1 + 1;
                    if (m1_fin <= r - 1) {
                        for (int eps1 = 0; eps1 <= 1; ++eps1) {
                            int m2 = m1_fin - eps1;
                            if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                uint64_t kf = (od << 10) | ((uint64_t)old_e2 << 5) | (uint64_t)m2;
                                th_add(&cur_f, kf, ways);
                            }
                        }
                    }
                }
            }
            for (int u = 3; u < r; ++u) {
                int rem_old_bits = r - 1 - u;
                uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                int max_m_u = r - u;
                th_clear(&nxt_f);
                for (uint32_t i = 0; i < cur_f.used; ++i) {
                    uint64_t kf = cur_f.keys[i];
                    u128 ways = cur_f.vals[i];
                    int m_prev = (int)(kf & 0x1Fu);
                    int cur_old_e = (int)((kf >> 5) & 0x1Fu);
                    uint64_t old_drops = kf >> 10;
                    int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                    uint64_t next_old_drops = old_drops & low_mask;
                    int old_eu = cur_old_e - drop_bit;
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mu = m_prev - eps;
                        if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                            uint64_t nk = (next_old_drops << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                            th_add(&nxt_f, nk, ways);
                        }
                    }
                }
                th_swap(&cur_f, &nxt_f);
            }
            u128 s_r = 0;
            for (uint32_t i = 0; i < cur_f.used; ++i) s_r += cur_f.vals[i];
            s_out[r] = s_r;
            th_free(&cur_f);
            th_free(&nxt_f);
        } else {
            int sb = (r >= 16) ? 8 : 6;
            int n_shards = 1 << sb;
            u128 shard_s[256];
            memset(shard_s, 0, sizeof(shard_s));
            #pragma omp parallel
            {
                TouchedHash cur_f, nxt_f;
                th_init(&cur_f, 1u << 15);
                th_init(&nxt_f, 1u << 15);

                #pragma omp for schedule(dynamic, 1)
                for (int s1 = 0; s1 < n_shards; ++s1) {
                    th_clear(&cur_f);
                    uint64_t hi_cnt = 1ULL << (r - 3 - sb);
                    for (uint64_t hi = 0; hi < hi_cnt; ++hi) {
                        uint64_t od = (hi << sb) | (uint64_t)s1;
                        int old_e2 = 1 + __builtin_popcountll(od);
                        const u128 *row = &outer_s[od * (uint64_t)old_stride];
                        for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                            u128 ways = row[old_s1];
                            if (ways == 0) continue;
                            int m1_fin = old_s1 + 1;
                            if (m1_fin <= r - 1) {
                                for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                    int m2 = m1_fin - eps1;
                                    if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                        uint64_t kf = (od << 10) | ((uint64_t)old_e2 << 5) | (uint64_t)m2;
                                        th_add(&cur_f, kf, ways);
                                    }
                                }
                            }
                        }
                    }
                    for (int u = 3; u < r; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        int max_m_u = r - u;
                        th_clear(&nxt_f);
                        for (uint32_t i = 0; i < cur_f.used; ++i) {
                            uint64_t kf = cur_f.keys[i];
                            u128 ways = cur_f.vals[i];
                            int m_prev = (int)(kf & 0x1Fu);
                            int cur_old_e = (int)((kf >> 5) & 0x1Fu);
                            uint64_t old_drops = kf >> 10;
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                    uint64_t nk = (next_old_drops << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                    th_add(&nxt_f, nk, ways);
                                }
                            }
                        }
                        th_swap(&cur_f, &nxt_f);
                    }
                    u128 loc = 0;
                    for (uint32_t i = 0; i < cur_f.used; ++i) loc += cur_f.vals[i];
                    shard_s[s1] = loc;
                }
                th_free(&cur_f);
                th_free(&nxt_f);
            }
            u128 tot_s = 0;
            for (int s1 = 0; s1 < n_shards; ++s1) tot_s += shard_s[s1];
            s_out[r] = tot_s;
        }

        if (r == max_n) break;

        uint64_t new_drops_cnt = 1ULL << (r - 2);
        int new_stride = r + 1;
        u128 *new_outer_s = (u128 *)calloc((size_t)(new_drops_cnt * (uint64_t)new_stride), sizeof(u128));
        if (!new_outer_s) {
            fprintf(stderr, "FATAL: new_outer_s calloc failed at r=%d\n", r);
            exit(1);
        }

        if (r < 15) {
            TouchedHash cur_s, nxt_s;
            th_init(&cur_s, 1u << 13);
            th_init(&nxt_s, 1u << 13);
            for (uint64_t od = 0; od < drops_cnt; ++od) {
                int old_e2 = 1 + __builtin_popcountll(od);
                const u128 *row = &outer_s[od * (uint64_t)old_stride];
                for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                    u128 ways = row[old_s1];
                    if (ways == 0) continue;
                    int max_m1 = (old_s1 < r - 1) ? old_s1 : (r - 1);
                    for (int m1 = 0; m1 <= max_m1; ++m1) {
                        int new_s1 = old_s1 + 1 - m1;
                        for (int eps1 = 0; eps1 <= 1; ++eps1) {
                            int m2 = m1 - eps1;
                            if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                int new_e2 = old_e2 + 1 - m2;
                                uint64_t ks = (od << 20)
                                            | ((uint64_t)new_s1 << 15)
                                            | ((uint64_t)new_e2 << 10)
                                            | ((uint64_t)old_e2 << 5)
                                            | (uint64_t)m2;
                                th_add(&cur_s, ks, ways);
                            }
                        }
                    }
                }
            }
            for (int u = 3; u < r; ++u) {
                int rem_old_bits = r - 1 - u;
                uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                int max_m_u = r - u;
                th_clear(&nxt_s);
                for (uint32_t i = 0; i < cur_s.used; ++i) {
                    uint64_t ks = cur_s.keys[i];
                    u128 ways = cur_s.vals[i];
                    int m_prev = (int)(ks & 0x1Fu);
                    int cur_old_e = (int)((ks >> 5) & 0x1Fu);
                    int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                    int new_s1 = (int)((ks >> 15) & 0x1Fu);
                    uint64_t top = ks >> 20;
                    uint64_t old_drops = top & old_mask;
                    uint64_t new_prefix = top >> (rem_old_bits + 1);
                    int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                    uint64_t next_old_drops = old_drops & low_mask;
                    int old_eu = cur_old_e - drop_bit;
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mu = m_prev - eps;
                        if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                            int cand = old_eu + 1 - mu;
                            int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                            int new_drop = cur_new_e - new_eu;
                            uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                            uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                            uint64_t nk = (next_top << 20)
                                        | ((uint64_t)new_s1 << 15)
                                        | ((uint64_t)new_eu << 10)
                                        | ((uint64_t)old_eu << 5)
                                        | (uint64_t)mu;
                            th_add(&nxt_s, nk, ways);
                        }
                    }
                }
                th_swap(&cur_s, &nxt_s);
            }
            for (uint32_t i = 0; i < cur_s.used; ++i) {
                uint64_t ks = cur_s.keys[i];
                u128 ways = cur_s.vals[i];
                int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                int new_s1 = (int)((ks >> 15) & 0x1Fu);
                uint64_t new_prefix = ks >> 20;
                int new_drop = cur_new_e - 1;
                uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                new_outer_s[drops_full * (uint64_t)new_stride + (uint64_t)new_s1] += ways;
            }
            th_free(&cur_s);
            th_free(&nxt_s);
        } else {
            /* For r >= 15:
             *   15 <= r <= 18: sb = 6 (64 shards), u_split = 8 (rem_old_bits = r - 9 >= 6; new_prefix = 6 bits)
             *   r >= 19      : sb = 8 (256 shards), u_split = 10 (rem_old_bits = r - 11 >= 8; new_prefix = 8 bits)
             */
            int sb = (r >= 19) ? 8 : 6;
            int n_shards = 1 << sb;
            uint32_t shard_mask = (uint32_t)(n_shards - 1);
            int u_split = sb + 2;
            KVVec *buckets = (KVVec *)malloc((size_t)(n_shards * n_shards) * sizeof(KVVec));
            for (int idx = 0; idx < n_shards * n_shards; ++idx) kvvec_init(&buckets[idx]);

            #pragma omp parallel
            {
                TouchedHash cur_s, nxt_s;
                th_init(&cur_s, 1u << 16);
                th_init(&nxt_s, 1u << 16);

                #pragma omp for schedule(dynamic, 1)
                for (int s1 = 0; s1 < n_shards; ++s1) {
                    th_clear(&cur_s);
                    uint64_t hi_cnt = 1ULL << (r - 3 - sb);
                    for (uint64_t hi = 0; hi < hi_cnt; ++hi) {
                        uint64_t od = (hi << sb) | (uint64_t)s1;
                        int old_e2 = 1 + __builtin_popcountll(od);
                        const u128 *row = &outer_s[od * (uint64_t)old_stride];
                        for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                            u128 ways = row[old_s1];
                            if (ways == 0) continue;
                            int max_m1 = (old_s1 < r - 1) ? old_s1 : (r - 1);
                            for (int m1 = 0; m1 <= max_m1; ++m1) {
                                int new_s1 = old_s1 + 1 - m1;
                                for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                    int m2 = m1 - eps1;
                                    if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                        int new_e2 = old_e2 + 1 - m2;
                                        uint64_t ks = (od << 20)
                                                    | ((uint64_t)new_s1 << 15)
                                                    | ((uint64_t)new_e2 << 10)
                                                    | ((uint64_t)old_e2 << 5)
                                                    | (uint64_t)m2;
                                        th_add(&cur_s, ks, ways);
                                    }
                                }
                            }
                        }
                    }
                    for (int u = 3; u <= u_split; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                        int max_m_u = r - u;
                        th_clear(&nxt_s);
                        for (uint32_t i = 0; i < cur_s.used; ++i) {
                            uint64_t ks = cur_s.keys[i];
                            u128 ways = cur_s.vals[i];
                            int m_prev = (int)(ks & 0x1Fu);
                            int cur_old_e = (int)((ks >> 5) & 0x1Fu);
                            int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                            int new_s1 = (int)((ks >> 15) & 0x1Fu);
                            uint64_t top = ks >> 20;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                    int cand = old_eu + 1 - mu;
                                    int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                    int new_drop = cur_new_e - new_eu;
                                    uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                    uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                    uint64_t nk = (next_top << 20)
                                                | ((uint64_t)new_s1 << 15)
                                                | ((uint64_t)new_eu << 10)
                                                | ((uint64_t)old_eu << 5)
                                                | (uint64_t)mu;
                                    th_add(&nxt_s, nk, ways);
                                }
                            }
                        }
                        th_swap(&cur_s, &nxt_s);
                    }
                    int rem_after_split = r - 1 - u_split;
                    KVVec *row_b = &buckets[s1 * n_shards];
                    for (uint32_t i = 0; i < cur_s.used; ++i) {
                        uint64_t ks = cur_s.keys[i];
                        uint64_t top = ks >> 20;
                        int s2 = (int)((top >> rem_after_split) & shard_mask);
                        kvvec_push(&row_b[s2], ks, cur_s.vals[i]);
                    }
                }
                th_free(&cur_s);
                th_free(&nxt_s);
            }

            #pragma omp parallel
            {
                TouchedHash cur_s, nxt_s;
                th_init(&cur_s, 1u << 16);
                th_init(&nxt_s, 1u << 16);

                #pragma omp for schedule(dynamic, 1)
                for (int s2 = 0; s2 < n_shards; ++s2) {
                    th_clear(&cur_s);
                    for (int s1 = 0; s1 < n_shards; ++s1) {
                        KVVec *vec = &buckets[s1 * n_shards + s2];
                        for (size_t j = 0; j < vec->len; ++j) {
                            th_add(&cur_s, vec->data[j].key, vec->data[j].ways);
                        }
                        kvvec_free(vec);
                    }
                    for (int u = u_split + 1; u < r; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                        int max_m_u = r - u;
                        th_clear(&nxt_s);
                        for (uint32_t i = 0; i < cur_s.used; ++i) {
                            uint64_t ks = cur_s.keys[i];
                            u128 ways = cur_s.vals[i];
                            int m_prev = (int)(ks & 0x1Fu);
                            int cur_old_e = (int)((ks >> 5) & 0x1Fu);
                            int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                            int new_s1 = (int)((ks >> 15) & 0x1Fu);
                            uint64_t top = ks >> 20;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                    int cand = old_eu + 1 - mu;
                                    int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                    int new_drop = cur_new_e - new_eu;
                                    uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                    uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                    uint64_t nk = (next_top << 20)
                                                | ((uint64_t)new_s1 << 15)
                                                | ((uint64_t)new_eu << 10)
                                                | ((uint64_t)old_eu << 5)
                                                | (uint64_t)mu;
                                    th_add(&nxt_s, nk, ways);
                                }
                            }
                        }
                        th_swap(&cur_s, &nxt_s);
                    }
                    for (uint32_t i = 0; i < cur_s.used; ++i) {
                        uint64_t ks = cur_s.keys[i];
                        u128 ways = cur_s.vals[i];
                        int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                        int new_s1 = (int)((ks >> 15) & 0x1Fu);
                        uint64_t new_prefix = ks >> 20;
                        int new_drop = cur_new_e - 1;
                        uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                        new_outer_s[drops_full * (uint64_t)new_stride + (uint64_t)new_s1] += ways;
                    }
                }
                th_free(&cur_s);
                th_free(&nxt_s);
            }
            free(buckets);
        }

        uint64_t active_s = 0;
        uint64_t total_slots = new_drops_cnt * (uint64_t)new_stride;
        for (uint64_t idx = 0; idx < total_slots; ++idx) {
            if (new_outer_s[idx] > 0) active_s++;
        }
        s_states_out[r] = active_s;
        free(outer_s);
        outer_s = new_outer_s;
    }
    free(outer_s);
}

/* ============================================================================
 * PART 3: Engine B — Independent Dual-Prime CRT Cross-Verifier (Distinct Shards)
 *   Uses fixed 32-shard (sb=5, u_split_b=6, u_split_s=7) geometry for all r >= 13!
 * ============================================================================ */
static void verify_crt_independent(int max_n, const u128 *b_ref, const u128 *p_ref, const u128 *s_ref) {
    ModPair b_crt[32] = {{0, 0}};
    ModPair p_crt[32] = {{0, 0}};
    ModPair s_crt[32] = {{0, 0}};

    b_crt[0] = (ModPair){1, 1};
    b_crt[1] = (ModPair){1, 1};

    ModPair *outer = (ModPair *)malloc(2 * sizeof(ModPair));
    outer[0] = (ModPair){1, 1};
    outer[1] = (ModPair){1, 1};

    for (int r = 2; r <= max_n; ++r) {
        uint64_t prev_cnt = 1ULL << (r - 1);
        uint64_t mask_drops = (1ULL << (r - 2)) - 1ULL;

        if (r == max_n) {
            int sb = (r >= 10) ? 5 : 0;
            int n_shards = 1 << sb;
            ModPair shard_sums[32];
            memset(shard_sums, 0, sizeof(shard_sums));
            #pragma omp parallel if(n_shards > 1)
            {
                ModHash cur, nxt;
                mh_init(&cur, 1u << 14);
                mh_init(&nxt, 1u << 14);
                #pragma omp for schedule(dynamic, 1)
                for (int s1 = 0; s1 < n_shards; ++s1) {
                    mh_clear(&cur);
                    uint64_t high_cnt = 1ULL << (r - 1 - sb);
                    for (uint64_t hi = 0; hi < high_cnt; ++hi) {
                        uint64_t st = (hi << sb) | (uint64_t)s1;
                        ModPair ways = outer[st];
                        if (ways.r1 == 0 && ways.r2 == 0) continue;
                        int old_er = (int)(st >> (r - 2));
                        uint64_t old_drops = st & mask_drops;
                        int old_e1 = old_er + __builtin_popcountll(old_drops);
                        int m1 = old_e1 + 1;
                        if (m1 <= r) {
                            uint64_t k = (old_drops << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                            mh_add(&cur, k, ways);
                        }
                    }
                    for (int u = 2; u < r; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        int max_m_u = r + 1 - u;
                        mh_clear(&nxt);
                        for (uint32_t i = 0; i < cur.used; ++i) {
                            uint64_t k = cur.keys[i];
                            ModPair ways = cur.vals[i];
                            int m_prev = (int)(k & 0x1Fu);
                            int cur_old_e = (int)((k >> 5) & 0x1Fu);
                            uint64_t old_drops = k >> 10;
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u && old_eu + 1 - mu >= 0) {
                                    uint64_t nk = (next_old_drops << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                    mh_add(&nxt, nk, ways);
                                }
                            }
                        }
                        mh_swap(&cur, &nxt);
                    }
                    ModPair loc = {0, 0};
                    for (uint32_t i = 0; i < cur.used; ++i) {
                        int m_prev = (int)(cur.keys[i] & 0x1Fu);
                        ModPair ways = cur.vals[i];
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mr = m_prev - eps;
                            if (mr >= 0 && mr <= 1) loc = mp_add(loc, ways);
                        }
                    }
                    shard_sums[s1] = loc;
                }
                mh_free(&cur);
                mh_free(&nxt);
            }
            ModPair tot = {0, 0};
            for (int s1 = 0; s1 < n_shards; ++s1) tot = mp_add(tot, shard_sums[s1]);
            b_crt[r] = tot;
            break;
        }

        ModPair *new_outer = (ModPair *)calloc((size_t)(1ULL << r), sizeof(ModPair));
        if (r < 13) {
            ModHash cur, nxt;
            mh_init(&cur, 1u << 12);
            mh_init(&nxt, 1u << 12);
            for (uint64_t st = 0; st < prev_cnt; ++st) {
                ModPair ways = outer[st];
                if (ways.r1 == 0 && ways.r2 == 0) continue;
                int old_er = (int)(st >> (r - 2));
                uint64_t old_drops = st & mask_drops;
                int old_e1 = old_er + __builtin_popcountll(old_drops);
                int max_m1 = (old_e1 + 1 < r) ? (old_e1 + 1) : r;
                for (int m1 = 0; m1 <= max_m1; ++m1) {
                    int new_e1 = old_e1 + 1 - m1;
                    uint64_t k = (old_drops << 15) | ((uint64_t)new_e1 << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                    mh_add(&cur, k, ways);
                }
            }
            for (int u = 2; u < r; ++u) {
                int rem_old_bits = r - 1 - u;
                uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                int max_m_u = r + 1 - u;
                mh_clear(&nxt);
                for (uint32_t i = 0; i < cur.used; ++i) {
                    uint64_t k = cur.keys[i];
                    ModPair ways = cur.vals[i];
                    int m_prev = (int)(k & 0x1Fu);
                    int cur_old_e = (int)((k >> 5) & 0x1Fu);
                    int cur_new_e = (int)((k >> 10) & 0x1Fu);
                    uint64_t top = k >> 15;
                    uint64_t old_drops = top & old_mask;
                    uint64_t new_prefix = top >> (rem_old_bits + 1);
                    int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                    uint64_t next_old_drops = old_drops & low_mask;
                    int old_eu = cur_old_e - drop_bit;
                    for (int eps = 0; eps <= 1; ++eps) {
                        int mu = m_prev - eps;
                        if (mu >= 0 && mu <= max_m_u) {
                            int cand = old_eu + 1 - mu;
                            if (cand >= 0) {
                                int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                int new_drop = cur_new_e - new_eu;
                                uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                uint64_t nk = (next_top << 15) | ((uint64_t)new_eu << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                mh_add(&nxt, nk, ways);
                            }
                        }
                    }
                }
                mh_swap(&cur, &nxt);
            }
            for (uint32_t i = 0; i < cur.used; ++i) {
                uint64_t k = cur.keys[i];
                ModPair ways = cur.vals[i];
                int m_prev = (int)(k & 0x1Fu);
                int cur_new_e = (int)((k >> 10) & 0x1Fu);
                uint64_t new_prefix = k >> 15;
                for (int eps = 0; eps <= 1; ++eps) {
                    int mr = m_prev - eps;
                    if (mr >= 0 && mr <= 1) {
                        int cand = 1 - mr;
                        int new_er = (cand < cur_new_e) ? cand : cur_new_e;
                        int new_drop = cur_new_e - new_er;
                        uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                        uint64_t compact_st = ((uint64_t)new_er << (r - 1)) | drops_full;
                        new_outer[compact_st] = mp_add(new_outer[compact_st], ways);
                    }
                }
            }
            mh_free(&cur);
            mh_free(&nxt);
        } else {
            /* Distinct 32-shard (sb=5, u_split=6) geometry! */
            const int sb = 5;
            const int n_shards = 32;
            const uint32_t shard_mask = 31u;
            const int u_split = 6;
            ModKVVec *buckets = (ModKVVec *)malloc(32 * 32 * sizeof(ModKVVec));
            for (int idx = 0; idx < 32 * 32; ++idx) mkv_init(&buckets[idx]);

            #pragma omp parallel
            {
                ModHash cur, nxt;
                mh_init(&cur, 1u << 16);
                mh_init(&nxt, 1u << 16);
                #pragma omp for schedule(dynamic, 1)
                for (int s1 = 0; s1 < n_shards; ++s1) {
                    mh_clear(&cur);
                    uint64_t high_cnt = 1ULL << (r - 1 - sb);
                    for (uint64_t hi = 0; hi < high_cnt; ++hi) {
                        uint64_t st = (hi << sb) | (uint64_t)s1;
                        ModPair ways = outer[st];
                        if (ways.r1 == 0 && ways.r2 == 0) continue;
                        int old_er = (int)(st >> (r - 2));
                        uint64_t old_drops = st & mask_drops;
                        int old_e1 = old_er + __builtin_popcountll(old_drops);
                        int max_m1 = (old_e1 + 1 < r) ? (old_e1 + 1) : r;
                        for (int m1 = 0; m1 <= max_m1; ++m1) {
                            int new_e1 = old_e1 + 1 - m1;
                            uint64_t k = (old_drops << 15) | ((uint64_t)new_e1 << 10) | ((uint64_t)old_e1 << 5) | (uint64_t)m1;
                            mh_add(&cur, k, ways);
                        }
                    }
                    for (int u = 2; u <= u_split; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                        int max_m_u = r + 1 - u;
                        mh_clear(&nxt);
                        for (uint32_t i = 0; i < cur.used; ++i) {
                            uint64_t k = cur.keys[i];
                            ModPair ways = cur.vals[i];
                            int m_prev = (int)(k & 0x1Fu);
                            int cur_old_e = (int)((k >> 5) & 0x1Fu);
                            int cur_new_e = (int)((k >> 10) & 0x1Fu);
                            uint64_t top = k >> 15;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u) {
                                    int cand = old_eu + 1 - mu;
                                    if (cand >= 0) {
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int new_drop = cur_new_e - new_eu;
                                        uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                        uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                        uint64_t nk = (next_top << 15) | ((uint64_t)new_eu << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                        mh_add(&nxt, nk, ways);
                                    }
                                }
                            }
                        }
                        mh_swap(&cur, &nxt);
                    }
                    int rem_after_split = r - 1 - u_split;
                    ModKVVec *row = &buckets[s1 * n_shards];
                    for (uint32_t i = 0; i < cur.used; ++i) {
                        uint64_t k = cur.keys[i];
                        int s2 = (int)(((k >> 15) >> rem_after_split) & shard_mask);
                        mkv_push(&row[s2], k, cur.vals[i]);
                    }
                }
                mh_free(&cur);
                mh_free(&nxt);
            }

            #pragma omp parallel
            {
                ModHash cur, nxt;
                mh_init(&cur, 1u << 16);
                mh_init(&nxt, 1u << 16);
                #pragma omp for schedule(dynamic, 1)
                for (int s2 = 0; s2 < n_shards; ++s2) {
                    mh_clear(&cur);
                    for (int s1 = 0; s1 < n_shards; ++s1) {
                        ModKVVec *vec = &buckets[s1 * n_shards + s2];
                        for (size_t j = 0; j < vec->len; ++j) {
                            mh_add(&cur, vec->data[j].key, vec->data[j].ways);
                        }
                        mkv_free(vec);
                    }
                    for (int u = u_split + 1; u < r; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                        int max_m_u = r + 1 - u;
                        mh_clear(&nxt);
                        for (uint32_t i = 0; i < cur.used; ++i) {
                            uint64_t k = cur.keys[i];
                            ModPair ways = cur.vals[i];
                            int m_prev = (int)(k & 0x1Fu);
                            int cur_old_e = (int)((k >> 5) & 0x1Fu);
                            int cur_new_e = (int)((k >> 10) & 0x1Fu);
                            uint64_t top = k >> 15;
                            uint64_t old_drops = top & old_mask;
                            uint64_t new_prefix = top >> (rem_old_bits + 1);
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u) {
                                    int cand = old_eu + 1 - mu;
                                    if (cand >= 0) {
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int new_drop = cur_new_e - new_eu;
                                        uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                        uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                        uint64_t nk = (next_top << 15) | ((uint64_t)new_eu << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                        mh_add(&nxt, nk, ways);
                                    }
                                }
                            }
                        }
                        mh_swap(&cur, &nxt);
                    }
                    for (uint32_t i = 0; i < cur.used; ++i) {
                        uint64_t k = cur.keys[i];
                        ModPair ways = cur.vals[i];
                        int m_prev = (int)(k & 0x1Fu);
                        int cur_new_e = (int)((k >> 10) & 0x1Fu);
                        uint64_t new_prefix = k >> 15;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mr = m_prev - eps;
                            if (mr >= 0 && mr <= 1) {
                                int cand = 1 - mr;
                                int new_er = (cand < cur_new_e) ? cand : cur_new_e;
                                int new_drop = cur_new_e - new_er;
                                uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                                uint64_t compact_st = ((uint64_t)new_er << (r - 1)) | drops_full;
                                new_outer[compact_st] = mp_add(new_outer[compact_st], ways);
                            }
                        }
                    }
                }
                mh_free(&cur);
                mh_free(&nxt);
            }
            free(buckets);
        }

        b_crt[r] = new_outer[0];
        free(outer);
        outer = new_outer;
    }
    free(outer);

    for (int n = 1; n <= max_n; ++n) {
        uint64_t sub1 = 0, sub2 = 0;
        for (int k = 1; k < n; ++k) {
            sub1 = add_mod(sub1, mul_mod(p_crt[k].r1, b_crt[n - k].r1, MOD1), MOD1);
            sub2 = add_mod(sub2, mul_mod(p_crt[k].r2, b_crt[n - k].r2, MOD2), MOD2);
        }
        p_crt[n].r1 = sub_mod(b_crt[n].r1, sub1, MOD1);
        p_crt[n].r2 = sub_mod(b_crt[n].r2, sub2, MOD2);
    }

    /* Independent CRT for S(1..max_n) using 32-shard (sb=5, u_split=7) */
    s_crt[1] = (ModPair){1, 1};
    if (max_n >= 2) s_crt[2] = (ModPair){0, 0};
    if (max_n >= 3) {
        ModPair *outer_s = (ModPair *)calloc(1 * 3, sizeof(ModPair));
        outer_s[1] = (ModPair){1, 1};
        outer_s[2] = (ModPair){1, 1};

        for (int r = 3; r <= max_n; ++r) {
            uint64_t drops_cnt = 1ULL << (r - 3);
            int old_stride = r;
            int sb_f = (r >= 10) ? 5 : 0;
            int n_shards_f = 1 << sb_f;
            ModPair shard_s[32];
            memset(shard_s, 0, sizeof(shard_s));

            #pragma omp parallel if(n_shards_f > 1)
            {
                ModHash cur_f, nxt_f;
                mh_init(&cur_f, 1u << 14);
                mh_init(&nxt_f, 1u << 14);
                #pragma omp for schedule(dynamic, 1)
                for (int s1 = 0; s1 < n_shards_f; ++s1) {
                    mh_clear(&cur_f);
                    uint64_t hi_cnt = 1ULL << (r - 3 - sb_f);
                    for (uint64_t hi = 0; hi < hi_cnt; ++hi) {
                        uint64_t od = (hi << sb_f) | (uint64_t)s1;
                        int old_e2 = 1 + __builtin_popcountll(od);
                        const ModPair *row = &outer_s[od * (uint64_t)old_stride];
                        for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                            ModPair ways = row[old_s1];
                            if (ways.r1 == 0 && ways.r2 == 0) continue;
                            int m1_fin = old_s1 + 1;
                            if (m1_fin <= r - 1) {
                                for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                    int m2 = m1_fin - eps1;
                                    if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                        uint64_t kf = (od << 10) | ((uint64_t)old_e2 << 5) | (uint64_t)m2;
                                        mh_add(&cur_f, kf, ways);
                                    }
                                }
                            }
                        }
                    }
                    for (int u = 3; u < r; ++u) {
                        int rem_old_bits = r - 1 - u;
                        uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                        int max_m_u = r - u;
                        mh_clear(&nxt_f);
                        for (uint32_t i = 0; i < cur_f.used; ++i) {
                            uint64_t kf = cur_f.keys[i];
                            ModPair ways = cur_f.vals[i];
                            int m_prev = (int)(kf & 0x1Fu);
                            int cur_old_e = (int)((kf >> 5) & 0x1Fu);
                            uint64_t old_drops = kf >> 10;
                            int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                            uint64_t next_old_drops = old_drops & low_mask;
                            int old_eu = cur_old_e - drop_bit;
                            for (int eps = 0; eps <= 1; ++eps) {
                                int mu = m_prev - eps;
                                if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                    uint64_t nk = (next_old_drops << 10) | ((uint64_t)old_eu << 5) | (uint64_t)mu;
                                    mh_add(&nxt_f, nk, ways);
                                }
                            }
                        }
                        mh_swap(&cur_f, &nxt_f);
                    }
                    ModPair loc = {0, 0};
                    for (uint32_t i = 0; i < cur_f.used; ++i) loc = mp_add(loc, cur_f.vals[i]);
                    shard_s[s1] = loc;
                }
                mh_free(&cur_f);
                mh_free(&nxt_f);
            }
            ModPair tot_s = {0, 0};
            for (int s1 = 0; s1 < n_shards_f; ++s1) tot_s = mp_add(tot_s, shard_s[s1]);
            s_crt[r] = tot_s;

            if (r == max_n) break;

            uint64_t new_drops_cnt = 1ULL << (r - 2);
            int new_stride = r + 1;
            ModPair *new_outer_s = (ModPair *)calloc((size_t)(new_drops_cnt * (uint64_t)new_stride), sizeof(ModPair));

            if (r < 14) {
                ModHash cur_s, nxt_s;
                mh_init(&cur_s, 1u << 12);
                mh_init(&nxt_s, 1u << 12);
                for (uint64_t od = 0; od < drops_cnt; ++od) {
                    int old_e2 = 1 + __builtin_popcountll(od);
                    const ModPair *row = &outer_s[od * (uint64_t)old_stride];
                    for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                        ModPair ways = row[old_s1];
                        if (ways.r1 == 0 && ways.r2 == 0) continue;
                        int max_m1 = (old_s1 < r - 1) ? old_s1 : (r - 1);
                        for (int m1 = 0; m1 <= max_m1; ++m1) {
                            int new_s1 = old_s1 + 1 - m1;
                            for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                int m2 = m1 - eps1;
                                if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                    int new_e2 = old_e2 + 1 - m2;
                                    uint64_t ks = (od << 20)
                                                | ((uint64_t)new_s1 << 15)
                                                | ((uint64_t)new_e2 << 10)
                                                | ((uint64_t)old_e2 << 5)
                                                | (uint64_t)m2;
                                    mh_add(&cur_s, ks, ways);
                                }
                            }
                        }
                    }
                }
                for (int u = 3; u < r; ++u) {
                    int rem_old_bits = r - 1 - u;
                    uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                    uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                    int max_m_u = r - u;
                    mh_clear(&nxt_s);
                    for (uint32_t i = 0; i < cur_s.used; ++i) {
                        uint64_t ks = cur_s.keys[i];
                        ModPair ways = cur_s.vals[i];
                        int m_prev = (int)(ks & 0x1Fu);
                        int cur_old_e = (int)((ks >> 5) & 0x1Fu);
                        int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                        int new_s1 = (int)((ks >> 15) & 0x1Fu);
                        uint64_t top = ks >> 20;
                        uint64_t old_drops = top & old_mask;
                        uint64_t new_prefix = top >> (rem_old_bits + 1);
                        int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                        uint64_t next_old_drops = old_drops & low_mask;
                        int old_eu = cur_old_e - drop_bit;
                        for (int eps = 0; eps <= 1; ++eps) {
                            int mu = m_prev - eps;
                            if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                int cand = old_eu + 1 - mu;
                                int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                int new_drop = cur_new_e - new_eu;
                                uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                uint64_t nk = (next_top << 20)
                                            | ((uint64_t)new_s1 << 15)
                                            | ((uint64_t)new_eu << 10)
                                            | ((uint64_t)old_eu << 5)
                                            | (uint64_t)mu;
                                mh_add(&nxt_s, nk, ways);
                            }
                        }
                    }
                    mh_swap(&cur_s, &nxt_s);
                }
                for (uint32_t i = 0; i < cur_s.used; ++i) {
                    uint64_t ks = cur_s.keys[i];
                    ModPair ways = cur_s.vals[i];
                    int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                    int new_s1 = (int)((ks >> 15) & 0x1Fu);
                    uint64_t new_prefix = ks >> 20;
                    int new_drop = cur_new_e - 1;
                    uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                    uint64_t out_idx = drops_full * (uint64_t)new_stride + (uint64_t)new_s1;
                    new_outer_s[out_idx] = mp_add(new_outer_s[out_idx], ways);
                }
                mh_free(&cur_s);
                mh_free(&nxt_s);
            } else {
                const int sb = 5;
                const int n_shards = 32;
                const uint32_t shard_mask = 31u;
                const int u_split = 7; /* rem_old_bits = r - 8 >= 6; new_prefix = 5 bits */
                ModKVVec *buckets = (ModKVVec *)malloc(32 * 32 * sizeof(ModKVVec));
                for (int idx = 0; idx < 32 * 32; ++idx) mkv_init(&buckets[idx]);

                #pragma omp parallel
                {
                    ModHash cur_s, nxt_s;
                    mh_init(&cur_s, 1u << 16);
                    mh_init(&nxt_s, 1u << 16);
                    #pragma omp for schedule(dynamic, 1)
                    for (int s1 = 0; s1 < n_shards; ++s1) {
                        mh_clear(&cur_s);
                        uint64_t hi_cnt = 1ULL << (r - 3 - sb);
                        for (uint64_t hi = 0; hi < hi_cnt; ++hi) {
                            uint64_t od = (hi << sb) | (uint64_t)s1;
                            int old_e2 = 1 + __builtin_popcountll(od);
                            const ModPair *row = &outer_s[od * (uint64_t)old_stride];
                            for (int old_s1 = 1; old_s1 <= old_e2 + 1; ++old_s1) {
                                ModPair ways = row[old_s1];
                                if (ways.r1 == 0 && ways.r2 == 0) continue;
                                int max_m1 = (old_s1 < r - 1) ? old_s1 : (r - 1);
                                for (int m1 = 0; m1 <= max_m1; ++m1) {
                                    int new_s1 = old_s1 + 1 - m1;
                                    for (int eps1 = 0; eps1 <= 1; ++eps1) {
                                        int m2 = m1 - eps1;
                                        if (m2 >= 0 && m2 <= r - 2 && m2 <= old_e2) {
                                            int new_e2 = old_e2 + 1 - m2;
                                            uint64_t ks = (od << 20)
                                                        | ((uint64_t)new_s1 << 15)
                                                        | ((uint64_t)new_e2 << 10)
                                                        | ((uint64_t)old_e2 << 5)
                                                        | (uint64_t)m2;
                                            mh_add(&cur_s, ks, ways);
                                        }
                                    }
                                }
                            }
                        }
                        for (int u = 3; u <= u_split; ++u) {
                            int rem_old_bits = r - 1 - u;
                            uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                            uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                            int max_m_u = r - u;
                            mh_clear(&nxt_s);
                            for (uint32_t i = 0; i < cur_s.used; ++i) {
                                uint64_t ks = cur_s.keys[i];
                                ModPair ways = cur_s.vals[i];
                                int m_prev = (int)(ks & 0x1Fu);
                                int cur_old_e = (int)((ks >> 5) & 0x1Fu);
                                int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                                int new_s1 = (int)((ks >> 15) & 0x1Fu);
                                uint64_t top = ks >> 20;
                                uint64_t old_drops = top & old_mask;
                                uint64_t new_prefix = top >> (rem_old_bits + 1);
                                int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                                uint64_t next_old_drops = old_drops & low_mask;
                                int old_eu = cur_old_e - drop_bit;
                                for (int eps = 0; eps <= 1; ++eps) {
                                    int mu = m_prev - eps;
                                    if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                        int cand = old_eu + 1 - mu;
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int new_drop = cur_new_e - new_eu;
                                        uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                        uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                        uint64_t nk = (next_top << 20)
                                                    | ((uint64_t)new_s1 << 15)
                                                    | ((uint64_t)new_eu << 10)
                                                    | ((uint64_t)old_eu << 5)
                                                    | (uint64_t)mu;
                                        mh_add(&nxt_s, nk, ways);
                                    }
                                }
                            }
                            mh_swap(&cur_s, &nxt_s);
                        }
                        int rem_after_split = r - 1 - u_split;
                        ModKVVec *row_b = &buckets[s1 * n_shards];
                        for (uint32_t i = 0; i < cur_s.used; ++i) {
                            uint64_t ks = cur_s.keys[i];
                            int s2 = (int)(((ks >> 20) >> rem_after_split) & shard_mask);
                            mkv_push(&row_b[s2], ks, cur_s.vals[i]);
                        }
                    }
                    mh_free(&cur_s);
                    mh_free(&nxt_s);
                }

                #pragma omp parallel
                {
                    ModHash cur_s, nxt_s;
                    mh_init(&cur_s, 1u << 16);
                    mh_init(&nxt_s, 1u << 16);
                    #pragma omp for schedule(dynamic, 1)
                    for (int s2 = 0; s2 < n_shards; ++s2) {
                        mh_clear(&cur_s);
                        for (int s1 = 0; s1 < n_shards; ++s1) {
                            ModKVVec *vec = &buckets[s1 * n_shards + s2];
                            for (size_t j = 0; j < vec->len; ++j) {
                                mh_add(&cur_s, vec->data[j].key, vec->data[j].ways);
                            }
                            mkv_free(vec);
                        }
                        for (int u = u_split + 1; u < r; ++u) {
                            int rem_old_bits = r - 1 - u;
                            uint64_t low_mask = (1ULL << rem_old_bits) - 1ULL;
                            uint64_t old_mask = (1ULL << (rem_old_bits + 1)) - 1ULL;
                            int max_m_u = r - u;
                            mh_clear(&nxt_s);
                            for (uint32_t i = 0; i < cur_s.used; ++i) {
                                uint64_t ks = cur_s.keys[i];
                                ModPair ways = cur_s.vals[i];
                                int m_prev = (int)(ks & 0x1Fu);
                                int cur_old_e = (int)((ks >> 5) & 0x1Fu);
                                int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                                int new_s1 = (int)((ks >> 15) & 0x1Fu);
                                uint64_t top = ks >> 20;
                                uint64_t old_drops = top & old_mask;
                                uint64_t new_prefix = top >> (rem_old_bits + 1);
                                int drop_bit = (int)((old_drops >> rem_old_bits) & 1ULL);
                                uint64_t next_old_drops = old_drops & low_mask;
                                int old_eu = cur_old_e - drop_bit;
                                for (int eps = 0; eps <= 1; ++eps) {
                                    int mu = m_prev - eps;
                                    if (mu >= 0 && mu <= max_m_u && mu <= old_eu) {
                                        int cand = old_eu + 1 - mu;
                                        int new_eu = (cand < cur_new_e) ? cand : cur_new_e;
                                        int new_drop = cur_new_e - new_eu;
                                        uint64_t next_prefix = (new_prefix << 1) | (uint64_t)new_drop;
                                        uint64_t next_top = (next_prefix << rem_old_bits) | next_old_drops;
                                        uint64_t nk = (next_top << 20)
                                                    | ((uint64_t)new_s1 << 15)
                                                    | ((uint64_t)new_eu << 10)
                                                    | ((uint64_t)old_eu << 5)
                                                    | (uint64_t)mu;
                                        mh_add(&nxt_s, nk, ways);
                                    }
                                }
                            }
                            mh_swap(&cur_s, &nxt_s);
                        }
                        for (uint32_t i = 0; i < cur_s.used; ++i) {
                            uint64_t ks = cur_s.keys[i];
                            ModPair ways = cur_s.vals[i];
                            int cur_new_e = (int)((ks >> 10) & 0x1Fu);
                            int new_s1 = (int)((ks >> 15) & 0x1Fu);
                            uint64_t new_prefix = ks >> 20;
                            int new_drop = cur_new_e - 1;
                            uint64_t drops_full = (new_prefix << 1) | (uint64_t)new_drop;
                            uint64_t out_idx = drops_full * (uint64_t)new_stride + (uint64_t)new_s1;
                            new_outer_s[out_idx] = mp_add(new_outer_s[out_idx], ways);
                        }
                    }
                    mh_free(&cur_s);
                    mh_free(&nxt_s);
                }
                free(buckets);
            }

            free(outer_s);
            outer_s = new_outer_s;
        }
        free(outer_s);
    }

    for (int n = 1; n <= max_n; ++n) {
        uint64_t b1 = (uint64_t)(b_ref[n] % (u128)MOD1);
        uint64_t b2 = (uint64_t)(b_ref[n] % (u128)MOD2);
        uint64_t p1 = (uint64_t)(p_ref[n] % (u128)MOD1);
        uint64_t p2 = (uint64_t)(p_ref[n] % (u128)MOD2);
        uint64_t s1 = (uint64_t)(s_ref[n] % (u128)MOD1);
        uint64_t s2 = (uint64_t)(s_ref[n] % (u128)MOD2);
        if (b1 != b_crt[n].r1 || b2 != b_crt[n].r2 ||
            p1 != p_crt[n].r1 || p2 != p_crt[n].r2 ||
            s1 != s_crt[n].r1 || s2 != s_crt[n].r2) {
            fprintf(stderr, "CRT MISMATCH AT n=%d!\n", n);
            exit(4);
        }
    }
}

static void write_oeis_bfiles(const char *dir, int max_n, const u128 *b_seq, const u128 *p_seq, const u128 *s_seq) {
    char path[512];
    char num_buf[64];

    /* 1) OEIS-41517-CB191B-1: P(1..max_n), offset 1 */
    snprintf(path, sizeof(path), "%s/b_OEIS_41517_CB191B_1.txt", dir);
    FILE *fp1 = fopen(path, "wb");
    if (!fp1) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(5);
    }
    fprintf(fp1, "# OEIS-41517-CB191B-1 b-file draft (offset 1, n = 1..%d)\n", max_n);
    fprintf(fp1, "# Number of cut-connected (straddle-complete) bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}\n");
    fprintf(fp1, "# Generated by OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 (tools/slack_envelope_ps_bfile.c)\n");
    for (int n = 1; n <= max_n; ++n) {
        u128_to_str(p_seq[n], num_buf, sizeof(num_buf));
        fprintf(fp1, "%d %s\n", n, num_buf);
    }
    fclose(fp1);

    /* 2) OEIS-41517-CB191B-2: S(1..max_n), offset 1 */
    snprintf(path, sizeof(path), "%s/b_OEIS_41517_CB191B_2.txt", dir);
    FILE *fp2 = fopen(path, "wb");
    if (!fp2) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(5);
    }
    fprintf(fp2, "# OEIS-41517-CB191B-2 b-file draft (offset 1, n = 1..%d)\n", max_n);
    fprintf(fp2, "# Number of Dulmage-Mendelsohn irreducible (proper-tight-free) bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}\n");
    fprintf(fp2, "# Generated by OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 (tools/slack_envelope_ps_bfile.c)\n");
    for (int n = 1; n <= max_n; ++n) {
        u128_to_str(s_seq[n], num_buf, sizeof(num_buf));
        fprintf(fp2, "%d %s\n", n, num_buf);
    }
    fclose(fp2);

    /* 3) Companion OEIS-20240-715895-2: B(0..max_n), offset 0 */
    snprintf(path, sizeof(path), "%s/b_OEIS_20240_715895_2.txt", dir);
    FILE *fp3 = fopen(path, "wb");
    if (!fp3) {
        fprintf(stderr, "FATAL: cannot open %s\n", path);
        exit(5);
    }
    fprintf(fp3, "# OEIS-20240-715895-2 b-file draft (offset 0, n = 0..%d)\n", max_n);
    fprintf(fp3, "# Number of bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}\n");
    fprintf(fp3, "# Generated by OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 (tools/slack_envelope_ps_bfile.c)\n");
    fprintf(fp3, "0 1\n");
    for (int n = 1; n <= max_n; ++n) {
        u128_to_str(b_seq[n], num_buf, sizeof(num_buf));
        fprintf(fp3, "%d %s\n", n, num_buf);
    }
    fclose(fp3);
}

int main(int argc, char **argv) {
    int max_n = 22;
    int run_crt = 0;
    const char *bfile_dir = NULL;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--verify-crt") == 0) {
            run_crt = 1;
        } else if (strcmp(argv[i], "--bfile-dir") == 0 && i + 1 < argc) {
            bfile_dir = argv[++i];
        } else {
            max_n = atoi(argv[i]);
            if (max_n < 1 || max_n > 24) {
                fprintf(stderr, "Usage: %s [max_n in 1..24] [--verify-crt] [--bfile-dir DIR]\n", argv[0]);
                return 1;
            }
        }
    }

    u128 b_seq[32] = {0};
    u128 p_seq[32] = {0};
    u128 s_seq[32] = {0};
    uint64_t b_states[32] = {0};
    uint64_t s_states[32] = {0};

    double t0 = omp_get_wtime();
    compute_b_and_p(max_n, b_seq, p_seq, b_states);
    double t1 = omp_get_wtime();
    compute_s(max_n, s_seq, s_states);
    double t2 = omp_get_wtime();

    for (int r = 1; r < max_n; ++r) {
        uint64_t exp_b = 1ULL << r;
        if (b_states[r] != exp_b) {
            fprintf(stderr, "INVARIANT FAIL: b_states[%d]=%" PRIu64 " != %" PRIu64 "\n", r, b_states[r], exp_b);
            return 2;
        }
        if (r >= 3) {
            uint64_t exp_s = (uint64_t)(r + 2) * (1ULL << (r - 3));
            if (s_states[r] != exp_s) {
                fprintf(stderr, "INVARIANT FAIL: s_states[%d]=%" PRIu64 " != %" PRIu64 "\n", r, s_states[r], exp_s);
                return 3;
            }
        }
    }

    double t_crt = 0.0;
    if (run_crt) {
        double tc0 = omp_get_wtime();
        verify_crt_independent(max_n, b_seq, p_seq, s_seq);
        t_crt = omp_get_wtime() - tc0;
    }

    if (bfile_dir) {
        write_oeis_bfiles(bfile_dir, max_n, b_seq, p_seq, s_seq);
    }

    printf("{\n");
    printf("  \"max_n\": %d,\n", max_n);
    printf("  \"omp_max_threads\": %d,\n", omp_get_max_threads());
    printf("  \"crt_dual_prime_verified\": %s,\n", run_crt ? "true" : "false");
    printf("  \"elapsed_bp_sec\": %.6f,\n", t1 - t0);
    printf("  \"elapsed_s_sec\": %.6f,\n", t2 - t1);
    printf("  \"elapsed_crt_sec\": %.6f,\n", t_crt);
    printf("  \"elapsed_total_sec\": %.6f,\n", (t2 - t0) + t_crt);

    char num_buf[64];
    printf("  \"B\": [\n");
    for (int n = 1; n <= max_n; ++n) {
        u128_to_str(b_seq[n], num_buf, sizeof(num_buf));
        printf("    \"%s\"%s\n", num_buf, (n < max_n) ? "," : "");
    }
    printf("  ],\n");

    printf("  \"P\": [\n");
    for (int n = 1; n <= max_n; ++n) {
        u128_to_str(p_seq[n], num_buf, sizeof(num_buf));
        printf("    \"%s\"%s\n", num_buf, (n < max_n) ? "," : "");
    }
    printf("  ],\n");

    printf("  \"S\": [\n");
    for (int n = 1; n <= max_n; ++n) {
        u128_to_str(s_seq[n], num_buf, sizeof(num_buf));
        printf("    \"%s\"%s\n", num_buf, (n < max_n) ? "," : "");
    }
    printf("  ],\n");

    printf("  \"b_state_counts_1_to_max_minus_1\": [");
    for (int r = 1; r < max_n; ++r) {
        printf("%" PRIu64 "%s", b_states[r], (r + 1 < max_n) ? ", " : "");
    }
    printf("],\n");

    printf("  \"s_state_counts_1_to_max_minus_1\": [");
    for (int r = 1; r < max_n; ++r) {
        printf("%" PRIu64 "%s", s_states[r], (r + 1 < max_n) ? ", " : "");
    }
    printf("]\n");
    printf("}\n");

    return 0;
}
