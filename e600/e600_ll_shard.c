/*
 * SPDX-License-Identifier: MIT
 *
 * e600_ll_shard.c — Exact, sharded, checkpoint-resumable C11 + OpenMP solver
 * for Erdos Problem #600 (r = 2, locally linear graphs, OEIS A400028).
 *
 * Definition:
 *   T(n) = maximum number of triangles in an n-vertex locally linear graph G
 *          (every edge of G lies in a unique triangle; e(n, 2) = 3*T(n) + 1
 *          for n >= 3).
 *   Equivalently, maximum size of a 3-uniform hypergraph H on {0..n-1} that
 *   is linear (two triples share <= 1 vertex) and has no extra triangles in
 *   its shadow graph G(H) (adding {u,v,w} requires pairwise dist_G >= 3).
 *
 * Features:
 *   - Exact degree-sequence partition generator with active-vertex bound
 *     d_x + d_y + d_z <= floor((n_pos + 3) / 2), neighbor-capacity bound,
 *     and exact triple-slack budget Delta = T * S_max - sum(d_i^2) >= 0.
 *   - Sound isomorphism symmetry breaking via dynamic MRV star completion
 *     with virgin-block leaders + lexicographically ordered incident pairs.
 *   - Deterministic frontier sharding (--shard-mod M --shard-rem R
 *     --split-depth D) for parallel CI waves across hundreds of jobs.
 *   - Atomic checkpoint/resume (--ckpt-in / --ckpt-out / --max-wall-sec +
 *     SIGTERM/SIGINT handler) protected by embedded FIPS 180-4 SHA-256.
 *   - Built-in independent witness verifier executed before reporting SAT.
 */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#define MAXN 42
#define MAXT 84
#define MAX_PARTS 32768

/* -------------------- Embedded FIPS 180-4 SHA-256 -------------------- */

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_transform(sha256_ctx_t *ctx, const uint8_t data[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; ++i) {
        m[i] = ((uint32_t)data[i * 4] << 24) |
               ((uint32_t)data[i * 4 + 1] << 16) |
               ((uint32_t)data[i * 4 + 2] << 8) |
               ((uint32_t)data[i * 4 + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i - 15], 7) ^ rotr32(m[i - 15], 18) ^ (m[i - 15] >> 3);
        uint32_t s1 = rotr32(m[i - 2], 17) ^ rotr32(m[i - 2], 19) ^ (m[i - 2] >> 10);
        m[i] = m[i - 16] + s0 + m[i - 7] + s1;
    }
    uint32_t a = ctx->state[0], b = ctx->state[1], c = ctx->state[2], d = ctx->state[3];
    uint32_t e = ctx->state[4], f = ctx->state[5], g = ctx->state[6], h = ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += d;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->datalen = 0;
    ctx->bitlen = 0;
    ctx->state[0] = 0x6a09e667U; ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U; ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU; ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU; ctx->state[7] = 0x5be0cd19U;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512;
            ctx->datalen = 0;
        }
    }
}

static void sha256_final_hex(sha256_ctx_t *ctx, char out_hex[65]) {
    size_t i = ctx->datalen;
    if (ctx->datalen < 56) {
        ctx->data[i++] = 0x80U;
        while (i < 56) ctx->data[i++] = 0x00U;
    } else {
        ctx->data[i++] = 0x80U;
        while (i < 64) ctx->data[i++] = 0x00U;
        sha256_transform(ctx, ctx->data);
        memset(ctx->data, 0, 56);
    }
    ctx->bitlen += (uint64_t)ctx->datalen * 8ULL;
    for (int j = 0; j < 8; ++j) {
        ctx->data[63 - j] = (uint8_t)((ctx->bitlen >> (j * 8)) & 0xffU);
    }
    sha256_transform(ctx, ctx->data);
    static const char hex[] = "0123456789abcdef";
    for (int j = 0; j < 8; ++j) {
        uint32_t w = ctx->state[j];
        for (int k = 0; k < 4; ++k) {
            uint8_t byte = (uint8_t)((w >> ((3 - k) * 8)) & 0xffU);
            out_hex[j * 8 + k * 2] = hex[byte >> 4];
            out_hex[j * 8 + k * 2 + 1] = hex[byte & 0x0fU];
        }
    }
    out_hex[64] = '\0';
}

/* -------------------- Timing & Signals -------------------- */

static volatile sig_atomic_t g_sig_stop = 0;

static void handle_sig(int sig) {
    (void)sig;
    g_sig_stop = 1;
}

static double monotonic_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* -------------------- Data Structures -------------------- */

typedef struct {
    uint8_t u, v, w;
} triple_t;

typedef struct {
    uint8_t d[MAXN];
    int n_pos;
    int s_max;
    int slack0;
} deg_part_t;

typedef struct {
    int n;
    int target_t;
    int s_max;
    int slack_rem;
    int placed_t;
    uint8_t d[MAXN];
    uint8_t rem[MAXN];
    uint64_t adj[MAXN];
    uint64_t compat[MAXN]; /* dist >= 3 and rem > 0 */
    triple_t triples[MAXT];
} search_state_t;

static deg_part_t g_parts[MAX_PARTS];
static int g_num_parts = 0;

static const char *g_allowed_multisets = NULL;
static uint64_t g_z3_filter_fnv = 0ULL;

static bool validate_z3_survivors_spec(const char *spec, int n, int target_t) {
    if (!spec || !*spec) return false;
    const char *p = spec;
    while (*p) {
        int prev_deg = MAXN + 1;
        int sum_v = 0;
        int sum_d = 0;
        int pairs_in_clause = 0;
        while (*p && *p != ';') {
            if (pairs_in_clause > 0) {
                if (*p != ',') return false;
                p++;
            }
            if (*p < '0' || *p > '9') return false;
            long deg = 0;
            while (*p >= '0' && *p <= '9') {
                deg = deg * 10 + (*p - '0');
                if (deg >= MAXN) return false;
                p++;
            }
            if (*p != ':') return false;
            p++;
            if (*p < '0' || *p > '9') return false;
            long cnt = 0;
            while (*p >= '0' && *p <= '9') {
                cnt = cnt * 10 + (*p - '0');
                if (cnt > MAXN) return false;
                p++;
            }
            if (deg < 1 || cnt < 1 || deg >= prev_deg) return false;
            prev_deg = (int)deg;
            sum_v += (int)cnt;
            sum_d += (int)(deg * cnt);
            pairs_in_clause++;
        }
        if (pairs_in_clause == 0 || sum_v > n || sum_d != 3 * target_t) return false;
        if (*p == ';') {
            p++;
            if (!*p) return false;
        }
    }
    return true;
}

static bool multiset_allowed_by_z3(int n_pos, const uint8_t d[MAXN]) {
    if (!g_allowed_multisets || !*g_allowed_multisets) return true;
    int cnt[MAXN];
    memset(cnt, 0, sizeof(cnt));
    for (int i = 0; i < n_pos; ++i) cnt[d[i]]++;
    char spec[256];
    int off = 0;
    for (int k = MAXN - 1; k >= 1; --k) {
        if (cnt[k] > 0) {
            off += snprintf(spec + off, sizeof(spec) - (size_t)off, "%s%d:%d", (off ? "," : ""), k, cnt[k]);
        }
    }
    const char *p = g_allowed_multisets;
    size_t slen = strlen(spec);
    while (*p) {
        const char *semi = strchr(p, ';');
        size_t tok_len = semi ? (size_t)(semi - p) : strlen(p);
        if (tok_len == slen && strncmp(p, spec, slen) == 0) return true;
        if (!semi) break;
        p = semi + 1;
    }
    return false;
}

static uint64_t compute_z3_filter_fnv1a64(int n, const char *spec) {
    uint64_t h = 14695981039346656037ULL;
    for (const unsigned char *s = (const unsigned char *)spec; *s; ++s) {
        h ^= (uint64_t)(*s);
        h *= 1099511628211ULL;
    }
    h ^= (uint64_t)(unsigned)g_num_parts;
    h *= 1099511628211ULL;
    for (int p = 0; p < g_num_parts; ++p) {
        for (int i = 0; i < n; ++i) {
            h ^= (uint64_t)g_parts[p].d[i];
            h *= 1099511628211ULL;
        }
    }
    return h | 1ULL;
}

/* -------------------- Independent Witness Verifier -------------------- */

static bool verify_witness_exact(int n, int target_t, const triple_t *triples) {
    if (n < 0 || n > MAXN || target_t < 0 || target_t > MAXT) return false;
    uint64_t adj[MAXN];
    memset(adj, 0, sizeof(adj));
    int edge_count = 0;
    for (int i = 0; i < target_t; ++i) {
        int u = triples[i].u, v = triples[i].v, w = triples[i].w;
        if (u < 0 || v < 0 || w < 0 || u >= n || v >= n || w >= n) return false;
        if (!(u < v && v < w)) return false;
        if ((adj[u] >> v) & 1ULL) return false;
        if ((adj[u] >> w) & 1ULL) return false;
        if ((adj[v] >> w) & 1ULL) return false;
        adj[u] |= (1ULL << v) | (1ULL << w);
        adj[v] |= (1ULL << u) | (1ULL << w);
        adj[w] |= (1ULL << u) | (1ULL << v);
        edge_count += 3;
    }
    if (edge_count != 3 * target_t) return false;
    int graph_triangles = 0;
    for (int u = 0; u < n; ++u) {
        uint64_t nu = adj[u];
        for (int v = u + 1; v < n; ++v) {
            if (!((nu >> v) & 1ULL)) continue;
            uint64_t common = nu & adj[v];
            /* every edge uv must lie in EXACTLY 1 triangle */
            if (__builtin_popcountll(common) != 1) return false;
            uint64_t hi = common & (~((1ULL << (v + 1)) - 1ULL));
            graph_triangles += __builtin_popcountll(hi);
        }
    }
    return graph_triangles == target_t;
}

/* -------------------- Degree Partition Enumeration -------------------- */

static bool check_partition_feasible(int n, int target_t, const uint8_t d[MAXN], deg_part_t *out) {
    int n_pos = 0;
    int sum_d = 0;
    int sum_sq = 0;
    for (int i = 0; i < n; ++i) {
        if (d[i] > 0) n_pos++;
        sum_d += d[i];
        sum_sq += (int)d[i] * (int)d[i];
    }
    if (sum_d != 3 * target_t) return false;
    if (target_t == 0) {
        memcpy(out->d, d, (size_t)n);
        out->n_pos = 0;
        out->s_max = (n + 3) / 2;
        out->slack0 = 0;
        return true;
    }
    if (n_pos < 3) return false;
    int s_max = (n_pos + 3) / 2;
    int slack0 = target_t * s_max - sum_sq;
    if (slack0 < 0) return false;

    for (int i = 0; i < n_pos; ++i) {
        int di = d[i];
        if (2 * di > n_pos - 1) return false;
        int max_partner_d = s_max - di - 1;
        if (max_partner_d < 1) return false;

        int elig_degs[MAXN];
        int elig_cnt = 0;
        for (int j = 0; j < n_pos; ++j) {
            if (j == i) continue;
            if (d[j] >= 1 && d[j] <= max_partner_d) {
                elig_degs[elig_cnt++] = d[j];
            }
        }
        if (elig_cnt < 2 * di) return false;
        /* elig_degs is non-increasing; last 2*di entries are the smallest */
        int min_sum = 0;
        for (int k = elig_cnt - 2 * di; k < elig_cnt; ++k) {
            min_sum += elig_degs[k];
        }
        if (min_sum > di * (s_max - di)) return false;
    }

    if (!multiset_allowed_by_z3(n_pos, d)) return false;
    memcpy(out->d, d, (size_t)n);
    out->n_pos = n_pos;
    out->s_max = s_max;
    out->slack0 = slack0;
    return true;
}

static void gen_deg_rec(int n, int target_t, int idx, int max_val, int rem_sum, int rem_sq, uint8_t cur[MAXN]) {
    if (idx == n) {
        if (rem_sum == 0) {
            deg_part_t pt;
            if (check_partition_feasible(n, target_t, cur, &pt)) {
                if (g_num_parts < MAX_PARTS) {
                    g_parts[g_num_parts++] = pt;
                } else {
                    fprintf(stderr, "ERROR: MAX_PARTS exceeded\n");
                    exit(2);
                }
            }
        }
        return;
    }
    int slots_left = n - idx;
    if (rem_sum < 0 || rem_sq < 0 || rem_sum > slots_left * max_val) return;
    int q = rem_sum / slots_left;
    int r = rem_sum % slots_left;
    int min_sq = (slots_left - r) * q * q + r * (q + 1) * (q + 1);
    if (min_sq > rem_sq) return;
    int hi = max_val < rem_sum ? max_val : rem_sum;
    int lo = (rem_sum + slots_left - 1) / slots_left;
    if (rem_sum == 0) lo = 0;
    for (int v = hi; v >= lo; --v) {
        if (v * v <= rem_sq) {
            cur[idx] = (uint8_t)v;
            gen_deg_rec(n, target_t, idx + 1, v, rem_sum - v, rem_sq - v * v, cur);
        }
    }
}

static int cmp_part_balanced_first(const void *a, const void *b) {
    const deg_part_t *pa = (const deg_part_t *)a;
    const deg_part_t *pb = (const deg_part_t *)b;
    if (pa->n_pos != pb->n_pos) return pb->n_pos - pa->n_pos;
    if (pa->slack0 != pb->slack0) return pb->slack0 - pa->slack0;
    return memcmp(pa->d, pb->d, MAXN);
}

static void enumerate_degree_partitions(int n, int target_t) {
    g_num_parts = 0;
    uint8_t cur[MAXN];
    memset(cur, 0, sizeof(cur));
    int max_d = (n >= 1) ? ((n - 1) / 2) : 0;
    gen_deg_rec(n, target_t, 0, max_d, 3 * target_t, target_t * ((n + 3) / 2), cur);
    if (g_num_parts > 1) {
        qsort(g_parts, (size_t)g_num_parts, sizeof(deg_part_t), cmp_part_balanced_first);
    }
}

/* -------------------- State Manipulation & Pruning -------------------- */

static void init_state_from_part(int n, int target_t, const deg_part_t *pt, search_state_t *st) {
    memset(st, 0, sizeof(*st));
    st->n = n;
    st->target_t = target_t;
    st->s_max = pt->s_max;
    st->slack_rem = pt->slack0;
    st->placed_t = 0;
    uint64_t active_mask = 0;
    for (int i = 0; i < n; ++i) {
        st->d[i] = pt->d[i];
        st->rem[i] = pt->d[i];
        if (pt->d[i] > 0) active_mask |= (1ULL << i);
    }
    for (int i = 0; i < n; ++i) {
        if (st->rem[i] > 0) {
            uint64_t cm = active_mask & ~(1ULL << i);
            /* Filter out pairs (i, j) where d[i] + d[j] + 1 > s_max */
            for (int j = 0; j < n; ++j) {
                if (((cm >> j) & 1ULL) && ((int)st->d[i] + (int)st->d[j] + 1 > st->s_max)) {
                    cm &= ~(1ULL << j);
                }
            }
            st->compat[i] = cm;
        }
    }
}

static inline bool apply_triple(search_state_t *st, int u, int v, int w) {
    int slack_cost = st->s_max - ((int)st->d[u] + (int)st->d[v] + (int)st->d[w]);
    if (slack_cost < 0 || slack_cost > st->slack_rem) return false;
    st->slack_rem -= slack_cost;

    uint64_t old_au = st->adj[u];
    uint64_t old_av = st->adj[v];
    uint64_t old_aw = st->adj[w];

    int a = u, b = v, c = w;
    if (a > b) { int t = a; a = b; b = t; }
    if (b > c) { int t = b; b = c; c = t; }
    if (a > b) { int t = a; a = b; b = t; }
    st->triples[st->placed_t].u = (uint8_t)a;
    st->triples[st->placed_t].v = (uint8_t)b;
    st->triples[st->placed_t].w = (uint8_t)c;
    st->placed_t++;

    st->adj[u] |= (1ULL << v) | (1ULL << w);
    st->adj[v] |= (1ULL << u) | (1ULL << w);
    st->adj[w] |= (1ULL << u) | (1ULL << v);

    st->rem[u]--;
    st->rem[v]--;
    st->rem[w]--;

    /* New distance <= 2 pairs involve at least one of u, v, w */
    uint64_t lose_u = (1ULL << v) | (1ULL << w) | old_av | old_aw;
    uint64_t lose_v = (1ULL << u) | (1ULL << w) | old_au | old_aw;
    uint64_t lose_w = (1ULL << u) | (1ULL << v) | old_au | old_av;

    st->compat[u] &= ~lose_u;
    st->compat[v] &= ~lose_v;
    st->compat[w] &= ~lose_w;

    uint64_t tmp = lose_u;
    while (tmp) {
        int x = __builtin_ctzll(tmp);
        st->compat[x] &= ~(1ULL << u);
        tmp &= tmp - 1ULL;
    }
    tmp = lose_v;
    while (tmp) {
        int x = __builtin_ctzll(tmp);
        st->compat[x] &= ~(1ULL << v);
        tmp &= tmp - 1ULL;
    }
    tmp = lose_w;
    while (tmp) {
        int x = __builtin_ctzll(tmp);
        st->compat[x] &= ~(1ULL << w);
        tmp &= tmp - 1ULL;
    }

    uint64_t exhausted = 0;
    if (st->rem[u] == 0) { exhausted |= (1ULL << u); st->compat[u] = 0; }
    if (st->rem[v] == 0) { exhausted |= (1ULL << v); st->compat[v] = 0; }
    if (st->rem[w] == 0) { exhausted |= (1ULL << w); st->compat[w] = 0; }

    int n = st->n;
    if (exhausted) {
        uint64_t not_ex = ~exhausted;
        for (int i = 0; i < n; ++i) {
            st->compat[i] &= not_ex;
        }
    }

    /* Fast lookahead capacity check on every active vertex */
    for (int i = 0; i < n; ++i) {
        int ri = st->rem[i];
        if (ri == 0) continue;
        uint64_t ci = st->compat[i];
        if (__builtin_popcountll(ci) < 2 * ri) return false;
    }
    /* Exact closed-neighborhood union domination check on every placed triangle:
     * For any placed triangle {a,b,c}, |N_G[a] U N_G[b] U N_G[c]| == 2*(d[a]+d[b]+d[c]) - 3
     * in every valid completion, and every vertex in that union must lie in
     * {a,b,c} U adj[a..c] U compat[a..c]. */
    for (int t = 0; t < st->placed_t; ++t) {
        int a = st->triples[t].u;
        int b = st->triples[t].v;
        int c = st->triples[t].w;
        int req_u = 2 * ((int)st->d[a] + (int)st->d[b] + (int)st->d[c]) - 3;
        uint64_t m_abc = (1ULL << a) | (1ULL << b) | (1ULL << c);
        uint64_t reach = m_abc | st->adj[a] | st->adj[b] | st->adj[c] | st->compat[a] | st->compat[b] | st->compat[c];
        if (__builtin_popcountll(reach) < req_u) return false;
    }
    return true;
}

/* Count valid pairs (v, w) for vertex u and check local triangle capacity */
static inline int count_valid_pairs_for_u(const search_state_t *st, int u) {
    uint64_t cu = st->compat[u];
    int ru = st->rem[u];
    if (__builtin_popcountll(cu) < 2 * ru) return 0;
    int du = st->d[u];
    int s_max = st->s_max;
    int slack_rem = st->slack_rem;

    int total_pairs = 0;
    uint64_t participating = 0;
    uint64_t vm = cu;
    while (vm) {
        int v = __builtin_ctzll(vm);
        vm &= vm - 1ULL;
        uint64_t wm = cu & st->compat[v] & (~((1ULL << (v + 1)) - 1ULL));
        int dv = st->d[v];
        while (wm) {
            int w = __builtin_ctzll(wm);
            wm &= wm - 1ULL;
            int sc = s_max - (du + dv + (int)st->d[w]);
            if (sc >= 0 && sc <= slack_rem) {
                total_pairs++;
                participating |= (1ULL << v) | (1ULL << w);
            }
        }
    }
    if (total_pairs < ru) return 0;
    if (__builtin_popcountll(participating) < 2 * ru) return 0;
    return total_pairs;
}

static inline int choose_mrv_pivot(const search_state_t *st, bool *dead_out) {
    int best_u = -1;
    int best_pairs = 1000000000;
    int best_rem = -1;
    int n = st->n;
    *dead_out = false;

    for (int i = 0; i < n; ++i) {
        int ri = st->rem[i];
        if (ri == 0) continue;
        /* Virgin leader skip during pivot scan: identical virgin vertices in same block have identical pair count */
        if (st->adj[i] == 0 && i > 0 && st->d[i - 1] == st->d[i] && st->adj[i - 1] == 0) {
            continue;
        }
        int pcnt = count_valid_pairs_for_u(st, i);
        if (pcnt == 0) {
            *dead_out = true;
            return -1;
        }
        if (pcnt < best_pairs || (pcnt == best_pairs && ri > best_rem)) {
            best_pairs = pcnt;
            best_rem = ri;
            best_u = i;
        }
    }
    return best_u;
}

/* Check if virgin vertex x is the leader among available virgins in its degree block excluding skip1, skip2 */
static inline bool is_virgin_leader(const search_state_t *st, int x, int skip1, int skip2) {
    if (st->adj[x] != 0) return true;
    uint8_t dx = st->d[x];
    for (int y = x - 1; y >= 0 && st->d[y] == dx; --y) {
        if (y == skip1 || y == skip2) continue;
        if (st->adj[y] == 0) return false;
    }
    return true;
}

/* -------------------- Frontier Collector & Exact DFS -------------------- */

/*
 * Recursive search:
 *   If pivot_u == -1, select a new MRV pivot u (or finish if placed_t == target_t).
 *   While st->rem[pivot_u] > 0, keep adding triples {pivot_u, v, w} with
 *   (v, w) > (min_v, min_w) and virgin-block leader symmetry breaking.
 *   When collecting frontier (collect_mode == true && st->placed_t == split_depth &&
 *   (pivot_u == -1 || st->rem[pivot_u] == 0)): push to frontier!
 *   Wait: splitting ONLY at star-completion boundaries OR splitting at exact placed_t == split_depth?
 *   Wait: if we store (pivot_u, min_v, min_w) inside frontier item, we can split at EXACT placed_t == split_depth!
 */
typedef struct {
    search_state_t st;
    int pivot_u;
    int min_v;
    int min_w;
} frontier_item_t;

static frontier_item_t *g_fitems = NULL;
static size_t g_fitems_cap = 0;
static size_t g_fitems_len = 0;

static uint64_t fnv1a_fitem(uint64_t h, const frontier_item_t *fi) {
    h ^= (uint64_t)(uint32_t)fi->st.placed_t; h *= 1099511628211ULL;
    h ^= (uint64_t)(uint32_t)fi->st.slack_rem; h *= 1099511628211ULL;
    h ^= (uint64_t)(uint32_t)(fi->pivot_u + 128); h *= 1099511628211ULL;
    h ^= (uint64_t)(uint32_t)(fi->min_v + 128); h *= 1099511628211ULL;
    h ^= (uint64_t)(uint32_t)(fi->min_w + 128); h *= 1099511628211ULL;
    for (int i = 0; i < fi->st.n; ++i) {
        h ^= (uint64_t)fi->st.rem[i]; h *= 1099511628211ULL;
        h ^= fi->st.adj[i]; h *= 1099511628211ULL;
    }
    return h;
}

static void push_fitem(const search_state_t *st, int pivot_u, int min_v, int min_w) {
    if (g_fitems_len == g_fitems_cap) {
        size_t ncap = (g_fitems_cap == 0) ? 1024 : (g_fitems_cap * 2);
        frontier_item_t *nb = (frontier_item_t *)realloc(g_fitems, ncap * sizeof(frontier_item_t));
        if (!nb) {
            fprintf(stderr, "ERROR: realloc fitems failed\n");
            exit(2);
        }
        g_fitems = nb;
        g_fitems_cap = ncap;
    }
    g_fitems[g_fitems_len].st = *st;
    g_fitems[g_fitems_len].pivot_u = pivot_u;
    g_fitems[g_fitems_len].min_v = min_v;
    g_fitems[g_fitems_len].min_w = min_w;
    g_fitems_len++;
}

typedef struct {
    uint64_t nodes;
    int split_depth;
    bool collect_only;
    bool count_collect_nodes;
    double deadline_monotonic;
    volatile int *shared_found;
    volatile int *shared_timeout;
    search_state_t *sol_out;
} worker_ctx_t;

static bool dfs_rec(
    const search_state_t *st,
    int pivot_u,
    int min_v,
    int min_w,
    worker_ctx_t *wctx
) {
    if (wctx->collect_only && wctx->count_collect_nodes && st->placed_t < wctx->split_depth && st->placed_t < st->target_t) { wctx->nodes++; }
    if (!wctx->collect_only) {
        if (*wctx->shared_found || *wctx->shared_timeout || g_sig_stop) {
            return false;
        }
        wctx->nodes++;
        if ((wctx->nodes & 4095ULL) == 0ULL) {
            if (g_sig_stop || (wctx->deadline_monotonic > 0.0 && monotonic_sec() >= wctx->deadline_monotonic)) {
                *wctx->shared_timeout = 1;
                return false;
            }
        }
    }

    if (st->placed_t == st->target_t) {
        if (wctx->collect_only) {
            push_fitem(st, -1, -1, -1);
            return false;
        }
        if (!verify_witness_exact(st->n, st->target_t, st->triples)) {
            fprintf(stderr, "FATAL: internal witness verification failed!\n");
            exit(3);
        }
        #ifdef _OPENMP
        #pragma omp critical(sol_lock)
        #endif
        {
            if (!(*wctx->shared_found)) {
                *wctx->shared_found = 1;
                *wctx->sol_out = *st;
            }
        }
        return true;
    }

    if (wctx->collect_only && st->placed_t >= wctx->split_depth) {
        push_fitem(st, pivot_u, min_v, min_w);
        return false;
    }

    int u = pivot_u;
    int mv = min_v;
    int mw = min_w;
    if (u < 0 || st->rem[u] == 0) {
        bool dead = false;
        u = choose_mrv_pivot(st, &dead);
        if (dead || u < 0) return false;
        mv = -1;
        mw = -1;
    } else {
        /* Still completing pivot u: verify u still has enough valid pairs */
        if (count_valid_pairs_for_u(st, u) == 0) return false;
    }

    uint64_t cu = st->compat[u];
    int du = st->d[u];
    int s_max = st->s_max;

    uint64_t vm = cu;
    if (mv >= 0) {
        /* v >= mv */
        if (mv > 0) vm &= ~((1ULL << mv) - 1ULL);
    }

    while (vm) {
        int v = __builtin_ctzll(vm);
        vm &= vm - 1ULL;

        if (!is_virgin_leader(st, v, u, -1)) continue;

        uint64_t wm = cu & st->compat[v];
        int start_w = (v == mv && mw > v) ? (mw + 1) : (v + 1);
        if (start_w >= st->n) continue;
        wm &= ~((1ULL << start_w) - 1ULL);

        int dv = st->d[v];
        while (wm) {
            int w = __builtin_ctzll(wm);
            wm &= wm - 1ULL;

            int sc = s_max - (du + dv + (int)st->d[w]);
            if (sc < 0 || sc > st->slack_rem) continue;
            if (!is_virgin_leader(st, w, u, v)) continue;

            search_state_t nxt = *st;
            if (!apply_triple(&nxt, u, v, w)) continue;

            int next_u = (nxt.rem[u] > 0) ? u : -1;
            int next_mv = (nxt.rem[u] > 0) ? v : -1;
            int next_mw = (nxt.rem[u] > 0) ? w : -1;

            if (dfs_rec(&nxt, next_u, next_mv, next_mw, wctx)) {
                return true;
            }
            if (!wctx->collect_only && (*wctx->shared_found || *wctx->shared_timeout || g_sig_stop)) {
                return false;
            }
        }
    }
    return false;
}

/* -------------------- Checkpoint I/O (SHA-256 Verified) -------------------- */

static bool load_checkpoint(
    const char *path,
    int n,
    int target_t,
    int shard_mod,
    int shard_rem,
    int split_depth,
    size_t assigned_cnt,
    uint8_t *done_arr,
    uint64_t *prev_nodes_out,
    double *prev_elapsed_out
) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return false; }
    long fsz = ftell(fp);
    if (fsz <= 0) { fclose(fp); return false; }
    rewind(fp);
    char *buf = (char *)malloc((size_t)fsz + 1);
    if (!buf) { fclose(fp); return false; }
    size_t rd = fread(buf, 1, (size_t)fsz, fp);
    fclose(fp);
    if (rd != (size_t)fsz) { free(buf); return false; }
    buf[rd] = '\0';

    /* Find final line "sha256=<64hex>\n" */
    char *sha_pos = strstr(buf, "\nsha256=");
    if (!sha_pos) { free(buf); return false; }
    size_t body_len = (size_t)(sha_pos - buf) + 1; /* include newline before sha256= */
    const char *file_hex = sha_pos + 8;
    if (strlen(file_hex) < 64) { free(buf); return false; }

    sha256_ctx_t sctx;
    char calc_hex[65];
    sha256_init(&sctx);
    sha256_update(&sctx, (const uint8_t *)buf, body_len);
    sha256_final_hex(&sctx, calc_hex);
    if (strncmp(file_hex, calc_hex, 64) != 0) {
        fprintf(stderr, "ERROR: checkpoint SHA-256 mismatch (%s)\n", path);
        free(buf);
        exit(4);
    }

    int cn = -1, ct = -1, cmod = -1, crem = -1, cdep = -1;
    unsigned long long cassigned = 0, cnodes = 0, cz3fnv = 0ULL;
    double celapsed = 0.0;
    char *bits_line = NULL;

    char *saveptr = NULL;
    char *line = strtok_r(buf, "\n", &saveptr);
    while (line) {
        if (strncmp(line, "sha256=", 7) == 0) break;
        if (sscanf(line, "n=%d", &cn) == 1) {}
        else if (sscanf(line, "target_t=%d", &ct) == 1) {}
        else if (sscanf(line, "shard_mod=%d", &cmod) == 1) {}
        else if (sscanf(line, "shard_rem=%d", &crem) == 1) {}
        else if (sscanf(line, "split_depth=%d", &cdep) == 1) {}
        else if (sscanf(line, "assigned_cnt=%llu", &cassigned) == 1) {}
        else if (sscanf(line, "completed_nodes=%llu", &cnodes) == 1) {}
        else if (sscanf(line, "elapsed_sec=%lf", &celapsed) == 1) {}
        else if (sscanf(line, "z3_filter_fnv1a64=%llx", &cz3fnv) == 1) {}
        else if (strncmp(line, "done_bits=", 10) == 0) { bits_line = line + 10; }
        line = strtok_r(NULL, "\n", &saveptr);
    }

    if (cn != n || ct != target_t || cmod != shard_mod || crem != shard_rem ||
        cdep != split_depth || (size_t)cassigned != assigned_cnt || (uint64_t)cz3fnv != g_z3_filter_fnv || !bits_line ||
        strlen(bits_line) != assigned_cnt) {
        fprintf(stderr, "ERROR: checkpoint metadata mismatch (%s)\n", path);
        free(buf);
        exit(4);
    }
    for (size_t i = 0; i < assigned_cnt; ++i) {
        done_arr[i] = (bits_line[i] == '1') ? 1U : 0U;
    }
    *prev_nodes_out = (uint64_t)cnodes;
    *prev_elapsed_out = celapsed;
    free(buf);
    return true;
}

static bool save_checkpoint_atomic(
    const char *path,
    int n,
    int target_t,
    int shard_mod,
    int shard_rem,
    int split_depth,
    size_t assigned_cnt,
    const uint8_t *done_arr,
    uint64_t completed_nodes,
    double total_elapsed
) {
    size_t done_cnt = 0;
    for (size_t i = 0; i < assigned_cnt; ++i) {
        if (done_arr[i]) done_cnt++;
    }
    size_t cap = 512 + assigned_cnt + 128;
    char *body = (char *)malloc(cap);
    if (!body) return false;
    int off = snprintf(
        body, cap,
        "format=e600_ll_ckpt_v1\n"
        "n=%d\n"
        "target_t=%d\n"
        "shard_mod=%d\n"
        "shard_rem=%d\n"
        "split_depth=%d\n"
        "assigned_cnt=%zu\n"
        "done_cnt=%zu\n"
        "completed_nodes=%" PRIu64 "\n"
        "elapsed_sec=%.6f\n",
        n, target_t, shard_mod, shard_rem, split_depth,
        assigned_cnt, done_cnt, completed_nodes, total_elapsed
    );
    if (g_z3_filter_fnv != 0ULL) {
        off += snprintf(body + off, cap - (size_t)off, "z3_filter_fnv1a64=%016" PRIx64 "\n", g_z3_filter_fnv);
    }
    off += snprintf(body + off, cap - (size_t)off, "done_bits=");
    for (size_t i = 0; i < assigned_cnt; ++i) {
        body[(size_t)off + i] = done_arr[i] ? '1' : '0';
    }
    size_t blen = (size_t)off + assigned_cnt;
    body[blen++] = '\n';

    sha256_ctx_t sctx;
    char hex[65];
    sha256_init(&sctx);
    sha256_update(&sctx, (const uint8_t *)body, blen);
    sha256_final_hex(&sctx, hex);

    char tmp_path[1024];
    snprintf(tmp_path, sizeof(tmp_path), "%s.tmp", path);
    FILE *fp = fopen(tmp_path, "wb");
    if (!fp) { free(body); return false; }
    size_t w1 = fwrite(body, 1, blen, fp);
    int w2 = fprintf(fp, "sha256=%s\n", hex);
    int fl = fflush(fp);
    int cl = fclose(fp);
    free(body);
    if (w1 != blen || w2 < 70 || fl != 0 || cl != 0) return false;
    if (rename(tmp_path, path) != 0) return false;
    return true;
}

/* -------------------- CLI & Main -------------------- */

static void usage(const char *prog) {
    fprintf(
        stderr,
        "Usage: %s --n N --target-t T [--shard-mod M --shard-rem R] [--split-depth D]\n"
        "          [--subshard-mod SM --subshard-rem SR] [--subsplit-min MIN]\n"
        "          [--threads TH] [--max-wall-sec SEC] [--ckpt-in FILE] [--ckpt-out FILE]\n"
        "          [--json-out FILE] [--enumerate-partitions] [--z3-survivors SPEC]\n",
        prog
    );
}

int main(int argc, char **argv) {
    int n = -1;
    int target_t = -1;
    int shard_mod = 1;
    int shard_rem = 0;
    int split_depth = 2;
    int subshard_mod = 1;
    int subshard_rem = 0;
    int subsplit_min = 0;
    int threads = 1;
    double max_wall_sec = 0.0;
    const char *ckpt_in = NULL;
    const char *ckpt_out = NULL;
    const char *json_out = NULL;
    bool enum_parts_only = false;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--n") == 0 && i + 1 < argc) n = atoi(argv[++i]);
        else if (strcmp(argv[i], "--target-t") == 0 && i + 1 < argc) target_t = atoi(argv[++i]);
        else if (strcmp(argv[i], "--shard-mod") == 0 && i + 1 < argc) shard_mod = atoi(argv[++i]);
        else if (strcmp(argv[i], "--shard-rem") == 0 && i + 1 < argc) shard_rem = atoi(argv[++i]);
        else if (strcmp(argv[i], "--split-depth") == 0 && i + 1 < argc) split_depth = atoi(argv[++i]);
        else if (strcmp(argv[i], "--subshard-mod") == 0 && i + 1 < argc) subshard_mod = atoi(argv[++i]);
        else if (strcmp(argv[i], "--subshard-rem") == 0 && i + 1 < argc) subshard_rem = atoi(argv[++i]);
        else if (strcmp(argv[i], "--subsplit-min") == 0 && i + 1 < argc) subsplit_min = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-wall-sec") == 0 && i + 1 < argc) max_wall_sec = atof(argv[++i]);
        else if (strcmp(argv[i], "--ckpt-in") == 0 && i + 1 < argc) ckpt_in = argv[++i];
        else if (strcmp(argv[i], "--ckpt-out") == 0 && i + 1 < argc) ckpt_out = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--enumerate-partitions") == 0) enum_parts_only = true;
        else if (strcmp(argv[i], "--z3-survivors") == 0 && i + 1 < argc) g_allowed_multisets = argv[++i];
        else {
            usage(argv[0]);
            return 2;
        }
    }

    if (n < 0 || n > MAXN || target_t < 0 || target_t > MAXT ||
        shard_mod < 1 || shard_rem < 0 || shard_rem >= shard_mod ||
        subshard_mod < 1 || subshard_rem < 0 || subshard_rem >= subshard_mod ||
        subsplit_min < 0 || split_depth < 0 || split_depth > MAXT || threads < 1) {
        usage(argv[0]);
        return 2;
    }

    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = handle_sig;
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGINT, &sa, NULL);

    double t_start = monotonic_sec();
    double deadline = (max_wall_sec > 0.0) ? (t_start + max_wall_sec) : 0.0;

    if (g_allowed_multisets != NULL && !validate_z3_survivors_spec(g_allowed_multisets, n, target_t)) {
        fprintf(stderr, "ERROR: invalid --z3-survivors specification for (n=%d, T=%d): %s\n", n, target_t, g_allowed_multisets);
        return 2;
    }
    enumerate_degree_partitions(n, target_t);
    if (g_allowed_multisets != NULL) {
        g_z3_filter_fnv = compute_z3_filter_fnv1a64(n, g_allowed_multisets);
    }

    if (enum_parts_only) {
        printf("n=%d target_t=%d feasible_partitions=%d\n", n, target_t, g_num_parts);
        for (int p = 0; p < g_num_parts; ++p) {
            printf("  part[%d] n_pos=%d s_max=%d slack0=%d deg=[",
                   p, g_parts[p].n_pos, g_parts[p].s_max, g_parts[p].slack0);
            for (int i = 0; i < n; ++i) {
                printf("%s%u", (i ? "," : ""), (unsigned)g_parts[p].d[i]);
            }
            printf("]\n");
        }
        return 0;
    }

    /* Deterministic single-threaded frontier generation up to split_depth */
    g_fitems_len = 0;
    int eff_split = (target_t < split_depth) ? target_t : split_depth;
    for (int p = 0; p < g_num_parts; ++p) {
        search_state_t root;
        init_state_from_part(n, target_t, &g_parts[p], &root);
        if (eff_split == 0) {
            push_fitem(&root, -1, -1, -1);
        } else {
            worker_ctx_t cctx;
            memset(&cctx, 0, sizeof(cctx));
            cctx.split_depth = eff_split;
            cctx.collect_only = true;
            dfs_rec(&root, -1, -1, -1, &cctx);
        }
    }

    /* Filter frontier items belonging to (shard_rem mod shard_mod) */
    size_t total_frontier = g_fitems_len;
    size_t assigned_cnt = 0;
    for (size_t idx = (size_t)shard_rem; idx < total_frontier; idx += (size_t)shard_mod) {
        assigned_cnt++;
    }

    uint8_t *done_arr = (uint8_t *)calloc(assigned_cnt > 0 ? assigned_cnt : 1, 1);
    uint64_t *item_nodes = (uint64_t *)calloc(assigned_cnt > 0 ? assigned_cnt : 1, sizeof(uint64_t));
    if (!done_arr || !item_nodes) {
        fprintf(stderr, "ERROR: calloc failed\n");
        return 2;
    }

    uint64_t prev_completed_nodes = 0;
    double prev_elapsed_sec = 0.0;
    bool resumed = false;
    if (ckpt_in) {
        resumed = load_checkpoint(
            ckpt_in, n, target_t, shard_mod, shard_rem, eff_split,
            assigned_cnt, done_arr, &prev_completed_nodes, &prev_elapsed_sec
        );
    }

    #ifdef _OPENMP
    omp_set_num_threads(threads);
    #endif

    volatile int shared_found = 0;
    volatile int shared_timeout = 0;
    search_state_t witness_st;
    memset(&witness_st, 0, sizeof(witness_st));
    uint64_t partial_aborted_nodes = 0;

    size_t rem_undone = 0;
    for (size_t i = 0; i < assigned_cnt; ++i) if (!done_arr[i]) rem_undone++;
    size_t base_done_cnt = assigned_cnt - rem_undone;
    uint64_t sub_fnv = 14695981039346656037ULL;
    size_t tot_sub_total = 0;
    size_t tot_sub_assigned = 0;
    size_t tot_sub_done = 0;
    uint64_t tot_sub_exp_nodes = 0;
    uint64_t tot_sub_leaf_nodes = 0;
    bool used_subshard = (subshard_mod > 1);

    if (rem_undone > 0 && (subshard_mod > 1 || (threads > 1 && rem_undone <= (size_t)(threads * 4) && eff_split < target_t))) {
        /* Adaptive level-by-level (+1) intra-item sub-splitting & cross-runner sub-sharding */
        frontier_item_t *tail_items = (frontier_item_t *)malloc(rem_undone * sizeof(frontier_item_t));
        size_t *tail_aidx = (size_t *)malloc(rem_undone * sizeof(size_t));
        size_t tc = 0;
        for (size_t aidx = 0; aidx < assigned_cnt; ++aidx) {
            if (!done_arr[aidx]) {
                tail_items[tc] = g_fitems[(size_t)shard_rem + aidx * (size_t)shard_mod];
                tail_aidx[tc] = aidx;
                tc++;
            }
        }
        for (size_t t = 0; t < tc && !shared_found && !shared_timeout && !g_sig_stop; ++t) {
            frontier_item_t *cur_buf = (frontier_item_t *)malloc(sizeof(frontier_item_t));
            cur_buf[0] = tail_items[t];
            size_t cur_len = 1;
            int d_cur = tail_items[t].st.placed_t;
            uint64_t exp_nodes = 0;
            size_t eff_sub_min = (subsplit_min > 0) ? (size_t)subsplit_min : (size_t)(subshard_mod * 256);
            while (cur_len > 0 && cur_len < eff_sub_min && exp_nodes < 65536ULL && d_cur < target_t) {
                g_fitems_len = 0;
                for (size_t ci = 0; ci < cur_len; ++ci) {
                    if (cur_buf[ci].st.placed_t >= target_t) {
                        push_fitem(&cur_buf[ci].st, cur_buf[ci].pivot_u, cur_buf[ci].min_v, cur_buf[ci].min_w);
                    } else {
                        worker_ctx_t cctx;
                        memset(&cctx, 0, sizeof(cctx));
                        cctx.split_depth = d_cur + 1;
                        cctx.collect_only = true;
                        cctx.count_collect_nodes = true;
                        dfs_rec(&cur_buf[ci].st, cur_buf[ci].pivot_u, cur_buf[ci].min_v, cur_buf[ci].min_w, &cctx);
                        exp_nodes += cctx.nodes;
                    }
                }
                free(cur_buf);
                cur_len = g_fitems_len;
                cur_buf = (frontier_item_t *)malloc((cur_len > 0 ? cur_len : 1) * sizeof(frontier_item_t));
                if (cur_len > 0) memcpy(cur_buf, g_fitems, cur_len * sizeof(frontier_item_t));
                d_cur++;
            }
            for (size_t si = 0; si < cur_len; ++si) {
                sub_fnv = fnv1a_fitem(sub_fnv, &cur_buf[si]);
            }
            size_t my_sub_asg = 0;
            for (size_t si = (size_t)subshard_rem; si < cur_len; si += (size_t)subshard_mod) my_sub_asg++;
            uint64_t leaf_nodes = 0;
            size_t my_sub_done = 0;
            #ifdef _OPENMP
            #pragma omp parallel for schedule(dynamic, 1) reduction(+:leaf_nodes, partial_aborted_nodes, my_sub_done)
            #endif
            for (size_t k = 0; k < my_sub_asg; ++k) {
                if (shared_found || shared_timeout || g_sig_stop) continue;
                if (deadline > 0.0 && monotonic_sec() >= deadline) { shared_timeout = 1; continue; }
                size_t sidx = (size_t)subshard_rem + k * (size_t)subshard_mod;
                const frontier_item_t *sfi = &cur_buf[sidx];
                worker_ctx_t wctx;
                memset(&wctx, 0, sizeof(wctx));
                wctx.split_depth = d_cur;
                wctx.collect_only = false;
                wctx.deadline_monotonic = deadline;
                wctx.shared_found = &shared_found;
                wctx.shared_timeout = &shared_timeout;
                wctx.sol_out = &witness_st;
                dfs_rec(&sfi->st, sfi->pivot_u, sfi->min_v, sfi->min_w, &wctx);
                if (!shared_timeout && !g_sig_stop) {
                    leaf_nodes += wctx.nodes;
                    my_sub_done += 1;
                } else {
                    partial_aborted_nodes += wctx.nodes;
                }
            }
            free(cur_buf);
            tot_sub_total += cur_len;
            tot_sub_assigned += my_sub_asg;
            tot_sub_done += my_sub_done;
            tot_sub_exp_nodes += exp_nodes;
            tot_sub_leaf_nodes += leaf_nodes;
            if (!used_subshard && (shared_found || (my_sub_done == my_sub_asg && !shared_timeout && !g_sig_stop))) {
                item_nodes[tail_aidx[t]] = exp_nodes + leaf_nodes;
                done_arr[tail_aidx[t]] = 1U;
            }
        }
        free(tail_items);
        free(tail_aidx);
    } else {
    #ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:partial_aborted_nodes)
    #endif
    for (size_t aidx = 0; aidx < assigned_cnt; ++aidx) {
        if (done_arr[aidx]) continue;
        if (shared_found || shared_timeout || g_sig_stop) continue;
        if (deadline > 0.0 && monotonic_sec() >= deadline) {
            shared_timeout = 1;
            continue;
        }

        size_t fidx = (size_t)shard_rem + aidx * (size_t)shard_mod;
        const frontier_item_t *fi = &g_fitems[fidx];

        worker_ctx_t wctx;
        memset(&wctx, 0, sizeof(wctx));
        wctx.nodes = 0;
        wctx.split_depth = eff_split;
        wctx.collect_only = false;
        wctx.deadline_monotonic = deadline;
        wctx.shared_found = &shared_found;
        wctx.shared_timeout = &shared_timeout;
        wctx.sol_out = &witness_st;

        bool sat = dfs_rec(&fi->st, fi->pivot_u, fi->min_v, fi->min_w, &wctx);
        if (sat) {
            item_nodes[aidx] = wctx.nodes;
            done_arr[aidx] = 1U;
        } else if (!shared_found && !shared_timeout && !g_sig_stop) {
            item_nodes[aidx] = wctx.nodes;
            done_arr[aidx] = 1U;
        } else {
            partial_aborted_nodes += wctx.nodes;
        }
    }
    }

    double run_elapsed = monotonic_sec() - t_start;
    double total_elapsed = prev_elapsed_sec + run_elapsed;

    uint64_t new_completed_nodes = 0;
    size_t done_cnt = 0;
    for (size_t i = 0; i < assigned_cnt; ++i) {
        new_completed_nodes += item_nodes[i];
        if (done_arr[i]) done_cnt++;
    }
    uint64_t total_completed_nodes = prev_completed_nodes + new_completed_nodes;
    if (used_subshard) {
        new_completed_nodes = (subshard_rem == 0 ? tot_sub_exp_nodes : 0ULL) + tot_sub_leaf_nodes;
        total_completed_nodes = (subshard_rem == 0 ? (prev_completed_nodes + tot_sub_exp_nodes) : 0ULL) + tot_sub_leaf_nodes;
    }

    const char *status_str = "UNSAT";
    int exit_code = 0;
    if (shared_found) {
        if (!verify_witness_exact(n, target_t, witness_st.triples)) {
            fprintf(stderr, "FATAL: post-run witness verification failed!\n");
            return 3;
        }
        status_str = "SAT";
        exit_code = 0;
    } else if (used_subshard) {
        if (tot_sub_done < tot_sub_assigned || shared_timeout || g_sig_stop) {
            status_str = "PARTIAL_CHECKPOINT";
            exit_code = 75;
        } else {
            done_cnt = assigned_cnt;
        }
    } else if (done_cnt < assigned_cnt) {
        status_str = "PARTIAL_CHECKPOINT";
        exit_code = 75;
    }

    if (ckpt_out && !used_subshard) {
        if (!save_checkpoint_atomic(
                ckpt_out, n, target_t, shard_mod, shard_rem, eff_split,
                assigned_cnt, done_arr, total_completed_nodes, total_elapsed)) {
            fprintf(stderr, "ERROR: failed to write checkpoint %s\n", ckpt_out);
            return 4;
        }
    }

    double nps = (run_elapsed > 1e-9) ? ((double)(new_completed_nodes + partial_aborted_nodes) / run_elapsed) : 0.0;

    printf("RESULT=%s n=%d target_t=%d e_cand=%d partitions=%d frontier=%zu shard=%d/%d "
           "done=%zu/%zu resumed=%d completed_nodes=%" PRIu64 " run_nodes=%" PRIu64 " "
           "run_sec=%.4f total_sec=%.4f nodes_per_sec=%.1f threads=%d\n",
           status_str, n, target_t, (n >= 3 ? 3 * target_t + 1 : 0),
           g_num_parts, total_frontier, shard_rem, shard_mod,
           done_cnt, assigned_cnt, resumed ? 1 : 0,
           total_completed_nodes, new_completed_nodes + partial_aborted_nodes,
           run_elapsed, total_elapsed, nps, threads);

    if (shared_found) {
        printf("WITNESS_TRIPLES=[");
        for (int i = 0; i < target_t; ++i) {
            printf("%s[%u,%u,%u]", (i ? "," : ""),
                   (unsigned)witness_st.triples[i].u,
                   (unsigned)witness_st.triples[i].v,
                   (unsigned)witness_st.triples[i].w);
        }
        printf("]\n");
    }

    if (json_out) {
        FILE *jf = fopen(json_out, "wb");
        if (!jf) {
            fprintf(stderr, "ERROR: failed to open json_out %s\n", json_out);
            return 4;
        }
        fprintf(jf, "{\n");
        fprintf(jf, "  \"status\": \"%s\",\n", status_str);
        fprintf(jf, "  \"n\": %d,\n", n);
        fprintf(jf, "  \"target_t\": %d,\n", target_t);
        fprintf(jf, "  \"e_n_2_candidate\": %d,\n", (n >= 3 ? 3 * target_t + 1 : 0));
        fprintf(jf, "  \"feasible_partitions\": %d,\n", g_num_parts);
        fprintf(jf, "  \"split_depth\": %d,\n", eff_split);
        fprintf(jf, "  \"total_frontier\": %zu,\n", total_frontier);
        fprintf(jf, "  \"shard_mod\": %d,\n", shard_mod);
        fprintf(jf, "  \"shard_rem\": %d,\n", shard_rem);
        fprintf(jf, "  \"assigned_items\": %zu,\n", assigned_cnt);
        fprintf(jf, "  \"done_items\": %zu,\n", done_cnt);
        fprintf(jf, "  \"resumed\": %s,\n", resumed ? "true" : "false");
        fprintf(jf, "  \"completed_nodes\": %" PRIu64 ",\n", total_completed_nodes);
        fprintf(jf, "  \"run_nodes\": %" PRIu64 ",\n", new_completed_nodes + partial_aborted_nodes);
        fprintf(jf, "  \"run_sec\": %.6f,\n", run_elapsed);
        fprintf(jf, "  \"total_sec\": %.6f,\n", total_elapsed);
        fprintf(jf, "  \"nodes_per_sec\": %.2f,\n", nps);
        fprintf(jf, "  \"threads\": %d", threads);
        if (used_subshard) {
            fprintf(jf, ",\n  \"subshard_mod\": %d,\n  \"subshard_rem\": %d", subshard_mod, subshard_rem);
            fprintf(jf, ",\n  \"base_done_items\": %zu,\n  \"base_completed_nodes\": %" PRIu64, base_done_cnt, prev_completed_nodes);
            fprintf(jf, ",\n  \"subfrontier_total\": %zu,\n  \"subfrontier_assigned\": %zu,\n  \"subfrontier_done\": %zu", tot_sub_total, tot_sub_assigned, tot_sub_done);
            fprintf(jf, ",\n  \"subfrontier_fnv1a64\": \"%016" PRIx64 "\"", sub_fnv);
            fprintf(jf, ",\n  \"sub_expansion_nodes\": %" PRIu64 ",\n  \"sub_leaf_nodes\": %" PRIu64, tot_sub_exp_nodes, tot_sub_leaf_nodes);
        }
        if (shared_found) {
            fprintf(jf, ",\n  \"witness_triples\": [");
            for (int i = 0; i < target_t; ++i) {
                fprintf(jf, "%s[%u,%u,%u]", (i ? "," : ""),
                        (unsigned)witness_st.triples[i].u,
                        (unsigned)witness_st.triples[i].v,
                        (unsigned)witness_st.triples[i].w);
            }
            fprintf(jf, "]\n");
        } else {
            fprintf(jf, "\n");
        }
        fprintf(jf, "}\n");
        fclose(jf);
    }

    free(done_arr);
    free(item_nodes);
    free(g_fitems);
    return exit_code;
}
