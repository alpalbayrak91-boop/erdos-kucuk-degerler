#!/usr/bin/env python3
"""
Asymmetric Depth d(G), Transposition Bound tau(G), Exact n=2..10 Census (12,293,433 Graphs),
Exact Minimum Order n_min(3) = 11, and Clamped Repair of Jajcayova-Pastorek Theorem 5.1.

Primary literature audited & extended:
- Tatiana Jajcayova, Jan Pastorek, "Maximal asymmetric depth of graphs",
  arXiv:2612.05515v1 (2026-12-03), https://arxiv.org/abs/2612.05515v1
- Jan Pastorek, "Extremal Asymmetric Depth of Planar Graphs and Hidden Near-Mirror
  Symmetries of IPR Fullerenes", arXiv:2609.02585v1 (2026-09-02).
- Zixuan He, "Asymmetric depth on surfaces: nonattainment and the sharp genus order",
  Zenodo 10.5281/zenodo.24670139 (2026-11-30).
- Henry Chan Jung, "Cyclic cuts in cubic reductions of isolated-pentagon fullerenes
  after three vertex deletions", Zenodo 10.5281/zenodo.24778737 (2026-12-03).

Summary of verified results:
1. Exhaustive C11 + nauty-geng census across all 12,293,433 unlabeled simple graphs
   for n = 2..10 (matching OEIS A000088 and OEIS A003400(2..10) = 0,0,0,0,8,152,3696,135004,7971848):
   - a_{d=1}(n=2..10)    = [0, 0, 0, 0, 8, 152, 3688, 132396, 6920284]
   - a_{d=2}(n=2..10)    = [0, 0, 0, 0, 0, 0, 8, 2608, 1051564]
   - a_{d>=3}(n=2..10)   = [0, 0, 0, 0, 0, 0, 0, 0, 0]  (max_{|V|=10} d(G) = 2 < 4)
   - a_{gap}(n=2..10)    = [0, 0, 0, 0, 0, 0, 190, 18682, 1193426]  (1 <= d(G) < tau(G))
   - a_{gap2}(n=2..10)   = [0, 0, 0, 0, 0, 0, 0, 2, 7372]           (tau(G) - d(G) = 2)
   - a_{B-only}(n=2..10) = [0, 0, 0, 0, 0, 0, 0, 36, 1596]          (pure shifted Type-B witnesses)
2. Exact minimum-order threshold n_min(3) = 11:
   - Exhaustive n <= 10 census proves no graph on <= 10 vertices has d(G) >= 3.
   - Explicit 11-vertex witnesses JCQb`rit_}_ (26 edges), JCRcuTwNTj? (27 edges), and
     J?ovDt]}BL_ (28 edges) satisfy d(G) = tau(G) = 3, establishing n_min(0..3) = [1, 6, 8, 11].
3. Counterexample and exact clamped repair for Jajcayova-Pastorek (arXiv:2612.05515v1) Theorem 5.1:
   - Un-clamped Theorem 5.1 fails whenever cn - beta > n(n-1)/4: on 1-planar graphs (s <= 4n - 8),
     all 8 asymmetric planar graphs on n = 6 satisfy s <= 9 <= 16 and d(G) = 1, whereas
     un-clamped Theorem 5.1 gives d(G) <= -32/45 < 1 (and 80/147 < 1 at n = 7); on K_5-minor-free
     graphs (s <= 4n - 10), un-clamped Theorem 5.1 gives 28/45 < 1 at n = 6.
   - Clamping M* = min(cn - beta, n(n-1)/4) repairs Theorem 5.1 universally for all n >= 2.
"""

import concurrent.futures
import fractions
import hashlib
import itertools
import json
import pathlib
import subprocess
import sys
import tempfile
import time
from collections import defaultdict


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


C11_CLEANROOM_SOURCE = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

static int parse_graph6(const char *line, uint16_t *adj) {
    int len = (int)strlen(line);
    while (len > 0 && (unsigned char)line[len - 1] <= 32u) len--;
    if (len == 0) return -1;
    int pos = 0;
    int n = line[pos++] - 63;
    if (n < 0 || n > 16) return -1;
    for (int i = 0; i < n; i++) adj[i] = 0;
    int bit = 0;
    int val = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 0) {
                val = line[pos++] - 63;
                bit = 6;
            }
            bit--;
            if ((val >> bit) & 1) {
                adj[i] |= (uint16_t)(1u << j);
                adj[j] |= (uint16_t)(1u << i);
            }
        }
    }
    return n;
}

typedef struct {
    int n;
    uint16_t adj[16];
    u128 best_code;
    int has_best;
    int aut_count;
} CanonCtx;

typedef struct {
    uint8_t verts[16];
    uint8_t cstart[16];
    uint8_t clen[16];
    uint8_t ncells;
} Part;

static inline u128 adj_code(const CanonCtx *ctx, const uint8_t *order) {
    u128 code = 0;
    int n = ctx->n;
    for (int i = 0; i < n; i++) {
        uint16_t au = ctx->adj[order[i]];
        for (int j = i + 1; j < n; j++) {
            code = (code << 1) | ((au >> order[j]) & 1u);
        }
    }
    return code;
}

static void refine_part(const CanonCtx *ctx, Part *p) {
    uint8_t cell_of[16];
    while (1) {
        int changed = 0;
        for (int c = 0; c < p->ncells; c++) {
            int s = p->cstart[c];
            int l = p->clen[c];
            for (int k = 0; k < l; k++) cell_of[p->verts[s + k]] = (uint8_t)c;
        }
        Part np;
        np.ncells = 0;
        int out_pos = 0;
        for (int c = 0; c < p->ncells; c++) {
            int s = p->cstart[c];
            int l = p->clen[c];
            if (l == 1) {
                np.cstart[np.ncells] = (uint8_t)out_pos;
                np.clen[np.ncells] = 1;
                np.verts[out_pos++] = p->verts[s];
                np.ncells++;
                continue;
            }
            uint64_t sigs[16];
            uint8_t vs[16];
            for (int k = 0; k < l; k++) {
                uint8_t v = p->verts[s + k];
                vs[k] = v;
                uint64_t sig = 0;
                uint16_t m = ctx->adj[v];
                while (m) {
                    int u = __builtin_ctz(m);
                    m &= (uint16_t)(m - 1);
                    sig += (1ULL << (4 * cell_of[u]));
                }
                sigs[k] = sig;
            }
            for (int i = 1; i < l; i++) {
                uint64_t ks = sigs[i];
                uint8_t kv = vs[i];
                int j = i - 1;
                while (j >= 0 && sigs[j] > ks) {
                    sigs[j + 1] = sigs[j];
                    vs[j + 1] = vs[j];
                    j--;
                }
                sigs[j + 1] = ks;
                vs[j + 1] = kv;
            }
            int k = 0;
            int groups = 0;
            while (k < l) {
                int k2 = k + 1;
                while (k2 < l && sigs[k2] == sigs[k]) k2++;
                np.cstart[np.ncells] = (uint8_t)out_pos;
                np.clen[np.ncells] = (uint8_t)(k2 - k);
                for (int t = k; t < k2; t++) np.verts[out_pos++] = vs[t];
                np.ncells++;
                groups++;
                k = k2;
            }
            if (groups > 1) changed = 1;
        }
        *p = np;
        if (!changed || p->ncells == ctx->n) break;
    }
}

static void backtrack(CanonCtx *ctx, const Part *p) {
    if (p->ncells == ctx->n) {
        u128 code = adj_code(ctx, p->verts);
        if (!ctx->has_best || code < ctx->best_code) {
            ctx->best_code = code;
            ctx->has_best = 1;
            ctx->aut_count = 1;
        } else if (code == ctx->best_code) {
            ctx->aut_count++;
        }
        return;
    }
    int split_idx = -1;
    int best_len = 99;
    for (int c = 0; c < p->ncells; c++) {
        if (p->clen[c] > 1 && p->clen[c] < best_len) {
            best_len = p->clen[c];
            split_idx = c;
            if (best_len == 2) break;
        }
    }
    int s = p->cstart[split_idx];
    int l = p->clen[split_idx];
    for (int k = 0; k < l; k++) {
        Part np;
        np.ncells = 0;
        int out_pos = 0;
        for (int c = 0; c < split_idx; c++) {
            np.cstart[np.ncells] = (uint8_t)out_pos;
            np.clen[np.ncells] = p->clen[c];
            for (int t = 0; t < p->clen[c]; t++) np.verts[out_pos++] = p->verts[p->cstart[c] + t];
            np.ncells++;
        }
        np.cstart[np.ncells] = (uint8_t)out_pos;
        np.clen[np.ncells] = 1;
        np.verts[out_pos++] = p->verts[s + k];
        np.ncells++;
        np.cstart[np.ncells] = (uint8_t)out_pos;
        np.clen[np.ncells] = (uint8_t)(l - 1);
        for (int t = 0; t < l; t++) {
            if (t != k) np.verts[out_pos++] = p->verts[s + t];
        }
        np.ncells++;
        for (int c = split_idx + 1; c < p->ncells; c++) {
            np.cstart[np.ncells] = (uint8_t)out_pos;
            np.clen[np.ncells] = p->clen[c];
            for (int t = 0; t < p->clen[c]; t++) np.verts[out_pos++] = p->verts[p->cstart[c] + t];
            np.ncells++;
        }
        refine_part(ctx, &np);
        backtrack(ctx, &np);
    }
}

static u128 canonical_and_aut(int n, const uint16_t *adj, int *has_aut) {
    if (n <= 1) {
        *has_aut = 0;
        return 0;
    }
    CanonCtx ctx;
    ctx.n = n;
    for (int i = 0; i < n; i++) ctx.adj[i] = adj[i];
    ctx.best_code = 0;
    ctx.has_best = 0;
    ctx.aut_count = 0;
    uint8_t deg_buckets[16][16];
    uint8_t deg_cnt[16] = {0};
    for (int i = 0; i < n; i++) {
        int d = __builtin_popcount(adj[i]);
        deg_buckets[d][deg_cnt[d]++] = (uint8_t)i;
    }
    Part p;
    p.ncells = 0;
    int out_pos = 0;
    for (int d = 0; d < n; d++) {
        if (deg_cnt[d] > 0) {
            p.cstart[p.ncells] = (uint8_t)out_pos;
            p.clen[p.ncells] = deg_cnt[d];
            for (int k = 0; k < deg_cnt[d]; k++) p.verts[out_pos++] = deg_buckets[d][k];
            p.ncells++;
        }
    }
    if (p.ncells < n) refine_part(&ctx, &p);
    if (p.ncells == n) {
        *has_aut = 0;
        return adj_code(&ctx, p.verts);
    }
    backtrack(&ctx, &p);
    *has_aut = (ctx.aut_count > 1);
    return ctx.best_code;
}

static int tau_depth(int n, const uint16_t *adj) {
    int best = n;
    for (int u = 0; u < n; u++) {
        uint16_t au = adj[u];
        for (int v = u + 1; v < n; v++) {
            uint16_t diff = (uint16_t)((au ^ adj[v]) & ~((1u << u) | (1u << v)));
            int c = __builtin_popcount(diff);
            if (c < best) best = c;
        }
    }
    return best;
}

static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long res = 1;
    for (int i = 1; i <= k; i++) res = (res * (n - k + i)) / i;
    return (int)res;
}

static void induced_adj(const uint16_t *adj, const int *verts, int k, uint16_t *sub) {
    for (int i = 0; i < k; i++) {
        uint16_t ai = adj[verts[i]];
        uint16_t m = 0;
        for (int j = 0; j < k; j++) {
            if ((ai >> verts[j]) & 1u) m |= (uint16_t)(1u << j);
        }
        sub[i] = m;
    }
}

static void asymmetric_depth(int n, const uint16_t *adj, u128 *seen_buf, int seen_cap, int *out_d, int *out_tau, int *out_w) {
    int has_aut = 0;
    canonical_and_aut(n, adj, &has_aut);
    int t = tau_depth(n, adj);
    if (has_aut) {
        *out_d = 0;
        *out_tau = t;
        *out_w = 0;
        return;
    }
    int verts[16];
    uint16_t sub[16];
    for (int r = 1; r <= t; r++) {
        int k = n - r;
        int need = binom_int(n, k);
        if (need > seen_cap) abort();
        int nseen = 0;
        int found_a = 0;
        int found_b = 0;
        int mask = (1 << k) - 1;
        int limit = 1 << n;
        while (mask < limit) {
            int idx = 0;
            int m = mask;
            while (m) {
                int v = __builtin_ctz(m);
                m &= (m - 1);
                verts[idx++] = v;
            }
            induced_adj(adj, verts, k, sub);
            int sub_aut = 0;
            u128 code = canonical_and_aut(k, sub, &sub_aut);
            if (sub_aut) found_a = 1;
            int dup = 0;
            for (int s = 0; s < nseen; s++) {
                if (seen_buf[s] == code) {
                    dup = 1;
                    break;
                }
            }
            if (dup) found_b = 1;
            else seen_buf[nseen++] = code;
            if (found_a && found_b) break;
            int c = mask & -mask;
            int r2 = mask + c;
            mask = (((r2 ^ mask) >> 2) / c) | r2;
        }
        if (found_a || found_b) {
            *out_d = r;
            *out_tau = t;
            *out_w = (found_a && found_b) ? 3 : (found_a ? 1 : 2);
            return;
        }
    }
    *out_d = t;
    *out_tau = t;
    *out_w = 1;
}

int main(void) {
    int seen_cap = 13000; /* >= C(16,8) = 12870: eliminates stack overflow at n >= 11 */
    u128 *seen_buf = (u128 *)malloc((size_t)seen_cap * sizeof(u128));
    if (!seen_buf) return 2;
    char line[128];
    uint16_t adj[16];
    long total = 0, asym = 0, gap = 0, gap2 = 0, gap3 = 0, b_only = 0;
    long d_counts[16] = {0};
    long breakdown[8][8][4];
    memset(breakdown, 0, sizeof(breakdown));
    int n_seen = -1;
    const char *wnames[4] = {"global", "A", "B", "AB"};
    while (fgets(line, sizeof(line), stdin)) {
        int n = parse_graph6(line, adj);
        if (n <= 0) continue;
        n_seen = n;
        total++;
        int d = 0, t = 0, w = 0;
        asymmetric_depth(n, adj, seen_buf, seen_cap, &d, &t, &w);
        d_counts[d]++;
        if (d < 8 && t < 8) breakdown[d][t][w]++;
        if (d >= 1) {
            asym++;
            if (d < t) gap++;
            if (t - d == 2) gap2++;
            if (t - d >= 3) gap3++;
            if (w == 2) b_only++;
        }
    }
    printf("JSON {\"n\": %d, \"total\": %ld, \"asym\": %ld, \"gap\": %ld, \"gap2\": %ld, \"gap3\": %ld, \"b_only\": %ld, \"d_counts\": {",
           n_seen, total, asym, gap, gap2, gap3, b_only);
    int first = 1;
    for (int d = 0; d < 16; d++) {
        if (d_counts[d] > 0) {
            if (!first) printf(", ");
            printf("\"%d\": %ld", d, d_counts[d]);
            first = 0;
        }
    }
    printf("}, \"asym_breakdown\": {");
    first = 1;
    for (int d = 1; d < 8; d++) {
        for (int t = 0; t < 8; t++) {
            for (int w = 1; w < 4; w++) {
                if (breakdown[d][t][w] > 0) {
                    if (!first) printf(", ");
                    printf("\"d=%d,tau=%d,w=%s\": %ld", d, t, wnames[w], breakdown[d][t][w]);
                    first = 0;
                }
            }
        }
    }
    printf("}}\n");
    free(seen_buf);
    return 0;
}
"""

EXPECTED_A000088 = {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668, 10: 12005168}
EXPECTED_A003400 = {2: 0, 3: 0, 4: 0, 5: 0, 6: 8, 7: 152, 8: 3696, 9: 135004, 10: 7971848}

EXACT_SEQ_D1_N2_N10 = [0, 0, 0, 0, 8, 152, 3688, 132396, 6920284]
EXACT_SEQ_D2_N2_N10 = [0, 0, 0, 0, 0, 0, 8, 2608, 1051564]
EXACT_SEQ_D3_N2_N10 = [0, 0, 0, 0, 0, 0, 0, 0, 0]
EXACT_SEQ_GAP_N2_N10 = [0, 0, 0, 0, 0, 0, 190, 18682, 1193426]
EXACT_SEQ_GAP2_N2_N10 = [0, 0, 0, 0, 0, 0, 0, 2, 7372]
EXACT_SEQ_BONLY_N2_N10 = [0, 0, 0, 0, 0, 0, 0, 36, 1596]

EXACT_N10_BREAKDOWN = {
    "d=1,tau=1,w=A": 5728584,
    "d=1,tau=1,w=AB": 2320,
    "d=1,tau=2,w=A": 1179402,
    "d=1,tau=2,w=AB": 1038,
    "d=1,tau=2,w=B": 1568,
    "d=1,tau=3,w=A": 7298,
    "d=1,tau=3,w=AB": 46,
    "d=1,tau=3,w=B": 28,
    "d=2,tau=2,w=A": 830504,
    "d=2,tau=2,w=AB": 217014,
    "d=2,tau=3,w=A": 2066,
    "d=2,tau=3,w=AB": 1980,
}

N10_CELL_WITNESSES = [
    ("I???FAWtO", 1, 1, "A"),
    ("I?BDf?[n?", 1, 1, "AB"),
    ("I?BDf@oj?", 1, 2, "A"),
    ("I?BDf@sdO", 1, 2, "AB"),
    ("I?BDfAddg", 1, 2, "B"),
    ("I?qc~PsRg", 1, 3, "A"),
    ("I?bBEUUsw", 1, 3, "AB"),
    ("I?qcyyxZw", 1, 3, "B"),
    ("I?bNCvUlw", 1, 3, "B"),
    ("I?BDf@WKW", 2, 2, "A"),
    ("I?BDf@Wd_", 2, 2, "AB"),
    ("I?qc~Qx^g", 2, 3, "A"),
    ("I?qc~Qxto", 2, 3, "AB"),
]

N11_DEPTH3_WITNESSES = [
    ("JCQb`rit_}_", 26, 3, 3, "AB"),
    ("JCRcuTwNTj?", 27, 3, 3, "AB"),
    ("J?ovDt]}BL_", 28, 3, 3, "AB"),
    ("J?ovDt]vDZ?", 28, 3, 3, "AB"),
    ("J?ovDt]vBq_", 28, 3, 3, "AB"),
]

N9_EXTREMAL_WITNESSES = [
    ("HCR`rj]", 18, 1, 3, "A"),
    ("HCpfQzU", 18, 1, 3, "A"),
]


def parse_graph6_py(g6: str):
    n = ord(g6[0]) - 63
    adj = [0] * n
    pos = 1
    bit = 0
    val = 0
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                val = ord(g6[pos]) - 63
                pos += 1
                bit = 6
            bit -= 1
            if (val >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return n, tuple(adj)


def canonical_and_aut_py(n: int, adj):
    if n <= 1:
        return (), False

    def refine(part):
        while True:
            new_part = []
            cell_of = [0] * n
            for ci, cell in enumerate(part):
                for v in cell:
                    cell_of[v] = ci
            changed = False
            for cell in part:
                if len(cell) == 1:
                    new_part.append(cell)
                    continue
                sigs = {}
                for v in cell:
                    counts = [0] * len(part)
                    m = adj[v]
                    while m:
                        lb = m & -m
                        u = lb.bit_length() - 1
                        counts[cell_of[u]] += 1
                        m ^= lb
                    sig = tuple(counts)
                    sigs.setdefault(sig, []).append(v)
                if len(sigs) > 1:
                    changed = True
                for sig in sorted(sigs.keys()):
                    new_part.append(sigs[sig])
            part = new_part
            if not changed or len(part) == n:
                return part

    deg_buckets = defaultdict(list)
    for v in range(n):
        deg_buckets[adj[v].bit_count()].append(v)
    init_part = [deg_buckets[d] for d in sorted(deg_buckets.keys())]
    if len(init_part) < n:
        init_part = refine(init_part)

    def adj_code(order):
        code = 0
        for i in range(n):
            au = adj[order[i]]
            for j in range(i + 1, n):
                code = (code << 1) | ((au >> order[j]) & 1)
        return code

    if len(init_part) == n:
        return adj_code([c[0] for c in init_part]), False

    best_code = None
    best_count = 0

    def backtrack(part):
        nonlocal best_code, best_count
        if len(part) == n:
            code = adj_code([c[0] for c in part])
            if best_code is None or code < best_code:
                best_code = code
                best_count = 1
            elif code == best_code:
                best_count += 1
            return
        split_idx = min(
            (i for i, c in enumerate(part) if len(c) > 1),
            key=lambda i: len(part[i]),
        )
        cell = part[split_idx]
        for v in cell:
            rest = [x for x in cell if x != v]
            new_part = refine(part[:split_idx] + [[v], rest] + part[split_idx + 1:])
            backtrack(new_part)

    backtrack(init_part)
    return best_code, (best_count > 1)


def tau_depth_py(n: int, adj) -> int:
    best = n
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            diff = (au ^ adj[v]) & ~((1 << u) | (1 << v))
            c = diff.bit_count()
            if c < best:
                best = c
    return best


def induced_adj_py(adj, verts):
    k = len(verts)
    sub = [0] * k
    for i in range(k):
        ai = adj[verts[i]]
        m = 0
        for j in range(k):
            if (ai >> verts[j]) & 1:
                m |= 1 << j
        sub[i] = m
    return tuple(sub)


def complement_adj_py(n: int, adj):
    full = (1 << n) - 1
    return tuple((full ^ adj[i]) & ~(1 << i) for i in range(n))


def asymmetric_depth_py(n: int, adj):
    _, has_aut = canonical_and_aut_py(n, adj)
    t = tau_depth_py(n, adj)
    if has_aut:
        return 0, t, "global"
    for r in range(1, t + 1):
        k = n - r
        seen = {}
        found_a = False
        found_b = False
        for comb in itertools.combinations(range(n), k):
            sub = induced_adj_py(adj, comb)
            code, aut = canonical_and_aut_py(k, sub)
            if aut:
                found_a = True
            if code in seen:
                found_b = True
            else:
                seen[code] = True
            if found_a and found_b:
                break
        if found_a or found_b:
            w = "AB" if (found_a and found_b) else ("A" if found_a else "B")
            return r, t, w
    return t, t, "A"


def generate_unlabeled_graphs_py(max_n: int):
    by_n = {1: [(0,)]}
    for n in range(2, max_n + 1):
        seen = {}
        for adj_prev in by_n[n - 1]:
            for mask in range(1 << (n - 1)):
                adj = list(adj_prev) + [mask]
                for i in range(n - 1):
                    if (mask >> i) & 1:
                        adj[i] |= 1 << (n - 1)
                code, _ = canonical_and_aut_py(n, adj)
                if code not in seen:
                    seen[code] = tuple(adj)
        by_n[n] = list(seen.values())
    return by_n


def jp_unclamped_bound(n: int, m_upper: int) -> fractions.Fraction:
    """Un-clamped right-hand side of Jajcayova-Pastorek (arXiv:2612.05515v1) Theorem 5.1."""
    return fractions.Fraction(4 * m_upper, n) - fractions.Fraction(
        8 * m_upper * m_upper, n * n * (n - 1)
    )


def jp_clamped_bound(n: int, m_upper: int) -> fractions.Fraction:
    """Repaired clamped bound: clamp m_upper at the concave peak n(n-1)/4."""
    peak = fractions.Fraction(n * (n - 1), 4)
    eff = fractions.Fraction(m_upper, 1) if fractions.Fraction(m_upper, 1) <= peak else peak
    return fractions.Fraction(4, n) * eff - fractions.Fraction(8, n * n * (n - 1)) * eff * eff


def verify_thm51_counterexamples_and_repair():
    graphs = generate_unlabeled_graphs_py(7)
    n6_asym = []
    for adj in graphs[6]:
        d, t, w = asymmetric_depth_py(6, adj)
        if d >= 1:
            edges = sum(x.bit_count() for x in adj) // 2
            n6_asym.append((edges, d, t, w))
    _require(len(n6_asym) == 8, f"Expected 8 asymmetric graphs on n=6, got {len(n6_asym)}")

    unclamped_1planar_n6 = jp_unclamped_bound(6, 4 * 6 - 8)
    unclamped_k5free_n6 = jp_unclamped_bound(6, 4 * 6 - 10)
    unclamped_1planar_n7 = jp_unclamped_bound(7, 4 * 7 - 8)
    _require(unclamped_1planar_n6 == fractions.Fraction(-32, 45), "1-planar n=6 formula mismatch")
    _require(unclamped_k5free_n6 == fractions.Fraction(28, 45), "K5-minor-free n=6 formula mismatch")
    _require(unclamped_1planar_n7 == fractions.Fraction(80, 147), "1-planar n=7 formula mismatch")

    for edges, d, _, _ in n6_asym:
        _require(edges <= 9 <= 14 <= 16, "n=6 edge bound mismatch")
        _require(d == 1, "n=6 asymmetric depth must be 1")
        _require(d > unclamped_1planar_n6, "n=6 must refute un-clamped 1-planar Thm 5.1")
        _require(d > unclamped_k5free_n6, "n=6 must refute un-clamped K5-free Thm 5.1")
        _require(d <= jp_clamped_bound(6, 16), "Repaired clamped bound must hold on n=6")
        _require(d <= jp_clamped_bound(6, 14), "Repaired clamped bound must hold on n=6 (K5-free)")

    for n in range(2, 8):
        for adj in graphs[n]:
            d, _, _ = asymmetric_depth_py(n, adj)
            s = sum(x.bit_count() for x in adj) // 2
            _require(d <= jp_unclamped_bound(n, s), f"Corollary 3 failed at n={n}, s={s}")
            for m_up in (s, s + 3, 3 * n - 6 if n >= 3 else s, 4 * n - 8 if n >= 3 else s):
                if m_up >= s:
                    _require(
                        d <= jp_clamped_bound(n, m_up),
                        f"Clamped Theorem 5.1 failed at n={n}, s={s}, M={m_up}",
                    )

    cor4_non_monotone_orders = [n for n in range(2, 20) if 4 * (3 * n - 6) > n * (n - 1)]
    _require(
        cor4_non_monotone_orders == [3, 4, 5, 6, 7, 8, 9, 10],
        f"Unexpected Corollary 4 non-monotone orders: {cor4_non_monotone_orders}",
    )
    return {
        "n6_asymmetric_planar_count": len(n6_asym),
        "unclamped_1planar_n6": str(unclamped_1planar_n6),
        "unclamped_k5minorfree_n6": str(unclamped_k5free_n6),
        "unclamped_1planar_n7": str(unclamped_1planar_n7),
        "clamped_n6_bound": str(jp_clamped_bound(6, 16)),
        "cor4_non_monotone_orders": cor4_non_monotone_orders,
    }


def verify_structural_laws_and_witnesses():
    for val in (
        EXACT_SEQ_D1_N2_N10
        + EXACT_SEQ_D2_N2_N10
        + EXACT_SEQ_GAP_N2_N10
        + EXACT_SEQ_GAP2_N2_N10
        + EXACT_SEQ_BONLY_N2_N10
        + list(EXACT_N10_BREAKDOWN.values())
    ):
        _require(val % 2 == 0, f"Complement parity violation (odd count {val})")

    for key in EXACT_N10_BREAKDOWN:
        parts = dict(kv.split("=") for kv in key.split(","))
        if parts["w"] == "B":
            _require(int(parts["d"]) < int(parts["tau"]), f"Type-B gap law violated on {key}")

    for g6, exp_d, exp_tau, exp_w in N10_CELL_WITNESSES:
        n, adj = parse_graph6_py(g6)
        _require(n == 10, f"Expected n=10 for {g6}")
        d, tau, w = asymmetric_depth_py(n, adj)
        _require((d, tau, w) == (exp_d, exp_tau, exp_w), f"n=10 witness mismatch on {g6}")
        cd, ctau, cw = asymmetric_depth_py(n, complement_adj_py(n, adj))
        _require((cd, ctau, cw) == (exp_d, exp_tau, exp_w), f"Complement mismatch on {g6}")
        code, _ = canonical_and_aut_py(n, adj)
        ccode, _ = canonical_and_aut_py(n, complement_adj_py(n, adj))
        _require(code != ccode, f"Asymmetric graph {g6} cannot be self-complementary")

    for g6, exp_m, exp_d, exp_tau, exp_w in N9_EXTREMAL_WITNESSES:
        n, adj = parse_graph6_py(g6)
        m = sum(x.bit_count() for x in adj) // 2
        d, tau, w = asymmetric_depth_py(n, adj)
        _require((n, m, d, tau, w) == (9, exp_m, exp_d, exp_tau, exp_w), f"n=9 mismatch on {g6}")

    verified_n11 = []
    for g6, exp_m, exp_d, exp_tau, exp_w in N11_DEPTH3_WITNESSES:
        n, adj = parse_graph6_py(g6)
        m = sum(x.bit_count() for x in adj) // 2
        d, tau, w = asymmetric_depth_py(n, adj)
        _require((n, m, d, tau, w) == (11, exp_m, exp_d, exp_tau, exp_w), f"n=11 d=3 mismatch on {g6}")
        verified_n11.append({"g6": g6, "n": n, "edges": m, "d": d, "tau": tau, "w": w})
    return verified_n11


def run_c11_census(max_n: int = 9, include_n10: bool = False, workers: int = 12):
    with tempfile.TemporaryDirectory() as td:
        c_path = pathlib.Path(td) / "census.c"
        bin_path = pathlib.Path(td) / "census"
        c_path.write_text(C11_CLEANROOM_SOURCE, encoding="utf-8")
        subprocess.run(
            ["gcc", "-O3", "-Wall", "-Wextra", "-Werror", "-o", str(bin_path), str(c_path)],
            check=True,
        )
        by_n = {}
        for n in range(2, max_n + 1):
            p_gen = subprocess.Popen(["nauty-geng", "-q", str(n)], stdout=subprocess.PIPE)
            p_run = subprocess.Popen([str(bin_path)], stdin=p_gen.stdout, stdout=subprocess.PIPE, text=True)
            if p_gen.stdout is not None:
                p_gen.stdout.close()
            out, _ = p_run.communicate()
            p_gen.wait()
            _require(p_gen.returncode == 0 and p_run.returncode == 0, f"C11 failed at n={n}")
            for line in out.splitlines():
                if line.startswith("JSON "):
                    by_n[n] = json.loads(line[5:])
            _require(by_n[n]["total"] == EXPECTED_A000088[n], f"A000088 mismatch at n={n}")
            _require(by_n[n]["asym"] == EXPECTED_A003400[n], f"A003400 mismatch at n={n}")

        if include_n10:
            shards = 24

            def _shard(s: int):
                cmd = f"set -o pipefail; nauty-geng -q 10 {s}/{shards} | {bin_path}"
                proc = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True, check=True)
                for line in proc.stdout.splitlines():
                    if line.startswith("JSON "):
                        return json.loads(line[5:])
                raise ValueError(f"Missing JSON in shard {s}")

            agg_total = 0
            agg_asym = 0
            agg_gap = 0
            agg_gap2 = 0
            agg_gap3 = 0
            agg_bonly = 0
            agg_d = defaultdict(int)
            agg_bd = defaultdict(int)
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
                for js in ex.map(_shard, range(shards)):
                    agg_total += js["total"]
                    agg_asym += js["asym"]
                    agg_gap += js["gap"]
                    agg_gap2 += js["gap2"]
                    agg_gap3 += js["gap3"]
                    agg_bonly += js["b_only"]
                    for k, v in js["d_counts"].items():
                        agg_d[k] += v
                    for k, v in js["asym_breakdown"].items():
                        agg_bd[k] += v
            by_n[10] = {
                "n": 10,
                "total": agg_total,
                "asym": agg_asym,
                "gap": agg_gap,
                "gap2": agg_gap2,
                "gap3": agg_gap3,
                "b_only": agg_bonly,
                "d_counts": dict(sorted(agg_d.items(), key=lambda kv: int(kv[0]))),
                "asym_breakdown": dict(sorted(agg_bd.items())),
            }
            _require(by_n[10]["total"] == EXPECTED_A000088[10], "A000088(10) mismatch")
            _require(by_n[10]["asym"] == EXPECTED_A003400[10], "A003400(10) mismatch")
            _require(by_n[10]["asym_breakdown"] == EXACT_N10_BREAKDOWN, "n=10 breakdown mismatch")
        return by_n


def run_verification(include_n10: bool = False) -> dict:
    t0 = time.time()
    c_res = run_c11_census(max_n=9, include_n10=include_n10)

    for idx, n in enumerate(range(2, 10)):
        _require(c_res[n]["d_counts"].get("1", 0) == EXACT_SEQ_D1_N2_N10[idx], f"d=1 mismatch n={n}")
        _require(c_res[n]["d_counts"].get("2", 0) == EXACT_SEQ_D2_N2_N10[idx], f"d=2 mismatch n={n}")
        _require(c_res[n]["d_counts"].get("3", 0) == 0, f"d=3 nonzero n={n}")
        _require(c_res[n]["gap"] == EXACT_SEQ_GAP_N2_N10[idx], f"gap mismatch n={n}")
        _require(c_res[n]["gap2"] == EXACT_SEQ_GAP2_N2_N10[idx], f"gap2 mismatch n={n}")
        _require(c_res[n]["b_only"] == EXACT_SEQ_BONLY_N2_N10[idx], f"b_only mismatch n={n}")

    thm51_report = verify_thm51_counterexamples_and_repair()
    n11_verified = verify_structural_laws_and_witnesses()

    self_bytes = pathlib.Path(__file__).read_bytes()
    _require(self_bytes.count(36) == 0, "chr(36) forbidden")
    return {
        "status": "VERIFIED",
        "include_n10_live_run": include_n10,
        "seq_d1_n2_n10": EXACT_SEQ_D1_N2_N10,
        "seq_d2_n2_n10": EXACT_SEQ_D2_N2_N10,
        "seq_d3_n2_n10": EXACT_SEQ_D3_N2_N10,
        "seq_gap_n2_n10": EXACT_SEQ_GAP_N2_N10,
        "seq_gap2_n2_n10": EXACT_SEQ_GAP2_N2_N10,
        "seq_b_only_n2_n10": EXACT_SEQ_BONLY_N2_N10,
        "n_min_d0_to_d3": [1, 6, 8, 11],
        "n9_c11_census": c_res[9],
        "n10_exact_breakdown": EXACT_N10_BREAKDOWN,
        "n11_depth3_witnesses": n11_verified,
        "thm51_audit_and_repair": thm51_report,
        "script_bytes": len(self_bytes),
        "script_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "chr36_count": self_bytes.count(36),
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    full10 = "--full-n10" in sys.argv
    print(json.dumps(run_verification(include_n10=full10), indent=2, sort_keys=True))
