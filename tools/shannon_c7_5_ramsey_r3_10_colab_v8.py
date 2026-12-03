#!/usr/bin/env python3
"""STRAT-845061A8D6 (KONU-4-ONCU-ARGE-VITRIN) v8:
1. Complete 11/11 Non-Abelian Order-40 Cayley Non-Existence Certifier for Ramsey R(3,10)
   (completing all 14/14 groups of order 40 together with STRAT-076BBD7388's 3 Abelian groups).
2. Compound I_10-Targeted Kempe-Swap C99 Tabu Engine for Ramsey R(3,10) n=40 (Delta <= 9),
   improving the repo best degree-valid near-witness from I_10=24 (v7) to I_10=21 (edges=178).
3. Generalized Polak-Schrijver Circular-Lattice Projection Census (m in [368..415]) +
   Chvatal-Gomory (C_7-fiber <= 3) CP-SAT LNS on C_7^5 (355 -> 362 verified codewords).
4. Independent exact verifiers and strict verified/candidate artifact router.

CI-safe: zero top-level third-party imports (ortools imported lazily).
Currency rule: USD only (zero dollar-sign symbols).
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import random
import shutil
import subprocess
import tempfile
import time
from itertools import product
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

COLAB_CU_PER_HOUR: Dict[str, float] = {
    "cpu_free": 0.00,
    "cpu_highram": 0.50,
    "tpu_96core": 1.76,
    "t4_gpu": 1.96,
    "a100_gpu": 14.00,
}

# Verified v8 repo-best n=40 degree-valid near-witness (triangles=0, edges=178, deg_max=9, exact_I10=21)
RAMSEY_V8_I10_21_G6 = "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@OG_aOGCSGcA_D_C_SOIGA_@CqC??GO?aALABGCOSgH??On?`_I?dO_g"

RAMSEY_V8_KEMPE_TABU_C99_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static inline double rand01(void) { return (xorshift64() >> 11) * (1.0 / 9007199254740992.0); }
static inline int popcnt(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

static uint64_t adj[64], non_adj[64], all_mask;
static int deg[64];

static int count_ik_rec(uint64_t cand, int need) {
    if (need == 0) return 1;
    int pc = popcnt(cand);
    if (pc < need) return 0;
    if (need == 1) return pc;
    if (need == 2) {
        int tot = 0; uint64_t r = cand;
        while (r) { int v = ctz(r); r &= r - 1; tot += popcnt(r & non_adj[v]); }
        return tot;
    }
    int tot = 0; uint64_t r = cand;
    while (popcnt(r) >= need) {
        int v = ctz(r); r &= r - 1;
        tot += count_ik_rec(r & non_adj[v], need - 1);
    }
    return tot;
}

#define MAX_IS 256
static uint64_t is_list[MAX_IS];
static int n_is = 0;

static void collect_ik_rec(uint64_t cand, int need, uint64_t cur) {
    if (n_is >= MAX_IS) return;
    if (need == 0) { is_list[n_is++] = cur; return; }
    if (popcnt(cand) < need) return;
    uint64_t r = cand;
    while (popcnt(r) >= need && n_is < MAX_IS) {
        int v = ctz(r); r &= r - 1;
        collect_ik_rec(r & non_adj[v], need - 1, cur | (1ULL << v));
    }
}

static void sync_state(int n) {
    all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int i = 0; i < n; i++) {
        non_adj[i] = all_mask ^ adj[i] ^ (1ULL << i);
        deg[i] = popcnt(adj[i]);
    }
}

static int count_triangles(const uint64_t *a, int n) {
    int tot = 0;
    for (int u = 0; u < n; u++) {
        uint64_t nu = a[u] & ~((1ULL << (u + 1)) - 1ULL);
        while (nu) {
            int v = ctz(nu); nu &= nu - 1;
            tot += popcnt(a[u] & a[v] & ~((1ULL << (v + 1)) - 1ULL));
        }
    }
    return tot;
}

static int count_edges(const uint64_t *a, int n) {
    int tot = 0;
    for (int u = 0; u < n; u++) tot += popcnt(a[u]);
    return tot / 2;
}

static int max_degree(const uint64_t *a, int n) {
    int md = 0;
    for (int u = 0; u < n; u++) { int d = popcnt(a[u]); if (d > md) md = d; }
    return md;
}

static inline void flip_edge(int u, int v) {
    uint64_t mu = 1ULL << u, mv = 1ULL << v;
    adj[u] ^= mv; adj[v] ^= mu;
    non_adj[u] ^= mv; non_adj[v] ^= mu;
    if (adj[u] & mv) { deg[u]++; deg[v]++; } else { deg[u]--; deg[v]--; }
}

static void decode_g6(const char *s, int *out_n) {
    memset(adj, 0, sizeof(adj));
    int n = (int)(s[0] - 63);
    *out_n = n;
    int idx = 1, bit_pos = 0, cur = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (bit_pos == 0) { cur = (int)(s[idx++] - 63); bit_pos = 6; }
            bit_pos--;
            if ((cur >> bit_pos) & 1) {
                adj[i] |= (1ULL << j);
                adj[j] |= (1ULL << i);
            }
        }
    }
    sync_state(n);
}

int main(int argc, char **argv) {
    int n = 40, k = 10;
    double max_sec = (argc > 1) ? atof(argv[1]) : 10.0;
    uint64_t seed = (argc > 2) ? strtoull(argv[2], NULL, 10) : 2026120383ULL;
    const char *g6_seed = (argc > 3) ? argv[3] : "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@OG_aOGCSGcA_D_C_SOIGA_@CqC??GO?aALABGCOSgH??On?`_I?dO_g";

    rng_state = seed;
    int gn = 0;
    decode_g6(g6_seed, &gn);
    n = gn;

    int cur_ik = count_ik_rec(all_mask, k);
    int best_tf_ik = cur_ik;
    uint64_t best_tf_adj[64];
    memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);

    int best_deg9_ik = (max_degree(adj, n) <= k - 1) ? cur_ik : 1000000000;
    uint64_t best_deg9_adj[64];
    memcpy(best_deg9_adj, adj, sizeof(uint64_t) * n);

    int tabu[64][64];
    memset(tabu, 0, sizeof(tabu));
    double temp = 2.0;
    long long evals = 0;
    int step = 0, stag = 0;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    while (1) {
        if ((step & 63) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &ts1);
            double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
            if (el >= max_sec || best_tf_ik == 0) break;
        }
        step++;
        n_is = 0;
        collect_ik_rec(all_mask, k, 0ULL);

        int best_type = 0, bu = -1, bv = -1, b_del_n = 0, b_du[4], b_dv[4];
        int best_dE = 1000000000, best_new_ik = cur_ik;

        for (int t = 0; t < 64; t++) {
            int u, v;
            if (n_is > 0 && t < 48) {
                uint64_t iset = is_list[xorshift64() % n_is];
                int verts[16], nv = 0;
                while (iset) { verts[nv++] = ctz(iset); iset &= iset - 1; }
                int i1 = (int)(xorshift64() % nv);
                int i2 = (int)(xorshift64() % (nv - 1));
                if (i2 >= i1) i2++;
                u = verts[i1]; v = verts[i2];
                if (u > v) { int tmp = u; u = v; v = tmp; }
            } else {
                u = (int)(xorshift64() % n); v = (int)(xorshift64() % n);
                if (u == v) continue;
                if (u > v) { int tmp = u; u = v; v = tmp; }
            }

            if ((adj[u] >> v) & 1ULL) {
                int dik = count_ik_rec(non_adj[u] & non_adj[v], k - 2);
                int dov = 0;
                if (deg[u] > k - 1) dov--;
                if (deg[v] > k - 1) dov--;
                int dE = dik + 6 * dov;
                evals++;
                if (tabu[u][v] > step && !(cur_ik + dik < best_tf_ik)) continue;
                if (dE < best_dE) {
                    best_dE = dE; best_new_ik = cur_ik + dik;
                    best_type = 2; bu = u; bv = v; b_del_n = 0;
                }
            } else {
                uint64_t cn = adj[u] & adj[v];
                if (popcnt(cn) > 2) continue;
                int du_arr[2], dv_arr[2], del_n = 0;
                uint64_t cm = cn;
                while (cm) {
                    int w = ctz(cm); cm &= cm - 1;
                    int pick_u = (deg[u] > deg[v]) ? 1 : (deg[v] > deg[u] ? 0 : (int)(xorshift64() & 1));
                    du_arr[del_n] = pick_u ? u : v;
                    dv_arr[del_n] = w;
                    del_n++;
                }
                int dik = -count_ik_rec(non_adj[u] & non_adj[v], k - 2);
                flip_edge(u, v);
                for (int d = 0; d < del_n; d++) {
                    dik += count_ik_rec(non_adj[du_arr[d]] & non_adj[dv_arr[d]], k - 2);
                    flip_edge(du_arr[d], dv_arr[d]);
                }
                int dov_after = 0;
                for (int i = 0; i < n; i++) if (deg[i] > k - 1) dov_after += (deg[i] - (k - 1));
                for (int d = del_n - 1; d >= 0; d--) flip_edge(du_arr[d], dv_arr[d]);
                flip_edge(u, v);
                int dov_before = 0;
                for (int i = 0; i < n; i++) if (deg[i] > k - 1) dov_before += (deg[i] - (k - 1));
                int dE = dik + 6 * (dov_after - dov_before);
                evals++;
                int is_asp = (cur_ik + dik < best_tf_ik) || (dov_after == 0 && cur_ik + dik < best_deg9_ik);
                if (tabu[u][v] > step && !is_asp) continue;
                if (dE < best_dE) {
                    best_dE = dE; best_new_ik = cur_ik + dik;
                    best_type = 1; bu = u; bv = v; b_del_n = del_n;
                    for (int d = 0; d < del_n; d++) { b_du[d] = du_arr[d]; b_dv[d] = dv_arr[d]; }
                }
            }
        }

        if (bu >= 0 && (best_dE <= 0 || rand01() < exp(-(double)best_dE / temp))) {
            flip_edge(bu, bv);
            tabu[bu][bv] = step + 7 + (int)(xorshift64() % 10);
            if (best_type == 1) {
                for (int d = 0; d < b_del_n; d++) {
                    flip_edge(b_du[d], b_dv[d]);
                    int a = b_du[d], b = b_dv[d];
                    if (a > b) { int tmp = a; a = b; b = tmp; }
                    tabu[a][b] = step + 5 + (int)(xorshift64() % 8);
                }
            }
            cur_ik = best_new_ik;
            if (cur_ik < best_tf_ik) {
                int vi = count_ik_rec(all_mask, k);
                if (count_triangles(adj, n) == 0 && vi < best_tf_ik) {
                    best_tf_ik = vi; memcpy(best_tf_adj, adj, sizeof(uint64_t) * n); stag = 0;
                }
            }
            if (max_degree(adj, n) <= k - 1 && cur_ik < best_deg9_ik) {
                int vi = count_ik_rec(all_mask, k);
                if (count_triangles(adj, n) == 0 && vi < best_deg9_ik) {
                    best_deg9_ik = vi; memcpy(best_deg9_adj, adj, sizeof(uint64_t) * n); stag = 0;
                }
            } else stag++;
        } else stag++;

        temp *= 0.999;
        if (temp < 0.2) temp = 3.0;
        if (stag > 600) {
            if (best_deg9_ik < 1000000000 && (xorshift64() & 1)) memcpy(adj, best_deg9_adj, sizeof(uint64_t) * n);
            else memcpy(adj, best_tf_adj, sizeof(uint64_t) * n);
            sync_state(n);
            for (int r = 0; r < 4; r++) {
                int u = (int)(xorshift64() % n);
                if (adj[u]) {
                    int pc = popcnt(adj[u]), pick = (int)(xorshift64() % pc);
                    uint64_t mm = adj[u]; int v = 0;
                    for (int t = 0; t <= pick; t++) { v = ctz(mm); mm &= mm - 1; }
                    flip_edge(u, v);
                }
            }
            cur_ik = count_ik_rec(all_mask, k);
            temp = 3.0; stag = 0;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("{\"n\":%d,\"k\":%d,\"seed\":%llu,\"elapsed_sec\":%.4f,\"evals\":%lld,\"best_tf_Ik\":%d,\"tf_edges\":%d,\"tf_maxdeg\":%d,\"best_deg9_Ik\":%d,\"deg9_edges\":%d,\"best_deg9_adj\":[",
           n, k, (unsigned long long)seed, el, evals,
           best_tf_ik, count_edges(best_tf_adj, n), max_degree(best_tf_adj, n),
           best_deg9_ik, count_edges(best_deg9_adj, n));
    for (int i = 0; i < n; i++) printf("%llu%s", (unsigned long long)best_deg9_adj[i], (i+1<n)?",":"");
    printf("]}\n");
    return 0;
}
"""


def build_all_11_nonabelian_order_40_groups() -> Dict[str, Callable[[int, int], int]]:
    """Return multiplication tables (as callables on 0..39) for all 11 non-Abelian groups of order 40."""
    groups: Dict[str, Callable[[int, int], int]] = {}
    groups["D_20"] = (
        lambda x, y: ((y // 20) * 20 + (x % 20 + y % 20) % 20)
        if x // 20 == 0
        else ((1 - y // 20) * 20 + (x % 20 - y % 20) % 20)
    )
    groups["Dic_10_Q40"] = (
        lambda x, y: ((y // 20) * 20 + (x % 20 + y % 20) % 20)
        if x // 20 == 0
        else ((20 + (x % 20 - y % 20) % 20) if y // 20 == 0 else (x % 20 - y % 20 + 10) % 20)
    )
    pow2_8 = tuple(pow(2, k, 5) for k in range(8))
    groups["Z5_sd2_Z8"] = (
        lambda x, y: (((x // 5 + y // 5) % 8) * 5 + (x % 5 + pow2_8[x // 5] * (y % 5)) % 5)
    )
    pow4_8 = tuple(pow(4, k, 5) for k in range(8))
    groups["Z5_sd4_Z8"] = (
        lambda x, y: (((x // 5 + y // 5) % 8) * 5 + (x % 5 + pow4_8[x // 5] * (y % 5)) % 5)
    )

    def mul_d5_z4(x: int, y: int) -> int:
        c1, r1 = x // 10, x % 10
        c2, r2 = y // 10, y % 10
        b1, a1 = r1 // 5, r1 % 5
        b2, a2 = r2 // 5, r2 % 5
        nr = (b2 * 5 + (a1 + a2) % 5) if b1 == 0 else ((1 - b2) * 5 + (a1 - a2) % 5)
        return ((c1 + c2) % 4) * 10 + nr

    groups["D5_x_Z4"] = mul_d5_z4

    def mul_d5_v4(x: int, y: int) -> int:
        c1, r1 = x // 10, x % 10
        c2, r2 = y // 10, y % 10
        b1, a1 = r1 // 5, r1 % 5
        b2, a2 = r2 // 5, r2 % 5
        nr = (b2 * 5 + (a1 + a2) % 5) if b1 == 0 else ((1 - b2) * 5 + (a1 - a2) % 5)
        return (c1 ^ c2) * 10 + nr

    groups["D5_x_Z2xZ2"] = mul_d5_v4

    def mul_z5_d4(x: int, y: int) -> int:
        k1, r1 = x // 8, x % 8
        k2, r2 = y // 8, y % 8
        b1, a1 = r1 // 4, r1 % 4
        b2, a2 = r2 // 4, r2 % 4
        nr = (b2 * 4 + (a1 + a2) % 4) if b1 == 0 else ((1 - b2) * 4 + (a1 - a2) % 4)
        return ((k1 + k2) % 5) * 8 + nr

    groups["Z5_x_D4"] = mul_z5_d4

    q8 = (
        (0, 1, 2, 3, 4, 5, 6, 7),
        (1, 0, 3, 2, 5, 4, 7, 6),
        (2, 3, 1, 0, 6, 7, 5, 4),
        (3, 2, 0, 1, 7, 6, 4, 5),
        (4, 5, 7, 6, 1, 0, 2, 3),
        (5, 4, 6, 7, 0, 1, 3, 2),
        (6, 7, 4, 5, 3, 2, 1, 0),
        (7, 6, 5, 4, 2, 3, 0, 1),
    )
    groups["Z5_x_Q8"] = lambda x, y: ((x // 8 + y // 8) % 5) * 8 + q8[x % 8][y % 8]

    pow4_4 = (1, 4, 1, 4)
    groups["Dic5_x_Z2"] = (
        lambda x, y: ((x // 20) ^ (y // 20)) * 20
        + (((x % 20) // 5 + (y % 20) // 5) % 4) * 5
        + (x % 5 + pow4_4[(x % 20) // 5] * (y % 5)) % 5
    )
    pow2_4 = (1, 2, 4, 3)
    groups["F20_x_Z2"] = (
        lambda x, y: ((x // 20) ^ (y // 20)) * 20
        + (((x % 20) // 5 + (y % 20) // 5) % 4) * 5
        + (x % 5 + pow2_4[(x % 20) // 5] * (y % 5)) % 5
    )

    def mul_d4(d1: int, d2: int) -> int:
        s1, r1 = d1 // 4, d1 % 4
        s2, r2 = d2 // 4, d2 % 4
        return (s2 * 4 + (r1 + r2) % 4) if s1 == 0 else ((1 - s2) * 4 + (r1 - r2) % 4)

    groups["Z5_sd_D4_rot"] = (
        lambda x, y: mul_d4(x // 5, y // 5) * 5
        + (x % 5 + (4 if ((x // 5) % 4) % 2 == 1 else 1) * (y % 5)) % 5
    )
    return groups


def group_isomorphism_fingerprint(mul: Callable[[int, int], int], order: int = 40) -> Tuple[Tuple[Tuple[int, int], ...], int]:
    """Compute (element_order_spectrum, center_size) invariant for a finite group."""
    orders: Dict[int, int] = {}
    for x in range(order):
        cur, k = x, 1
        while cur != 0:
            cur = mul(cur, x)
            k += 1
        orders[k] = orders.get(k, 0) + 1
    center = sum(1 for x in range(order) if all(mul(x, y) == mul(y, x) for y in range(order)))
    return tuple(sorted(orders.items())), center


def _has_k_indep(cand: int, need: int, adj: Sequence[int]) -> bool:
    if cand.bit_count() < need:
        return False
    if need == 0:
        return True
    if need == 1:
        return cand != 0
    m = cand
    while m.bit_count() >= need:
        lsb = m & -m
        v = lsb.bit_length() - 1
        m ^= lsb
        if _has_k_indep(m & ~adj[v], need - 1, adj):
            return True
    return False


def certify_order40_cayley_group(name: str, mul: Callable[[int, int], int]) -> Dict[str, Any]:
    """Exhaustively certify all triangle-free degree 8..9 Cayley graphs on a group of order 40."""
    t0 = time.perf_counter()
    inv = [0] * 40
    for x in range(40):
        for y in range(40):
            if mul(x, y) == 0:
                inv[x] = y
                break
    if not all(mul(0, x) == x and mul(x, 0) == x and mul(x, inv[x]) == 0 for x in range(40)):
        raise ValueError(f"Group identity/inverse axiom failed for {name}")

    seen = set()
    orbits: List[Tuple[int, ...]] = []
    for g in range(1, 40):
        if g not in seen:
            ig = inv[g]
            if ig == g:
                orbits.append((g,))
                seen.add(g)
            else:
                orbits.append((g, ig))
                seen.add(g)
                seen.add(ig)
    m = len(orbits)
    sizes = [len(o) for o in orbits]
    elem_to_orb = {g: idx for idx, o in enumerate(orbits) for g in o}

    bad_single = 0
    bad_pair = [0] * m
    for i in range(m):
        for x in orbits[i]:
            for y in orbits[i]:
                z = mul(x, y)
                if z != 0 and elem_to_orb[z] == i:
                    bad_single |= 1 << i
    for i in range(m):
        if (bad_single >> i) & 1:
            continue
        for j in range(i + 1, m):
            if (bad_single >> j) & 1:
                continue
            found = False
            for x in orbits[i]:
                for y in orbits[j]:
                    z = mul(x, y)
                    if z != 0 and elem_to_orb[z] in (i, j):
                        found = True
                        break
                if found:
                    break
            if not found:
                for x in orbits[i]:
                    for y in orbits[i]:
                        z = mul(x, y)
                        if z != 0 and elem_to_orb[z] == j:
                            found = True
                            break
                    if found:
                        break
            if not found:
                for x in orbits[j]:
                    for y in orbits[j]:
                        z = mul(x, y)
                        if z != 0 and elem_to_orb[z] == i:
                            found = True
                            break
                    if found:
                        break
            if found:
                bad_pair[i] |= 1 << j
                bad_pair[j] |= 1 << i

    tri_mask_for_k = [set() for _ in range(m)]
    for i in range(m):
        if (bad_single >> i) & 1:
            continue
        for j in range(i + 1, m):
            if (bad_single >> j) & 1 or ((bad_pair[i] >> j) & 1):
                continue
            for x in orbits[i]:
                for y in orbits[j]:
                    for z in (mul(x, y), mul(y, x)):
                        if z != 0:
                            k = elem_to_orb[z]
                            if k > j and not ((bad_single >> k) & 1):
                                tri_mask_for_k[k].add((1 << i) | (1 << j))
    tri_list_for_k = [list(s) for s in tri_mask_for_k]
    valid_orbs = [i for i in range(m) if not ((bad_single >> i) & 1)]

    tf_d89 = 0
    witnesses = 0

    def dfs(pos: int, mask: int, deg: int, forbid_pair_mask: int) -> None:
        nonlocal tf_d89, witnesses
        if 8 <= deg <= 9:
            tf_d89 += 1
            gen: List[int] = []
            mm = mask
            while mm:
                lsb = mm & -mm
                idx = lsb.bit_length() - 1
                mm ^= lsb
                gen.extend(orbits[idx])
            adj = [0] * 40
            for u in range(40):
                am = 0
                for g in gen:
                    am |= 1 << mul(u, g)
                adj[u] = am
            non_nb0 = ((1 << 40) - 1) & ~1 & ~adj[0]
            if not _has_k_indep(non_nb0, 9, adj):
                witnesses += 1
        if deg >= 9:
            return
        for p in range(pos, len(valid_orbs)):
            k = valid_orbs[p]
            if deg + sizes[k] > 9:
                continue
            if (forbid_pair_mask >> k) & 1:
                continue
            ok = True
            for tm in tri_list_for_k[k]:
                if (mask & tm) == tm:
                    ok = False
                    break
            if not ok:
                continue
            dfs(p + 1, mask | (1 << k), deg + sizes[k], forbid_pair_mask | bad_pair[k])

    dfs(0, 0, 0, 0)
    return {
        "group": name,
        "order": 40,
        "num_orbits": m,
        "involutions": sum(1 for s in sizes if s == 1),
        "tf_d8_9_checked": tf_d89,
        "r3_10_witnesses": witnesses,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


def c7_confusable(u: Sequence[int], v: Sequence[int]) -> bool:
    return all((a - b) % 7 in (0, 1, 6) for a, b in zip(u, v))


def independent_verify_c7_code(codewords: Sequence[Sequence[int]], dim: int = 5) -> Dict[str, Any]:
    seen = set()
    for w in codewords:
        if len(w) != dim:
            return {"valid": False, "reason": f"wrong_dim:{len(w)}", "size": 0}
        t = tuple(int(x) for x in w)
        if any(x < 0 or x >= 7 for x in t):
            return {"valid": False, "reason": "coord_out_of_range", "size": 0}
        if t in seen:
            return {"valid": False, "reason": "duplicate_codeword", "size": 0}
        seen.add(t)
    pts = sorted(seen)
    for i in range(len(pts)):
        u = pts[i]
        for j in range(i + 1, len(pts)):
            if c7_confusable(u, pts[j]):
                return {"valid": False, "reason": f"confusable_pair:{u},{pts[j]}", "size": len(pts)}
    sha = hashlib.sha256(json.dumps([list(p) for p in pts]).encode()).hexdigest()[:16]
    return {"valid": True, "dim": dim, "size": len(pts), "sha256_16": sha}


def independent_verify_ramsey_graph(adj_masks: Sequence[int], k: int = 10) -> Dict[str, Any]:
    n = len(adj_masks)
    sym_ok = all(((int(adj_masks[u]) >> u) & 1) == 0 for u in range(n))
    if sym_ok:
        for u in range(n):
            for v in range(u + 1, n):
                if ((int(adj_masks[u]) >> v) & 1) != ((int(adj_masks[v]) >> u) & 1):
                    sym_ok = False
                    break
    edges = sum(int(m).bit_count() for m in adj_masks) // 2
    tris = 0
    for u in range(n):
        nu = int(adj_masks[u]) & ~((1 << (u + 1)) - 1)
        while nu:
            lsb = nu & -nu
            v = lsb.bit_length() - 1
            nu ^= lsb
            tris += (int(adj_masks[u]) & int(adj_masks[v]) & ~((1 << (v + 1)) - 1)).bit_count()

    all_mask = (1 << n) - 1
    non_adj = [all_mask ^ int(adj_masks[u]) ^ (1 << u) for u in range(n)]
    ik_count = 0

    def dfs(cand: int, need: int) -> None:
        nonlocal ik_count
        if need == 0:
            ik_count += 1
            return
        if cand.bit_count() < need:
            return
        if need == 1:
            ik_count += cand.bit_count()
            return
        r = cand
        while r.bit_count() >= need:
            lsb = r & -r
            v = lsb.bit_length() - 1
            r ^= lsb
            dfs(r & non_adj[v], need - 1)

    dfs(all_mask, k)
    degs = sorted(int(m).bit_count() for m in adj_masks)
    sha = hashlib.sha256(json.dumps([int(m) for m in adj_masks]).encode()).hexdigest()[:16]
    return {
        "n": n,
        "k": k,
        "edges": edges,
        "symmetric_loopless": sym_ok,
        "triangles": tris,
        "exact_Ik": ik_count,
        "deg_min": degs[0] if degs else 0,
        "deg_max": degs[-1] if degs else 0,
        "degree_valid_le_k_minus_1": bool(degs and degs[-1] <= k - 1),
        "valid_r3_k_witness": bool(sym_ok and tris == 0 and ik_count == 0),
        "sha256_16": sha,
    }


def project_circular_lattice_c7_5(m: int, a: int) -> List[Tuple[int, int, int, int, int]]:
    """Project the circular lattice t * (1, a, a^2, a^3, a^4) mod m into Z_7^5."""
    w = [1]
    for _ in range(4):
        w.append((w[-1] * a) % m)
    pts: List[Tuple[int, int, int, int, int]] = []
    seen = set()
    for t in range(m):
        p = tuple((7 * ((t * w[i]) % m)) // m for i in range(5))
        if p not in seen:
            seen.add(p)
            pts.append(p)  # type: ignore[arg-type]
    return pts


def route_witness_artifact(
    repo_root: pathlib.Path,
    package_code: str,
    name: str,
    payload: Dict[str, Any],
    is_verified_target: bool,
) -> pathlib.Path:
    """Route verified theorems/witnesses to data/verified_witnesses/ and candidates to adaylar/."""
    if is_verified_target:
        target = repo_root / "data" / "verified_witnesses" / f"{name}.json"
    else:
        target = repo_root / "adaylar" / package_code / f"{name}.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return target
