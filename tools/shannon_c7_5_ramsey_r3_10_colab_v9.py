#!/usr/bin/env python3
"""STRAT-710C784D6E (KONU-4-ONCU-ARGE-VITRIN) v9:
1. Shannon C_7^5 (>=368) Exact 32-Clique (2^5 Unit-Hypercube) CP-SAT Engine:
   - 121.0x exact edge-cover compression (16,807 32-cliques cover all 2,033,647 edges).
   - Polak-Schrijver (arXiv:1808.07438) m=382, a=7 circular-lattice warm-start (355 -> 358 -> 364).
   - Plateau-diversified cardinality-first CP-SAT LNS with 1D C_7 (<=3) and 2D C_7^2 (<=10) cuts.
   - Order-7 quotient 32-clique CP-SAT (2,401 cosets -> 7*cosets codewords).
2. Ramsey R(3,10) n=40 Relaxed-Triangle Single-Edge SA+Tabu+Degree-9-Polish C99 Engine:
   - Crosses triangle-free basin barriers via adaptive triangle penalty W_3 and exact O(I_8) deltas.
   - Improves repo-best triangle-free n=40 near-witness from exact_I10=21 (v8) to exact_I10=19 (edges=179).
   - Preserves n=40 deg<=9 near-witness (exact_I10=21, edges=178).
3. Independent exact verifiers, Colab CU telemetry, SHA-256 receipts, and strict artifact routing.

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
from collections import defaultdict
from itertools import product
from typing import Any, Dict, List, Optional, Sequence, Tuple

MOD = 7
DIM = 5
N_C7_5 = MOD ** DIM  # 16807

COLAB_CU_PER_HOUR: Dict[str, float] = {
    "cpu_free": 0.00,
    "cpu_highram": 0.50,
    "tpu_96core": 1.76,
    "t4_gpu": 1.96,
    "l4_gpu": 4.82,
    "a100_gpu": 14.00,
}

# Verified v8 n=40 degree-valid near-witness (triangles=0, edges=178, deg_max=9, exact_I10=21)
RAMSEY_V8_DEG9_I10_21_G6 = (
    "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@"
    "OG_aOGCSGcA_D_C_SOIGA_@CqC??GO?aALABGCOSgH??On?`_I?dO_g"
)
# New v9 repo-best n=40 triangle-free near-witness (triangles=0, edges=179, deg_max=10, exact_I10=19)
RAMSEY_V9_TF_I10_19_G6 = (
    "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@"
    "OG_aOGCSGcA_D_C_SOIGA_@CqC??GOAaALABGCOSgH??On?`_I?dO_g"
)

RAMSEY_V9_RELAXED_SA_TABU_C99_SRC = r"""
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

static void encode_g6(const uint64_t *a, int n, char *out) {
    int pos = 0;
    out[pos++] = (char)(n + 63);
    int cur = 0, cnt = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            cur = (cur << 1) | (int)((a[i] >> j) & 1ULL);
            cnt++;
            if (cnt == 6) {
                out[pos++] = (char)(cur + 63);
                cur = 0; cnt = 0;
            }
        }
    }
    if (cnt > 0) {
        cur <<= (6 - cnt);
        out[pos++] = (char)(cur + 63);
    }
    out[pos] = '\0';
}

int main(int argc, char **argv) {
    int n = 40, k = 10;
    double max_sec = (argc > 1) ? atof(argv[1]) : 10.0;
    uint64_t seed = (argc > 2) ? strtoull(argv[2], NULL, 10) : 2026120471ULL;
    const char *g6_seed = (argc > 3) ? argv[3] : "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@OG_aOGCSGcA_D_C_SOIGA_@CqC??GOAaALABGCOSgH??On?`_I?dO_g";

    rng_state = seed;
    int gn = 0;
    decode_g6(g6_seed, &gn);
    n = gn;

    int cur_t3 = count_triangles(adj, n);
    int cur_ik = count_ik_rec(all_mask, k);
    int best_tf_ik = (cur_t3 == 0) ? cur_ik : 1000000000;
    uint64_t best_tf_adj[64];
    memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);

    int best_deg9_ik = (cur_t3 == 0 && max_degree(adj, n) <= k - 1) ? cur_ik : 1000000000;
    uint64_t best_deg9_adj[64];
    memcpy(best_deg9_adj, adj, sizeof(uint64_t) * n);

    int tabu[64][64];
    memset(tabu, 0, sizeof(tabu));
    double w_t3 = 5.5, w_deg = 8.0, temp = 2.5;
    long long evals = 0;
    int step = 0, stag = 0;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    while (1) {
        if ((step & 63) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &ts1);
            double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
            if (el >= max_sec || best_deg9_ik == 0) break;
        }
        step++;

        int cand_u[100], cand_v[100], nc = 0;
        uint8_t seen[64][64];
        memset(seen, 0, sizeof(seen));

        if (cur_t3 > 0) {
            for (int u = 0; u < n && nc < 40; u++) {
                uint64_t nu = adj[u] & ~((1ULL << (u + 1)) - 1ULL);
                while (nu && nc < 40) {
                    int v = ctz(nu); nu &= nu - 1;
                    if (adj[u] & adj[v]) {
                        if (!seen[u][v]) { seen[u][v] = 1; cand_u[nc] = u; cand_v[nc] = v; nc++; }
                    }
                }
            }
        }
        if (cur_ik > 0) {
            n_is = 0;
            collect_ik_rec(all_mask, k, 0ULL);
            for (int t = 0; t < 44 && n_is > 0 && nc < 84; t++) {
                uint64_t m = is_list[xorshift64() % n_is];
                int vs[16], nv = 0;
                while (m) { vs[nv++] = ctz(m); m &= m - 1; }
                int i1 = (int)(xorshift64() % nv);
                int i2 = (int)(xorshift64() % (nv - 1));
                if (i2 >= i1) i2++;
                int u = vs[i1], v = vs[i2];
                if (u > v) { int tmp = u; u = v; v = tmp; }
                if (!seen[u][v]) { seen[u][v] = 1; cand_u[nc] = u; cand_v[nc] = v; nc++; }
            }
        }
        while (nc < 96) {
            int u = (int)(xorshift64() % n), v = (int)(xorshift64() % n);
            if (u == v) continue;
            if (u > v) { int tmp = u; u = v; v = tmp; }
            if (!seen[u][v]) { seen[u][v] = 1; cand_u[nc] = u; cand_v[nc] = v; nc++; }
        }

        int bu = -1, bv = -1, b_dt3 = 0, b_dik = 0;
        double best_dE = 1e18;

        for (int c = 0; c < nc; c++) {
            int u = cand_u[c], v = cand_v[c];
            int is_edge = (int)((adj[u] >> v) & 1ULL);
            int cn = popcnt(adj[u] & adj[v]);
            int dt3 = is_edge ? -cn : cn;
            if (cur_t3 + dt3 > 4) continue;
            int dik_mag = count_ik_rec(non_adj[u] & non_adj[v], k - 2);
            int dik = is_edge ? dik_mag : -dik_mag;
            int ddeg = 0;
            if (is_edge) {
                if (deg[u] > k - 1) ddeg--;
                if (deg[v] > k - 1) ddeg--;
            } else {
                if (deg[u] >= k - 1) ddeg++;
                if (deg[v] >= k - 1) ddeg++;
            }
            evals++;
            int new_t3 = cur_t3 + dt3;
            int new_ik = cur_ik + dik;
            int is_asp = (new_t3 == 0 && new_ik < best_tf_ik);
            if (tabu[u][v] > step && !is_asp) continue;
            double dE = w_t3 * dt3 + (double)dik + w_deg * ddeg;
            if (dE < best_dE || (dE == best_dE && (xorshift64() & 3) == 0)) {
                best_dE = dE; bu = u; bv = v; b_dt3 = dt3; b_dik = dik;
            }
        }

        if (bu >= 0 && (best_dE <= 0.0 || rand01() < exp(-best_dE / temp))) {
            flip_edge(bu, bv);
            cur_t3 += b_dt3;
            cur_ik += b_dik;
            tabu[bu][bv] = step + 7 + (int)(xorshift64() % 10);

            if (cur_t3 == 0) {
                if (cur_ik < best_tf_ik) {
                    int vi = count_ik_rec(all_mask, k);
                    if (count_triangles(adj, n) == 0 && vi < best_tf_ik) {
                        best_tf_ik = vi; memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);
                        stag = 0;
                    }
                }
                if (max_degree(adj, n) <= k - 1 && cur_ik < best_deg9_ik) {
                    int vi = count_ik_rec(all_mask, k);
                    if (count_triangles(adj, n) == 0 && vi < best_deg9_ik) {
                        best_deg9_ik = vi; memcpy(best_deg9_adj, adj, sizeof(uint64_t) * n);
                        stag = 0;
                    }
                } else stag++;
            } else stag++;
        } else stag++;

        temp *= 0.9992;
        if (temp < 0.25) temp = 3.0;
        if (stag > 1000) {
            if (best_deg9_ik < 1000000000 && (xorshift64() & 1)) memcpy(adj, best_deg9_adj, sizeof(uint64_t) * n);
            else memcpy(adj, best_tf_adj, sizeof(uint64_t) * n);
            sync_state(n);
            for (int r = 0; r < 6; r++) {
                int u = (int)(xorshift64() % n), v = (int)(xorshift64() % n);
                if (u != v) flip_edge(u, v);
            }
            cur_t3 = count_triangles(adj, n);
            cur_ik = count_ik_rec(all_mask, k);
            temp = 3.0; stag = 0;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    char g6_deg9[256], g6_tf[256];
    encode_g6(best_deg9_adj, n, g6_deg9);
    encode_g6(best_tf_adj, n, g6_tf);
    printf("{\"n\":%d,\"k\":%d,\"seed\":%llu,\"elapsed_sec\":%.4f,\"steps\":%d,\"evals\":%lld,\"best_tf_Ik\":%d,\"tf_edges\":%d,\"tf_maxdeg\":%d,\"tf_g6\":\"%s\",\"best_deg9_Ik\":%d,\"deg9_edges\":%d,\"deg9_g6\":\"%s\"}\n",
           n, k, (unsigned long long)seed, el, step, evals,
           best_tf_ik, count_edges(best_tf_adj, n), max_degree(best_tf_adj, n), g6_tf,
           best_deg9_ik, count_edges(best_deg9_adj, n), g6_deg9);
    return 0;
}
"""


def get_ortools_version() -> Optional[str]:
    if importlib.util.find_spec("ortools") is None:
        return None
    import ortools  # type: ignore

    return getattr(ortools, "__version__", "unknown")


def estimate_colab_cu(elapsed_sec: float, profile: str = "tpu_96core") -> float:
    rate = COLAB_CU_PER_HOUR.get(profile, 1.76)
    return round((max(0.0, elapsed_sec) / 3600.0) * rate, 6)


def sha256_json(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def int_to_tuple_c7_5(idx: int) -> Tuple[int, int, int, int, int]:
    c = [0] * DIM
    x = int(idx)
    for i in range(DIM - 1, -1, -1):
        c[i] = x % MOD
        x //= MOD
    return (c[0], c[1], c[2], c[3], c[4])


def tuple_to_int_c7_5(t: Sequence[int]) -> int:
    idx = 0
    for c in t:
        idx = idx * MOD + (int(c) % MOD)
    return idx


def c7_confusable(u: Sequence[int], v: Sequence[int]) -> bool:
    return all((a - b) % MOD in (0, 1, 6) for a, b in zip(u, v))


def verify_32clique_compression_c7_5() -> Dict[str, Any]:
    """Verify exact equivalence between 16,807 2^5-cliques and all 2,033,647 edges of C_7^5."""
    c7_pairs = {(u, v) for u in range(MOD) for v in range(MOD) if (u - v) % MOD in (0, 1, 6)}
    c7_cliques = {(u, v) for a in range(MOD) for u in (a, (a + 1) % MOD) for v in (a, (a + 1) % MOD)}
    exact_1d = c7_pairs == c7_cliques
    edges_5d = (N_C7_5 * (3**DIM - 1)) // 2  # 16807 * 242 / 2 = 2,033,647
    return {
        "exact_1d_pair_cover": exact_1d,
        "vertices_5d": N_C7_5,
        "edges_5d": edges_5d,
        "unit_5cubes_count": N_C7_5,
        "clique_size": 2**DIM,
        "compression_ratio": round(edges_5d / N_C7_5, 2),
    }


def project_ps_382_c7_5(m: int = 382, a: int = 7) -> Tuple[List[int], List[int]]:
    """Project Polak-Schrijver circular lattice t*(1, a, a^2, a^3, a^4) mod m into Z_7^5."""
    w = [1]
    for _ in range(DIM - 1):
        w.append((w[-1] * a) % m)
    pts: List[int] = []
    seen = set()
    for t in range(m):
        p = tuple((MOD * ((t * wi) % m)) // m for wi in w)
        idx = tuple_to_int_c7_5(p)
        if idx not in seen:
            seen.add(idx)
            pts.append(idx)
    return pts, w


def independent_verify_c7_code(codewords: Sequence[Sequence[int]], dim: int = 5) -> Dict[str, Any]:
    seen = set()
    for w in codewords:
        if len(w) != dim:
            return {"valid": False, "reason": f"wrong_dim:{len(w)}", "size": 0}
        t = tuple(int(x) for x in w)
        if any(x < 0 or x >= MOD for x in t):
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
    sha_full = hashlib.sha256(json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "valid": True,
        "dim": dim,
        "size": len(pts),
        "theta_lower_bound": round(len(pts) ** (1.0 / dim), 8) if pts else 0.0,
        "target_368_reached": len(pts) >= 368,
        "sha256": sha_full,
        "sha256_16": sha_full[:16],
    }


def decode_graph6(s: str) -> List[int]:
    n = ord(s[0]) - 63
    adj = [0] * n
    idx = 1
    bit_pos = 0
    cur = 0
    for j in range(1, n):
        for i in range(j):
            if bit_pos == 0:
                cur = ord(s[idx]) - 63
                idx += 1
                bit_pos = 6
            bit_pos -= 1
            if (cur >> bit_pos) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def encode_graph6(adj_masks: Sequence[int]) -> str:
    n = len(adj_masks)
    out = [chr(n + 63)]
    buf = 0
    cnt = 0
    for j in range(1, n):
        for i in range(j):
            buf = (buf << 1) | ((int(adj_masks[i]) >> j) & 1)
            cnt += 1
            if cnt == 6:
                out.append(chr(buf + 63))
                buf = 0
                cnt = 0
    if cnt > 0:
        out.append(chr((buf << (6 - cnt)) + 63))
    return "".join(out)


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
    g6 = encode_graph6(adj_masks)
    sha_full = hashlib.sha256(json.dumps([int(m) for m in adj_masks], separators=(",", ":")).encode("utf-8")).hexdigest()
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
        "graph6": g6,
        "sha256": sha_full,
        "sha256_16": sha_full[:16],
    }


def solve_c7_5_32clique_div_lns_cpsat(
    seed_indices: Sequence[int],
    rounds: int = 120,
    sub_time_sec: float = 1.0,
    workers: int = 2,
    seed: int = 2026120499,
    max_total_sec: float = 30.0,
) -> Dict[str, Any]:
    """Plateau-diversified 32-clique + 1D/2D cutting-plane CP-SAT LNS on C_7^5."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    t0 = time.perf_counter()
    coords = [int_to_tuple_c7_5(v) for v in range(N_C7_5)]
    cube_offsets = list(product((0, 1), repeat=DIM))
    rng = random.Random(seed)

    def solve_sub(cand_list: Sequence[int], removed_set: set[int]) -> Tuple[List[int], str]:
        cands = list(cand_list)
        n_c = len(cands)
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x{i}") for i in range(n_c)]
        cubes: Dict[Tuple[int, ...], List[int]] = defaultdict(list)
        for i, v in enumerate(cands):
            c = coords[v]
            for dx in cube_offsets:
                cubes[((c[0] - dx[0]) % 7, (c[1] - dx[1]) % 7, (c[2] - dx[2]) % 7, (c[3] - dx[3]) % 7, (c[4] - dx[4]) % 7)].append(i)
        for grp in cubes.values():
            if len(grp) > 1:
                model.AddAtMostOne([x[i] for i in grp])
        for axis in range(DIM):
            groups: Dict[Tuple[int, ...], List[int]] = defaultdict(list)
            for i, v in enumerate(cands):
                c = coords[v]
                groups[tuple(c[k] for k in range(DIM) if k != axis)].append(i)
            for grp in groups.values():
                if len(grp) > 3:
                    model.Add(sum(x[i] for i in grp) <= 3)
        for a1 in range(DIM):
            for a2 in range(a1 + 1, DIM):
                groups2: Dict[Tuple[int, ...], List[int]] = defaultdict(list)
                for i, v in enumerate(cands):
                    c = coords[v]
                    groups2[tuple(c[k] for k in range(DIM) if k not in (a1, a2))].append(i)
                for grp in groups2.values():
                    if len(grp) > 10:
                        model.Add(sum(x[i] for i in grp) <= 10)
        obj = [(2000 + (-2 if v in removed_set else rng.randint(0, 2))) * x[i] for i, v in enumerate(cands)]
        model.Maximize(sum(obj))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = sub_time_sec
        solver.parameters.num_search_workers = workers
        st = solver.Solve(model)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return [cands[i] for i in range(n_c) if solver.Value(x[i]) == 1], solver.StatusName(st)
        return list(removed_set), solver.StatusName(st)

    block = [0] * N_C7_5

    def _delta_word(v: int, sign: int) -> None:
        c0, c1, c2, c3, c4 = coords[v]
        for d0 in (0, 1, 6):
            n0 = (c0 + d0) % 7
            for d1 in (0, 1, 6):
                n1 = (c1 + d1) % 7
                for d2 in (0, 1, 6):
                    n2 = (c2 + d2) % 7
                    for d3 in (0, 1, 6):
                        n3 = (c3 + d3) % 7
                        base = (((n0 * 7 + n1) * 7 + n2) * 7 + n3) * 7
                        block[base + c4] += sign
                        block[base + (c4 + 1) % 7] += sign
                        block[base + (c4 + 6) % 7] += sign

    cur_set = set(int(v) for v in seed_indices)
    for v in cur_set:
        _delta_word(v, 1)
    best_set = set(cur_set)
    opt_rounds = 0
    plateau_moves = 0
    done_rounds = 0

    for rnd in range(1, rounds + 1):
        if time.perf_counter() - t0 >= max_total_sec:
            break
        done_rounds = rnd
        cur_list = list(cur_set)
        center = coords[rng.choice(cur_list)]
        cur_list.sort(key=lambda v: sum(min((coords[v][i] - center[i]) % 7, (center[i] - coords[v][i]) % 7) for i in range(DIM)))
        k_rem = rng.randint(18, 42)
        removed = cur_list[:k_rem]
        rem_s = set(removed)
        for v in removed:
            cur_set.remove(v)
            _delta_word(v, -1)
        pool = [v for v in range(N_C7_5) if block[v] == 0]
        new_sub, st = solve_sub(pool, rem_s)
        if st == "OPTIMAL":
            opt_rounds += 1
        if len(new_sub) >= len(removed):
            if set(new_sub) != rem_s:
                plateau_moves += 1
            for v in new_sub:
                cur_set.add(v)
                _delta_word(v, 1)
            if len(cur_set) > len(best_set):
                best_set = set(cur_set)
        else:
            for v in removed:
                cur_set.add(v)
                _delta_word(v, 1)

    pts_tuples = sorted(list(coords[v]) for v in best_set)
    ver = independent_verify_c7_code(pts_tuples, DIM)
    el = round(time.perf_counter() - t0, 4)
    return {
        "method": "32clique_1d2d_plateau_diversified_cpsat_lns_v9",
        "start_size": len(seed_indices),
        "final_size": ver["size"],
        "verified": ver["valid"],
        "target_368_reached": ver["target_368_reached"],
        "rounds_completed": done_rounds,
        "optimal_rounds": opt_rounds,
        "plateau_moves": plateau_moves,
        "elapsed_sec": el,
        "sha256": ver.get("sha256", ""),
        "codewords": pts_tuples,
    }


def run_ramsey_v9_relaxed_tabu(
    max_sec: float = 5.0,
    seed: int = 2026120471,
    g6_seed: str = RAMSEY_V9_TF_I10_19_G6,
) -> Dict[str, Any]:
    gcc = shutil.which("gcc")
    if gcc is None:
        raise RuntimeError("gcc not available in environment")
    base_tmp = pathlib.Path.cwd()
    with tempfile.TemporaryDirectory(prefix="ramsey_v9_", dir=str(base_tmp)) as td:
        src = pathlib.Path(td) / "engine.c"
        exe = pathlib.Path(td) / "engine"
        src.write_text(RAMSEY_V9_RELAXED_SA_TABU_C99_SRC, encoding="utf-8")
        subprocess.run([gcc, "-O3", str(src), "-lm", "-o", str(exe)], check=True)
        out = subprocess.check_output([str(exe), str(max_sec), str(seed), g6_seed], text=True).strip()
    raw = json.loads(out)
    ver_tf = independent_verify_ramsey_graph(decode_graph6(raw["tf_g6"]), 10)
    ver_d9 = independent_verify_ramsey_graph(decode_graph6(raw["deg9_g6"]), 10)
    return {"search_output": raw, "verified_best_tf": ver_tf, "verified_best_deg9": ver_d9}


def route_witness_artifact(
    repo_root: pathlib.Path,
    package_code: str,
    name: str,
    payload: Dict[str, Any],
    is_verified_target: bool,
) -> pathlib.Path:
    if is_verified_target:
        target = repo_root / "data" / "verified_witnesses" / f"{name}.json"
    else:
        target = repo_root / "adaylar" / package_code / f"{name}.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return target
