#!/usr/bin/env python3
"""STRAT-BD21C3A31F (KONU-4-ONCU-ARGE-VITRIN):
Shannon C7^5 (>=368) 14-Orbit Order-7 Subgroup Quotient CP-SAT Census + Full 16807-Vertex
Conflict-Driven CP-SAT LNS & Ramsey R(3,10) n=40 Degree-Penalized (Delta<=9) C99 O(I_8)
Delta-Tabu Engine + Independent Exact Verifiers + Strict Verified/Candidate Router.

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
from typing import Any, Dict, List, Optional, Sequence, Tuple

COLAB_CU_PER_HOUR: Dict[str, float] = {
    "cpu_free": 0.00,
    "cpu_highram": 0.50,
    "tpu_96core": 1.76,
    "t4_gpu": 1.96,
    "a100_gpu": 14.00,
}

# Verified n=40 CP-SAT 1-vertex extension of Exoo+1_38 (triangles=0, edges=177, deg_max=9, exact I_10=154)
EXOO_EXT40_G6 = (
    "ghcKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOc_P@D?KGCOOoG_`OG_hA`@?oGOSI@AA`GCKACSGGDHC@"
    "OG_aOGCSGcA_D_C_SOIGA_PC_???AaAaADABGCOAgHHCOT?Och@@Q?G"
)

RAMSEY_V7_DEG9_TABU_C99_SRC = r"""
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
static inline double rand01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}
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

static void flip_edge(int u, int v) {
    uint64_t mu = 1ULL << u, mv = 1ULL << v;
    if (adj[u] & mv) {
        adj[u] ^= mv; adj[v] ^= mu;
        non_adj[u] ^= mv; non_adj[v] ^= mu;
        deg[u]--; deg[v]--;
    } else {
        adj[u] |= mv; adj[v] |= mu;
        non_adj[u] ^= mv; non_adj[v] ^= mu;
        deg[u]++; deg[v]++;
    }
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
    int n = (argc > 1) ? atoi(argv[1]) : 40;
    int k = (argc > 2) ? atoi(argv[2]) : 10;
    double max_sec = (argc > 3) ? atof(argv[3]) : 10.0;
    uint64_t seed = (argc > 4) ? strtoull(argv[4], NULL, 10) : 2026120350ULL;
    int w_deg10 = (argc > 5) ? atoi(argv[5]) : 8;
    const char *g6_seed = (argc > 6) ? argv[6] : "ghcKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOc_P@D?KGCOOoG_`OG_hA`@?oGOSI@AA`GCKACSGGDHC@OG_aOGCSGcA_D_C_SOIGA_PC_???AaAaADABGCOAgHHCOT?Och@@Q?G";

    rng_state = seed;
    int gn = 0;
    decode_g6(g6_seed, &gn);
    if (gn != n) { n = gn; }

    int cur_tri = count_triangles(adj, n);
    int cur_ik = count_ik_rec(all_mask, k);
    int cur_deg_ov = 0;
    for (int i = 0; i < n; i++) if (deg[i] > k - 1) cur_deg_ov += (deg[i] - (k - 1));

    int best_tf_ik = (cur_tri == 0) ? cur_ik : 1000000000;
    uint64_t best_tf_adj[64];
    memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);

    int best_deg9_ik = (cur_tri == 0 && cur_deg_ov == 0) ? cur_ik : 1000000000;
    uint64_t best_deg9_adj[64];
    memcpy(best_deg9_adj, adj, sizeof(uint64_t) * n);

    int tabu[64][64];
    memset(tabu, 0, sizeof(tabu));
    double temp = 3.5;
    long long evals = 0;
    int step = 0, stag = 0;
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    while (1) {
        if ((step & 255) == 0) {
            clock_gettime(CLOCK_MONOTONIC, &ts1);
            double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
            if (el >= max_sec || best_tf_ik == 0) break;
        }
        step++;

        int eff_w_tri = (cur_ik > 60) ? 14 : 9;
        int tri_edges[128][2], n_te = 0;
        if (cur_tri > 0) {
            for (int u = 0; u < n && n_te < 120; u++) {
                uint64_t nu = adj[u] & ~((1ULL << (u + 1)) - 1ULL);
                while (nu && n_te < 120) {
                    int v = ctz(nu); nu &= nu - 1;
                    if (adj[u] & adj[v]) { tri_edges[n_te][0] = u; tri_edges[n_te][1] = v; n_te++; }
                }
            }
        }

        int best_u = -1, best_v = -1, best_dE = 1000000000, best_dtri = 0, best_dik = 0, best_dov = 0;
        for (int t = 0; t < 48; t++) {
            int u, v;
            if (n_te > 0 && t < n_te && t < 16) { u = tri_edges[t][0]; v = tri_edges[t][1]; }
            else {
                u = (int)(xorshift64() % n); v = (int)(xorshift64() % n);
                if (u == v) continue;
                if (u > v) { int tmp = u; u = v; v = tmp; }
            }
            int has_edge = (int)((adj[u] >> v) & 1ULL);
            int common = popcnt(adj[u] & adj[v]);
            int dtri = has_edge ? -common : common;
            if (cur_tri + dtri > 3) continue;

            int dov = 0;
            if (has_edge) {
                if (deg[u] > k - 1) dov--;
                if (deg[v] > k - 1) dov--;
            } else {
                if (deg[u] >= k - 1) dov++;
                if (deg[v] >= k - 1) dov++;
            }

            int cnt_km2 = count_ik_rec(non_adj[u] & non_adj[v], k - 2);
            int dik = has_edge ? cnt_km2 : -cnt_km2;
            int dE = eff_w_tri * dtri + dik + w_deg10 * dov;
            evals++;

            int is_asp = (cur_tri + dtri == 0 && (cur_ik + dik < best_tf_ik || (cur_deg_ov + dov == 0 && cur_ik + dik < best_deg9_ik)));
            if (tabu[u][v] > step && !is_asp) continue;
            if (dE < best_dE) { best_dE = dE; best_dtri = dtri; best_dik = dik; best_dov = dov; best_u = u; best_v = v; }
        }

        if (best_u >= 0 && (best_dE <= 0 || rand01() < exp(-(double)best_dE / temp))) {
            int u = best_u, v = best_v;
            flip_edge(u, v);
            cur_tri += best_dtri; cur_ik += best_dik; cur_deg_ov += best_dov;
            tabu[u][v] = step + 8 + (int)(xorshift64() % 12);
            if (cur_tri == 0) {
                if (cur_ik < best_tf_ik) {
                    int vt = count_triangles(adj, n);
                    int vi = count_ik_rec(all_mask, k);
                    if (vt == 0 && vi < best_tf_ik) {
                        best_tf_ik = vi;
                        memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);
                        stag = 0;
                    }
                }
                if (cur_deg_ov == 0 && cur_ik < best_deg9_ik) {
                    int vt = count_triangles(adj, n);
                    int vi = count_ik_rec(all_mask, k);
                    if (vt == 0 && max_degree(adj, n) <= k - 1 && vi < best_deg9_ik) {
                        best_deg9_ik = vi;
                        memcpy(best_deg9_adj, adj, sizeof(uint64_t) * n);
                        stag = 0;
                    }
                }
            } else stag++;
        } else stag++;

        temp *= 0.9993;
        if (temp < 0.25) temp = 4.0;
        if (stag > 2500) {
            if (best_deg9_ik < 1000000000 && (xorshift64() & 1)) {
                memcpy(adj, best_deg9_adj, sizeof(uint64_t) * n);
            } else {
                memcpy(adj, best_tf_adj, sizeof(uint64_t) * n);
            }
            sync_state(n);
            for (int r = 0; r < 5; r++) {
                int u = (int)(xorshift64() % n);
                if (adj[u]) {
                    int pc = popcnt(adj[u]); int pick = (int)(xorshift64() % pc);
                    uint64_t mm = adj[u]; int v = 0;
                    for (int t = 0; t <= pick; t++) { v = ctz(mm); mm &= mm - 1; }
                    flip_edge(u, v);
                }
            }
            cur_tri = count_triangles(adj, n);
            cur_ik = count_ik_rec(all_mask, k);
            cur_deg_ov = 0;
            for (int i = 0; i < n; i++) if (deg[i] > k - 1) cur_deg_ov += (deg[i] - (k - 1));
            temp = 4.0; stag = 0;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("{\"n\":%d,\"k\":%d,\"seed\":%llu,\"w_deg10\":%d,\"elapsed_sec\":%.4f,\"evals\":%lld,\"best_tf_Ik\":%d,\"tf_edges\":%d,\"tf_maxdeg\":%d,\"best_deg9_Ik\":%d,\"deg9_edges\":%d,\"best_tf_adj\":[",
           n, k, (unsigned long long)seed, w_deg10, el, evals,
           best_tf_ik, count_edges(best_tf_adj, n), max_degree(best_tf_adj, n),
           best_deg9_ik, count_edges(best_deg9_adj, n));
    for (int i = 0; i < n; i++) printf("%llu%s", (unsigned long long)best_tf_adj[i], (i+1<n)?",":"");
    printf("],\"best_deg9_adj\":[");
    for (int i = 0; i < n; i++) printf("%llu%s", (unsigned long long)best_deg9_adj[i], (i+1<n)?",":"");
    printf("]}\n");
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


def c7_confusable(u: Sequence[int], v: Sequence[int]) -> bool:
    for a, b in zip(u, v):
        if (a - b) % 7 not in (0, 1, 6):
            return False
    return True


def enumerate_order7_subgroup_orbits() -> List[Tuple[int, int, int, int, int]]:
    """Enumerate all symmetry-reduced orbits of independent order-7 subgroups in Z_7^5."""
    zero = (0, 0, 0, 0, 0)
    orbits = set()
    for g in product(range(4), repeat=5):
        if g == zero:
            continue
        if any(c7_confusable(zero, tuple((k * x) % 7 for x in g)) for k in range(1, 7)):
            continue
        best = None
        for k in range(1, 7):
            cand = tuple(sorted(min((k * x) % 7, (-(k * x)) % 7) for x in g))
            if best is None or cand < best:
                best = cand
        if best is not None:
            orbits.add(best)
    return sorted(orbits)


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


def encode_graph6(n: int, adj_masks: Sequence[int]) -> str:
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


def solve_c7_5_14orbit_quotient_census(
    time_per_orbit_sec: float = 3.0,
    workers: int = 2,
    seed: int = 20261203,
) -> Dict[str, Any]:
    """Run CP-SAT across all 14 non-equivalent independent order-7 subgroup orbits of Z_7^5."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    orbits = enumerate_order7_subgroup_orbits()
    reps = list(product(range(7), repeat=4))
    rep_to_idx = {r: i for i, r in enumerate(reps)}
    offsets = list(product((0, 1), repeat=5))

    rows: List[Dict[str, Any]] = []
    best_words: List[List[int]] = []
    t_all = time.perf_counter()

    for g in orbits:
        nz = next(i for i, v in enumerate(g) if v != 0)
        gp = (g[nz],) + g[:nz] + g[nz + 1 :]
        inv0 = pow(gp[0], -1, 7)
        g_norm = tuple((x * inv0) % 7 for x in gp)

        t0 = time.perf_counter()

        def coset_of(p: Tuple[int, ...]) -> int:
            t = p[0]
            return rep_to_idx[tuple((p[idx] - t * g_norm[idx]) % 7 for idx in range(1, 5))]

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"c_{i}") for i in range(2401)]
        model.Add(x[0] == 1)
        for r in reps:
            base = (0,) + r
            clq = {coset_of(tuple((base[idx] + o[idx]) % 7 for idx in range(5))) for o in offsets}
            model.Add(sum(x[idx] for idx in clq) <= 1)
        model.Maximize(sum(x))

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_per_orbit_sec
        solver.parameters.num_search_workers = workers
        solver.parameters.random_seed = seed
        st = solver.Solve(model)
        el = round(time.perf_counter() - t0, 4)

        chosen = [reps[i] for i in range(2401) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and solver.Value(x[i]) == 1]
        words = sorted(
            [[(base[idx] + t * g_norm[idx]) % 7 for idx in range(5)] for r in chosen for base in [(0,) + r] for t in range(7)]
        )
        ub_cosets = int(solver.BestObjectiveBound())
        rows.append(
            {
                "orbit": list(g),
                "g_norm": list(g_norm),
                "status": solver.StatusName(st),
                "cosets": len(chosen),
                "codewords": len(words),
                "upper_bound_cosets": ub_cosets,
                "upper_bound_codewords": 7 * ub_cosets,
                "ruled_out_368": bool(7 * ub_cosets < 368),
                "elapsed_sec": el,
            }
        )
        if len(words) > len(best_words):
            best_words = words

    ver = independent_verify_c7_code(best_words, 5)
    return {
        "method": "14orbit_order7_subgroup_quotient_cpsat",
        "num_orbits": len(orbits),
        "best_size": len(best_words),
        "target_368_reached": bool(len(best_words) >= 368 and ver["valid"]),
        "verified": ver["valid"],
        "sha256_16": ver.get("sha256_16", ""),
        "elapsed_sec": round(time.perf_counter() - t_all, 4),
        "orbits": rows,
        "best_codewords": best_words,
    }


def solve_c7_5_conflict_lns_cpsat(
    seed_codewords: Sequence[Sequence[int]],
    rounds: int = 24,
    sub_time_sec: float = 1.5,
    workers: int = 2,
    seed: int = 2026120399,
) -> Dict[str, Any]:
    """Full 16807-vertex C_7^5 Conflict-Driven CP-SAT LNS with 2^5-box cliques and plateau walks."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    t0 = time.perf_counter()
    rng = random.Random(seed)
    cur = {tuple(int(x) % 7 for x in w) for w in seed_codewords}
    start_size = len(cur)
    nbr_offsets = [o for o in product((-1, 0, 1), repeat=5) if any(o)]
    box_offsets = list(product((0, 1), repeat=5))
    optimal_rounds = 0
    improved_rounds = 0

    for rnd in range(1, rounds + 1):
        c1, c2 = rng.sample(range(5), 2)
        v1, v2 = rng.randrange(7), rng.randrange(7)
        w1 = 4 if (rnd % 3 == 0) else 3
        s1 = {(v1 + d) % 7 for d in range(w1)}
        s2 = {(v2 + d) % 7 for d in range(3)}
        fixed = {w for w in cur if not (w[c1] in s1 and w[c2] in s2)}
        removed = cur - fixed
        blocked = set()
        for w in fixed:
            blocked.add(w)
            for o in nbr_offsets:
                blocked.add(tuple((w[idx] + o[idx]) % 7 for idx in range(5)))

        free_verts = []
        other_coords = [idx for idx in range(5) if idx not in (c1, c2)]
        for a1 in s1:
            for a2 in s2:
                for rest in product(range(7), repeat=3):
                    pt = [0] * 5
                    pt[c1], pt[c2] = a1, a2
                    for idx_c, val in zip(other_coords, rest):
                        pt[idx_c] = val
                    t = tuple(pt)
                    if t not in blocked:
                        free_verts.append(t)

        if len(free_verts) <= len(removed):
            continue
        free_idx = {p: i for i, p in enumerate(free_verts)}
        box_map: Dict[Tuple[int, ...], List[int]] = {}
        for i, p in enumerate(free_verts):
            for o in box_offsets:
                box_map.setdefault(tuple((p[idx] - o[idx]) % 7 for idx in range(5)), []).append(i)

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(len(free_verts))]
        for p in removed:
            if p in free_idx:
                model.AddHint(x[free_idx[p]], 1)
        for clq in box_map.values():
            if len(clq) >= 2:
                model.Add(sum(x[i] for i in clq) <= 1)
        model.Maximize(sum(x))

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = sub_time_sec
        solver.parameters.num_search_workers = workers
        solver.parameters.random_seed = seed + rnd
        st = solver.Solve(model)
        if st == cp_model.OPTIMAL:
            optimal_rounds += 1
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            picked = {free_verts[i] for i in range(len(free_verts)) if solver.Value(x[i]) == 1}
            if len(picked) > len(removed):
                cur = fixed | picked
                improved_rounds += 1
            elif len(picked) == len(removed):
                cur = fixed | picked

    sol = sorted(list(w) for w in cur)
    ver = independent_verify_c7_code(sol, 5)
    return {
        "method": "full_16807_conflict_lns_cpsat_v7",
        "start_size": start_size,
        "final_size": len(sol),
        "target_368_reached": bool(len(sol) >= 368 and ver["valid"]),
        "verified": ver["valid"],
        "rounds": rounds,
        "optimal_rounds": optimal_rounds,
        "improved_rounds": improved_rounds,
        "sha256_16": ver.get("sha256_16", ""),
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "codewords": sol,
    }


def run_ramsey_v7_deg9_tabu(
    n: int = 40,
    k: int = 10,
    max_sec: float = 10.0,
    seed: int = 2026120350,
    w_deg10: int = 8,
    g6_seed: str = EXOO_EXT40_G6,
) -> Dict[str, Any]:
    """Compile and run the C99 Degree-Penalized (Delta<=9) O(I_8) Delta-Tabu engine + Python verify."""
    gcc = shutil.which("gcc")
    if gcc is None:
        raise RuntimeError("gcc not available in environment")
    with tempfile.TemporaryDirectory(prefix="ramsey_v7_") as td:
        src = pathlib.Path(td) / "engine.c"
        exe = pathlib.Path(td) / "engine"
        src.write_text(RAMSEY_V7_DEG9_TABU_C99_SRC, encoding="utf-8")
        subprocess.run([gcc, "-O3", str(src), "-lm", "-o", str(exe)], check=True)
        out = subprocess.check_output(
            [str(exe), str(n), str(k), str(max_sec), str(seed), str(w_deg10), g6_seed],
            text=True,
        ).strip()
    raw = json.loads(out)
    ver_tf = independent_verify_ramsey_graph(raw["best_tf_adj"], k)
    ver_d9 = independent_verify_ramsey_graph(raw["best_deg9_adj"], k)
    return {
        "search_output": raw,
        "verified_best_tf": ver_tf,
        "verified_best_deg9": ver_d9,
    }


def route_witness_artifact(
    repo_root: pathlib.Path,
    package_code: str,
    name: str,
    payload: Dict[str, Any],
    is_verified_target: bool,
) -> pathlib.Path:
    """Route verified open-problem witnesses to data/verified_witnesses/ and candidates to adaylar/."""
    if is_verified_target:
        target = repo_root / "data" / "verified_witnesses" / f"{name}.json"
    else:
        target = repo_root / "adaylar" / package_code / f"{name}.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return target
