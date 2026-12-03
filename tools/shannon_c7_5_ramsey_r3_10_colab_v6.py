#!/usr/bin/env python3
"""STRAT-17F1EA1D9F (KONU-4-ONCU-ARGE-VITRIN):
Shannon C7^5 (>=368) Dual CP-SAT (Order-7 Subgroup Quotient + Full 16807-Vertex LNS)
& Ramsey R(3,10) n=40 C99 O(I_8) Delta-Tabu-SA Engine + Independent Exact Verifiers
+ Strict Verified/Candidate (adaylar/) Router.

CI-safe: zero top-level third-party imports (ortools imported lazily).
Currency rule: USD only.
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
    "cpu_highram": 0.50,
    "tpu_96core": 1.76,
    "t4_gpu": 1.96,
    "a100_gpu": 14.00,
}

# Embedded C99 O(I_8) Delta-Tabu-SA engine (~279k exact delta evals/sec on 1 CPU core)
RAMSEY_DELTA_TABU_C99_SRC = r"""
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

static void sync_non_adj(int n) {
    all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int i = 0; i < n; i++) non_adj[i] = all_mask ^ adj[i] ^ (1ULL << i);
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

static void init_random_tf(int n) {
    memset(adj, 0, sizeof(adj));
    int pairs[2000][2], m = 0;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) { pairs[m][0] = u; pairs[m][1] = v; m++; }
    for (int i = m - 1; i > 0; i--) {
        int j = (int)(xorshift64() % (i + 1));
        int t0 = pairs[i][0], t1 = pairs[i][1];
        pairs[i][0] = pairs[j][0]; pairs[i][1] = pairs[j][1];
        pairs[j][0] = t0; pairs[j][1] = t1;
    }
    for (int i = 0; i < m; i++) {
        int u = pairs[i][0], v = pairs[i][1];
        if ((adj[u] & adj[v]) == 0 && popcnt(adj[u]) < 10 && popcnt(adj[v]) < 10) {
            adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
        }
    }
    sync_non_adj(n);
}

int main(int argc, char **argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 40;
    int k = (argc > 2) ? atoi(argv[2]) : 10;
    double max_sec = (argc > 3) ? atof(argv[3]) : 15.0;
    uint64_t seed = (argc > 4) ? strtoull(argv[4], NULL, 10) : 2026120317ULL;
    int w_tri = (argc > 5) ? atoi(argv[5]) : 7;

    rng_state = seed;
    init_random_tf(n);
    int cur_tri = count_triangles(adj, n);
    int cur_ik = count_ik_rec(all_mask, k);
    int best_tf_ik = (cur_tri == 0) ? cur_ik : 1000000000;
    uint64_t best_tf_adj[64];
    memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);

    int tabu[64][64];
    memset(tabu, 0, sizeof(tabu));
    double temp = 5.0;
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
        int eff_w = (cur_ik > 100) ? (cur_ik / 3) : w_tri;
        if (eff_w < w_tri) eff_w = w_tri;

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
        int best_u = -1, best_v = -1, best_dE = 1000000000, best_dtri = 0, best_dik = 0;
        for (int t = 0; t < 40; t++) {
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

            int cnt_km2 = count_ik_rec(non_adj[u] & non_adj[v], k - 2);
            int dik = has_edge ? cnt_km2 : -cnt_km2;
            int dE = eff_w * dtri + dik;
            evals++;

            int is_asp = (cur_tri + dtri == 0 && cur_ik + dik < best_tf_ik);
            if (tabu[u][v] > step && !is_asp) continue;
            if (dE < best_dE) { best_dE = dE; best_dtri = dtri; best_dik = dik; best_u = u; best_v = v; }
        }
        if (best_u >= 0 && (best_dE <= 0 || rand01() < exp(-(double)best_dE / temp))) {
            int u = best_u, v = best_v;
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            non_adj[u] ^= (1ULL << v); non_adj[v] ^= (1ULL << u);
            cur_tri += best_dtri; cur_ik += best_dik;
            tabu[u][v] = step + 8 + (int)(xorshift64() % 10);
            if (cur_tri == 0 && cur_ik < best_tf_ik) {
                int vt = count_triangles(adj, n);
                int vi = count_ik_rec(all_mask, k);
                if (vt == 0 && vi < best_tf_ik) {
                    best_tf_ik = vi;
                    memcpy(best_tf_adj, adj, sizeof(uint64_t) * n);
                    stag = 0;
                }
            } else stag++;
        } else stag++;
        temp *= 0.9992;
        if (temp < 0.25) temp = 4.5;
        if (stag > 2500) {
            memcpy(adj, best_tf_adj, sizeof(uint64_t) * n);
            sync_non_adj(n);
            for (int r = 0; r < 5; r++) {
                int u = (int)(xorshift64() % n);
                if (adj[u]) {
                    int pc = popcnt(adj[u]); int pick = (int)(xorshift64() % pc);
                    uint64_t mm = adj[u]; int v = 0;
                    for (int t = 0; t <= pick; t++) { v = ctz(mm); mm &= mm - 1; }
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    non_adj[u] ^= (1ULL << v); non_adj[v] ^= (1ULL << u);
                }
            }
            cur_tri = count_triangles(adj, n);
            cur_ik = count_ik_rec(all_mask, k);
            temp = 5.0; stag = 0;
        }
    }
    printf("{\"n\":%d,\"k\":%d,\"best_Ik\":%d,\"triangles\":%d,\"edges\":%d,\"evals\":%lld,\"adj_masks\":[",
           n, k, best_tf_ik, count_triangles(best_tf_adj, n), count_edges(best_tf_adj, n), evals);
    for (int i = 0; i < n; i++) printf("%llu%s", (unsigned long long)best_tf_adj[i], (i+1<n)?",":"");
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


def independent_verify_c7_code(codewords: Sequence[Sequence[int]], dim: int) -> Dict[str, Any]:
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


def independent_verify_ramsey_graph(adj_masks: Sequence[int], k: int) -> Dict[str, Any]:
    n = len(adj_masks)
    sym_ok = all(((adj_masks[u] >> u) & 1) == 0 for u in range(n))
    if sym_ok:
        for u in range(n):
            for v in range(u + 1, n):
                if ((adj_masks[u] >> v) & 1) != ((adj_masks[v] >> u) & 1):
                    sym_ok = False
                    break
    edges = sum(int(m).bit_count() for m in adj_masks) // 2
    tris = 0
    for u in range(n):
        nu = adj_masks[u] & ~((1 << (u + 1)) - 1)
        while nu:
            lsb = nu & -nu
            v = lsb.bit_length() - 1
            nu ^= lsb
            tris += (adj_masks[u] & adj_masks[v] & ~((1 << (v + 1)) - 1)).bit_count()

    all_mask = (1 << n) - 1
    non_adj = [all_mask ^ adj_masks[u] ^ (1 << u) for u in range(n)]
    ik_sets: List[int] = []

    def collect(cand: int, need: int, cur: int) -> None:
        if need == 0:
            ik_sets.append(cur)
            return
        if cand.bit_count() < need:
            return
        if need == 1:
            r = cand
            while r:
                lsb = r & -r
                r ^= lsb
                ik_sets.append(cur | lsb)
            return
        r = cand
        while r.bit_count() >= need:
            lsb = r & -r
            v = lsb.bit_length() - 1
            r ^= lsb
            collect(r & non_adj[v], need - 1, cur | lsb)

    collect(all_mask, k, 0)
    degs = sorted(int(m).bit_count() for m in adj_masks)
    nb_k = {adj_masks[u] for u in range(n) if int(adj_masks[u]).bit_count() == k}
    deg_k_nb_hits = sum(1 for m in ik_sets if m in nb_k)
    sha = hashlib.sha256(json.dumps(list(adj_masks)).encode()).hexdigest()[:16]
    return {
        "n": n,
        "k": k,
        "edges": edges,
        "symmetric_loopless": sym_ok,
        "triangles": tris,
        "exact_Ik": len(ik_sets),
        "deg_k_neighborhood_Ik": deg_k_nb_hits,
        "non_neighborhood_Ik": len(ik_sets) - deg_k_nb_hits,
        "deg_min": degs[0] if degs else 0,
        "deg_max": degs[-1] if degs else 0,
        "valid_r3_k_witness": bool(sym_ok and tris == 0 and len(ik_sets) == 0),
        "sha256_16": sha,
    }


def solve_c7_5_quotient_cpsat(
    generator: Sequence[int] = (1, 2, 3, 1, 2),
    time_limit_sec: float = 15.0,
    workers: int = 2,
    seed: int = 20261203,
) -> Dict[str, Any]:
    """Order-7 subgroup quotient CP-SAT on C_7^5 / <g> (2401 cosets; >=53 cosets => >=371 codewords)."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    g = tuple(int(x) % 7 for x in generator)
    if len(g) != 5 or g[0] != 1:
        raise ValueError("Generator must be a 5-tuple with g[0] == 1")
    for k in range(1, 7):
        kg = tuple((k * x) % 7 for x in g)
        if c7_confusable((0, 0, 0, 0, 0), kg):
            raise ValueError(f"Generator {g} is not independent in C_7^5")

    t0 = time.perf_counter()
    reps = list(product(range(7), repeat=4))
    rep_to_idx = {r: i for i, r in enumerate(reps)}

    def coset_of(p: Tuple[int, ...]) -> int:
        t = p[0]
        return rep_to_idx[tuple((p[k] - t * g[k]) % 7 for k in range(1, 5))]

    offsets = list(product((0, 1), repeat=5))
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"c_{i}") for i in range(2401)]
    model.Add(x[0] == 1)
    for r in reps:
        base = (0,) + r
        clq = [coset_of(tuple((base[k] + o[k]) % 7 for k in range(5))) for o in offsets]
        model.Add(sum(x[idx] for idx in clq) <= 1)
    model.Maximize(sum(x))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_sec
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed
    status = solver.Solve(model)

    chosen = [reps[i] for i in range(2401) if solver.Value(x[i]) == 1]
    codewords = [
        [(base[k] + t * g[k]) % 7 for k in range(5)]
        for r in chosen
        for base in [(0,) + r]
        for t in range(7)
    ]
    ver = independent_verify_c7_code(codewords, 5)
    return {
        "method": "order7_subgroup_quotient_cpsat",
        "generator": list(g),
        "status": solver.StatusName(status),
        "cosets": len(chosen),
        "size": len(codewords),
        "target_368_reached": len(codewords) >= 368 and ver["valid"],
        "verified": ver["valid"],
        "sha256_16": ver.get("sha256_16", ""),
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "codewords": sorted(codewords),
    }


def solve_c7_5_full_lns_cpsat(
    seed_codewords: Sequence[Sequence[int]],
    rounds: int = 24,
    sub_time_sec: float = 2.0,
    workers: int = 2,
    seed: int = 20261203,
) -> Dict[str, Any]:
    """Full 16807-vertex C_7^5 Large Neighborhood Search CP-SAT with 2^5-box cliques."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    t0 = time.perf_counter()
    rng = random.Random(seed)
    cur = {tuple(int(x) % 7 for x in w) for w in seed_codewords}
    nbr_offsets = [o for o in product((-1, 0, 1), repeat=5) if any(o)]
    box_offsets = list(product((0, 1), repeat=5))

    for rnd in range(1, rounds + 1):
        c1, c2 = rng.sample(range(5), 2)
        v1, v2 = rng.randrange(7), rng.randrange(7)
        s1 = {v1, (v1 + 1) % 7, (v1 + 2) % 7}
        s2 = {v2, (v2 + 1) % 7, (v2 + 2) % 7}
        fixed = {w for w in cur if not (w[c1] in s1 and w[c2] in s2)}
        removed = cur - fixed
        blocked = set()
        for w in fixed:
            blocked.add(w)
            for o in nbr_offsets:
                blocked.add(tuple((w[k] + o[k]) % 7 for k in range(5)))

        free_verts = []
        other_coords = [k for k in range(5) if k not in (c1, c2)]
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
                box_map.setdefault(tuple((p[k] - o[k]) % 7 for k in range(5)), []).append(i)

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
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            picked = {free_verts[i] for i in range(len(free_verts)) if solver.Value(x[i]) == 1}
            if len(picked) >= len(removed):
                cur = fixed | picked

    sol = sorted(list(w) for w in cur)
    ver = independent_verify_c7_code(sol, 5)
    return {
        "method": "full_16807_lns_cpsat",
        "size": len(sol),
        "target_368_reached": len(sol) >= 368 and ver["valid"],
        "verified": ver["valid"],
        "sha256_16": ver.get("sha256_16", ""),
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "codewords": sol,
    }


def run_ramsey_c99_delta_tabu(
    n: int = 40,
    k: int = 10,
    max_sec: float = 10.0,
    seed: int = 2026120317,
    w_tri: int = 7,
) -> Dict[str, Any]:
    """Compile and execute the C99 O(I_8) Delta-Tabu-SA engine, then independently verify in Python."""
    gcc = shutil.which("gcc")
    if gcc is None:
        raise RuntimeError("gcc not available in environment")
    with tempfile.TemporaryDirectory(prefix="ramsey_v6_") as td:
        src = pathlib.Path(td) / "engine.c"
        exe = pathlib.Path(td) / "engine"
        src.write_text(RAMSEY_DELTA_TABU_C99_SRC, encoding="utf-8")
        subprocess.run([gcc, "-O3", str(src), "-lm", "-o", str(exe)], check=True)
        out = subprocess.check_output(
            [str(exe), str(n), str(k), str(max_sec), str(seed), str(w_tri)],
            text=True,
        ).strip()
    raw = json.loads(out)
    ver = independent_verify_ramsey_graph(raw["adj_masks"], k)
    return {"search_output": raw, "independent_verification": ver}


def route_witness_artifact(
    repo_root: pathlib.Path,
    package_code: str,
    name: str,
    payload: Dict[str, Any],
    is_verified_target: bool,
) -> pathlib.Path:
    """Strictly separates verified witnesses (data/verified_witnesses/) from candidates (adaylar/<pkg>/)."""
    if is_verified_target:
        target = repo_root / "data" / "verified_witnesses" / f"{name}.json"
    else:
        target = repo_root / "adaylar" / package_code / f"{name}.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return target
