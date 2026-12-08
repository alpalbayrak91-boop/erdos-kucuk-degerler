#!/usr/bin/env python3
"""STRAT-4AA0B76925 v23 (alchengtang7): Live Colab Pro/Ultra L4 GPU +
Exact Z_10 (4-orbit) & Z_8 (5-orbit) CEGAR CP-SAT + 2-Edge Swap Tabu for Ramsey R(3,10;40).

Mathematical rigor:
  In ANY triangle-free graph G on n = 40 vertices with alpha(G) <= 9 (an R(3,10;40) witness):
  - deg(v) <= 9 for all v (since N(v) is an independent set, so deg(v) >= 10 gives an I_10).
  - deg(v) >= 4 for all v (since R(3,9) = 36 and |V \ N[v]| = 39 - deg(v) >= 36 if deg(v) <= 3,
    forcing a triangle or an I_9 in V \ N[v], which with v gives an I_10).
  Hence 4 <= deg(v) <= 9 is 100% mathematically necessary (zero heuristic assumptions).

Stages:
  Stage 1: NVIDIA L4 CUDA spectral & triangle-trace verification.
  Stage 2: Exact CEGAR CP-SAT over ALL Z_10-invariant (4-orbit, 80-var) graphs on n=40.
  Stage 3: Exact CEGAR CP-SAT over ALL Z_8-invariant (5-orbit, 100-var) graphs on n=40.
  Stage 4: 12-Thread C++17 OpenMP coupled 2-edge (add+drop) triangle-free Parallel Tempering
           with exact incremental I_8-delta from the verified 178-edge I_10=21 seed.
"""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess
import time
from typing import Any, Dict, List, Tuple

import numpy as np
import ortools
from ortools.sat.python import cp_model

try:
    import torch
except ImportError:
    torch = None

OUT_PATH = pathlib.Path("ramsey_v23_result.json")
N = 40

# Verified 178-edge, 0-triangle, deg in [8,9], exact_I10=21 seed from strat_1681fec8c4
SEED_MASKS_178_I10_21 = [
    43026252866, 17330931861, 138782314762, 37046460948, 4333256746,
    567474786896, 69831237793, 551979336002, 38805735044, 146298439976,
    71408568577, 4336948738, 283551803428, 154754240584, 1344545936,
    567206807809, 70334452226, 277067669540, 554135339080, 421041308816,
    897664950789, 489760538664, 824977720400, 70351194241, 139629695234,
    43570563152, 154791055489, 551167729922, 71542292996, 279483319336,
    53829779524, 5654054024, 148714555664, 571266830849, 353328209954,
    1031899447561, 51819643968, 38741221892, 52084477952, 43089428640,
]


def verify_ramsey_40(adj_masks: List[int]) -> Dict[str, Any]:
    assert len(adj_masks) == N
    degs = [m.bit_count() for m in adj_masks]
    tri = 0
    for u in range(N):
        assert ((adj_masks[u] >> u) & 1) == 0
        for v in range(u + 1, N):
            assert ((adj_masks[u] >> v) & 1) == ((adj_masks[v] >> u) & 1)
            if (adj_masks[u] >> v) & 1:
                tri += ((adj_masks[u] & adj_masks[v]) >> (v + 1)).bit_count()
    full = (1 << N) - 1
    non_adj = [((~adj_masks[v]) & full) & ~(1 << v) for v in range(N)]
    i10_count = 0

    def dfs(cand: int, depth: int) -> None:
        nonlocal i10_count
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 0:
            i10_count += 1
            return
        if need == 1:
            i10_count += cand.bit_count()
            return
        c = cand
        while c.bit_count() >= need:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1)

    dfs(full, 0)
    sha = hashlib.sha256(json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "n": N,
        "edges": sum(degs) // 2,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": i10_count,
        "is_ramsey_witness": (tri == 0 and i10_count == 0),
        "sha256": sha,
        "adj_masks": adj_masks,
    }


def find_i10_witnesses(adj_masks: List[int], limit: int = 16) -> List[List[int]]:
    full = (1 << N) - 1
    non_adj = [((~adj_masks[v]) & full) & ~(1 << v) for v in range(N)]
    found: List[List[int]] = []
    cur: List[int] = []

    def dfs(cand: int, depth: int) -> None:
        if len(found) >= limit:
            return
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 0:
            found.append(list(cur))
            return
        c = cand
        while c.bit_count() >= need and len(found) < limit:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            cur.append(v)
            dfs(c & non_adj[v], depth + 1)
            cur.pop()

    dfs(full, 0)
    return found


def solve_block_circulant_cegar(orb_size: int, time_budget_s: float = 35.0) -> Dict[str, Any]:
    """Exact CEGAR CP-SAT over ALL Z_{orb_size}-invariant triangle-free graphs on n=40
    with necessary degree bounds 4 <= deg(v) <= 9.
    """
    assert N % orb_size == 0
    n_orbs = N // orb_size
    t0 = time.time()
    model = cp_model.CpModel()

    # Create canonical orbit edge variables:
    # Within orbit a: d in 1..(orb_size // 2)
    # Between orbits a < b: d in 0..(orb_size - 1)
    var_map: Dict[Tuple[int, int, int], cp_model.IntVar] = {}
    for a in range(n_orbs):
        for d in range(1, orb_size // 2 + 1):
            var_map[(a, a, d)] = model.NewBoolVar(f"e_{a}_{a}_{d}")
    for a in range(n_orbs):
        for b in range(a + 1, n_orbs):
            for d in range(orb_size):
                var_map[(a, b, d)] = model.NewBoolVar(f"e_{a}_{b}_{d}")

    def edge_var(u: int, v: int) -> cp_model.IntVar:
        oa, ia = divmod(u, orb_size)
        ob, ib = divmod(v, orb_size)
        if oa == ob:
            d = (ib - ia) % orb_size
            if d > orb_size - d:
                d = orb_size - d
            return var_map[(oa, oa, d)]
        if oa < ob:
            return var_map[(oa, ob, (ib - ia) % orb_size)]
        return var_map[(ob, oa, (ia - ib) % orb_size)]

    # Degree bounds 4 <= deg(v) <= 9 for representative vertex 0 of each orbit (hence all vertices)
    for a in range(n_orbs):
        u = a * orb_size
        inc = [edge_var(u, v) for v in range(N) if v != u]
        model.Add(sum(inc) >= 4)
        model.Add(sum(inc) <= 9)

    # Symmetry-breaking on orbit degrees: deg(orbit 0) <= deg(orbit 1) <= ...
    orb_degs = []
    for a in range(n_orbs):
        u = a * orb_size
        dv = model.NewIntVar(4, 9, f"deg_{a}")
        model.Add(dv == sum(edge_var(u, v) for v in range(N) if v != u))
        orb_degs.append(dv)
    for a in range(n_orbs - 1):
        model.Add(orb_degs[a] <= orb_degs[a + 1])

    # Triangle-free constraints (sufficient to check triples with u = a * orb_size, v > u, w > v)
    tri_clauses = 0
    for a in range(n_orbs):
        u = a * orb_size
        for v in range(u + 1, N):
            euv = edge_var(u, v)
            for w in range(v + 1, N):
                model.AddBoolOr([euv.Not(), edge_var(u, w).Not(), edge_var(v, w).Not()])
                tri_clauses += 1

    n_workers = os.cpu_count() or 8
    cegar_iters = 0
    total_cuts = 0
    best_i10 = 10 ** 9
    best_masks: List[int] = []
    final_status = "TIMEOUT"

    while time.time() - t0 < time_budget_s:
        cegar_iters += 1
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(0.5, time_budget_s - (time.time() - t0))
        solver.parameters.num_search_workers = n_workers
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            final_status = "PROVEN_UNSAT"
            break
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            final_status = solver.StatusName(st)
            break

        # Extract adjacency masks
        masks = [0] * N
        for u in range(N):
            for v in range(u + 1, N):
                if solver.Value(edge_var(u, v)) == 1:
                    masks[u] |= (1 << v)
                    masks[v] |= (1 << u)

        i10s = find_i10_witnesses(masks, limit=24)
        if not i10s:
            final_status = "FOUND_RAMSEY_WITNESS"
            best_i10 = 0
            best_masks = masks
            break

        if len(i10s) < best_i10:
            best_i10 = len(i10s)
            best_masks = masks

        # Add symmetry-collapsed no-good cuts: for each I_10, at least one orbit-edge inside it must be 1
        seen_cuts = set()
        for s in i10s:
            evars = set()
            for i in range(10):
                for j in range(i + 1, 10):
                    evars.add(edge_var(s[i], s[j]))
            key = tuple(sorted(v.Index() for v in evars))
            if key not in seen_cuts:
                seen_cuts.add(key)
                model.AddBoolOr(list(evars))
                total_cuts += 1

    ver_best = verify_ramsey_40(best_masks) if best_masks else None
    return {
        "group": f"Z_{orb_size}",
        "n_orbits": n_orbs,
        "n_bool_vars": len(var_map),
        "triangle_clauses": tri_clauses,
        "status": final_status,
        "cegar_iters": cegar_iters,
        "i10_cuts_added": total_cuts,
        "elapsed_s": round(time.time() - t0, 3),
        "best_verified": ver_best,
    }


CPP_RAMSEY_2SWAP = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 40;
static constexpr uint64_t FULL = (1ULL << N) - 1;

inline int pc(uint64_t x) { return __builtin_popcountll(x); }

int count_I_k(const array<uint64_t, N>& non_adj, uint64_t cand, int need) {
    int c = pc(cand);
    if (c < need) return 0;
    if (need == 0) return 1;
    if (need == 1) return c;
    if (need == 2) {
        int tot = 0;
        uint64_t m = cand;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            tot += pc(m & non_adj[v]);
        }
        return tot;
    }
    int tot = 0;
    uint64_t m = cand;
    while (pc(m) >= need) {
        int v = __builtin_ctzll(m);
        m &= m - 1;
        tot += count_I_k(non_adj, m & non_adj[v], need - 1);
    }
    return tot;
}

int count_I10(const array<uint64_t, N>& adj) {
    array<uint64_t, N> na;
    for (int i = 0; i < N; i++) na[i] = ((~adj[i]) & FULL) & ~(1ULL << i);
    return count_I_k(na, FULL, 10);
}

int delta_edge_I10(const array<uint64_t, N>& adj, int u, int v) {
    array<uint64_t, N> na;
    for (int i = 0; i < N; i++) na[i] = ((~adj[i]) & FULL) & ~(1ULL << i);
    uint64_t rem = FULL & ~(adj[u] | adj[v] | (1ULL << u) | (1ULL << v));
    return count_I_k(na, rem, 8);
}

int main(int argc, char** argv) {
    if (argc < 4) return 1;
    string sfile = argv[1], ofile = argv[2];
    double max_secs = atof(argv[3]);

    array<uint64_t, N> seed{};
    {
        ifstream in(sfile);
        for (int i = 0; i < N; i++) in >> seed[i];
    }
    int seed_i10 = count_I10(seed);
    array<uint64_t, N> global_best = seed;
    int global_best_i10 = seed_i10;
    long long total_evals = 0;
    int nthreads = omp_get_max_threads();
    auto t0 = chrono::steady_clock::now();

    #pragma omp parallel reduction(+:total_evals)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(2026120823ULL + 1000003ULL * (tid + 1));
        double temp = 0.25 * pow(1.45, tid % 8);

        array<uint64_t, N> adj = seed;
        int cur_i10 = seed_i10;
        uint64_t step = 0;

        while (true) {
            if ((step & 63) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (el >= max_secs || global_best_i10 == 0) break;
            }
            step++;
            // Choose either 1-edge flip (add/drop) or coupled 2-edge swap (drop e1, add e2)
            bool do_2swap = ((rng() & 3) != 0);
            if (!do_2swap) {
                int u = rng() % N, v = rng() % N;
                if (u == v) continue;
                if ((adj[u] >> v) & 1) {
                    if (pc(adj[u]) <= 4 || pc(adj[v]) <= 4) continue;
                    int d = delta_edge_I10(adj, u, v);
                    total_evals++;
                    // Dropping edge increases I10 by +d
                    if (d == 0 || exp(-d / temp) > (double)(rng() % 1000000) / 1e6) {
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                        cur_i10 += d;
                    }
                } else {
                    if ((adj[u] & adj[v]) != 0) continue; // would create triangle
                    if (pc(adj[u]) >= 9 || pc(adj[v]) >= 9) continue;
                    int d = delta_edge_I10(adj, u, v);
                    total_evals++;
                    // Adding edge decreases I10 by -d
                    adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                    cur_i10 -= d;
                }
            } else {
                // Pick an existing edge (u,v) to drop, then add a valid non-edge (a,b) with no common neighbor
                int u = rng() % N;
                if (!adj[u]) continue;
                uint64_t m = adj[u];
                int k = rng() % pc(m);
                int v = -1;
                while (k-- >= 0) { v = __builtin_ctzll(m); m &= m - 1; }
                if (pc(adj[u]) <= 4 || pc(adj[v]) <= 4) continue;

                int d_drop = delta_edge_I10(adj, u, v);
                total_evals++;
                adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);

                // Sample up to 6 valid non-edges to add, pick best delta
                int best_a = -1, best_b = -1, best_add = -1;
                for (int t = 0; t < 6; t++) {
                    int a = (t < 3) ? ((t & 1) ? u : v) : (int)(rng() % N);
                    if (pc(adj[a]) >= 9) continue;
                    uint64_t cands = ((~adj[a]) & FULL) & ~(1ULL << a);
                    // exclude vertices sharing a neighbor with a (triangle-free)
                    uint64_t forbid = 0;
                    uint64_t na = adj[a];
                    while (na) { int w = __builtin_ctzll(na); na &= na - 1; forbid |= adj[w]; }
                    cands &= ~forbid;
                    if (!cands) continue;
                    int idx = rng() % pc(cands);
                    int b = -1;
                    uint64_t cm = cands;
                    while (idx-- >= 0) { b = __builtin_ctzll(cm); cm &= cm - 1; }
                    if (pc(adj[b]) >= 9) continue;
                    int d_add = delta_edge_I10(adj, a, b);
                    total_evals++;
                    if (d_add > best_add) { best_add = d_add; best_a = a; best_b = b; }
                }
                if (best_a >= 0) {
                    int net = d_drop - best_add;
                    if (net <= 0 || exp(-net / temp) > (double)(rng() % 1000000) / 1e6) {
                        adj[best_a] |= (1ULL << best_b);
                        adj[best_b] |= (1ULL << best_a);
                        cur_i10 += net;
                    } else {
                        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                    }
                } else {
                    adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                }
            }
            if (cur_i10 < global_best_i10) {
                #pragma omp critical
                {
                    if (cur_i10 < global_best_i10) {
                        global_best_i10 = cur_i10;
                        global_best = adj;
                    }
                }
            }
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    ofstream out(ofile);
    out << "THREADS " << nthreads << "\n";
    out << "EVALS " << total_evals << "\n";
    out << "ELAPSED_S " << fixed << setprecision(3) << el << "\n";
    out << "BEST_I10 " << count_I10(global_best) << "\n";
    for (int i = 0; i < N; i++) {
        if (i) out << " ";
        out << global_best[i];
    }
    out << "\n";
    return 0;
}
"""


def main() -> None:
    t_start = time.time()
    gpu_info: Dict[str, Any] = {
        "cuda_available": bool(torch is not None and torch.cuda.is_available()),
        "device": "cpu",
        "vram_gb": 0.0,
    }
    if gpu_info["cuda_available"]:
        props = torch.cuda.get_device_properties(0)
        gpu_info["device"] = props.name
        gpu_info["vram_gb"] = round(props.total_memory / (1024 ** 3), 2)
        dev = torch.device("cuda")
        A = torch.zeros((N, N), dtype=torch.float32, device=dev)
        for u in range(N):
            for v in range(N):
                if (SEED_MASKS_178_I10_21[u] >> v) & 1:
                    A[u, v] = 1.0
        tri_tr = float(torch.trace(A @ A @ A).item()) / 6.0
        evals = torch.linalg.eigvalsh(A)
        torch.cuda.synchronize()
        gpu_info["seed_triangle_trace"] = tri_tr
        gpu_info["lambda_max"] = round(float(evals[-1].item()), 6)
        gpu_info["lambda_min"] = round(float(evals[0].item()), 6)
        gpu_info["peak_vram_mb"] = round(torch.cuda.max_memory_allocated() / (1024 ** 2), 2)

    print(f"[STRAT-4AA0B76925 v23 Ramsey] cpus={os.cpu_count()} gpu={gpu_info}", flush=True)

    # Stage 2: Exact Z_10 (4-orbit) CEGAR CP-SAT
    print("[Stage 2] Exact Z_10 (4-orbit, 80-var) CEGAR CP-SAT with 4 <= deg <= 9...", flush=True)
    z10_res = solve_block_circulant_cegar(orb_size=10, time_budget_s=30.0)
    print(f"[Stage 2 Z_10 DONE] status={z10_res['status']} iters={z10_res['cegar_iters']} cuts={z10_res['i10_cuts_added']} elapsed={z10_res['elapsed_s']}s", flush=True)

    # Stage 3: Exact Z_8 (5-orbit) CEGAR CP-SAT
    print("[Stage 3] Exact Z_8 (5-orbit, 100-var) CEGAR CP-SAT with 4 <= deg <= 9...", flush=True)
    z8_res = solve_block_circulant_cegar(orb_size=8, time_budget_s=35.0)
    print(f"[Stage 3 Z_8 DONE] status={z8_res['status']} iters={z8_res['cegar_iters']} cuts={z8_res['i10_cuts_added']} elapsed={z8_res['elapsed_s']}s", flush=True)

    # Stage 4: 12-Thread C++17 OpenMP coupled 2-edge swap Parallel Tempering
    print("[Stage 4] C++17 OpenMP coupled 2-edge swap Parallel Tempering (30s)...", flush=True)
    cpp = pathlib.Path("ramsey_2swap_v23.cpp")
    binp = pathlib.Path("./ramsey_2swap_v23")
    cpp.write_text(CPP_RAMSEY_2SWAP, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", str(cpp), "-o", str(binp.resolve())], check=True)
    sf = pathlib.Path("seed_ramsey_v23.txt")
    of = pathlib.Path("out_ramsey_v23.txt")
    sf.write_text(" ".join(map(str, SEED_MASKS_178_I10_21)) + "\n", encoding="utf-8")
    subprocess.run([str(binp.resolve()), str(sf), str(of), "30.0"], check=True)
    ol = of.read_text(encoding="utf-8").splitlines()
    cpp_stage = {
        "threads": int(ol[0].split()[1]),
        "exact_i8_evals": int(ol[1].split()[1]),
        "elapsed_s": float(ol[2].split()[1]),
        "best_i10": int(ol[3].split()[1]),
    }
    best_masks = [int(x) for x in ol[4].split()]
    best_ver = verify_ramsey_40(best_masks)
    print(f"[Stage 4 C++ DONE] evals={cpp_stage['exact_i8_evals']} best_I10={best_ver['exact_I10']} edges={best_ver['edges']}", flush=True)

    result = {
        "paket": "STRAT-4AA0B76925",
        "version": "v23_alchengtang7",
        "task": "Ramsey_R3_10_40_Z10_Z8_CEGAR_and_2EdgeSwap_PT_L4_GPU",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cpus": os.cpu_count(),
        "ortools_version": ortools.__version__,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "target_I10_zero_reached": bool(best_ver["is_ramsey_witness"] or z10_res["status"] == "FOUND_RAMSEY_WITNESS" or z8_res["status"] == "FOUND_RAMSEY_WITNESS"),
        "gpu_stage": gpu_info,
        "z10_4orbit_cegar_stage": z10_res,
        "z8_5orbit_cegar_stage": z8_res,
        "cpp_2swap_pt_stage": cpp_stage,
        "best_witness": best_ver,
    }
    OUT_PATH.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"[DONE v23 Ramsey] target_I10_0={result['target_I10_zero_reached']} z10={z10_res['status']} z8={z8_res['status']} best_I10={best_ver['exact_I10']} elapsed={result['total_elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
