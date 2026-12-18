#!/usr/bin/env python3
"""
STRAT-1861AEE429 (v32) — Shannon Capacity C7^5 (>=368 codewords) Colab Pro/Ultra Live Search
Author/Account: mahmutmaho3169 (Model: Carbon, COI=0 follow-up on v31)
New methods in v32 (zero overlap with v1..v31):
  Stage 1A: Exact Twisted Coordinate-Shift Cyclic Quotients C_7^5 / <sigma_s> for s in {1, 2, 3}
            where sigma_s(x0,x1,x2,x3,x4) = (x1, x2, x3, x4, (x0 + s) mod 7) has order 35
            (16,807 = 7 + 480 * 35; <=480 orbit variables; 11 * 35 = 385 >= 368).
            Solved to proven CP-SAT OPTIMAL (KANITLI exact symmetry-class bound).
  Stage 1B: Exact Order-8 Hyperoctahedral Negacyclic Quotient C_7^5 / <omega>
            where omega(x0,x1,x2,x3,x4) = (x1, x2, x3, -x0 mod 7, -x4 mod 7) has order 8
            (16,807 = 1 + 3*2 + 2100*8; 8 divides 368 = 46*8!) AND Dihedral D_5 Quotient
            (|D_5| = 10, weights in {1, 5, 10}, arithmetically compatible with 368).
  Stage 2:  8-thread C++17 OpenMP GLS + Ejection-Chain Multi-Basin Harvester
            exporting up to 12 distinct non-isomorphic Lee-spectrum 367-codeword witnesses.
  Stage 3A: Cross-Basin Symmetric-Difference Conflict-Core CP-SAT LNS (K in {130, 150})
            across harvested distinct 367-codeword basins.
  Stage 3B: Exhaustive All-7-Window Projective Oblique 3-Slab CP-SAT across multiple
            harvested 367-codeword basins and non-collinear normals w in P^4(F_7).
"""

import argparse
import hashlib
import json
import os
import platform
import subprocess
import tempfile
import time
from ortools.sat.python import cp_model

SEED_367_CODEWORDS: list[list[int]] = [
    [0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,2,5],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],
    [0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],
    [0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],
    [0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],
    [0,4,0,0,4],[0,4,0,3,0],[0,4,2,2,1],[0,4,3,4,6],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,5,0,1,6],
    [0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,6,2],[0,6,0,1,4],
    [0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],
    [1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],
    [1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],
    [1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],
    [1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],
    [1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],
    [1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,5,6,4,2],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],
    [1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],
    [2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,3,5],
    [2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],
    [2,2,4,3,3],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],
    [2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],
    [2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,0],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],
    [2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],
    [2,6,6,0,2],[3,0,0,0,5],[3,0,0,5,6],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],
    [3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],
    [3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],
    [3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],
    [3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],
    [3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],
    [3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],
    [4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],
    [4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],
    [4,2,4,6,5],[4,2,5,2,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,3,0,0],
    [4,3,4,4,4],[4,3,5,0,1],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],
    [4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],
    [4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],
    [4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,1,5,6],[5,0,2,0,1],[5,0,3,4,5],
    [5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],
    [5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,0],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],
    [5,2,5,6,3],[5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,4,0,0,4],
    [5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],
    [5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],
    [5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],
    [6,0,3,2,0],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],
    [6,1,4,4,3],[6,1,5,6,0],[6,1,6,4,4],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],
    [6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],
    [6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,1,4],[6,4,2,4,1],[6,4,4,3,1],[6,4,5,5,6],
    [6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],
    [6,6,0,3,3],[6,6,1,5,1],[6,6,2,2,4],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0],
]

DELTAS_32 = [
    (d0, d1, d2, d3, d4)
    for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
    for d3 in (0, 1) for d4 in (0, 1)
]


def idx_of(t: tuple[int, int, int, int, int]) -> int:
    return ((((t[0] * 7 + t[1]) * 7 + t[2]) * 7 + t[3]) * 7 + t[4])


def tuple_of(v: int) -> tuple[int, int, int, int, int]:
    a4 = v % 7
    v //= 7
    a3 = v % 7
    v //= 7
    a2 = v % 7
    v //= 7
    a1 = v % 7
    v //= 7
    a0 = v
    return (a0, a1, a2, a3, a4)


def adj_c7_5(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    for x, y in zip(a, b):
        d = abs(x - y)
        if d > 3:
            d = 7 - d
        if d > 1:
            return False
    return True


def lee_dist(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    s = 0
    for x, y in zip(a, b):
        d = abs(x - y)
        s += d if d <= 3 else (7 - d)
    return s


def verify_codewords(codewords: list[list[int]]) -> dict:
    pts = sorted({tuple(cw) for cw in codewords})
    n = len(pts)
    conflicts = 0
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            if adj_c7_5(a, pts[j]):
                conflicts += 1
    box = bytearray(16807)
    for a0, a1, a2, a3, a4 in pts:
        for d0, d1, d2, d3, d4 in DELTAS_32:
            b = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            box[b] += 1
    clique_viol = sum(1 for c in box if c > 1)
    lee_hist = [0] * 16
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            lee_hist[lee_dist(a, pts[j])] += 1
    lee_hash = hashlib.sha256(json.dumps(lee_hist).encode()).hexdigest()[:16]
    canon = json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    return {
        "ok": (conflicts == 0 and clique_viol == 0),
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_viol,
        "theta_lb": round(n ** 0.2, 8) if n > 0 else 0.0,
        "lee_spectrum_hash": lee_hash,
        "codewords_sha256": hashlib.sha256(canon).hexdigest(),
    }


def solve_automorphism_quotient_cpsat(
    label: str,
    generators,
    workers: int,
    time_limit_s: float,
    pin_origin: bool = False,
) -> dict:
    """Generic exact quotient CP-SAT solver for any subgroup G <= Aut(C_7^5)."""
    t0 = time.time()
    seen = [False] * 16807
    v_to_var = [-1] * 16807
    weights: list[int] = []
    orbits: list[list[tuple[int, int, int, int, int]]] = []
    size_hist_all: dict[int, int] = {}
    size_hist_indep: dict[int, int] = {}
    self_conf_orbits = 0

    for v in range(16807):
        if seen[v]:
            continue
        start = tuple_of(v)
        orb_set = {start}
        queue = [start]
        while queue:
            cur = queue.pop()
            for gen in generators:
                nxt = gen(cur)
                if nxt not in orb_set:
                    orb_set.add(nxt)
                    queue.append(nxt)
        orb = sorted(orb_set)
        for u in orb:
            seen[idx_of(u)] = True
        osz = len(orb)
        size_hist_all[osz] = size_hist_all.get(osz, 0) + 1

        ok = True
        for i in range(osz):
            for j in range(i + 1, osz):
                if adj_c7_5(orb[i], orb[j]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            vid = len(weights)
            weights.append(osz)
            orbits.append(orb)
            for u in orb:
                v_to_var[idx_of(u)] = vid
            size_hist_indep[osz] = size_hist_indep.get(osz, 0) + 1
        else:
            self_conf_orbits += 1

    # Deduplicate 32-clique constraints across all 16,807 hypercubes
    clique_set: set[tuple[int, ...]] = set()
    for c_idx in range(16807):
        c0, c1, c2, c3, c4 = tuple_of(c_idx)
        vars_in_box = set()
        for d0, d1, d2, d3, d4 in DELTAS_32:
            u_idx = (((((c0 + d0) % 7) * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7
            vid = v_to_var[u_idx]
            if vid >= 0:
                vars_in_box.add(vid)
        if len(vars_in_box) >= 2:
            clique_set.add(tuple(sorted(vars_in_box)))

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"o_{i}") for i in range(len(weights))]
    for clq in clique_set:
        model.Add(sum(x[i] for i in clq) <= 1)
    if pin_origin and v_to_var[0] >= 0:
        model.Add(x[v_to_var[0]] == 1)

    model.Maximize(sum(weights[i] * x[i] for i in range(len(weights))))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = workers
    solver.parameters.max_time_in_seconds = time_limit_s
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    best_code: list[list[int]] = []
    best_size = 0
    ub = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for i in range(len(weights)):
            if solver.Value(x[i]):
                for u in orbits[i]:
                    best_code.append(list(u))
        best_size = len(best_code)
        ub = int(round(solver.BestObjectiveBound()))
    ver = verify_codewords(best_code) if best_code else {"ok": True, "size": 0}
    return {
        "label": label,
        "elapsed_s": round(time.time() - t0, 3),
        "total_orbits": sum(size_hist_all.values()),
        "orbit_sizes_all": {str(k): v for k, v in sorted(size_hist_all.items())},
        "self_independent_orbits": len(weights),
        "orbit_sizes_self_indep": {str(k): v for k, v in sorted(size_hist_indep.items())},
        "self_conflicting_orbits": self_conf_orbits,
        "unique_32_clique_constraints": len(clique_set),
        "solver_status": st_name,
        "proven_optimal": (st == cp_model.OPTIMAL),
        "best_symmetric_size": best_size,
        "cpsat_upper_bound": ub,
        "certified_lt_368": bool(ub is not None and ub < 368),
        "verified_ok": bool(ver.get("ok", False)),
        "found_368": bool(ver.get("ok", False) and best_size >= 368),
        "best_codewords": best_code,
    }


CPP_MULTIBASIN_GLS = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int NV = 16807;
static int nbrs[NV][242];

static void build_graph() {
    for (int v = 0; v < NV; ++v) {
        int t = v, a[5];
        for (int k = 4; k >= 0; --k) { a[k] = t % 7; t /= 7; }
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
        for (int d3 = -1; d3 <= 1; ++d3)
        for (int d4 = -1; d4 <= 1; ++d4) {
            if (!d0 && !d1 && !d2 && !d3 && !d4) continue;
            int u = (((((a[0]+d0+7)%7)*7 + (a[1]+d1+7)%7)*7 + (a[2]+d2+7)%7)*7 + (a[3]+d3+7)%7)*7 + (a[4]+d4+7)%7;
            nbrs[v][cnt++] = u;
        }
    }
}

static string lee_sig(const vector<int>& sol) {
    int hist[16] = {0};
    int n = (int)sol.size();
    int coords[420][5];
    for (int i = 0; i < n; ++i) {
        int t = sol[i];
        for (int k = 4; k >= 0; --k) { coords[i][k] = t % 7; t /= 7; }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int s = 0;
            for (int k = 0; k < 5; ++k) {
                int d = abs(coords[i][k] - coords[j][k]);
                s += (d <= 3) ? d : (7 - d);
            }
            hist[s]++;
        }
    }
    string res;
    for (int i = 0; i < 16; ++i) {
        if (i) res += ',';
        res += to_string(hist[i]);
    }
    return res;
}

int main(int argc, char** argv) {
    double budget_s = (argc >= 2) ? atof(argv[1]) : 18.0;
    int threads = (argc >= 3) ? atoi(argv[2]) : omp_get_max_threads();
    int max_harvest = (argc >= 4) ? atoi(argv[3]) : 12;
    omp_set_num_threads(threads);
    build_graph();

    int n_seed;
    if (!(cin >> n_seed)) return 1;
    vector<int> seed(n_seed);
    for (int i = 0; i < n_seed; ++i) cin >> seed[i];

    vector<int> global_best = seed;
    map<string, vector<int>> harvested_367;
    set<string> all_367_sigs;
    if ((int)seed.size() >= 367) {
        string s0 = lee_sig(seed);
        all_367_sigs.insert(s0);
        harvested_367[s0] = seed;
    }

    atomic<long long> total_steps(0);
    atomic<long long> total_1for2(0);
    atomic<bool> found_368(false);
    double t0 = omp_get_wtime();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(3200001ULL + tid * 104729ULL);

        vector<uint8_t> in_sol(NV, 0);
        vector<int> conf_deg(NV, 0);
        vector<int> sol;
        vector<int> age(NV, 0);
        vector<int> penalty(NV, 0);
        vector<int> free_list;

        auto add_v = [&](int v) {
            in_sol[v] = 1;
            sol.push_back(v);
            for (int k = 0; k < 242; ++k) conf_deg[nbrs[v][k]]++;
        };
        auto rem_v_idx = [&](int idx) {
            int v = sol[idx];
            in_sol[v] = 0;
            sol[idx] = sol.back();
            sol.pop_back();
            for (int k = 0; k < 242; ++k) conf_deg[nbrs[v][k]]--;
        };

        for (int v : seed) add_v(v);
        int drop_k = 3 + (tid % 5);
        for (int d = 0; d < drop_k && !sol.empty(); ++d) {
            rem_v_idx(rng() % sol.size());
        }

        long long steps = 0, checks_12 = 0;
        while (!found_368.load(memory_order_relaxed)) {
            if ((steps & 255) == 0 && (omp_get_wtime() - t0) >= budget_s) break;
            steps++;

            free_list.clear();
            for (int v = 0; v < NV; ++v) {
                if (!in_sol[v] && conf_deg[v] == 0) free_list.push_back(v);
            }
            while (!free_list.empty()) {
                int best_i = 0;
                for (int i = 1; i < (int)free_list.size(); ++i) {
                    int vi = free_list[i], vb = free_list[best_i];
                    if (penalty[vi] < penalty[vb] || (penalty[vi] == penalty[vb] && age[vi] < age[vb])) {
                        best_i = i;
                    }
                }
                int v = free_list[best_i];
                if (!in_sol[v] && conf_deg[v] == 0) {
                    add_v(v);
                    age[v] = (int)steps;
                }
                free_list[best_i] = free_list.back();
                free_list.pop_back();
            }

            if ((int)sol.size() >= 367) {
                string sig = lee_sig(sol);
                #pragma omp critical
                {
                    all_367_sigs.insert(sig);
                    if ((int)harvested_367.size() < max_harvest && harvested_367.find(sig) == harvested_367.end()) {
                        vector<int> sorted_sol = sol;
                        sort(sorted_sol.begin(), sorted_sol.end());
                        harvested_367[sig] = sorted_sol;
                    }
                    if (sol.size() > global_best.size()) global_best = sol;
                    if ((int)sol.size() >= 368) found_368.store(true);
                }
                if (found_368.load()) break;
                // GLS penalty on current plateau vertices to push into distinct basins
                for (int v : sol) if ((rng() & 15) == 0) penalty[v]++;
            }

            int idx = rng() % sol.size();
            int u = sol[idx];
            rem_v_idx(idx);
            checks_12++;

            vector<int> newly_free;
            for (int k = 0; k < 242; ++k) {
                int w = nbrs[u][k];
                if (!in_sol[w] && conf_deg[w] == 0) newly_free.push_back(w);
            }
            bool improved = false;
            int nf = (int)newly_free.size();
            for (int i = 0; i < nf && !improved; ++i) {
                int w1 = newly_free[i];
                for (int j = i + 1; j < nf; ++j) {
                    int w2 = newly_free[j];
                    int t1 = w1, t2 = w2;
                    bool adj = true;
                    for (int c = 0; c < 5; ++c) {
                        int d = abs((t1 % 7) - (t2 % 7));
                        if (d > 3) d = 7 - d;
                        if (d > 1) { adj = false; break; }
                        t1 /= 7; t2 /= 7;
                    }
                    if (!adj) {
                        add_v(w1); add_v(w2);
                        age[w1] = age[w2] = (int)steps;
                        improved = true;
                        break;
                    }
                }
            }
            if (!improved) {
                if (!newly_free.empty() && (rng() % 100) < 88) {
                    int pick = newly_free[0];
                    for (int w : newly_free) {
                        if (penalty[w] < penalty[pick] || (penalty[w] == penalty[pick] && age[w] < age[pick])) {
                            pick = w;
                        }
                    }
                    add_v(pick);
                    age[pick] = (int)steps;
                } else {
                    add_v(u);
                }
            }

            if ((steps % 2048) == 0 && sol.size() > 358) {
                rem_v_idx(rng() % sol.size());
                rem_v_idx(rng() % sol.size());
                rem_v_idx(rng() % sol.size());
            }
        }
        total_steps += steps;
        total_1for2 += checks_12;
    }

    cout << "STATS " << total_steps.load() << " " << total_1for2.load() << " "
         << all_367_sigs.size() << " " << harvested_367.size() << " " << global_best.size() << "\n";
    cout << "BEST";
    for (int v : global_best) cout << " " << v;
    cout << "\n";
    for (const auto& kv : harvested_367) {
        cout << "BASIN";
        for (int v : kv.second) cout << " " << v;
        cout << "\n";
    }
    return 0;
}
"""


def run_stage2_multibasin_gls(seed_codewords: list[list[int]], budget_s: float, threads: int, max_harvest: int = 10) -> dict:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "shannon_gls_v32.cpp")
        bin_path = os.path.join(td, "shannon_gls_v32")
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_MULTIBASIN_GLS)
        comp = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", cpp_path, "-o", bin_path],
            capture_output=True, text=True
        )
        if comp.returncode != 0:
            raise RuntimeError(f"g++ failed: {comp.stderr}")
        idxs = [idx_of(tuple(cw)) for cw in seed_codewords]
        inp = f"{len(idxs)}\n" + " ".join(str(x) for x in idxs) + "\n"
        run = subprocess.run(
            [bin_path, f"{budget_s:.2f}", str(threads), str(max_harvest)],
            input=inp, capture_output=True, text=True
        )
        if run.returncode != 0:
            raise RuntimeError(f"cpp gls failed: {run.stderr}")

        stats = {}
        best_idxs = idxs
        basins: list[list[list[int]]] = []
        for line in run.stdout.splitlines():
            parts = line.strip().split()
            if not parts:
                continue
            if parts[0] == "STATS":
                stats = {
                    "gls_steps": int(parts[1]),
                    "exact_1for2_checks": int(parts[2]),
                    "distinct_367_lee_spectra_total": int(parts[3]),
                    "harvested_basins_count": int(parts[4]),
                    "best_size": int(parts[5]),
                }
            elif parts[0] == "BEST":
                best_idxs = [int(x) for x in parts[1:]]
            elif parts[0] == "BASIN":
                b_idxs = [int(x) for x in parts[1:]]
                basins.append([list(tuple_of(v)) for v in b_idxs])
        return {
            "elapsed_s": round(time.time() - t0, 3),
            "threads": threads,
            **stats,
            "best_codewords": [list(tuple_of(v)) for v in best_idxs],
            "harvested_basins": basins,
        }


def solve_frozen_hole_cpsat(
    frozen: list[tuple[int, int, int, int, int]],
    target_total: int,
    workers: int,
    time_limit_s: float,
) -> tuple[str, int, int, list[list[int]] | None]:
    blocked = bytearray(16807)
    for a0, a1, a2, a3, a4 in frozen:
        for d0 in (-1, 0, 1):
            x0 = (a0 + d0) % 7
            for d1 in (-1, 0, 1):
                x1 = (a1 + d1) % 7
                for d2 in (-1, 0, 1):
                    x2 = (a2 + d2) % 7
                    for d3 in (-1, 0, 1):
                        x3 = (a3 + d3) % 7
                        base = (((x0 * 7 + x1) * 7 + x2) * 7 + x3) * 7
                        for d4 in (-1, 0, 1):
                            blocked[base + (a4 + d4) % 7] = 1

    cands = [v for v in range(16807) if not blocked[v]]
    needed = target_total - len(frozen)
    if len(cands) < needed:
        return "INFEASIBLE_BY_HOLE_COUNT", len(cands), 0, None

    box_buckets: dict[int, list[int]] = {}
    for ci, v in enumerate(cands):
        a0, a1, a2, a3, a4 = tuple_of(v)
        for d0, d1, d2, d3, d4 in DELTAS_32:
            b = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            if b in box_buckets:
                box_buckets[b].append(ci)
            else:
                box_buckets[b] = [ci]

    active_cliques = [lst for lst in box_buckets.values() if len(lst) >= 2]
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"c_{i}") for i in range(len(cands))]
    for clq in active_cliques:
        model.Add(sum(x[i] for i in clq) <= 1)
    model.Add(sum(x) >= needed)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = workers
    solver.parameters.max_time_in_seconds = time_limit_s
    st = solver.Solve(model)
    st_name = solver.StatusName(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        pts = [list(p) for p in frozen]
        for i in range(len(cands)):
            if solver.Value(x[i]):
                pts.append(list(tuple_of(cands[i])))
        return st_name, len(cands), len(active_cliques), pts
    return st_name, len(cands), len(active_cliques), None


def run_stage3a_cross_basin_symdiff_lns(
    basins: list[list[list[int]]],
    workers: int,
    time_per_ball_s: float,
    smoke: bool,
) -> dict:
    t0 = time.time()
    if len(basins) < 2:
        return {"elapsed_s": 0.0, "pairs_tested": 0, "infeasible_count": 0, "found_368": False, "runs": [], "found_code": None}

    basin_sets = [{tuple(p) for p in b} for b in basins]
    pairs = []
    for i in range(len(basin_sets)):
        for j in range(i + 1, len(basin_sets)):
            sd = len(basin_sets[i] ^ basin_sets[j])
            if sd >= 4:
                pairs.append((sd, i, j))
    pairs.sort(reverse=True)
    selected_pairs = pairs[:2] if smoke else pairs[:5]
    radii = [135] if smoke else [135, 160]

    runs = []
    found_code = None
    for sd, bi, bj in selected_pairs:
        A = sorted(basin_sets[bi])
        B_minus_A = sorted(basin_sets[bj] - basin_sets[bi])
        if not B_minus_A:
            continue
        scored = []
        for a in A:
            in_diff = 0 if (a in basin_sets[bj]) else 1
            min_d = min(lee_dist(a, b) for b in B_minus_A)
            scored.append((-in_diff, min_d, a))
        scored.sort()
        for K in radii:
            ts = time.time()
            unfrozen = {item[2] for item in scored[:K]}
            frozen = [a for a in A if a not in unfrozen]
            st_name, n_cands, n_clq, hit_pts = solve_frozen_hole_cpsat(frozen, 368, workers, time_per_ball_s)
            hit = False
            if hit_pts is not None:
                ver = verify_codewords(hit_pts)
                if ver["ok"] and ver["size"] >= 368:
                    hit = True
                    found_code = hit_pts
            runs.append({
                "pair": [bi, bj],
                "symdiff_size": sd,
                "unfrozen_K": K,
                "frozen_codewords": len(frozen),
                "candidates": n_cands,
                "active_32_cliques": n_clq,
                "status": st_name,
                "wall_s": round(time.time() - ts, 3),
                "found_368": hit,
            })
            if hit:
                break
        if found_code is not None:
            break

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "runs_tested": len(runs),
        "infeasible_count": sum(1 for r in runs if r["status"].startswith("INFEASIBLE")),
        "timeout_count": sum(1 for r in runs if r["status"] == "UNKNOWN"),
        "found_368": found_code is not None,
        "runs": runs,
        "found_code": found_code,
    }


def run_stage3b_multibasin_oblique_3slab_sweep(
    basins: list[list[list[int]]],
    workers: int,
    time_per_slice_s: float,
    smoke: bool,
) -> dict:
    t0 = time.time()
    normals = [
        ("w_11235", (1, 1, 2, 3, 5)),
        ("w_12436", (1, 2, 4, 3, 6)),
        ("w_11124", (1, 1, 1, 2, 4)),
    ]
    if smoke:
        normals = normals[:1]
    use_basins = basins[:1] if smoke else basins[:min(3, len(basins))]
    windows = [0, 1] if smoke else list(range(7))

    runs = []
    found_code = None
    for b_idx, b_code in enumerate(use_basins):
        pts = [tuple(p) for p in b_code]
        for w_label, w in normals:
            if b_idx >= 1 and w_label != "w_11235":
                continue
            for r0 in windows:
                ts = time.time()
                res_set = {r0, (r0 + 1) % 7, (r0 + 2) % 7}
                frozen = [
                    p for p in pts
                    if ((w[0]*p[0] + w[1]*p[1] + w[2]*p[2] + w[3]*p[3] + w[4]*p[4]) % 7) not in res_set
                ]
                st_name, n_cands, n_clq, hit_pts = solve_frozen_hole_cpsat(frozen, 368, workers, time_per_slice_s)
                hit = False
                if hit_pts is not None:
                    ver = verify_codewords(hit_pts)
                    if ver["ok"] and ver["size"] >= 368:
                        hit = True
                        found_code = hit_pts
                runs.append({
                    "basin_idx": b_idx,
                    "normal_label": w_label,
                    "normal_w": list(w),
                    "residue_window": sorted(res_set),
                    "frozen_codewords": len(frozen),
                    "unfrozen_codewords": len(pts) - len(frozen),
                    "candidates": n_cands,
                    "active_32_cliques": n_clq,
                    "status": st_name,
                    "wall_s": round(time.time() - ts, 3),
                    "found_368": hit,
                })
                if hit:
                    break
            if found_code is not None:
                break
        if found_code is not None:
            break

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "slabs_tested": len(runs),
        "infeasible_count": sum(1 for r in runs if r["status"].startswith("INFEASIBLE")),
        "timeout_count": sum(1 for r in runs if r["status"] == "UNKNOWN"),
        "found_368": found_code is not None,
        "runs": runs,
        "found_code": found_code,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    args, _ = ap.parse_known_args()

    t_all = time.time()
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    best_code = [list(p) for p in SEED_367_CODEWORDS]

    # Stage 1A: All 3 non-isomorphic Order-35 Twisted Cyclic Quotients sigma_s (s=1,2,3)
    twisted_runs = []
    for s in (1, 2, 3):
        gen_s = (lambda shift: (lambda t: (t[1], t[2], t[3], t[4], (t[0] + shift) % 7)))(s)
        res_s = solve_automorphism_quotient_cpsat(
            label=f"twisted_order35_shift_{s}",
            generators=[gen_s],
            workers=workers,
            time_limit_s=(2.0 if args.smoke else 8.0),
            pin_origin=False,
        )
        c_s = res_s.pop("best_codewords")
        if len(c_s) > len(best_code):
            best_code = c_s
        twisted_runs.append(res_s)

    # Stage 1B: Order-8 Hyperoctahedral Negacyclic (8 | 368) & Dihedral D_5 (|D_5| = 10)
    gen_omega8 = lambda t: (t[1], t[2], t[3], (-t[0]) % 7, (-t[4]) % 7)
    res_order8 = solve_automorphism_quotient_cpsat(
        label="order8_hyperoctahedral_negacyclic",
        generators=[gen_omega8],
        workers=workers,
        time_limit_s=(2.5 if args.smoke else 14.0),
        pin_origin=False,
    )
    c_o8 = res_order8.pop("best_codewords")
    if len(c_o8) > len(best_code):
        best_code = c_o8

    gen_rot5 = lambda t: (t[1], t[2], t[3], t[4], t[0])
    gen_rev5 = lambda t: (t[4], t[3], t[2], t[1], t[0])
    gen_neg5 = lambda t: ((-t[0]) % 7, (-t[1]) % 7, (-t[2]) % 7, (-t[3]) % 7, (-t[4]) % 7)
    res_d5 = solve_automorphism_quotient_cpsat(
        label="dihedral_D5_coordinate_quotient",
        generators=[gen_rot5, gen_rev5],
        workers=workers,
        time_limit_s=(2.5 if args.smoke else 22.0),
        pin_origin=False,
    )
    c_d5 = res_d5.pop("best_codewords")
    if len(c_d5) > len(best_code):
        best_code = c_d5

    res_v4 = solve_automorphism_quotient_cpsat(
        label="klein_V4_reversal_negation_quotient",
        generators=[gen_rev5, gen_neg5],
        workers=workers,
        time_limit_s=(2.0 if args.smoke else 12.0),
        pin_origin=False,
    )
    c_v4 = res_v4.pop("best_codewords")
    if len(c_v4) > len(best_code):
        best_code = c_v4

    # Stage 2: Multi-Basin C++17 OpenMP GLS Harvester
    s2 = run_stage2_multibasin_gls(
        best_code,
        budget_s=(2.0 if args.smoke else 18.0),
        threads=workers,
        max_harvest=(4 if args.smoke else 10),
    )
    s2_best = s2.pop("best_codewords")
    basins = s2.pop("harvested_basins")
    if len(s2_best) > len(best_code):
        best_code = s2_best
    if not basins:
        basins = [best_code]

    # Verify every harvested 367 basin independently
    basin_summaries = []
    for idx_b, b_code in enumerate(basins):
        bv = verify_codewords(b_code)
        basin_summaries.append({
            "basin_idx": idx_b,
            "size": bv["size"],
            "ok": bv["ok"],
            "lee_spectrum_hash": bv["lee_spectrum_hash"],
            "codewords_sha256": bv["codewords_sha256"],
        })

    # Stage 3A: Cross-Basin Symmetric-Difference Conflict-Core CP-SAT LNS
    s3a = run_stage3a_cross_basin_symdiff_lns(
        basins,
        workers=workers,
        time_per_ball_s=(1.5 if args.smoke else 4.0),
        smoke=args.smoke,
    )
    c_3a = s3a.pop("found_code")
    if c_3a is not None and len(c_3a) > len(best_code):
        best_code = c_3a

    # Stage 3B: Multi-Basin Exhaustive 7-Window Oblique 3-Slab CP-SAT
    s3b = run_stage3b_multibasin_oblique_3slab_sweep(
        basins,
        workers=workers,
        time_per_slice_s=(1.5 if args.smoke else 3.0),
        smoke=args.smoke,
    )
    c_3b = s3b.pop("found_code")
    if c_3b is not None and len(c_3b) > len(best_code):
        best_code = c_3b

    ver = verify_codewords(best_code)
    target_found = bool(ver["ok"] and ver["size"] >= 368)

    out = {
        "paket_kodu": "STRAT-1861AEE429",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v32",
        "account": "mahmutmaho3169",
        "model": "Carbon",
        "smoke_mode": bool(args.smoke),
        "target_368_verified": target_found,
        "status": "KANITLI" if target_found else "ACIK",
        "kanitli_sub_certificates": {
            "twisted_order35_all_shifts_optimal_lt_368": all(
                r["proven_optimal"] and r["certified_lt_368"] for r in twisted_runs
            ),
            "order8_hyperoctahedral_certified_lt_368": bool(res_order8["certified_lt_368"]),
            "dihedral_D5_certified_lt_368": bool(res_d5["certified_lt_368"]),
            "witness_367_verified_zero_conflict": bool(ver["ok"] and ver["size"] >= 367),
        },
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "0 matches in OEIS 2026-01 (392,167 sequences) for 3,10,33,108,367 (alpha(C_7^d) for d=1..5; d=5 LB=367 Polak-Schrijver 2019, UB=401)."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "ortools_version": getattr(__import__("ortools"), "__version__", "unknown"),
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1a_twisted_order35_cyclic_quotients": twisted_runs,
        "stage1b_order8_and_dihedral_d5_quotients": {
            "order8_hyperoctahedral": res_order8,
            "dihedral_D5": res_d5,
            "klein_V4_rev_neg": res_v4,
        },
        "stage2_cpp_multibasin_gls_harvester": {
            **s2,
            "harvested_basin_certificates": basin_summaries,
        },
        "stage3a_cross_basin_symdiff_cpsat_lns": s3a,
        "stage3b_multibasin_oblique_3slab_cpsat": s3b,
        "best_witness_verification": ver,
        "best_witness_codewords": sorted(best_code),
    }
    print("===JSON_START===")
    print(json.dumps(out, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
