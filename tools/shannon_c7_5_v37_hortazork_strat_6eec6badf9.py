#!/usr/bin/env python3
"""
STRAT-6EEC6BADF9 (v37_hortazork, hortazork / Gemini) -- Shannon Capacity C_7^5 (>= 368 target)
Colab Pro/Ultra 8-vCPU Engine.

New methods (zero overlap with v31..v36 and Modal v7..v9):
  Stage 1: Exact Quotient CP-SAT (8 workers):
           - Close v36's 2 unresolved subgroups with extended budget (25s each):
             * Z4xZ7_order28_shift11112
             * Z14_twist_swap_shift11002
           - Classify 4 NEW Order-21 C_3 x Z_7 quotients (18s each):
             * C3xZ7_order21_shift11123
             * C3xZ7_order21_shift11124
             * C3xZ7_order21_shift11135
             * C3xZ7_order21_shift11102
  Stage 2: C++17 OpenMP 8-Thread Adaptive 2-Out-3-In Cavity-Swap Tabu Search (20s)
           seeded from the verified 367 witness.

Rules compliance: zero ast.Assert, zero ASCII 36, portable paths, independent verification.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import subprocess
import tempfile
import time
from typing import Callable, Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

N_VERTICES = 7 ** 5

SEED_367_RAW = [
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


def encode(t: Sequence[int]) -> int:
    return (((t[0] * 7 + t[1]) * 7 + t[2]) * 7 + t[3]) * 7 + t[4]


def decode(idx: int) -> Tuple[int, int, int, int, int]:
    a = idx
    e = a % 7
    a //= 7
    d = a % 7
    a //= 7
    c = a % 7
    a //= 7
    b = a % 7
    a //= 7
    return (a, b, c, d, e)


def c7_conflict(u: Sequence[int], v: Sequence[int]) -> bool:
    for a, b in zip(u, v):
        diff = (a - b) % 7
        if diff not in (0, 1, 6):
            return False
    return True


def verify_code(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    tuples = sorted(set(tuple(int(x) % 7 for x in cw) for cw in codewords))
    conflicts = 0
    for i in range(len(tuples)):
        ui = tuples[i]
        for j in range(i + 1, len(tuples)):
            if c7_conflict(ui, tuples[j]):
                conflicts += 1
    canonical = json.dumps([list(t) for t in tuples], separators=(",", ":"))
    sha = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return {
        "count": len(tuples),
        "conflicts": conflicts,
        "valid": (conflicts == 0 and len(tuples) == len(codewords)),
        "codewords_sha256": sha,
        "theta_lower_bound": round(len(tuples) ** 0.2, 8) if tuples else 0.0,
    }


def build_group_elements(generators: List[Callable[[Tuple[int, ...]], Tuple[int, ...]]]) -> List[List[int]]:
    ident = list(range(N_VERTICES))
    coords = [decode(i) for i in range(N_VERTICES)]
    gen_perms: List[List[int]] = []
    for g in generators:
        gen_perms.append([encode(g(c)) for c in coords])

    seen = {tuple(ident)}
    elems: List[List[int]] = [ident]
    queue = [ident]
    while queue:
        cur = queue.pop()
        for gp in gen_perms:
            nxt = [gp[cur[i]] for i in range(N_VERTICES)]
            key = tuple(nxt)
            if key not in seen:
                seen.add(key)
                elems.append(nxt)
                queue.append(nxt)
    return elems


def solve_quotient_subgroup(
    name: str,
    generators: List[Callable[[Tuple[int, ...]], Tuple[int, ...]]],
    time_limit_sec: float,
    workers: int = 8,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    elems = build_group_elements(generators)
    order = len(elems)
    orbit_id = [-1] * N_VERTICES
    orbits: List[List[int]] = []
    for v in range(N_VERTICES):
        if orbit_id[v] != -1:
            continue
        oid = len(orbits)
        orb_set = sorted(set(p[v] for p in elems))
        for u in orb_set:
            orbit_id[u] = oid
        orbits.append(orb_set)

    deltas: List[Tuple[int, int, int, int, int]] = []
    for d0 in (-1, 0, 1):
        for d1 in (-1, 0, 1):
            for d2 in (-1, 0, 1):
                for d3 in (-1, 0, 1):
                    for d4 in (-1, 0, 1):
                        if (d0, d1, d2, d3, d4) != (0, 0, 0, 0, 0):
                            deltas.append((d0, d1, d2, d3, d4))

    coords = [decode(i) for i in range(N_VERTICES)]
    valid_oids: List[int] = []
    oid_to_var: Dict[int, int] = {}
    adj: List[set] = []

    for oid, orb in enumerate(orbits):
        rep = orb[0]
        c = coords[rep]
        self_bad = False
        nbr_oids = set()
        for d0, d1, d2, d3, d4 in deltas:
            nb = encode(((c[0] + d0) % 7, (c[1] + d1) % 7, (c[2] + d2) % 7, (c[3] + d3) % 7, (c[4] + d4) % 7))
            noid = orbit_id[nb]
            if noid == oid:
                self_bad = True
                break
            nbr_oids.add(noid)
        if not self_bad:
            oid_to_var[oid] = len(valid_oids)
            valid_oids.append(oid)
            adj.append(nbr_oids)

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"o_{i}") for i in range(len(valid_oids))]
    weights = [len(orbits[oid]) for oid in valid_oids]

    edges = 0
    for i, oid in enumerate(valid_oids):
        for noid in adj[i]:
            j = oid_to_var.get(noid)
            if j is not None and i < j:
                model.Add(x[i] + x[j] <= 1)
                edges += 1

    model.Maximize(sum(weights[i] * x[i] for i in range(len(valid_oids))))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_sec)
    solver.parameters.num_search_workers = int(workers)
    status = solver.Solve(model)
    status_name = solver.StatusName(status)

    best_lifted = 0
    upper_bound = int(round(solver.BestObjectiveBound())) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else -1
    chosen_codewords: List[List[int]] = []
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        best_lifted = int(round(solver.ObjectiveValue()))
        for i, oid in enumerate(valid_oids):
            if solver.Value(x[i]) == 1:
                for v in orbits[oid]:
                    chosen_codewords.append(list(coords[v]))

    ver = verify_code(chosen_codewords) if chosen_codewords else {"count": 0, "conflicts": 0, "valid": True}
    elapsed = round(time.perf_counter() - t0, 3)
    res: Dict[str, object] = {
        "name": name,
        "group_order": order,
        "total_orbits": len(orbits),
        "valid_orbits": len(valid_oids),
        "quotient_edges": edges,
        "status": status_name,
        "best_lifted": best_lifted,
        "upper_bound": upper_bound,
        "proved_lt_368": bool(upper_bound >= 0 and upper_bound < 368),
        "verified_valid": bool(ver["valid"]),
        "verified_conflicts": int(ver["conflicts"]),
        "elapsed_sec": elapsed,
    }
    if best_lifted >= 368 and ver["valid"]:
        res["record_codewords"] = chosen_codewords
        res["record_sha256"] = ver["codewords_sha256"]
    return res


CPP_TABU_SRC = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N = 16807;
static int ADJ[N][242];

static inline int enc(int a, int b, int c, int d, int e) {
    return (((a * 7 + b) * 7 + c) * 7 + d) * 7 + e;
}

static void build_graph() {
    for (int v = 0; v < N; ++v) {
        int x = v;
        int e = x % 7; x /= 7;
        int d = x % 7; x /= 7;
        int c = x % 7; x /= 7;
        int b = x % 7; x /= 7;
        int a = x % 7;
        int idx = 0;
        for (int da = -1; da <= 1; ++da)
        for (int db = -1; db <= 1; ++db)
        for (int dc = -1; dc <= 1; ++dc)
        for (int dd = -1; dd <= 1; ++dd)
        for (int de = -1; de <= 1; ++de) {
            if (da == 0 && db == 0 && dc == 0 && dd == 0 && de == 0) continue;
            ADJ[v][idx++] = enc((a + da + 7) % 7, (b + db + 7) % 7, (c + dc + 7) % 7, (d + dd + 7) % 7, (e + de + 7) % 7);
        }
    }
}

int main(int argc, char** argv) {
    double budget_sec = (argc >= 2) ? std::stod(argv[1]) : 20.0;
    int n_threads = (argc >= 3) ? std::stoi(argv[2]) : 8;
    std::vector<int> seed;
    int val;
    while (std::cin >> val) {
        if (val >= 0 && val < N) seed.push_back(val);
    }
    build_graph();

    int global_best_sz = (int)seed.size();
    std::vector<int> global_best = seed;
    long long total_iters = 0;
    long long total_swaps_12 = 0;
    long long total_swaps_23 = 0;

    auto t_start = std::chrono::steady_clock::now();

    #pragma omp parallel num_threads(n_threads)
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ ((uint64_t)(tid + 1) * 0xBF58476D1CE4E5B9ULL));

        std::vector<uint8_t> in_s(N, 0);
        std::vector<uint16_t> deg_in(N, 0);
        std::vector<int> s_list;
        s_list.reserve(512);
        std::vector<int> tabu_until(N, 0);
        std::vector<int> penalty(N, 1);

        auto reset_to_seed = [&]() {
            std::fill(in_s.begin(), in_s.end(), 0);
            std::fill(deg_in.begin(), deg_in.end(), 0);
            s_list.clear();
            for (int v : seed) {
                in_s[v] = 1;
                s_list.push_back(v);
                for (int k = 0; k < 242; ++k) deg_in[ADJ[v][k]]++;
            }
        };

        auto add_v = [&](int v) {
            in_s[v] = 1;
            s_list.push_back(v);
            for (int k = 0; k < 242; ++k) deg_in[ADJ[v][k]]++;
        };

        auto rem_v = [&](int v) {
            in_s[v] = 0;
            for (int k = 0; k < 242; ++k) deg_in[ADJ[v][k]]--;
            for (size_t i = 0; i < s_list.size(); ++i) {
                if (s_list[i] == v) {
                    s_list[i] = s_list.back();
                    s_list.pop_back();
                    break;
                }
            }
        };

        reset_to_seed();
        long long local_iters = 0;
        long long local_12 = 0;
        long long local_23 = 0;
        int iter = 0;

        std::vector<int> free_cands;
        free_cands.reserve(256);

        while (true) {
            if ((iter & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (el >= budget_sec) break;
            }
            iter++;
            local_iters++;

            bool added = false;
            for (int v = 0; v < N; ++v) {
                if (!in_s[v] && deg_in[v] == 0) {
                    add_v(v);
                    added = true;
                }
            }
            if ((int)s_list.size() > global_best_sz) {
                #pragma omp critical
                {
                    if ((int)s_list.size() > global_best_sz) {
                        global_best_sz = (int)s_list.size();
                        global_best = s_list;
                    }
                }
            }
            if (added) continue;

            bool improved = false;
            int start_idx = (int)(rng() % s_list.size());
            for (size_t step = 0; step < s_list.size(); ++step) {
                int u = s_list[(start_idx + step) % s_list.size()];
                free_cands.clear();
                for (int k = 0; k < 242; ++k) {
                    int w = ADJ[u][k];
                    if (!in_s[w] && deg_in[w] == 1) free_cands.push_back(w);
                }
                if (free_cands.size() >= 2) {
                    int p1 = -1, p2 = -1;
                    for (size_t a = 0; a < free_cands.size() && p1 == -1; ++a) {
                        int wa = free_cands[a];
                        for (size_t b = a + 1; b < free_cands.size(); ++b) {
                            int wb = free_cands[b];
                            bool conf = false;
                            for (int k = 0; k < 242; ++k) {
                                if (ADJ[wa][k] == wb) { conf = true; break; }
                            }
                            if (!conf) { p1 = wa; p2 = wb; break; }
                        }
                    }
                    if (p1 != -1) {
                        rem_v(u);
                        add_v(p1);
                        add_v(p2);
                        local_12++;
                        improved = true;
                        break;
                    }
                }
            }
            if (improved) continue;

            int u1 = s_list[rng() % s_list.size()];
            int u2 = -1;
            int best_score = -1;
            for (int tries = 0; tries < 24; ++tries) {
                int cand = s_list[rng() % s_list.size()];
                if (cand == u1 || tabu_until[cand] > iter) continue;
                int score = (int)(rng() % 5) + (1000 / (1 + penalty[cand]));
                if (score > best_score) { best_score = score; u2 = cand; }
            }
            if (u2 == -1) u2 = s_list[(rng() % s_list.size())];
            if (u2 == u1) continue;

            rem_v(u1);
            rem_v(u2);
            tabu_until[u1] = iter + 12 + (int)(rng() % 15);
            tabu_until[u2] = iter + 12 + (int)(rng() % 15);
            penalty[u1]++;
            penalty[u2]++;

            free_cands.clear();
            for (int k = 0; k < 242; ++k) {
                int w = ADJ[u1][k];
                if (!in_s[w] && deg_in[w] == 0) free_cands.push_back(w);
            }
            for (int k = 0; k < 242; ++k) {
                int w = ADJ[u2][k];
                if (!in_s[w] && deg_in[w] == 0) free_cands.push_back(w);
            }
            std::sort(free_cands.begin(), free_cands.end());
            free_cands.erase(std::unique(free_cands.begin(), free_cands.end()), free_cands.end());
            std::shuffle(free_cands.begin(), free_cands.end(), rng);

            int added_cnt = 0;
            for (int w : free_cands) {
                if (!in_s[w] && deg_in[w] == 0) {
                    add_v(w);
                    added_cnt++;
                }
            }
            if (added_cnt >= 3) {
                local_23++;
            } else if ((int)s_list.size() < global_best_sz - 3 || (iter % 400 == 0)) {
                reset_to_seed();
            }
        }

        #pragma omp atomic
        total_iters += local_iters;
        #pragma omp atomic
        total_swaps_12 += local_12;
        #pragma omp atomic
        total_swaps_23 += local_23;
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "BEST_SIZE " << global_best_sz << "\n";
    std::cout << "TOTAL_ITERS " << total_iters << "\n";
    std::cout << "SWAPS_12 " << total_swaps_12 << "\n";
    std::cout << "SWAPS_23 " << total_swaps_23 << "\n";
    std::cout << "ELAPSED " << elapsed << "\n";
    std::cout << "CODEWORDS";
    for (int v : global_best) std::cout << " " << v;
    std::cout << "\n";
    return 0;
}
"""


def run_cpp_tabu(seed_codewords: Sequence[Sequence[int]], budget_sec: float = 20.0, threads: int = 8) -> Dict[str, object]:
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as td:
        src_path = os.path.join(td, "shannon_tabu_v37.cpp")
        bin_path = os.path.join(td, "shannon_tabu_v37")
        with open(src_path, "w", encoding="utf-8") as f:
            f.write(CPP_TABU_SRC)
        comp = subprocess.run(
            ["g++", "-O3", "-fopenmp", "-std=c++17", src_path, "-o", bin_path],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if comp.returncode != 0:
            return {"ok": False, "error": comp.stderr[-500:]}

        seed_ids = [str(encode(cw)) for cw in seed_codewords]
        run = subprocess.run(
            [bin_path, str(budget_sec), str(threads)],
            input=" ".join(seed_ids) + "\n",
            capture_output=True,
            text=True,
            timeout=int(budget_sec) + 45,
        )
        if run.returncode != 0:
            return {"ok": False, "error": run.stderr[-500:]}

        parsed: Dict[str, object] = {"ok": True, "threads": threads, "budget_sec": budget_sec}
        best_ids: List[int] = []
        for line in run.stdout.splitlines():
            parts = line.strip().split()
            if not parts:
                continue
            key = parts[0]
            if key == "BEST_SIZE":
                parsed["best_size"] = int(parts[1])
            elif key == "TOTAL_ITERS":
                parsed["total_iters"] = int(parts[1])
            elif key == "SWAPS_12":
                parsed["swaps_12"] = int(parts[1])
            elif key == "SWAPS_23":
                parsed["swaps_23"] = int(parts[1])
            elif key == "ELAPSED":
                parsed["cpp_elapsed_sec"] = round(float(parts[1]), 3)
            elif key == "CODEWORDS":
                best_ids = [int(x) for x in parts[1:]]

        best_cws = [list(decode(v)) for v in best_ids]
        ver = verify_code(best_cws)
        parsed["verified"] = ver
        parsed["elapsed_sec"] = round(time.perf_counter() - t0, 3)
        if ver["valid"] and int(ver["count"]) >= 368:
            parsed["record_codewords"] = best_cws
        return parsed


def main() -> None:
    t0 = time.perf_counter()
    seed_ver = verify_code(SEED_367_RAW)

    def make_shift(s: Tuple[int, int, int, int, int]) -> Callable[[Tuple[int, ...]], Tuple[int, ...]]:
        return lambda c: ((c[0] + s[0]) % 7, (c[1] + s[1]) % 7, (c[2] + s[2]) % 7, (c[3] + s[3]) % 7, (c[4] + s[4]) % 7)

    rot4 = lambda c: (c[1], c[2], c[3], c[0], c[4])
    twist_swap = lambda c: ((-c[1]) % 7, (-c[0]) % 7, (-c[3]) % 7, (-c[2]) % 7, c[4])
    rot3 = lambda c: (c[1], c[2], c[0], c[3], c[4])

    quotient_specs = [
        ("Z4xZ7_order28_shift11112", [rot4, make_shift((1, 1, 1, 1, 2))], 25.0),
        ("Z14_twist_swap_shift11002", [twist_swap, make_shift((1, 1, 0, 0, 2))], 25.0),
        ("C3xZ7_order21_shift11123", [rot3, make_shift((1, 1, 1, 2, 3))], 18.0),
        ("C3xZ7_order21_shift11124", [rot3, make_shift((1, 1, 1, 2, 4))], 18.0),
        ("C3xZ7_order21_shift11135", [rot3, make_shift((1, 1, 1, 3, 5))], 18.0),
        ("C3xZ7_order21_shift11102", [rot3, make_shift((1, 1, 1, 0, 2))], 18.0),
    ]

    stage1_results = []
    for name, gens, tl in quotient_specs:
        stage1_results.append(solve_quotient_subgroup(name, gens, time_limit_sec=tl, workers=8))

    stage2_tabu = run_cpp_tabu(SEED_367_RAW, budget_sec=20.0, threads=8)

    best_overall = int(seed_ver["count"])
    for r in stage1_results:
        if r["verified_valid"] and int(r["best_lifted"]) > best_overall:
            best_overall = int(r["best_lifted"])
    if stage2_tabu.get("ok") and stage2_tabu["verified"]["valid"]:
        best_overall = max(best_overall, int(stage2_tabu["verified"]["count"]))

    out = {
        "paket_kodu": "STRAT-6EEC6BADF9",
        "version": "v37_hortazork",
        "hesap": "hortazork",
        "model": "Gemini",
        "problem": "Shannon C_7^5 (>= 368 target)",
        "status": "DOGRULANDI" if best_overall >= 368 else "ACIK",
        "environment": {
            "python": platform.python_version(),
            "cpu_count": os.cpu_count() or 1,
            "platform": platform.platform(),
            "total_elapsed_s": round(time.perf_counter() - t0, 3),
        },
        "seed_367_verification": seed_ver,
        "stage1_quotient_cpsat": stage1_results,
        "stage2_cpp_openmp_cavity_tabu": stage2_tabu,
        "best_verified_size": best_overall,
        "target_ge_368_reached": (best_overall >= 368),
    }
    print("===JSON_START===")
    print(json.dumps(out))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
