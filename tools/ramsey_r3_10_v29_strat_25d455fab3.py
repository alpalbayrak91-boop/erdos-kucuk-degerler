#!/usr/bin/env python3
"""
STRAT-25D455FAB3 (v29) — Ramsey R(3,10; 40) (triangle-free, I10=0) Live Colab High-RAM Solver.

Mathematical context:
  - R(3,10) <= 41 proved in Nov 2025 (Electronic Journal of Combinatorics 32(4)), so R(3,10) in {40, 41}.
  - Any valid (3,10;40) witness MUST satisfy delta(G) >= 4 (since R(3,9)=36) and Delta(G) <= 9
    (since N(v) is independent in a triangle-free graph).

New methods in v29 (non-duplicating vs v26/v28):
  Stage 0: 100-flip exact incremental delta_I10 + delta_triangles self-test against full DFS.
  Stage 1: 8-thread C++17 OpenMP Parallel Tempering + Triangle-Relaxed Tunneling (transient T<=2
           with dynamic lambda_tri) + FIXED True Ruin-and-Recreate (steps_since_strict_best
           never reset on plateau moves, fixing v28's ruin_and_recreate_cycles=0 bug).
  Stage 2: Exact Hard-CEGAR CP-SAT on 4 distinct high-participation 4-vertex I10-hitting-set cores
           with hard degree bounds 4 <= deg(v) <= 9 (either finds I10=0 or certifies local INFEASIBLE).
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter

import ortools
from ortools.sat.python import cp_model

SEED_DEG9_MASKS = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
]

SEED_ANY_MASKS = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def count_triangles(adj: list[int]) -> int:
    tri = 0
    for i in range(40):
        for j in range(i + 1, 40):
            if (adj[i] >> j) & 1:
                tri += ((adj[i] & adj[j]) >> (j + 1)).bit_count()
    return tri


def enumerate_i10(adj: list[int], limit: int = 0) -> tuple[int, list[list[int]]]:
    all_mask = (1 << 40) - 1
    non_adj = [((~adj[i]) & all_mask) & ~(1 << i) for i in range(40)]
    total = 0
    collected: list[list[int]] = []
    cur: list[int] = []

    def dfs(cand: int, depth: int):
        nonlocal total
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 2:
            c2 = cand
            while c2:
                lsb = c2 & -c2
                v = lsb.bit_length() - 1
                c2 ^= lsb
                m = c2 & non_adj[v]
                cnt = m.bit_count()
                total += cnt
                if limit > 0 and len(collected) < limit and cnt > 0:
                    m2 = m
                    while m2 and len(collected) < limit:
                        lsb2 = m2 & -m2
                        w = lsb2.bit_length() - 1
                        m2 ^= lsb2
                        collected.append(cur + [v, w])
            return
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            cur.append(v)
            dfs(c & non_adj[v], depth + 1)
            cur.pop()

    dfs(all_mask, 0)
    return total, collected


def verify_ramsey(adj: list[int]) -> dict:
    degs = [m.bit_count() for m in adj]
    edges = sum(degs) // 2
    tri = count_triangles(adj)
    i10, _ = enumerate_i10(adj, limit=0) if tri == 0 else (-1, [])
    canon = json.dumps(adj, separators=(",", ":")).encode("utf-8")
    return {
        "ok": (tri == 0 and len(adj) == 40),
        "n": 40,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": i10,
        "is_r3_10_40_witness": (tri == 0 and i10 == 0),
        "adj_sha256": hashlib.sha256(canon).hexdigest(),
    }


CPP_RAMSEY_TUNNEL_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <random>
#include <string>
#include <vector>

static constexpr int N = 40;
static constexpr uint64_t ALL_MASK = (1ULL << N) - 1ULL;

inline int popc(uint64_t x) { return __builtin_popcountll(x); }
inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

// Exact count of independent sets of size k inside candidate mask 'cand'
int count_ik_rec(const uint64_t non_adj[N], uint64_t cand, int need) {
    int bc = popc(cand);
    if (bc < need) return 0;
    if (need == 0) return 1;
    if (need == 1) return bc;
    if (need == 2) {
        int tot = 0;
        uint64_t c = cand;
        while (c) {
            int v = ctz(c);
            c &= (c - 1);
            tot += popc(c & non_adj[v]);
        }
        return tot;
    }
    int tot = 0;
    uint64_t c = cand;
    while (c) {
        if (popc(c) < need) break;
        int v = ctz(c);
        c &= (c - 1);
        tot += count_ik_rec(non_adj, c & non_adj[v], need - 1);
    }
    return tot;
}

int exact_triangles(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t m = adj[i] >> (i + 1);
        while (m) {
            int j = i + 1 + ctz(m);
            m &= (m - 1);
            tri += popc((adj[i] & adj[j]) >> (j + 1));
        }
    }
    return tri;
}

int exact_i10(const uint64_t adj[N]) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
    return count_ik_rec(non_adj, ALL_MASK, 10);
}

// Exact delta_I10 when toggling edge (u, v):
// If (u,v) is currently an edge -> removing it ADDS independent sets of size 8 in common non-neighbors of u,v.
// If (u,v) is currently a non-edge -> adding it REMOVES independent sets of size 8 in common non-neighbors of u,v.
int delta_i10_flip(const uint64_t adj[N], const uint64_t non_adj[N], int u, int v) {
    uint64_t common_non = non_adj[u] & non_adj[v];
    int c8 = count_ik_rec(non_adj, common_non, 8);
    bool has_edge = (adj[u] >> v) & 1ULL;
    return has_edge ? +c8 : -c8;
}

int delta_tri_flip(const uint64_t adj[N], int u, int v) {
    int cn = popc(adj[u] & adj[v]);
    bool has_edge = (adj[u] >> v) & 1ULL;
    return has_edge ? -cn : +cn;
}

bool run_self_test(const uint64_t seed[N]) {
    uint64_t adj[N], non_adj[N];
    for (int i = 0; i < N; ++i) {
        adj[i] = seed[i];
        non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
    }
    int cur_i10 = exact_i10(adj);
    int cur_tri = exact_triangles(adj);
    std::mt19937_64 rng(20261214ULL);
    for (int step = 0; step < 100; ++step) {
        int u = (int)(rng() % N);
        int v = (int)(rng() % N);
        if (u == v) { v = (u + 1) % N; }
        int di10 = delta_i10_flip(adj, non_adj, u, v);
        int dtri = delta_tri_flip(adj, u, v);
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
        non_adj[u] ^= (1ULL << v);
        non_adj[v] ^= (1ULL << u);
        int ni10 = exact_i10(adj);
        int ntri = exact_triangles(adj);
        if (cur_i10 + di10 != ni10 || cur_tri + dtri != ntri) {
            return false;
        }
        cur_i10 = ni10;
        cur_tri = ntri;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: ramsey_tunnel seed_deg9.txt seed_any.txt time_s out_prefix\n";
        return 1;
    }
    double time_limit = std::stod(argv[3]);
    std::string out_prefix = argv[4];

    uint64_t seed_deg9[N], seed_any[N];
    {
        std::ifstream f1(argv[1]);
        for (int i = 0; i < N; ++i) f1 >> seed_deg9[i];
        std::ifstream f2(argv[2]);
        for (int i = 0; i < N; ++i) f2 >> seed_any[i];
    }

    bool st_ok = run_self_test(seed_deg9);
    if (!st_ok) {
        std::cout << "SELF_TEST_OK=0\n";
        return 2;
    }

    int nthreads = omp_get_max_threads();
    std::atomic<uint64_t> total_evals{0};
    std::atomic<uint64_t> total_rr_cycles{0};
    std::atomic<uint64_t> total_tunnel_steps{0};
    std::atomic<uint64_t> total_tri_repairs{0};
    std::atomic<bool> found_zero{false};

    int global_best_deg9_i10 = exact_i10(seed_deg9);
    int global_best_any_i10 = exact_i10(seed_any);
    uint64_t global_best_deg9[N], global_best_any[N];
    for (int i = 0; i < N; ++i) {
        global_best_deg9[i] = seed_deg9[i];
        global_best_any[i] = seed_any[i];
    }

    auto t_start = std::chrono::steady_clock::now();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2901040ULL + (uint64_t)tid * 1000003ULL);
        bool deg9_mode = (tid % 2 == 0);
        double base_temp = 0.35 * std::pow(1.45, (tid / 2) % 4);
        double base_lam = 10.0 + 4.0 * ((tid / 2) % 4);

        uint64_t adj[N], non_adj[N];
        int deg[N];
        for (int i = 0; i < N; ++i) {
            adj[i] = deg9_mode ? seed_deg9[i] : seed_any[i];
            non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
            deg[i] = popc(adj[i]);
        }
        int cur_i10 = exact_i10(adj);
        int cur_tri = exact_triangles(adj);
        int local_best_tf_i10 = cur_i10;

        int tabu[N][N];
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) tabu[i][j] = 0;

        auto toggle = [&](int u, int v, int di10, int dtri) {
            bool had = (adj[u] >> v) & 1ULL;
            adj[u] ^= (1ULL << v);
            adj[v] ^= (1ULL << u);
            non_adj[u] ^= (1ULL << v);
            non_adj[v] ^= (1ULL << u);
            deg[u] += had ? -1 : +1;
            deg[v] += had ? -1 : +1;
            cur_i10 += di10;
            cur_tri += dtri;
        };

        uint64_t local_evals = 0, local_rr = 0, local_tunnel = 0, local_repairs = 0;
        int iter = 0;
        int steps_since_strict_best = 0; // FIXED v29: never reset on plateau moves!

        while (!found_zero.load(std::memory_order_relaxed)) {
            if ((iter & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (el >= time_limit) break;
            }
            iter++;
            steps_since_strict_best++;

            // Dynamic oscillating triangle penalty for basin tunneling
            double phase = std::sin(iter * 0.015 + tid);
            double lam = base_lam + 6.0 * phase;
            double temp = base_temp * (1.0 + 0.5 * std::cos(iter * 0.01));

            // If we have exactly 1 triangle, try exact 1-triangle repair first!
            if (cur_tri == 1) {
                int tu = -1, tv = -1, tw = -1;
                for (int i = 0; i < N && tu < 0; ++i) {
                    uint64_t m = adj[i] >> (i + 1);
                    while (m && tu < 0) {
                        int j = i + 1 + ctz(m);
                        m &= (m - 1);
                        uint64_t cn = (adj[i] & adj[j]) >> (j + 1);
                        if (cn) { tu = i; tv = j; tw = j + 1 + ctz(cn); }
                    }
                }
                if (tu >= 0) {
                    int pairs[3][2] = {{tu, tv}, {tu, tw}, {tv, tw}};
                    int best_k = -1, best_di = 1e9;
                    for (int k = 0; k < 3; ++k) {
                        local_evals++;
                        int di = delta_i10_flip(adj, non_adj, pairs[k][0], pairs[k][1]);
                        if (di < best_di) { best_di = di; best_k = k; }
                    }
                    if (best_k >= 0) {
                        int a = pairs[best_k][0], b = pairs[best_k][1];
                        int dt = delta_tri_flip(adj, a, b);
                        toggle(a, b, best_di, dt);
                        tabu[a][b] = tabu[b][a] = iter + 5 + (int)(rng() % 5);
                        local_repairs++;
                        if (cur_tri == 0) {
                            int md = 0;
                            for (int i = 0; i < N; ++i) if (deg[i] > md) md = deg[i];
                            if (cur_i10 < local_best_tf_i10) {
                                local_best_tf_i10 = cur_i10;
                                steps_since_strict_best = 0;
                            }
                            #pragma omp critical
                            {
                                if (md <= 9 && cur_i10 < global_best_deg9_i10) {
                                    global_best_deg9_i10 = cur_i10;
                                    for (int i = 0; i < N; ++i) global_best_deg9[i] = adj[i];
                                }
                                if (cur_i10 < global_best_any_i10) {
                                    global_best_any_i10 = cur_i10;
                                    for (int i = 0; i < N; ++i) global_best_any[i] = adj[i];
                                }
                                if (cur_i10 == 0) found_zero.store(true);
                            }
                        }
                        continue;
                    }
                }
            }

            // Sample 48 candidate edge flips (mix of edges and non-edges with T <= 2)
            int best_u = -1, best_v = -1, best_di = 0, best_dt = 0;
            double best_score = 1e18;
            for (int s = 0; s < 48; ++s) {
                int u = (int)(rng() % N);
                int v = (int)(rng() % N);
                if (u == v) continue;
                if (u > v) std::swap(u, v);
                bool has_e = (adj[u] >> v) & 1ULL;
                if (!has_e && deg9_mode && (deg[u] >= 9 || deg[v] >= 9)) continue;
                if (has_e && (deg[u] <= 4 || deg[v] <= 4)) continue;

                int dt = delta_tri_flip(adj, u, v);
                if (cur_tri + dt > 2) continue; // bounded tunneling T <= 2

                local_evals++;
                int di = delta_i10_flip(adj, non_adj, u, v);
                bool is_tabu = (tabu[u][v] > iter);
                // Aspiration: allow tabu if strictly improving triangle-free global best
                if (is_tabu && !(cur_tri + dt == 0 && cur_i10 + di < local_best_tf_i10)) continue;

                double sc = (double)di + lam * (double)dt;
                if (sc < best_score) {
                    best_score = sc;
                    best_u = u; best_v = v; best_di = di; best_dt = dt;
                }
            }

            if (best_u >= 0) {
                bool accept = (best_score <= 0.0);
                if (!accept) {
                    double p = std::exp(-best_score / std::max(0.05, temp));
                    accept = (std::uniform_real_distribution<double>(0.0, 1.0)(rng) < p);
                }
                if (accept) {
                    if (best_dt > 0) local_tunnel++;
                    toggle(best_u, best_v, best_di, best_dt);
                    tabu[best_u][best_v] = tabu[best_v][best_u] = iter + 6 + (int)(rng() % 7);

                    if (cur_tri == 0) {
                        int md = 0;
                        for (int i = 0; i < N; ++i) if (deg[i] > md) md = deg[i];
                        if (cur_i10 < local_best_tf_i10) {
                            local_best_tf_i10 = cur_i10;
                            steps_since_strict_best = 0;
                        }
                        #pragma omp critical
                        {
                            if (md <= 9 && cur_i10 < global_best_deg9_i10) {
                                global_best_deg9_i10 = cur_i10;
                                for (int i = 0; i < N; ++i) global_best_deg9[i] = adj[i];
                            }
                            if (cur_i10 < global_best_any_i10) {
                                global_best_any_i10 = cur_i10;
                                for (int i = 0; i < N; ++i) global_best_any[i] = adj[i];
                            }
                            if (cur_i10 == 0) found_zero.store(true);
                        }
                    }
                }
            }

            // FIXED v29: True Ruin-and-Recreate fires reliably every 900 non-strictly-improving steps!
            if (steps_since_strict_best >= 900) {
                local_rr++;
                steps_since_strict_best = 0;
                // First clear any triangles
                while (cur_tri > 0) {
                    bool removed = false;
                    for (int i = 0; i < N && !removed; ++i) {
                        uint64_t m = adj[i] >> (i + 1);
                        while (m && !removed) {
                            int j = i + 1 + ctz(m);
                            m &= (m - 1);
                            if (adj[i] & adj[j]) {
                                int di = delta_i10_flip(adj, non_adj, i, j);
                                int dt = delta_tri_flip(adj, i, j);
                                toggle(i, j, di, dt);
                                removed = true;
                            }
                        }
                    }
                }
                // Ruin: remove 10 random edges
                for (int r = 0; r < 10; ++r) {
                    int u = (int)(rng() % N);
                    if (adj[u] == 0) continue;
                    int d = popc(adj[u]);
                    int pick = (int)(rng() % d);
                    uint64_t m = adj[u];
                    int v = -1;
                    while (pick-- >= 0) { v = ctz(m); m &= (m - 1); }
                    if (v >= 0) {
                        int di = delta_i10_flip(adj, non_adj, u, v);
                        int dt = delta_tri_flip(adj, u, v);
                        toggle(u, v, di, dt);
                    }
                }
                // Recreate: greedily add triangle-free edges minimizing I10
                for (int r = 0; r < 12; ++r) {
                    int bu = -1, bv = -1, bdi = 1e9;
                    for (int t = 0; t < 40; ++t) {
                        int u = (int)(rng() % N);
                        int v = (int)(rng() % N);
                        if (u == v || ((adj[u] >> v) & 1ULL)) continue;
                        if (deg9_mode && (deg[u] >= 9 || deg[v] >= 9)) continue;
                        if (adj[u] & adj[v]) continue; // strictly triangle-free
                        local_evals++;
                        int di = delta_i10_flip(adj, non_adj, u, v);
                        if (di < bdi) { bdi = di; bu = u; bv = v; }
                    }
                    if (bu >= 0 && bdi <= 0) {
                        toggle(bu, bv, bdi, 0);
                    }
                }
            }
        }

        total_evals.fetch_add(local_evals);
        total_rr_cycles.fetch_add(local_rr);
        total_tunnel_steps.fetch_add(local_tunnel);
        total_tri_repairs.fetch_add(local_repairs);
    }

    std::cout << "SELF_TEST_OK=1"
              << " THREADS=" << nthreads
              << " EVALS=" << total_evals.load()
              << " RR_CYCLES=" << total_rr_cycles.load()
              << " TUNNEL_STEPS=" << total_tunnel_steps.load()
              << " TRI_REPAIRS=" << total_tri_repairs.load()
              << " BEST_DEG9_I10=" << global_best_deg9_i10
              << " BEST_ANY_I10=" << global_best_any_i10 << "\n";

    std::ofstream fd(out_prefix + "_deg9.txt");
    for (int i = 0; i < N; ++i) fd << global_best_deg9[i] << "\n";
    std::ofstream fa(out_prefix + "_any.txt");
    for (int i = 0; i < N; ++i) fa << global_best_any[i] << "\n";
    return 0;
}
"""


def run_stage1_cpp_tunnel(
    seed_deg9: list[int],
    seed_any: list[int],
    time_limit_s: float,
) -> tuple[dict, list[int], list[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_tunnel.cpp")
        exe = os.path.join(td, "ramsey_tunnel")
        f_d9 = os.path.join(td, "seed_deg9.txt")
        f_an = os.path.join(td, "seed_any.txt")
        out_p = os.path.join(td, "out")

        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_RAMSEY_TUNNEL_SRC)
        with open(f_d9, "w", encoding="utf-8") as f:
            for m in seed_deg9:
                f.write(f"{m}\n")
        with open(f_an, "w", encoding="utf-8") as f:
            for m in seed_any:
                f.write(f"{m}\n")

        subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            check=True,
        )
        proc = subprocess.run(
            [exe, f_d9, f_an, str(time_limit_s), out_p],
            check=True,
            capture_output=True,
            text=True,
        )
        line = proc.stdout.strip().splitlines()[-1]
        kv = {}
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                kv[k] = int(v)

        best_d9 = [int(x.strip()) for x in open(out_p + "_deg9.txt") if x.strip()]
        best_an = [int(x.strip()) for x in open(out_p + "_any.txt") if x.strip()]

    stats = {
        "elapsed_s": round(time.time() - t0, 3),
        "self_test_100_i10_tri_passed": (kv.get("SELF_TEST_OK", 0) == 1),
        "threads": kv.get("THREADS", 1),
        "evaluations": kv.get("EVALS", 0),
        "ruin_and_recreate_cycles": kv.get("RR_CYCLES", 0),
        "triangle_tunnel_steps": kv.get("TUNNEL_STEPS", 0),
        "one_triangle_repairs": kv.get("TRI_REPAIRS", 0),
        "best_deg9_i10": kv.get("BEST_DEG9_I10", -1),
        "best_any_i10": kv.get("BEST_ANY_I10", -1),
    }
    return stats, best_d9, best_an


def run_stage2_hard_cegar_core(
    base_adj: list[int],
    free_verts: list[int],
    max_rounds: int,
    per_round_time_s: float,
    num_workers: int,
) -> tuple[dict, list[int] | None]:
    """Exact Hard-CEGAR CP-SAT on edges incident to free_verts with 4 <= deg(v) <= 9."""
    t0 = time.time()
    free_set = set(free_verts)
    fixed_verts = [v for v in range(40) if v not in free_set]

    # Free edge variables: all pairs (u, v) with u < v and ({u, v} & free_set) != empty
    free_pairs = []
    pair_to_idx = {}
    for u in range(40):
        for v in range(u + 1, 40):
            if u in free_set or v in free_set:
                pair_to_idx[(u, v)] = len(free_pairs)
                free_pairs.append((u, v))

    def is_fixed_edge(u: int, v: int) -> bool:
        return bool((base_adj[u] >> v) & 1)

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"e_{u}_{v}") for (u, v) in free_pairs]

    # Hard triangle-free constraints for all triples touching free_set
    tri_constraints = 0
    for i in range(40):
        for j in range(i + 1, 40):
            for k in range(j + 1, 40):
                if (i not in free_set) and (j not in free_set) and (k not in free_set):
                    continue
                vars_in_tri = []
                fixed_cnt = 0
                for a, b in ((i, j), (i, k), (j, k)):
                    if (a, b) in pair_to_idx:
                        vars_in_tri.append(x[pair_to_idx[(a, b)]])
                    elif is_fixed_edge(a, b):
                        fixed_cnt += 1
                if fixed_cnt == 2 and len(vars_in_tri) == 1:
                    model.Add(vars_in_tri[0] == 0)
                    tri_constraints += 1
                elif fixed_cnt == 1 and len(vars_in_tri) == 2:
                    model.Add(vars_in_tri[0] + vars_in_tri[1] <= 1)
                    tri_constraints += 1
                elif fixed_cnt == 0 and len(vars_in_tri) == 3:
                    model.Add(vars_in_tri[0] + vars_in_tri[1] + vars_in_tri[2] <= 2)
                    tri_constraints += 1

    # Hard degree bounds: 4 <= deg(v) <= 9 for all vertices (exact necessary condition for R(3,10;40))
    for v in range(40):
        inc_vars = []
        fixed_d = 0
        for u in range(40):
            if u == v:
                continue
            a, b = (u, v) if u < v else (v, u)
            if (a, b) in pair_to_idx:
                inc_vars.append(x[pair_to_idx[(a, b)]])
            elif is_fixed_edge(a, b):
                fixed_d += 1
        if inc_vars:
            model.Add(fixed_d + sum(inc_vars) <= 9)
            model.Add(fixed_d + sum(inc_vars) >= 4)

    # Seed with all current I10s
    _, init_i10s = enumerate_i10(base_adj, limit=500)
    cuts_added = 0
    for iset in init_i10s:
        free_in_iset = []
        has_fixed = False
        for idx_a in range(10):
            for idx_b in range(idx_a + 1, 10):
                a, b = iset[idx_a], iset[idx_b]
                if a > b:
                    a, b = b, a
                if (a, b) in pair_to_idx:
                    free_in_iset.append(x[pair_to_idx[(a, b)]])
                elif is_fixed_edge(a, b):
                    has_fixed = True
                    break
            if has_fixed:
                break
        if not has_fixed:
            if not free_in_iset:
                # Impossible: an I10 lies entirely inside fixed_verts!
                return {
                    "free_vertices": free_verts,
                    "free_edge_vars": len(free_pairs),
                    "triangle_constraints": tri_constraints,
                    "status": "INFEASIBLE_FIXED_I10",
                    "rounds": 0,
                    "total_hard_cuts": 0,
                    "elapsed_s": round(time.time() - t0, 3),
                }, None
            model.Add(sum(free_in_iset) >= 1)
            cuts_added += 1

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = per_round_time_s
    solver.parameters.num_search_workers = num_workers
    solver.parameters.random_seed = 291040

    rounds_log = []
    best_cand_adj = None
    best_cand_i10 = 10**9
    final_status = "MAX_ROUNDS"

    for rnd in range(1, max_rounds + 1):
        tr = time.time()
        st = solver.Solve(model)
        st_name = solver.StatusName(st)
        if st == cp_model.INFEASIBLE:
            final_status = "INFEASIBLE_CERTIFIED"
            rounds_log.append({
                "round": rnd,
                "status": st_name,
                "cuts_total": cuts_added,
                "wall_s": round(time.time() - tr, 3),
            })
            break
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            final_status = st_name
            rounds_log.append({
                "round": rnd,
                "status": st_name,
                "cuts_total": cuts_added,
                "wall_s": round(time.time() - tr, 3),
            })
            break

        # Reconstruct full 40-vertex graph
        cand_adj = list(base_adj)
        for idx_p, (u, v) in enumerate(free_pairs):
            val = solver.Value(x[idx_p])
            if val == 1:
                cand_adj[u] |= (1 << v)
                cand_adj[v] |= (1 << u)
            else:
                cand_adj[u] &= ~(1 << v)
                cand_adj[v] &= ~(1 << u)

        cnt_i10, new_i10s = enumerate_i10(cand_adj, limit=250)
        if cnt_i10 < best_cand_i10:
            best_cand_i10 = cnt_i10
            best_cand_adj = cand_adj

        if cnt_i10 == 0:
            final_status = "WITNESS_FOUND_I10_0"
            rounds_log.append({
                "round": rnd,
                "status": st_name,
                "exact_I10": 0,
                "cuts_total": cuts_added,
                "wall_s": round(time.time() - tr, 3),
            })
            break

        new_cuts = 0
        for iset in new_i10s:
            free_in_iset = []
            for idx_a in range(10):
                for idx_b in range(idx_a + 1, 10):
                    a, b = iset[idx_a], iset[idx_b]
                    if a > b:
                        a, b = b, a
                    if (a, b) in pair_to_idx:
                        free_in_iset.append(x[pair_to_idx[(a, b)]])
            if free_in_iset:
                model.Add(sum(free_in_iset) >= 1)
                cuts_added += 1
                new_cuts += 1

        rounds_log.append({
            "round": rnd,
            "status": st_name,
            "exact_I10": cnt_i10,
            "new_cuts": new_cuts,
            "cuts_total": cuts_added,
            "wall_s": round(time.time() - tr, 3),
        })

    summary = {
        "free_vertices": free_verts,
        "free_edge_vars": len(free_pairs),
        "triangle_constraints": tri_constraints,
        "status": final_status,
        "rounds_executed": len(rounds_log),
        "total_hard_cuts": cuts_added,
        "best_subproblem_I10": best_cand_i10 if best_cand_adj is not None else None,
        "elapsed_s": round(time.time() - t0, 3),
        "rounds": rounds_log,
    }
    return summary, best_cand_adj


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true", help="Fast local verification smoke test (~5s)")
    args, _ = ap.parse_known_args()

    t_global = time.time()
    ncpu = os.cpu_count() or 2

    best_deg9 = list(SEED_DEG9_MASKS)
    best_any = list(SEED_ANY_MASKS)

    # Stage 1: C++17 8-thread Parallel Tempering + Triangle-Relaxed Tunneling + FIXED Ruin-and-Recreate
    stage1_res, s1_d9, s1_an = run_stage1_cpp_tunnel(
        best_deg9,
        best_any,
        time_limit_s=2.0 if args.smoke else 55.0,
    )
    v_d9 = verify_ramsey(s1_d9)
    v_an = verify_ramsey(s1_an)
    if v_d9["ok"] and v_d9["max_deg"] <= 9 and v_d9["exact_I10"] <= verify_ramsey(best_deg9)["exact_I10"]:
        best_deg9 = s1_d9
    if v_an["ok"] and v_an["exact_I10"] <= verify_ramsey(best_any)["exact_I10"]:
        best_any = s1_an

    # Stage 2: Exact Hard-CEGAR CP-SAT on 4 distinct high-participation 4-vertex cores
    t_s2 = time.time()
    _, active_i10s = enumerate_i10(best_deg9, limit=500)
    freq = Counter()
    for iset in active_i10s:
        for v in iset:
            freq[v] += 1
    top_verts = [v for v, _ in freq.most_common(16)]
    while len(top_verts) < 16:
        for v in range(40):
            if v not in top_verts:
                top_verts.append(v)
                if len(top_verts) == 16:
                    break

    cores = [
        top_verts[0:4],
        top_verts[2:6],
        top_verts[4:8],
        top_verts[0:2] + top_verts[8:10],
    ]
    if args.smoke:
        cores = cores[:1]

    core_runs = []
    for core in cores:
        c_sum, c_adj = run_stage2_hard_cegar_core(
            best_deg9,
            core,
            max_rounds=3 if args.smoke else 15,
            per_round_time_s=1.0 if args.smoke else 2.5,
            num_workers=ncpu,
        )
        core_runs.append(c_sum)
        if c_adj is not None:
            vc = verify_ramsey(c_adj)
            if vc["ok"] and vc["max_deg"] <= 9 and vc["exact_I10"] < verify_ramsey(best_deg9)["exact_I10"]:
                best_deg9 = c_adj
            if vc["ok"] and vc["exact_I10"] < verify_ramsey(best_any)["exact_I10"]:
                best_any = c_adj
            if vc["ok"] and vc["exact_I10"] == 0:
                break

    stage2_res = {
        "elapsed_s": round(time.time() - t_s2, 3),
        "cores_tested": len(core_runs),
        "infeasible_certified_count": sum(1 for r in core_runs if "INFEASIBLE" in r["status"]),
        "witness_found": any(r["status"] == "WITNESS_FOUND_I10_0" for r in core_runs),
        "runs": core_runs,
    }

    final_d9_ver = verify_ramsey(best_deg9)
    final_an_ver = verify_ramsey(best_any)
    target_ok = bool(final_d9_ver["is_r3_10_40_witness"] or final_an_ver["is_r3_10_40_witness"])

    result = {
        "paket_kodu": "STRAT-25D455FAB3",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v29",
        "smoke_mode": args.smoke,
        "target_r3_10_40_verified": target_ok,
        "status": "DOGRULANDI" if target_ok else "DOGRULANMADI",
        "oeis_notes": {
            "A000791": "Ramsey numbers R(3,n): 1, 3, 6, 9, 14, 18, 23, 28, 36, ... (R(3,10) in {40, 41} after Nov 2025 EJC 32(4) proof of R(3,10) <= 41; a 40-vertex witness with I10=0 would settle R(3,10) = 41).",
        },
        "environment": {
            "python": sys.version.split()[0],
            "cpu_count": ncpu,
            "ortools_version": ortools.__version__,
            "num_workers": ncpu,
            "total_elapsed_s": round(time.time() - t_global, 3),
        },
        "stage1_cpp_pt_tunnel_rr": stage1_res,
        "stage2_4vertex_hard_cegar_cpsat": stage2_res,
        "best_deg9_verification": final_d9_ver,
        "best_deg9_adj_masks": best_deg9,
        "best_unrestricted_verification": final_an_ver,
        "best_unrestricted_adj_masks": best_any,
    }

    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
