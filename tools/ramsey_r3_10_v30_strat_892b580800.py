#!/usr/bin/env python3
"""
STRAT-892B580800 (v30): Live Colab Pro/Ultra L4 GPU + C++17 OpenMP + Exact
Minimal-Hitting-Set Hard-CEGAR CP-SAT for Ramsey R(3,10; 40) (K_3-free, I10=0).

Novel v30 methods (solving v29's tau>4 Hard-CEGAR blocker and adding GPU+GLS):
  Stage 1: Exact Minimum Hitting Set (tau) of the active I10 hypergraph on v29
           best_deg9 (I10=20) & best_unrestricted (I10=17), followed by exact
           tau-vertex Hard-CEGAR CP-SAT with lossless necessary degree bounds
           4 <= deg(v) <= 9 (proving non-trivial cuts instead of v29's 0-cut
           INFEASIBLE_FIXED_I10).
  Stage 2: 12-Thread C++17 OpenMP Guided Local Search (dynamic I10 hyperedge
           weighting + triangle-preserving 2-edge-swap + exact 100-flip
           incremental self-test) from BOTH v29 seeds AND fresh triangle-free starts.
  Stage 3: NVIDIA L4 CUDA batched eigendecomposition for Hoffman spectral bounds.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Tuple

import numpy as np
import ortools
from ortools.sat.python import cp_model

try:
    import torch
except ImportError:
    torch = None

N = 40
ALL_MASK = (1 << N) - 1

SEED_DEG9: List[int] = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
]

SEED_UNRESTRICTED: List[int] = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def enumerate_i10(adj: List[int], limit: int = 100000) -> List[int]:
    non_adj = [((~adj[i]) & ALL_MASK) & ~(1 << i) for i in range(N)]
    out: List[int] = []

    def dfs(cand: int, cur: int, depth: int) -> None:
        if len(out) >= limit:
            return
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
                while m:
                    lsb2 = m & -m
                    m ^= lsb2
                    out.append(cur | lsb | lsb2)
                    if len(out) >= limit:
                        return
            return
        c = cand
        while c:
            if c.bit_count() < need or len(out) >= limit:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], cur | lsb, depth + 1)

    dfs(ALL_MASK, 0, 0)
    return out


def verify_ramsey(adj: List[int]) -> Dict[str, Any]:
    degs = [m.bit_count() for m in adj]
    edges = sum(degs) // 2
    tri = 0
    for i in range(N):
        for j in range(i + 1, N):
            if (adj[i] >> j) & 1:
                tri += ((adj[i] & adj[j]) >> (j + 1)).bit_count()
    i10s = enumerate_i10(adj, limit=200000) if tri == 0 else []
    canon = json.dumps(adj, separators=(",", ":")).encode("utf-8")
    return {
        "ok": (tri == 0),
        "n": N,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": len(i10s) if tri == 0 else None,
        "is_r3_10_40_witness": (tri == 0 and len(i10s) == 0),
        "adj_sha256": hashlib.sha256(canon).hexdigest(),
    }


def exact_min_hitting_set(i10_masks: List[int]) -> Tuple[int, List[int]]:
    if not i10_masks:
        return 0, []
    model = cp_model.CpModel()
    y = [model.NewBoolVar(f"v_{i}") for i in range(N)]
    for m in i10_masks:
        verts = [i for i in range(N) if (m >> i) & 1]
        model.Add(sum(y[v] for v in verts) >= 1)
    freq = [sum(1 for m in i10_masks if (m >> i) & 1) for i in range(N)]
    model.Minimize(sum(y[i] * (1000 - freq[i]) for i in range(N)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 5.0
    st = solver.Solve(model)
    assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    chosen = [i for i in range(N) if solver.Value(y[i]) == 1]
    return len(chosen), chosen


def run_mhs_hard_cegar(adj_seed: List[int], free_verts: List[int], label: str, num_workers: int, max_rounds: int, per_round_s: float) -> Tuple[Dict[str, Any], List[int] | None]:
    t0 = time.time()
    free_set = set(free_verts)
    frozen_adj = [0] * N
    for i in range(N):
        if i not in free_set:
            for j in range(i + 1, N):
                if j not in free_set and ((adj_seed[i] >> j) & 1):
                    frozen_adj[i] |= (1 << j)
                    frozen_adj[j] |= (1 << i)
    frozen_mask = ALL_MASK
    for v in free_set:
        frozen_mask &= ~(1 << v)
    non_adj_f = [((~frozen_adj[i]) & frozen_mask) & ~(1 << i) for i in range(N)]

    def find_one_frozen(cand: int, depth: int) -> bool:
        need = 10 - depth
        if cand.bit_count() < need:
            return False
        if need == 2:
            c2 = cand
            while c2:
                lsb = c2 & -c2
                v = lsb.bit_length() - 1
                c2 ^= lsb
                if (c2 & non_adj_f[v]) != 0:
                    return True
            return False
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            if find_one_frozen(c & non_adj_f[v], depth + 1):
                return True
        return False

    if find_one_frozen(frozen_mask, 0):
        return {
            "label": label,
            "free_vertices": sorted(free_verts),
            "free_count": len(free_verts),
            "status": "INFEASIBLE_FIXED_I10",
            "rounds": 0,
            "total_hard_cuts": 0,
            "elapsed_s": round(time.time() - t0, 3),
        }, None

    model = cp_model.CpModel()
    evar: Dict[Tuple[int, int], cp_model.IntVar] = {}
    for u in range(N):
        for v in range(u + 1, N):
            if (u in free_set) or (v in free_set):
                evar[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")

    def is_edge_fixed(u: int, v: int) -> int:
        a, b = (u, v) if u < v else (v, u)
        return 1 if ((adj_seed[a] >> b) & 1) else 0

    tri_cnt = 0
    for i in range(N):
        for j in range(i + 1, N):
            for k in range(j + 1, N):
                if not ((i in free_set) or (j in free_set) or (k in free_set)):
                    continue
                terms = []
                fixed_ones = 0
                for a, b in ((i, j), (i, k), (j, k)):
                    if (a, b) in evar:
                        terms.append(evar[(a, b)])
                    else:
                        fixed_ones += is_edge_fixed(a, b)
                if fixed_ones == 0 and len(terms) == 3:
                    model.Add(sum(terms) <= 2); tri_cnt += 1
                elif fixed_ones == 1 and len(terms) == 2:
                    model.Add(terms[0] + terms[1] <= 1); tri_cnt += 1
                elif fixed_ones == 2 and len(terms) == 1:
                    model.Add(terms[0] == 0); tri_cnt += 1

    # Lossless necessary degree bounds 4 <= deg(v) <= 9
    for v in range(N):
        var_inc = []
        fix_inc = 0
        for u in range(N):
            if u == v:
                continue
            a, b = (u, v) if u < v else (v, u)
            if (a, b) in evar:
                var_inc.append(evar[(a, b)])
            else:
                fix_inc += is_edge_fixed(a, b)
        if var_inc:
            model.Add(sum(var_inc) + fix_inc <= 9)
            model.Add(sum(var_inc) + fix_inc >= 4)
        else:
            if fix_inc > 9 or fix_inc < 4:
                return {
                    "label": label,
                    "free_vertices": sorted(free_verts),
                    "free_count": len(free_verts),
                    "status": "INFEASIBLE_FIXED_DEG_BOUND",
                    "rounds": 0,
                    "total_hard_cuts": 0,
                    "elapsed_s": round(time.time() - t0, 3),
                }, None

    seen_cuts = set()
    total_cuts = 0
    for m in enumerate_i10(adj_seed, limit=5000):
        seen_cuts.add(m)
        verts = [i for i in range(N) if (m >> i) & 1]
        vars_in_m = []
        for ia in range(10):
            for ib in range(ia + 1, 10):
                pair = (verts[ia], verts[ib])
                if pair in evar:
                    vars_in_m.append(evar[pair])
        model.Add(sum(vars_in_m) >= 1)
        total_cuts += 1

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    best_local_adj = None
    best_local_i10 = 10**9
    final_status = "MAX_ROUNDS"
    last_r = 0

    for r in range(1, max_rounds + 1):
        last_r = r
        solver.parameters.max_time_in_seconds = per_round_s
        st = solver.Solve(model)
        st_name = solver.StatusName(st)
        if st == cp_model.INFEASIBLE:
            final_status = "INFEASIBLE_CERTIFIED"
            break
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            final_status = f"TIMEOUT_{st_name}"
            break
        cand_adj = list(adj_seed)
        for (u, v), var in evar.items():
            if solver.Value(var) == 1:
                cand_adj[u] |= (1 << v)
                cand_adj[v] |= (1 << u)
            else:
                cand_adj[u] &= ~(1 << v)
                cand_adj[v] &= ~(1 << u)
        i10s = enumerate_i10(cand_adj, limit=2000)
        if len(i10s) < best_local_i10:
            best_local_i10 = len(i10s)
            best_local_adj = cand_adj
        if len(i10s) == 0:
            final_status = "WITNESS_FOUND"
            return {
                "label": label,
                "free_vertices": sorted(free_verts),
                "free_count": len(free_verts),
                "free_edge_vars": len(evar),
                "triangle_constraints": tri_cnt,
                "status": final_status,
                "rounds": r,
                "total_hard_cuts": total_cuts,
                "best_i10_seen": 0,
                "elapsed_s": round(time.time() - t0, 3),
            }, cand_adj
        added = 0
        for m in i10s[:250]:
            if m in seen_cuts:
                continue
            seen_cuts.add(m)
            verts = [i for i in range(N) if (m >> i) & 1]
            vars_in_m = []
            for ia in range(10):
                for ib in range(ia + 1, 10):
                    pair = (verts[ia], verts[ib])
                    if pair in evar:
                        vars_in_m.append(evar[pair])
            if not vars_in_m:
                final_status = "INFEASIBLE_CERTIFIED"
                return {
                    "label": label,
                    "free_vertices": sorted(free_verts),
                    "free_count": len(free_verts),
                    "free_edge_vars": len(evar),
                    "triangle_constraints": tri_cnt,
                    "status": final_status,
                    "rounds": r,
                    "total_hard_cuts": total_cuts,
                    "best_i10_seen": best_local_i10,
                    "elapsed_s": round(time.time() - t0, 3),
                }, best_local_adj
            model.Add(sum(vars_in_m) >= 1)
            total_cuts += 1
            added += 1
        if added == 0:
            final_status = "STALLED_NO_NEW_CUTS"
            break

    return {
        "label": label,
        "free_vertices": sorted(free_verts),
        "free_count": len(free_verts),
        "free_edge_vars": len(evar),
        "triangle_constraints": tri_cnt,
        "status": final_status,
        "rounds": last_r,
        "total_hard_cuts": total_cuts,
        "best_i10_seen": best_local_i10 if best_local_i10 < 10**9 else None,
        "elapsed_s": round(time.time() - t0, 3),
    }, best_local_adj


def gpu_spectral_vulnerability(adj_list: List[List[int]]) -> Dict[str, Any]:
    t0 = time.time()
    use_cuda = (torch is not None and torch.cuda.is_available())
    gpu_name = torch.cuda.get_device_name(0) if use_cuda else "cpu_fallback"
    if torch is None:
        return {"cuda_used": False, "gpu_name": "no_torch", "elapsed_s": 0.0, "spectra": []}
    device = torch.device("cuda") if use_cuda else torch.device("cpu")
    mats = np.zeros((len(adj_list), N, N), dtype=np.float32)
    for gi, adj in enumerate(adj_list):
        for i in range(N):
            m = adj[i]
            for j in range(N):
                if (m >> j) & 1:
                    mats[gi, i, j] = 1.0
    t_mats = torch.from_numpy(mats).to(device)
    evals = torch.linalg.eigvalsh(t_mats)
    if use_cuda:
        torch.cuda.synchronize()
    evals_np = evals.detach().cpu().numpy()
    spectra = []
    for gi in range(len(adj_list)):
        lam_min = float(evals_np[gi, 0])
        lam_max = float(evals_np[gi, -1])
        hoffman = round(N * (-lam_min) / (lam_max - lam_min), 4) if (lam_max - lam_min) > 1e-9 else None
        spectra.append({"lam_min": round(lam_min, 5), "lam_max": round(lam_max, 5), "hoffman_bound": hoffman})
    return {"cuda_used": use_cuda, "gpu_name": gpu_name, "elapsed_s": round(time.time() - t0, 4), "spectra": spectra}


CPP_GLS_RAMSEY = r'''
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N = 40;
static constexpr uint64_t ALL_MASK = (1ULL << N) - 1ULL;

static inline int popc(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

struct Graph40 {
    uint64_t adj[N];
    uint64_t non_adj[N];
    int deg[N];

    void init(const uint64_t* a) {
        for (int i = 0; i < N; ++i) {
            adj[i] = a[i];
            non_adj[i] = ((~a[i]) & ALL_MASK) & ~(1ULL << i);
            deg[i] = popc(a[i]);
        }
    }
    inline void flip(int u, int v) {
        uint64_t bu = 1ULL << u, bv = 1ULL << v;
        if (adj[u] & bv) {
            adj[u] ^= bv; adj[v] ^= bu;
            non_adj[u] |= bv; non_adj[v] |= bu;
            deg[u]--; deg[v]--;
        } else {
            adj[u] |= bv; adj[v] |= bu;
            non_adj[u] ^= bv; non_adj[v] ^= bu;
            deg[u]++; deg[v]++;
        }
    }
    inline int tri_delta_add(int u, int v) const { return popc(adj[u] & adj[v]); }
    int count_triangles() const {
        int t = 0;
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                if ((adj[i] >> j) & 1ULL)
                    t += popc((adj[i] & adj[j]) >> (j + 1));
        return t;
    }
    int count_ik(uint64_t cand, int need) const {
        int pc = popc(cand);
        if (pc < need) return 0;
        if (need == 0) return 1;
        if (need == 1) return pc;
        if (need == 2) {
            int cnt = 0;
            uint64_t c = cand;
            while (c) {
                int v = ctz(c); c &= c - 1;
                cnt += popc(c & non_adj[v]);
            }
            return cnt;
        }
        int cnt = 0;
        uint64_t c = cand;
        while (c) {
            if (popc(c) < need) break;
            int v = ctz(c); c &= c - 1;
            cnt += count_ik(c & non_adj[v], need - 1);
        }
        return cnt;
    }
    int count_i10_all() const { return count_ik(ALL_MASK, 10); }
    int i10_delta_pair(int u, int v) const {
        uint64_t cn = non_adj[u] & non_adj[v];
        return count_ik(cn, 8);
    }
    void collect_i10(uint64_t cand, uint64_t cur, int need, std::vector<uint64_t>& out, int lim) const {
        if ((int)out.size() >= lim) return;
        if (popc(cand) < need) return;
        if (need == 2) {
            uint64_t c = cand;
            while (c) {
                int v = ctz(c); c &= c - 1;
                uint64_t m = c & non_adj[v];
                while (m) {
                    int w = ctz(m); m &= m - 1;
                    out.push_back(cur | (1ULL << v) | (1ULL << w));
                    if ((int)out.size() >= lim) return;
                }
            }
            return;
        }
        uint64_t c = cand;
        while (c) {
            if (popc(c) < need || (int)out.size() >= lim) break;
            int v = ctz(c); c &= c - 1;
            collect_i10(c & non_adj[v], cur | (1ULL << v), need - 1, out, lim);
        }
    }
};

int main(int argc, char** argv) {
    double budget_sec = (argc > 1) ? std::atof(argv[1]) : 35.0;
    int nthreads = (argc > 2) ? std::atoi(argv[2]) : omp_get_max_threads();
    omp_set_num_threads(nthreads);

    uint64_t seeds[2][N];
    for (int s = 0; s < 2; ++s)
        for (int i = 0; i < N; ++i)
            std::cin >> seeds[s][i];

    bool self_test_ok = true;
    {
        Graph40 g; g.init(seeds[0]);
        int cur_i10 = g.count_i10_all();
        int cur_tri = g.count_triangles();
        std::mt19937_64 rng(999111ULL);
        for (int k = 0; k < 100; ++k) {
            int u = rng() % N, v = rng() % N;
            if (u == v) { k--; continue; }
            if (u > v) std::swap(u, v);
            bool has = (g.adj[u] >> v) & 1ULL;
            int d_i10 = g.i10_delta_pair(u, v);
            int d_tri = g.tri_delta_add(u, v);
            g.flip(u, v);
            cur_i10 += (has ? d_i10 : -d_i10);
            cur_tri += (has ? -d_tri : d_tri);
            if (cur_i10 != g.count_i10_all() || cur_tri != g.count_triangles()) {
                self_test_ok = false; break;
            }
        }
    }

    auto t_start = std::chrono::steady_clock::now();
    std::atomic<int> global_best_deg9{1000000};
    std::atomic<int> global_best_any{1000000};
    std::atomic<long long> total_evals{0};
    std::atomic<long long> total_gls_updates{0};
    std::atomic<long long> total_2swaps{0};
    uint64_t best_deg9_adj[N], best_any_adj[N];
    memcpy(best_deg9_adj, seeds[0], sizeof(best_deg9_adj));
    memcpy(best_any_adj, seeds[1], sizeof(best_any_adj));
    { Graph40 g0; g0.init(seeds[0]); global_best_deg9.store(g0.count_i10_all()); }
    { Graph40 g1; g1.init(seeds[1]); global_best_any.store(g1.count_i10_all()); }

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026121699ULL + tid * 1000033ULL);
        bool strict_deg9 = (tid % 2 == 0);
        Graph40 g;
        g.init(seeds[tid % 2]);

        if (tid >= 8) {
            uint64_t z[N] = {0};
            g.init(z);
            std::vector<std::pair<int,int>> pairs;
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j)
                    pairs.push_back({i, j});
            std::shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs) {
                if (g.tri_delta_add(u, v) == 0 && (!strict_deg9 || (g.deg[u] < 9 && g.deg[v] < 9))) {
                    g.flip(u, v);
                }
            }
        }

        int cur_i10 = g.count_i10_all();
        int local_best = cur_i10;
        uint64_t local_best_adj[N];
        memcpy(local_best_adj, g.adj, sizeof(local_best_adj));

        int pair_pen[N][N];
        memset(pair_pen, 0, sizeof(pair_pen));
        int tabu[N][N];
        memset(tabu, 0, sizeof(tabu));

        long long evals = 0, gls_upd = 0, swaps2 = 0;
        int stall = 0;
        int iter = 0;
        std::vector<uint64_t> active_i10;
        active_i10.reserve(256);

        while (true) {
            if ((iter & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                if (el >= budget_sec || global_best_any.load() == 0) break;
            }
            iter++;

            int best_type = 0;
            int bu1=-1, bv1=-1, bu2=-1, bv2=-1;
            long long best_score = (1LL << 60);
            int best_di10 = 0;

            active_i10.clear();
            if (cur_i10 > 0 && cur_i10 <= 200) {
                g.collect_i10(ALL_MASK, 0, 10, active_i10, 64);
            }

            int n_cands = 48;
            for (int c = 0; c < n_cands; ++c) {
                int u, v;
                if (!active_i10.empty() && c < 28) {
                    uint64_t m = active_i10[rng() % active_i10.size()];
                    int vs[10], k = 0;
                    while (m) { vs[k++] = ctz(m); m &= m - 1; }
                    int a = rng() % 10, b = (a + 1 + rng() % 9) % 10;
                    u = vs[a]; v = vs[b];
                } else {
                    u = rng() % N; v = rng() % N;
                    if (u == v) continue;
                }
                if (u > v) std::swap(u, v);
                bool has = (g.adj[u] >> v) & 1ULL;
                if (tabu[u][v] > iter) continue;

                if (!has) {
                    if (strict_deg9 && (g.deg[u] >= 9 || g.deg[v] >= 9)) continue;
                    int dt = g.tri_delta_add(u, v);
                    if (dt == 0) {
                        evals++;
                        int di10 = -g.i10_delta_pair(u, v);
                        long long sc = (long long)di10 * 100 - pair_pen[u][v] * 12;
                        if (sc < best_score) {
                            best_score = sc; best_type = 1; bu1 = u; bv1 = v; best_di10 = di10;
                        }
                    } else if (dt == 1) {
                        int w = ctz(g.adj[u] & g.adj[v]);
                        int r_u = (rng() & 1) ? u : v;
                        int a = std::min(r_u, w), b = std::max(r_u, w);
                        if (tabu[a][b] <= iter) {
                            swaps2++;
                            g.flip(a, b);
                            int di10_rm = g.i10_delta_pair(a, b);
                            int di10_add = -g.i10_delta_pair(u, v);
                            g.flip(a, b);
                            evals += 2;
                            int di10 = di10_rm + di10_add;
                            long long sc = (long long)di10 * 100 - pair_pen[u][v] * 12 + pair_pen[a][b] * 6;
                            if (sc < best_score) {
                                best_score = sc; best_type = 2; bu1 = u; bv1 = v; bu2 = a; bv2 = b; best_di10 = di10;
                            }
                        }
                    }
                } else {
                    if (g.deg[u] <= 4 || g.deg[v] <= 4) continue;
                    evals++;
                    int di10 = g.i10_delta_pair(u, v);
                    long long sc = (long long)di10 * 100 + pair_pen[u][v] * 6;
                    if (sc < best_score) {
                        best_score = sc; best_type = 1; bu1 = u; bv1 = v; best_di10 = di10;
                    }
                }
            }

            if (best_type == 1) {
                g.flip(bu1, bv1);
                cur_i10 += best_di10;
                tabu[bu1][bv1] = iter + 6 + (rng() % 6);
            } else if (best_type == 2) {
                g.flip(bu2, bv2);
                g.flip(bu1, bv1);
                cur_i10 += best_di10;
                tabu[bu1][bv1] = iter + 6 + (rng() % 6);
                tabu[bu2][bv2] = iter + 6 + (rng() % 6);
            }

            if (cur_i10 < local_best) {
                local_best = cur_i10;
                memcpy(local_best_adj, g.adj, sizeof(local_best_adj));
                stall = 0;
                int maxd = 0;
                for (int i = 0; i < N; ++i) if (g.deg[i] > maxd) maxd = g.deg[i];
                if (maxd <= 9 && cur_i10 < global_best_deg9.load()) {
                    #pragma omp critical
                    {
                        if (cur_i10 < global_best_deg9.load()) {
                            global_best_deg9.store(cur_i10);
                            memcpy(best_deg9_adj, g.adj, sizeof(best_deg9_adj));
                        }
                    }
                }
                if (cur_i10 < global_best_any.load()) {
                    #pragma omp critical
                    {
                        if (cur_i10 < global_best_any.load()) {
                            global_best_any.store(cur_i10);
                            memcpy(best_any_adj, g.adj, sizeof(best_any_adj));
                        }
                    }
                }
            } else {
                stall++;
                if (stall >= 60) {
                    gls_upd++;
                    active_i10.clear();
                    g.collect_i10(ALL_MASK, 0, 10, active_i10, 64);
                    for (uint64_t m : active_i10) {
                        int vs[10], k = 0;
                        while (m) { vs[k++] = ctz(m); m &= m - 1; }
                        for (int i = 0; i < 10; ++i)
                            for (int j = i + 1; j < 10; ++j)
                                pair_pen[vs[i]][vs[j]] = std::min(pair_pen[vs[i]][vs[j]] + 1, 40);
                    }
                    for (int rk = 0; rk < 3; ++rk) {
                        int u = rng() % N;
                        if (g.adj[u]) {
                            int v = ctz(g.adj[u]);
                            if (u > v) std::swap(u, v);
                            g.flip(u, v);
                        }
                    }
                    cur_i10 = g.count_i10_all();
                    stall = 0;
                }
            }
        }
        total_evals.fetch_add(evals);
        total_gls_updates.fetch_add(gls_upd);
        total_2swaps.fetch_add(swaps2);
    }

    std::cout << "SELF_TEST " << (self_test_ok ? 1 : 0) << "\n";
    std::cout << "STATS " << total_evals.load() << " " << total_gls_updates.load() << " " << total_2swaps.load() << " " << global_best_deg9.load() << " " << global_best_any.load() << "\n";
    std::cout << "DEG9_ADJ";
    for (int i = 0; i < N; ++i) std::cout << " " << best_deg9_adj[i];
    std::cout << "\nANY_ADJ";
    for (int i = 0; i < N; ++i) std::cout << " " << best_any_adj[i];
    std::cout << "\n";
    return 0;
}
'''


def stage2_cpp_gls_ramsey(seed_deg9: List[int], seed_any: List[int], smoke: bool, num_workers: int) -> Dict[str, Any]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = pathlib.Path(td) / "gls_ramsey.cpp"
        bin_path = pathlib.Path(td) / "gls_ramsey"
        cpp_path.write_text(CPP_GLS_RAMSEY, encoding="utf-8")
        subprocess.run(["g++", "-O3", "-fopenmp", "-std=c++17", str(cpp_path), "-o", str(bin_path)], check=True)
        budget = 3.0 if smoke else 40.0
        stdin_txt = " ".join(map(str, seed_deg9)) + "\n" + " ".join(map(str, seed_any)) + "\n"
        proc = subprocess.run([str(bin_path), str(budget), str(num_workers)], input=stdin_txt, capture_output=True, text=True, check=True)
        out = proc.stdout

    st_ok = False
    evals = gls_upd = swaps2 = best_d9 = best_any = 0
    d9_adj = list(seed_deg9)
    any_adj = list(seed_any)
    for line in out.splitlines():
        parts = line.strip().split()
        if not parts:
            continue
        if parts[0] == "SELF_TEST":
            st_ok = (parts[1] == "1")
        elif parts[0] == "STATS":
            evals, gls_upd, swaps2, best_d9, best_any = map(int, parts[1:6])
        elif parts[0] == "DEG9_ADJ":
            d9_adj = [int(x) for x in parts[1:]]
        elif parts[0] == "ANY_ADJ":
            any_adj = [int(x) for x in parts[1:]]

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "self_test_100_i10_tri_passed": st_ok,
        "threads": num_workers,
        "evaluations": evals,
        "gls_penalty_updates": gls_upd,
        "triangle_preserving_2swaps": swaps2,
        "best_deg9_i10": best_d9,
        "best_any_i10": best_any,
        "best_deg9_adj": d9_adj,
        "best_any_adj": any_adj,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_known_args()[0]

    t_all = time.time()
    cpu_cnt = os.cpu_count() or 4
    num_workers = min(cpu_cnt, 12)

    t1 = time.time()
    i10_d9 = enumerate_i10(SEED_DEG9)
    i10_any = enumerate_i10(SEED_UNRESTRICTED)
    tau_d9, mhs_d9 = exact_min_hitting_set(i10_d9)
    tau_any, mhs_any = exact_min_hitting_set(i10_any)

    max_r = 4 if args.smoke else 25
    per_r = 1.5 if args.smoke else 4.0
    cegar_runs = []
    witness_adj = None
    best_d9 = list(SEED_DEG9)
    best_any = list(SEED_UNRESTRICTED)

    for lbl, seed_g, mhs in [
        (f"mhs_deg9_tau{tau_d9}", SEED_DEG9, mhs_d9),
        (f"mhs_unrestricted_tau{tau_any}", SEED_UNRESTRICTED, mhs_any),
    ]:
        rec, cand_adj = run_mhs_hard_cegar(seed_g, mhs, lbl, num_workers, max_r, per_r)
        cegar_runs.append(rec)
        if cand_adj is not None:
            v = verify_ramsey(cand_adj)
            if v["ok"] and v["exact_I10"] == 0:
                witness_adj = cand_adj
                best_d9 = cand_adj
                best_any = cand_adj
            elif v["ok"] and v["exact_I10"] is not None:
                if v["max_deg"] <= 9 and v["exact_I10"] < verify_ramsey(best_d9)["exact_I10"]:
                    best_d9 = cand_adj
                if v["exact_I10"] < verify_ramsey(best_any)["exact_I10"]:
                    best_any = cand_adj

    stage1_out = {
        "elapsed_s": round(time.time() - t1, 3),
        "seed_deg9_exact_tau": tau_d9,
        "seed_deg9_mhs_vertices": mhs_d9,
        "seed_unrestricted_exact_tau": tau_any,
        "seed_unrestricted_mhs_vertices": mhs_any,
        "runs": cegar_runs,
        "witness_found": (witness_adj is not None),
    }

    s2 = stage2_cpp_gls_ramsey(best_d9, best_any, args.smoke, num_workers)
    v_s2_d9 = verify_ramsey(s2["best_deg9_adj"])
    if v_s2_d9["ok"] and v_s2_d9["max_deg"] <= 9 and v_s2_d9["exact_I10"] < verify_ramsey(best_d9)["exact_I10"]:
        best_d9 = s2["best_deg9_adj"]
    v_s2_any = verify_ramsey(s2["best_any_adj"])
    if v_s2_any["ok"] and v_s2_any["exact_I10"] < verify_ramsey(best_any)["exact_I10"]:
        best_any = s2["best_any_adj"]

    gpu_spec = gpu_spectral_vulnerability([best_d9, best_any])

    ver_d9 = verify_ramsey(best_d9)
    ver_any = verify_ramsey(best_any)
    target_ok = bool(ver_d9["is_r3_10_40_witness"] or ver_any["is_r3_10_40_witness"])

    s2_out = {k: v for k, v in s2.items() if k not in ("best_deg9_adj", "best_any_adj")}
    result = {
        "paket_kodu": "STRAT-892B580800",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v30",
        "smoke_mode": bool(args.smoke),
        "target_r3_10_40_verified": target_ok,
        "status": "DOGRULANDI" if target_ok else "DOGRULANMADI",
        "oeis_notes": {
            "A000791": "Ramsey numbers R(3,n): 1, 3, 6, 9, 14, 18, 23, 28, 36, ... (R(3,10) in {40, 41}; Angeltveit EJC 32(4) 2025 proved R(3,10) <= 41)."
        },
        "environment": {
            "python": sys.version.split()[0],
            "cpu_count": cpu_cnt,
            "num_workers": num_workers,
            "ortools_version": ortools.__version__,
            "cuda_available": gpu_spec["cuda_used"],
            "gpu_name": gpu_spec["gpu_name"],
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_exact_mhs_hard_cegar_cpsat": stage1_out,
        "stage2_cpp_gls_2swap_search": s2_out,
        "stage3_gpu_spectral_bounds": gpu_spec,
        "best_deg9_verification": ver_d9,
        "best_deg9_adj_masks": best_d9,
        "best_unrestricted_verification": ver_any,
        "best_unrestricted_adj_masks": best_any,
    }
    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
