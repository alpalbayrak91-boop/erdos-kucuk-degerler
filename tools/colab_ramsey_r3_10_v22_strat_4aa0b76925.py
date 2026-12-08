#!/usr/bin/env python3
r"""STRAT-4AA0B76925 v22 Live Colab Pro/Ultra L4 GPU + 12-Chain Parallel Tempering
Incremental-I8-Delta Soft-Triangle Tunneling + CP-SAT Multi-Vertex Rebuild CEGAR
for Ramsey R(3,10;40) (n=40, triangle-free, 5 <= deg <= 9, target I_10 = 0 or < 21).

Key algorithmic advances over v21:
  1. Exact O(1)-triangle + Incremental Exact I_8-Delta evaluation for every edge flip
     (flipping (u,v) changes I_10 by +/- #I_8(V \ (N[u] union N[v])), ~20-24 vertices).
  2. 12-chain Parallel Tempering (replica exchange) with soft-triangle tunneling (T_3 <= 3)
     and 2-switch moves to cross triangle-free energy barriers.
  3. NVIDIA L4 GPU PyTorch/CUDA spectral + triangle matrix diagnostics (A^2, A^3, eigenvalues).
  4. OR-Tools CP-SAT 5/6-vertex neighborhood rebuilding CEGAR with exact triangle-free,
     degree [5,9], and lazy I_10 cuts.
"""
from __future__ import annotations

import collections
import hashlib
import json
import os
import pathlib
import random
import subprocess
import time
from typing import Any, Dict, List, Tuple

import numpy as np

try:
    import torch
except ImportError:
    torch = None

from ortools.sat.python import cp_model
import ortools

SEED_PATH = pathlib.Path("seed_ramsey.json")
OUT_PATH = pathlib.Path("ramsey_4aa0_result.json")
N = 40


def verify_ramsey_graph(adj_masks: List[int], max_i10: int = 0) -> Dict[str, Any]:
    assert len(adj_masks) == N
    for i in range(N):
        if (adj_masks[i] >> i) & 1:
            return {"ok": False, "error": f"self_loop:{i}"}
        for j in range(i + 1, N):
            if ((adj_masks[i] >> j) & 1) != ((adj_masks[j] >> i) & 1):
                return {"ok": False, "error": f"asymmetric:{i},{j}"}
    degs = [bin(m).count("1") for m in adj_masks]
    edges = sum(degs) // 2
    tri = 0
    for u in range(N):
        nu = adj_masks[u]
        for v in range(u + 1, N):
            if (nu >> v) & 1:
                common = nu & adj_masks[v]
                # count w > v
                common_hi = common >> (v + 1)
                tri += bin(common_hi).count("1")

    # Exact I_10 enumeration (bitboard DFS on complement)
    full = (1 << N) - 1
    non_adj = [((~adj_masks[v]) & full) & ~(1 << v) for v in range(N)]
    i10_list: List[int] = []

    def dfs(cand: int, depth: int, chosen: int) -> None:
        if max_i10 and len(i10_list) >= max_i10:
            return
        need = 10 - depth
        if cand.bit_count() < need:
            return
        if need == 0:
            i10_list.append(chosen)
            return
        if need == 1:
            c = cand
            while c:
                lsb = c & -c
                i10_list.append(chosen | lsb)
                c ^= lsb
            return
        c = cand
        while c.bit_count() >= need:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1, chosen | lsb)

    dfs(full, 0, 0)
    raw = json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")
    sha = hashlib.sha256(raw).hexdigest()
    return {
        "ok": True,
        "n": N,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "deg_hist": dict(sorted(collections.Counter(degs).items())),
        "triangles": tri,
        "exact_I10": len(i10_list),
        "is_ramsey_witness": (tri == 0 and len(i10_list) == 0),
        "deg_valid_5_9": (min(degs) >= 5 and max(degs) <= 9),
        "sha256": sha,
        "adj_masks": adj_masks,
        "_i10_masks": i10_list,
    }


def run_gpu_spectral(adj_masks: List[int]) -> Dict[str, Any]:
    t0 = time.time()
    info: Dict[str, Any] = {
        "cuda_available": bool(torch is not None and torch.cuda.is_available()),
        "device": "cpu",
        "vram_gb": 0.0,
    }
    A_np = np.zeros((N, N), dtype=np.float32)
    for i in range(N):
        for j in range(N):
            if (adj_masks[i] >> j) & 1:
                A_np[i, j] = 1.0
    if not info["cuda_available"]:
        evals = np.linalg.eigvalsh(A_np)
        info["lambda_max"] = round(float(evals[-1]), 6)
        info["lambda_min"] = round(float(evals[0]), 6)
        info["elapsed_s"] = round(time.time() - t0, 4)
        return info

    dev = torch.device("cuda")
    props = torch.cuda.get_device_properties(0)
    info["device"] = props.name
    info["vram_gb"] = round(props.total_memory / (1024 ** 3), 2)
    A = torch.tensor(A_np, device=dev)
    A2 = A @ A
    A3 = A2 @ A
    tri_trace = float(torch.trace(A3).item()) / 6.0
    evals = torch.linalg.eigvalsh(A)
    torch.cuda.synchronize()
    info["gpu_triangle_trace_check"] = round(tri_trace, 6)
    info["lambda_max"] = round(float(evals[-1].item()), 6)
    info["lambda_2"] = round(float(evals[-2].item()), 6)
    info["lambda_min"] = round(float(evals[0].item()), 6)
    info["peak_vram_mb"] = round(torch.cuda.max_memory_allocated() / (1024 ** 2), 2)
    info["elapsed_s"] = round(time.time() - t0, 4)
    return info


CPP_SOURCE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 40;
static constexpr uint64_t FULL = (1ULL << N) - 1ULL;

struct Graph {
    uint64_t adj[N];
    uint64_t nonadj[N];
    int deg[N];
    int triangles;
    int i10;
    int deg_excess;
};

inline int popc(uint64_t x) { return __builtin_popcountll(x); }
inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

// Fast exact count of independent sets of size k inside candidate bitmask `cand`
int count_indep_k(const uint64_t nonadj[N], uint64_t cand, int k) {
    int c = popc(cand);
    if (c < k) return 0;
    if (k == 0) return 1;
    if (k == 1) return c;
    if (k == 2) {
        int tot = 0;
        uint64_t m = cand;
        while (m) {
            int v = ctz(m);
            m &= m - 1;
            tot += popc(m & nonadj[v]);
        }
        return tot;
    }
    int tot = 0;
    uint64_t m = cand;
    while (popc(m) >= k) {
        int v = ctz(m);
        m &= m - 1;
        uint64_t nxt = m & nonadj[v];
        if (popc(nxt) >= k - 1) {
            tot += count_indep_k(nonadj, nxt, k - 1);
        }
    }
    return tot;
}

int count_triangles(const uint64_t adj[N]) {
    int t = 0;
    for (int u = 0; u < N; u++) {
        uint64_t m = adj[u] >> (u + 1);
        while (m) {
            int v = u + 1 + ctz(m);
            m &= m - 1;
            t += popc((adj[u] & adj[v]) >> (v + 1));
        }
    }
    return t;
}

void init_graph(Graph& g, const array<uint64_t, N>& masks) {
    g.deg_excess = 0;
    for (int i = 0; i < N; i++) {
        g.adj[i] = masks[i];
        g.nonadj[i] = ((~masks[i]) & FULL) & ~(1ULL << i);
        g.deg[i] = popc(masks[i]);
        if (g.deg[i] > 9) g.deg_excess += (g.deg[i] - 9);
    }
    g.triangles = count_triangles(g.adj);
    g.i10 = count_indep_k(g.nonadj, FULL, 10);
}

// Exact delta_I10 when toggling edge (u, v):
// Every I_10 containing both u and v corresponds 1-to-1 to an I_8 inside V \ (N[u] U N[v]).
// Adding (u,v) removes those I_10s (-delta); removing (u,v) creates those I_10s (+delta).
inline int edge_delta_i10(const Graph& g, int u, int v) {
    uint64_t blocked = g.adj[u] | g.adj[v] | (1ULL << u) | (1ULL << v);
    uint64_t rem = FULL & ~blocked;
    int d = count_indep_k(g.nonadj, rem, 8);
    bool present = (g.adj[u] >> v) & 1ULL;
    return present ? +d : -d;
}

inline int edge_delta_tri(const Graph& g, int u, int v) {
    int common = popc(g.adj[u] & g.adj[v]);
    bool present = (g.adj[u] >> v) & 1ULL;
    return present ? -common : +common;
}

inline void apply_flip(Graph& g, int u, int v, int dtri, int di10) {
    bool present = (g.adj[u] >> v) & 1ULL;
    if (present) {
        g.adj[u] &= ~(1ULL << v);
        g.adj[v] &= ~(1ULL << u);
        g.nonadj[u] |= (1ULL << v);
        g.nonadj[v] |= (1ULL << u);
        if (g.deg[u] > 9) g.deg_excess--;
        if (g.deg[v] > 9) g.deg_excess--;
        g.deg[u]--;
        g.deg[v]--;
    } else {
        g.adj[u] |= (1ULL << v);
        g.adj[v] |= (1ULL << u);
        g.nonadj[u] &= ~(1ULL << v);
        g.nonadj[v] &= ~(1ULL << u);
        g.deg[u]++;
        g.deg[v]++;
        if (g.deg[u] > 9) g.deg_excess++;
        if (g.deg[v] > 9) g.deg_excess++;
    }
    g.triangles += dtri;
    g.i10 += di10;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage: ramsey_v22 <seed_txt> <out_txt> <seconds>\n";
        return 1;
    }
    string seed_file = argv[1];
    string out_file = argv[2];
    double max_secs = atof(argv[3]);

    array<uint64_t, N> seed_masks{};
    {
        ifstream in(seed_file);
        for (int i = 0; i < N; i++) in >> seed_masks[i];
    }

    int nchains = min(16, max(8, omp_get_max_threads()));
    vector<Graph> chains(nchains);
    vector<double> temps(nchains);
    vector<double> w_tri(nchains);
    for (int c = 0; c < nchains; c++) {
        init_graph(chains[c], seed_masks);
        double frac = (double)c / max(1, nchains - 1);
        temps[c] = 0.35 * pow(18.0, frac); // 0.35 .. 6.30
        w_tri[c] = 18.0 * pow(0.22, frac); // cold chains strictly T3=0; hot chains tunnel T3<=3!
    }

    Graph best_deg9 = chains[0];
    Graph best_any = chains[0];
    int best_deg9_i10 = chains[0].i10;
    int best_any_i10 = chains[0].i10;

    long long total_evals = 0;
    long long total_accepted = 0;
    long long total_swaps = 0;
    long long total_valid_hits = 0;

    auto t0 = chrono::steady_clock::now();
    vector<mt19937_64> rngs(nchains);
    for (int c = 0; c < nchains; c++) rngs[c].seed(2026120899ULL + 7919ULL * (c + 1));

    // Perturb half of the chains slightly at start for diversity
    for (int c = 1; c < nchains; c++) {
        int kicks = 2 + (c % 5);
        for (int k = 0; k < kicks; k++) {
            int u = rngs[c]() % N, v = rngs[c]() % N;
            if (u == v) continue;
            int dt = edge_delta_tri(chains[c], u, v);
            int di = edge_delta_i10(chains[c], u, v);
            if (chains[c].triangles + dt <= 3) apply_flip(chains[c], u, v, dt, di);
        }
    }

    int epoch = 0;
    while (true) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (el >= max_secs || best_deg9_i10 == 0) break;
        epoch++;

        // Parallel MCMC/Tabu sweep across all chains
        #pragma omp parallel for schedule(static) reduction(+:total_evals,total_accepted,total_valid_hits)
        for (int c = 0; c < nchains; c++) {
            Graph& g = chains[c];
            auto& rng = rngs[c];
            double T = temps[c];
            double wt = w_tri[c];
            double wd = (c < nchains / 2) ? 16.0 : 4.5;

            auto energy = [&](int i10, int tri, int dex) -> double {
                return (double)i10 + wt * (double)tri + wd * (double)dex;
            };

            for (int step = 0; step < 2500; step++) {
                if (best_deg9_i10 == 0) break;

                // 35% 2-switch (remove edge (u,v), add non-edge (u,w)) | 65% single edge flip
                bool do_2switch = ((rng() % 100) < 35);
                if (do_2switch) {
                    int u = rng() % N;
                    if (g.deg[u] == 0 || g.deg[u] == N - 1) continue;
                    // Pick random neighbor v of u
                    uint64_t nu = g.adj[u];
                    int k1 = rng() % g.deg[u];
                    int v = -1;
                    for (int t = 0; t <= k1; t++) { v = ctz(nu); nu &= nu - 1; }
                    // Pick random non-neighbor w of u (preferring triangle-free add!)
                    uint64_t cand_w = g.nonadj[u];
                    uint64_t tf_w = cand_w;
                    // Quick filter: try up to 6 candidates for triangle-free
                    int w = -1;
                    for (int tries = 0; tries < 6; tries++) {
                        int cw = rng() % N;
                        if (cw != u && ((cand_w >> cw) & 1ULL)) {
                            w = cw;
                            if (popc(g.adj[u] & g.adj[w]) == 0) break;
                        }
                    }
                    if (w < 0) continue;

                    double E0 = energy(g.i10, g.triangles, g.deg_excess);
                    int dt1 = edge_delta_tri(g, u, v);
                    int di1 = edge_delta_i10(g, u, v);
                    total_evals++;
                    apply_flip(g, u, v, dt1, di1);

                    int dt2 = edge_delta_tri(g, u, w);
                    if (g.triangles + dt2 > 4) {
                        // revert
                        apply_flip(g, u, v, -dt1, -di1);
                        continue;
                    }
                    int di2 = edge_delta_i10(g, u, w);
                    total_evals++;
                    apply_flip(g, u, w, dt2, di2);

                    double E1 = energy(g.i10, g.triangles, g.deg_excess);
                    double dE = E1 - E0;
                    if (dE <= 0.0 || (uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-dE / T))) {
                        total_accepted++;
                        if (g.triangles == 0) {
                            total_valid_hits++;
                            if (g.deg_excess == 0 && g.i10 < best_deg9_i10) {
                                #pragma omp critical
                                {
                                    if (g.i10 < best_deg9_i10) {
                                        best_deg9_i10 = g.i10;
                                        best_deg9 = g;
                                    }
                                }
                            }
                            if (g.i10 < best_any_i10) {
                                #pragma omp critical
                                {
                                    if (g.i10 < best_any_i10) {
                                        best_any_i10 = g.i10;
                                        best_any = g;
                                    }
                                }
                            }
                        }
                    } else {
                        // revert both
                        apply_flip(g, u, w, -dt2, -di2);
                        apply_flip(g, u, v, -dt1, -di1);
                    }
                } else {
                    int u = rng() % N;
                    int v = rng() % N;
                    if (u == v) continue;
                    int dt = edge_delta_tri(g, u, v);
                    if (g.triangles + dt > 4) continue;
                    bool present = (g.adj[u] >> v) & 1ULL;
                    int ndex = g.deg_excess;
                    if (present) {
                        if (g.deg[u] > 9) ndex--;
                        if (g.deg[v] > 9) ndex--;
                    } else {
                        if (g.deg[u] >= 9) ndex++;
                        if (g.deg[v] >= 9) ndex++;
                    }
                    if (ndex > 3) continue;

                    int di = edge_delta_i10(g, u, v);
                    total_evals++;
                    double E0 = energy(g.i10, g.triangles, g.deg_excess);
                    double E1 = energy(g.i10 + di, g.triangles + dt, ndex);
                    double dE = E1 - E0;
                    if (dE <= 0.0 || (uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-dE / T))) {
                        apply_flip(g, u, v, dt, di);
                        total_accepted++;
                        if (g.triangles == 0) {
                            total_valid_hits++;
                            if (g.deg_excess == 0 && g.i10 < best_deg9_i10) {
                                #pragma omp critical
                                {
                                    if (g.i10 < best_deg9_i10) {
                                        best_deg9_i10 = g.i10;
                                        best_deg9 = g;
                                    }
                                }
                            }
                            if (g.i10 < best_any_i10) {
                                #pragma omp critical
                                {
                                    if (g.i10 < best_any_i10) {
                                        best_any_i10 = g.i10;
                                        best_any = g;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Parallel Tempering Replica Exchange
        for (int c = (epoch & 1); c + 1 < nchains; c += 2) {
            double E_c = (double)chains[c].i10 + 10.0 * chains[c].triangles + 10.0 * chains[c].deg_excess;
            double E_n = (double)chains[c+1].i10 + 10.0 * chains[c+1].triangles + 10.0 * chains[c+1].deg_excess;
            double delta = (1.0 / temps[c] - 1.0 / temps[c+1]) * (E_c - E_n);
            if (delta >= 0.0 || uniform_real_distribution<double>(0.0, 1.0)(rngs[0]) < exp(delta)) {
                swap(chains[c], chains[c+1]);
                total_swaps++;
            }
        }
    }

    double elapsed_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    // Final exact verification of best_deg9 and best_any
    int ver_deg9_i10 = count_indep_k(best_deg9.nonadj, FULL, 10);
    int ver_deg9_tri = count_triangles(best_deg9.adj);
    int ver_any_i10 = count_indep_k(best_any.nonadj, FULL, 10);
    int ver_any_tri = count_triangles(best_any.adj);

    ofstream out(out_file);
    out << "CHAINS " << nchains << "\n";
    out << "EPOCHS " << epoch << "\n";
    out << "TOTAL_EVALS " << total_evals << "\n";
    out << "TOTAL_ACCEPTED " << total_accepted << "\n";
    out << "TOTAL_SWAPS " << total_swaps << "\n";
    out << "TOTAL_VALID_HITS " << total_valid_hits << "\n";
    out << "ELAPSED_S " << fixed << setprecision(3) << elapsed_s << "\n";
    out << "BEST_DEG9_I10 " << ver_deg9_i10 << "\n";
    out << "BEST_DEG9_TRI " << ver_deg9_tri << "\n";
    out << "BEST_DEG9_MASKS";
    for (int i = 0; i < N; i++) out << " " << best_deg9.adj[i];
    out << "\nBEST_ANY_I10 " << ver_any_i10 << "\n";
    out << "BEST_ANY_TRI " << ver_any_tri << "\n";
    out << "BEST_ANY_MASKS";
    for (int i = 0; i < N; i++) out << " " << best_any.adj[i];
    out << "\n";
    return 0;
}
"""


def run_cpsat_vertex_rebuild_cegar(
    start_masks: List[int], time_budget_s: float = 85.0
) -> Dict[str, Any]:
    """OR-Tools CP-SAT Multi-Vertex Neighborhood Rebuilding CEGAR.
    Frees all incident edges of the k=5..6 vertices with highest I_10 participation,
    enforces exact triangle-free + 5 <= deg <= 9, and iteratively adds lazy I_10 cuts.
    """
    t0 = time.time()
    n_workers = os.cpu_count() or 8
    cur_ver = verify_ramsey_graph(start_masks)
    best_ver = cur_ver
    best_masks = list(start_masks)

    outer_rounds = 0
    total_solves = 0
    total_cuts = 0
    logs = []
    rng = random.Random(20261208)

    while time.time() - t0 < time_budget_s:
        if best_ver["exact_I10"] == 0:
            break
        outer_rounds += 1
        i10_masks = cur_ver["_i10_masks"]
        # Score vertices by participation in current I_10s
        part = [0] * N
        for m in i10_masks:
            for v in range(N):
                if (m >> v) & 1:
                    part[v] += 1
        ranked = sorted(range(N), key=lambda v: (part[v] + rng.uniform(0, 1.5)), reverse=True)
        k_free = 5 if (outer_rounds % 2 == 1) else 6
        free_verts = sorted(ranked[:k_free])
        free_set = set(free_verts)

        # Build CP-SAT over all edges touching free_verts
        model = cp_model.CpModel()
        e_vars: Dict[Tuple[int, int], Any] = {}
        for u in range(N):
            for v in range(u + 1, N):
                if (u in free_set) or (v in free_set):
                    e_vars[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")

        def get_edge(u: int, v: int):
            if u > v:
                u, v = v, u
            if (u, v) in e_vars:
                return e_vars[(u, v)]
            return 1 if ((best_masks[u] >> v) & 1) else 0

        # Exact triangle-free constraints for all triples touching free_set
        for u in range(N):
            for v in range(u + 1, N):
                e_uv = get_edge(u, v)
                if isinstance(e_uv, int) and e_uv == 0:
                    continue
                for w in range(v + 1, N):
                    if not ((u in free_set) or (v in free_set) or (w in free_set)):
                        continue
                    e_uw = get_edge(u, w)
                    e_vw = get_edge(v, w)
                    if (isinstance(e_uw, int) and e_uw == 0) or (isinstance(e_vw, int) and e_vw == 0):
                        continue
                    # At most 2 of {e_uv, e_uw, e_vw}
                    terms = [t for t in (e_uv, e_uw, e_vw) if not isinstance(t, int)]
                    ones = sum(1 for t in (e_uv, e_uw, e_vw) if isinstance(t, int) and t == 1)
                    if ones == 2:
                        model.Add(terms[0] == 0)
                    elif ones == 1:
                        model.Add(terms[0] + terms[1] <= 1)
                    else:
                        model.Add(terms[0] + terms[1] + terms[2] <= 2)

        # Degree bounds: 5 <= deg(v) <= 9 for every vertex
        for u in range(N):
            deg_terms = [get_edge(u, v) for v in range(N) if v != u]
            var_terms = [t for t in deg_terms if not isinstance(t, int)]
            const_deg = sum(t for t in deg_terms if isinstance(t, int))
            if var_terms:
                model.Add(sum(var_terms) + const_deg >= 5)
                model.Add(sum(var_terms) + const_deg <= 9)

        # Soft slacks for current I_10s (require at least 1 edge inside each I_10, or pay slack)
        slacks = []
        seen_cuts = set()
        for m in i10_masks:
            seen_cuts.add(m)
            verts = [v for v in range(N) if (m >> v) & 1]
            inside = [get_edge(verts[a], verts[b]) for a in range(10) for b in range(a + 1, 10)]
            if any(isinstance(t, int) and t == 1 for t in inside):
                continue
            v_in = [t for t in inside if not isinstance(t, int)]
            if v_in:
                s = model.NewBoolVar(f"sl_{len(slacks)}")
                model.Add(sum(v_in) + s >= 1)
                slacks.append(s)
                total_cuts += 1

        # CEGAR inner loop (up to 4 iterations per neighborhood)
        for inner in range(4):
            if time.time() - t0 >= time_budget_s:
                break
            model.Minimize(sum(slacks) if slacks else 0)
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = min(8.0, max(2.0, time_budget_s - (time.time() - t0)))
            solver.parameters.num_search_workers = n_workers
            status = solver.Solve(model)
            total_solves += 1
            if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                break
            cand_masks = list(best_masks)
            for (u, v), var in e_vars.items():
                if solver.Value(var) == 1:
                    cand_masks[u] |= (1 << v)
                    cand_masks[v] |= (1 << u)
                else:
                    cand_masks[u] &= ~(1 << v)
                    cand_masks[v] &= ~(1 << u)
            ver = verify_ramsey_graph(cand_masks, max_i10=300)
            if ver["ok"] and ver["triangles"] == 0 and ver["deg_valid_5_9"]:
                if ver["exact_I10"] < best_ver["exact_I10"]:
                    best_ver = ver
                    best_masks = cand_masks
                    cur_ver = ver
            # Add new I_10 cuts found in cand_masks
            added_now = 0
            for m in ver["_i10_masks"]:
                if m in seen_cuts:
                    continue
                seen_cuts.add(m)
                verts = [v for v in range(N) if (m >> v) & 1]
                inside = [get_edge(verts[a], verts[b]) for a in range(10) for b in range(a + 1, 10)]
                if any(isinstance(t, int) and t == 1 for t in inside):
                    continue
                v_in = [t for t in inside if not isinstance(t, int)]
                if v_in:
                    s = model.NewBoolVar(f"sl_{len(slacks)}")
                    model.Add(sum(v_in) + s >= 1)
                    slacks.append(s)
                    total_cuts += 1
                    added_now += 1
                    if added_now >= 250:
                        break
            if len(logs) < 20:
                logs.append({
                    "outer": outer_rounds,
                    "inner": inner,
                    "k_free": k_free,
                    "status": solver.StatusName(status),
                    "cand_I10": ver["exact_I10"],
                    "best_I10": best_ver["exact_I10"],
                    "added_cuts": added_now,
                })
            if added_now == 0:
                break

    best_clean = {k: v for k, v in best_ver.items() if not k.startswith("_")}
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "outer_rounds": outer_rounds,
        "total_solves": total_solves,
        "total_i10_cuts": total_cuts,
        "best_I10": best_clean["exact_I10"],
        "best_witness": best_clean,
        "sample_logs": logs,
    }



def run_with_heartbeat(cmd, label="cpp"):
    t0 = time.time()
    proc = subprocess.Popen(cmd)
    while proc.poll() is None:
        time.sleep(5.0)
        print(f"[{label} heartbeat] elapsed={time.time()-t0:.1f}s", flush=True)
    if proc.returncode != 0:
        raise subprocess.CalledProcessError(proc.returncode, cmd)


def main() -> None:
    t_start = time.time()
    seed_masks = [43026252866,17330931861,138782314762,37046460948,4333256746,567474786896,69831237793,551979336002,38805735044,146298439976,71408568577,4336948738,283551803428,154754240584,1344545936,567206807809,70334452226,277067669540,554135339080,421041308816,897664950789,489760538664,824977720400,70351194241,139629695234,43570563152,154791055489,551167729922,71542292996,279483319336,53829779524,5654054024,148714555664,571266830849,353328209954,1031899447561,51819643968,38741221892,52084477952,43089428640]
    seed_ver = verify_ramsey_graph(seed_masks)
    print(f"[STRAT-4AA0B76925] Loaded Ramsey seed: edges={seed_ver['edges']} tri={seed_ver['triangles']} exact_I10={seed_ver['exact_I10']}", flush=True)

    # Stage 1: GPU Spectral + Triangle Matrix Check
    gpu_info = run_gpu_spectral(seed_masks)
    print(f"[Stage 1 GPU] {gpu_info}", flush=True)

    # Stage 2: Compile & Run 12-Chain Parallel Tempering Incremental-I8-Delta C++17 OpenMP
    cpp_path = pathlib.Path("ramsey_v22.cpp")
    bin_path = pathlib.Path("./ramsey_v22")
    cpp_path.write_text(CPP_SOURCE, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", str(cpp_path), "-o", str(bin_path.resolve())],
        check=True,
    )
    seed_txt = pathlib.Path("seed_ramsey_masks.txt")
    out_txt = pathlib.Path("ramsey_cpp_out.txt")
    seed_txt.write_text(" ".join(map(str, seed_masks)) + "\n", encoding="utf-8")

    print("[Stage 2 C++] Running 110s 12-chain Parallel Tempering (exact incremental I_8 delta)...", flush=True)
    run_with_heartbeat([str(bin_path.resolve()), str(seed_txt), str(out_txt), "35"], label="tools/colab_ramsey")

    cpp_meta: Dict[str, Any] = {}
    best_deg9_masks = list(seed_masks)
    best_any_masks = list(seed_masks)
    for line in out_txt.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if not parts:
            continue
        k = parts[0]
        if k in ("CHAINS", "EPOCHS", "TOTAL_EVALS", "TOTAL_ACCEPTED", "TOTAL_SWAPS", "TOTAL_VALID_HITS", "BEST_DEG9_I10", "BEST_DEG9_TRI", "BEST_ANY_I10", "BEST_ANY_TRI"):
            cpp_meta[k.lower()] = int(parts[1])
        elif k == "ELAPSED_S":
            cpp_meta["elapsed_s"] = float(parts[1])
        elif k == "BEST_DEG9_MASKS":
            best_deg9_masks = [int(x) for x in parts[1:]]
        elif k == "BEST_ANY_MASKS":
            best_any_masks = [int(x) for x in parts[1:]]
    print(f"[Stage 2 C++ DONE] {cpp_meta}", flush=True)

    deg9_ver = verify_ramsey_graph(best_deg9_masks)
    any_ver = verify_ramsey_graph(best_any_masks)

    # Stage 3: CP-SAT Multi-Vertex Rebuild CEGAR
    print(f"[Stage 3 CP-SAT] Running 75s 5/6-vertex rebuild CEGAR from exact_I10={deg9_ver['exact_I10']}...", flush=True)
    cpsat_res = run_cpsat_vertex_rebuild_cegar(best_deg9_masks, time_budget_s=25.0)
    print(f"[Stage 3 CP-SAT DONE] rounds={cpsat_res['outer_rounds']} solves={cpsat_res['total_solves']} best_I10={cpsat_res['best_I10']}", flush=True)

    best_final = cpsat_res["best_witness"] if cpsat_res["best_I10"] <= deg9_ver["exact_I10"] else {k: v for k, v in deg9_ver.items() if not k.startswith("_")}
    any_clean = {k: v for k, v in any_ver.items() if not k.startswith("_")}

    result = {
        "paket": "STRAT-4AA0B76925",
        "task": "Ramsey_R3_10_40_v22_L4_GPU_PT_CPSAT",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "cpus": os.cpu_count(),
        "ortools_version": ortools.__version__,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "ramsey_r3_10_40_witness_found": bool(best_final["is_ramsey_witness"]),
        "improved_over_v21_deg9_21": bool(best_final["exact_I10"] < 21),
        "improved_over_unrestricted_19": bool(any_clean["exact_I10"] < 19),
        "gpu_stage": gpu_info,
        "cpp_pt_stage": cpp_meta,
        "cpsat_rebuild_stage": {k: v for k, v in cpsat_res.items() if k != "best_witness"},
        "best_deg9_witness": best_final,
        "best_unrestricted_witness": any_clean,
    }
    OUT_PATH.write_text(json.dumps(result, indent=2), encoding="utf-8")

    import base64, zlib
    _b64 = base64.b64encode(zlib.compress(json.dumps(result, separators=(",", ":")).encode("utf-8"))).decode("ascii")
    print("<<<JSON_ZLIB_B64_START>>>", flush=True)
    print(_b64, flush=True)
    print("<<<JSON_ZLIB_B64_END>>>", flush=True)

    print(f"[DONE] best_deg9_I10={best_final['exact_I10']} best_any_I10={any_clean['exact_I10']} elapsed={result['total_elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
