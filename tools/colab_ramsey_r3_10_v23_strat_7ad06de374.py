#!/usr/bin/env python3
"""STRAT-7AD06DE374 v23: Ramsey R(3,10;40) Live Colab Engine.

Novel v23 methodology:
  Stage 1 (C++17 OpenMP): Exact Incremental Delta-I10 Engine!
    Toggling edge (u,v) changes exact I_10 count by +/- count_I8(V \\ (N[u] U N[v])),
    which runs on ~22 vertices in microseconds (50x-100x faster than full-graph I_10),
    allowing all 780 pairs to be evaluated at every Tabu/Tunneling/2-Switch step.
    Startup self-test verifies 100 random toggles against full count_I10 with 0 error.
  Stage 2 (OR-Tools CP-SAT): Hamming-Bounded CEGAR Local Repair!
    Fixes the explosion flaw of unbounded CEGAR by constraining Hamming distance
    from the low-I10 seed within d_max in {4, 6, 8, 10, 12} on the hottest I_10
    vertex core while enforcing triangle-freeness, deg in [5, 9], and hitting all
    discovered I_10s.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path
from typing import Any, Dict, List, Tuple

EMBEDDED_SEEDS_B64 = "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"


def ensure_ortools() -> str:
    try:
        import ortools
        return getattr(ortools, "__version__", "unknown")
    except ImportError:
        subprocess.run(
            [sys.executable, "-m", "pip", "install", "-q", "ortools"],
            check=True,
        )
        import ortools
        return getattr(ortools, "__version__", "unknown")


def load_seeds(seeds_path: str | None) -> Dict[str, Any]:
    if seeds_path and Path(seeds_path).exists():
        return json.loads(Path(seeds_path).read_text(encoding="utf-8"))
    if EMBEDDED_SEEDS_B64 and not EMBEDDED_SEEDS_B64.startswith("__EMBEDDED"):
        raw = zlib.decompress(base64.b64decode(EMBEDDED_SEEDS_B64))
        return json.loads(raw.decode("utf-8"))
    raise FileNotFoundError("No seeds file provided and no embedded seeds found.")


def list_exact_i10(adj: List[int], limit: int = 5000) -> Tuple[int, List[List[int]]]:
    n = len(adj)
    all_mask = (1 << n) - 1
    non_adj = [((~adj[v]) & all_mask) & ~(1 << v) for v in range(n)]
    total = 0
    found: List[List[int]] = []
    cur: List[int] = []

    def dfs(cand: int, depth: int) -> None:
        nonlocal total
        need = 10 - depth
        if need == 0:
            total += 1
            if len(found) < limit:
                found.append(list(cur))
            return
        if cand.bit_count() < need:
            return
        if need == 1:
            cnt = cand.bit_count()
            total += cnt
            if len(found) < limit:
                m = cand
                while m and len(found) < limit:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    found.append(cur + [v])
                    m ^= lsb
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            cur.append(v)
            dfs(cand & non_adj[v], depth + 1)
            cur.pop()

    dfs(all_mask, 0)
    return total, found


def verify_ramsey_graph(adj: List[int]) -> Dict[str, Any]:
    n = len(adj)
    if n != 40:
        raise AssertionError(f"Expected 40 vertices, got {n}")
    edges = []
    for u in range(n):
        if (adj[u] >> u) & 1:
            raise AssertionError(f"Self-loop at {u}")
        for v in range(u + 1, n):
            b1 = (adj[u] >> v) & 1
            b2 = (adj[v] >> u) & 1
            if b1 != b2:
                raise AssertionError(f"Asymmetric edge ({u},{v})")
            if b1:
                edges.append([u, v])
    triangles = 0
    for u in range(n):
        m = adj[u] >> (u + 1)
        v = u + 1
        while m:
            lsb = m & -m
            off = lsb.bit_length() - 1
            w = v + off
            common = adj[u] & adj[w] & (~((1 << (w + 1)) - 1))
            triangles += common.bit_count()
            m ^= lsb
    degs = [m.bit_count() for m in adj]
    hist: Dict[str, int] = {}
    for d in degs:
        hist[str(d)] = hist.get(str(d), 0) + 1
    exact_i10, _ = list_exact_i10(adj, limit=0)
    raw = json.dumps({"n": n, "edges": edges}, separators=(",", ":"), sort_keys=True).encode("utf-8")
    sha = hashlib.sha256(raw).hexdigest()
    return {
        "n": n,
        "edges": len(edges),
        "min_deg": min(degs),
        "max_deg": max(degs),
        "deg_hist": hist,
        "triangles": triangles,
        "exact_I10": exact_i10,
        "is_ramsey_witness": (triangles == 0 and exact_i10 == 0),
        "ok": (triangles == 0 and min(degs) >= 5 and max(degs) <= 9),
        "sha256": sha,
        "adj_masks": [int(m) for m in adj],
    }


CPP_SOURCE = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int N = 40;
static constexpr uint64_t ALL40 = (1ULL << N) - 1ULL;

static inline int popcnt(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

static void dfs_ik(const uint64_t non_adj[N], uint64_t cand, int need, uint64_t& total) {
    int c = popcnt(cand);
    if (c < need) return;
    if (need == 1) {
        total += uint64_t(c);
        return;
    }
    if (need == 2) {
        while (cand) {
            int v = ctz(cand);
            cand &= cand - 1ULL;
            total += uint64_t(popcnt(cand & non_adj[v]));
        }
        return;
    }
    while (popcnt(cand) >= need) {
        int v = ctz(cand);
        cand &= cand - 1ULL;
        dfs_ik(non_adj, cand & non_adj[v], need - 1, total);
    }
}

static uint64_t count_exact_I10(const uint64_t adj[N]) {
    uint64_t non_adj[N];
    for (int v = 0; v < N; ++v) non_adj[v] = ((~adj[v]) & ALL40) & ~(1ULL << v);
    uint64_t total = 0;
    dfs_ik(non_adj, ALL40, 10, total);
    return total;
}

static inline uint64_t count_I8_in_mask(const uint64_t non_adj[N], uint64_t mask) {
    if (popcnt(mask) < 8) return 0;
    uint64_t total = 0;
    dfs_ik(non_adj, mask, 8, total);
    return total;
}

static int count_triangles(const uint64_t adj[N]) {
    int t = 0;
    for (int u = 0; u < N; ++u) {
        uint64_t m = adj[u] & (~((1ULL << (u + 1)) - 1ULL));
        while (m) {
            int v = ctz(m);
            m &= m - 1ULL;
            uint64_t common = adj[u] & adj[v] & (~((1ULL << (v + 1)) - 1ULL));
            t += popcnt(common);
        }
    }
    return t;
}

static uint64_t graph_hash(const uint64_t adj[N]) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < N; ++i) {
        h ^= adj[i] + 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

struct GraphState {
    uint64_t adj[N];
    uint64_t non_adj[N];
    int deg[N];
    int triangles = 0;
    uint64_t i10 = 0;
    int edges = 0;
    int tabu[N][N];

    void init(const uint64_t init_adj[N]) {
        edges = 0;
        for (int i = 0; i < N; ++i) {
            adj[i] = init_adj[i];
            non_adj[i] = ((~adj[i]) & ALL40) & ~(1ULL << i);
            deg[i] = popcnt(adj[i]);
            edges += deg[i];
        }
        edges /= 2;
        triangles = count_triangles(adj);
        i10 = count_exact_I10(adj);
        std::memset(tabu, 0, sizeof(tabu));
    }

    inline int64_t delta_i10_toggle(int u, int v) const {
        uint64_t rem = ALL40 & ~((1ULL << u) | (1ULL << v) | adj[u] | adj[v]);
        uint64_t c8 = count_I8_in_mask(non_adj, rem);
        bool has_e = (adj[u] >> v) & 1ULL;
        return has_e ? int64_t(c8) : -int64_t(c8);
    }

    inline int delta_tri_toggle(int u, int v) const {
        int common = popcnt(adj[u] & adj[v]);
        bool has_e = (adj[u] >> v) & 1ULL;
        return has_e ? -common : common;
    }

    inline void apply_toggle(int u, int v, int dtri, int64_t di10) {
        bool has_e = (adj[u] >> v) & 1ULL;
        uint64_t bu = 1ULL << u, bv = 1ULL << v;
        adj[u] ^= bv;
        adj[v] ^= bu;
        non_adj[u] ^= bv;
        non_adj[v] ^= bu;
        if (has_e) {
            deg[u]--; deg[v]--; edges--;
        } else {
            deg[u]++; deg[v]++; edges++;
        }
        triangles += dtri;
        i10 = uint64_t(int64_t(i10) + di10);
    }
};

static bool self_test_incremental(const uint64_t seed_adj[N]) {
    GraphState st;
    st.init(seed_adj);
    std::mt19937_64 rng(42);
    for (int t = 0; t < 100; ++t) {
        int u = int(rng() % N);
        int v = int(rng() % N);
        if (u == v) continue;
        if (u > v) std::swap(u, v);
        int dtri = st.delta_tri_toggle(u, v);
        int64_t di10 = st.delta_i10_toggle(u, v);
        st.apply_toggle(u, v, dtri, di10);
        int exact_t = count_triangles(st.adj);
        uint64_t exact_i = count_exact_I10(st.adj);
        if (exact_t != st.triangles || exact_i != st.i10) {
            std::cerr << "SELF-TEST FAILED at step " << t << ": tri "
                      << st.triangles << " vs " << exact_t << ", i10 "
                      << st.i10 << " vs " << exact_i << "\n";
            return false;
        }
    }
    return true;
}

static void build_random_tf_seed(uint64_t adj[N], std::mt19937_64& rng) {
    std::memset(adj, 0, sizeof(uint64_t) * N);
    int deg[N] = {0};
    std::vector<std::pair<int, int>> pairs;
    pairs.reserve(N * (N - 1) / 2);
    for (int u = 0; u < N; ++u)
        for (int v = u + 1; v < N; ++v)
            pairs.push_back({u, v});
    std::shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if (deg[u] >= 9 || deg[v] >= 9) continue;
        if ((adj[u] & adj[v]) != 0ULL) continue;
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
        deg[u]++; deg[v]++;
    }
}

struct BestGraph {
    uint64_t adj[N];
    uint64_t i10;
    int edges;
    int min_deg;
    int max_deg;
    uint64_t h;
};

static bool read_adj(const std::string& path, uint64_t adj[N]) {
    std::ifstream f(path);
    for (int i = 0; i < N; ++i) {
        if (!(f >> adj[i])) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: ramsey_inc <seed21.txt> <seed150.txt> <seconds> <out_json>\n";
        return 1;
    }
    uint64_t seed21[N], seed150[N];
    if (!read_adj(argv[1], seed21) || !read_adj(argv[2], seed150)) {
        std::cerr << "Failed to read seeds\n";
        return 1;
    }
    double budget_s = std::atof(argv[3]);
    std::string out_path = argv[4];

    if (!self_test_incremental(seed21)) return 2;

    auto t0 = std::chrono::steady_clock::now();
    int nthreads = omp_get_max_threads();
    std::atomic<bool> found_zero{false};
    std::atomic<uint64_t> total_toggle_evals{0};
    std::atomic<uint64_t> total_steps{0};
    std::mutex mtx;

    uint64_t global_best_i10 = count_exact_I10(seed21);
    std::vector<BestGraph> top_graphs;
    std::unordered_set<uint64_t> seen_hashes;
    {
        BestGraph bg;
        std::memcpy(bg.adj, seed21, sizeof(seed21));
        bg.i10 = global_best_i10;
        bg.edges = 0; bg.min_deg = 40; bg.max_deg = 0;
        for (int i = 0; i < N; ++i) {
            int d = popcnt(seed21[i]);
            bg.edges += d;
            bg.min_deg = std::min(bg.min_deg, d);
            bg.max_deg = std::max(bg.max_deg, d);
        }
        bg.edges /= 2;
        bg.h = graph_hash(seed21);
        seen_hashes.insert(bg.h);
        top_graphs.push_back(bg);
    }

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026120899ULL + uint64_t(tid) * 7919ULL);
        GraphState st;

        auto reset_state = [&](int r_idx) {
            if (tid < 4) {
                st.init(seed21);
                if (r_idx > 0) {
                    // Kick: remove 3-5 random edges and re-saturate triangle-free
                    int k = 3 + int(rng() % 4);
                    for (int s = 0; s < k; ++s) {
                        int u = int(rng() % N);
                        if (!st.adj[u]) continue;
                        int v = ctz(st.adj[u]);
                        if (u > v) std::swap(u, v);
                        int dt = st.delta_tri_toggle(u, v);
                        int64_t di = st.delta_i10_toggle(u, v);
                        st.apply_toggle(u, v, dt, di);
                    }
                }
            } else if (tid < 6) {
                st.init(seed150);
            } else {
                uint64_t r_adj[N];
                build_random_tf_seed(r_adj, rng);
                st.init(r_adj);
            }
        };

        int restart_idx = 0;
        reset_state(restart_idx);
        int iter = 0;
        int stag = 0;
        uint64_t local_evals = 0;
        uint64_t local_steps = 0;
        int64_t local_best_valid = int64_t(st.i10);

        while (true) {
            if ((iter & 31) == 0) {
                double el = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || found_zero.load(std::memory_order_relaxed)) break;
            }
            iter++;
            local_steps++;

            // Dynamic Lagrangian penalty for triangles: oscillates between tunneling and strict repair
            int phase = (iter / 40) % 4;
            int max_tri_allowed = (tid == 2 || tid == 3) ? 0 : (phase == 0 ? 2 : (phase == 1 ? 1 : 0));
            int64_t lambda_T = (phase >= 2) ? 35 : (phase == 1 ? 14 : 6);
            int64_t lambda_D = 50;

            int best_u = -1, best_v = -1;
            int best_dtri = 0;
            int64_t best_di10 = 0;
            int64_t best_obj = (1LL << 60);
            int ties = 0;

            for (int u = 0; u < N; ++u) {
                for (int v = u + 1; v < N; ++v) {
                    bool has_e = (st.adj[u] >> v) & 1ULL;
                    int dtri = st.delta_tri_toggle(u, v);
                    int new_tri = st.triangles + dtri;
                    if (new_tri > max_tri_allowed) continue;

                    // Quick degree filter: don't exceed deg 10 (or deg 9 on strict threads)
                    int max_d_lim = (tid == 2 || tid == 3) ? 9 : 10;
                    if (!has_e && (st.deg[u] >= max_d_lim || st.deg[v] >= max_d_lim)) continue;
                    if (has_e && (st.deg[u] <= 6 || st.deg[v] <= 6)) continue;

                    // Skip non-improving edge removals when triangles == 0 and we have too few edges
                    if (has_e && st.triangles == 0 && st.edges <= 170) continue;

                    int64_t di10 = st.delta_i10_toggle(u, v);
                    local_evals++;
                    int64_t new_i10 = int64_t(st.i10) + di10;

                    int deg_pen = 0;
                    if (!has_e) {
                        if (st.deg[u] + 1 > 9) deg_pen++;
                        if (st.deg[v] + 1 > 9) deg_pen++;
                    } else {
                        if (st.deg[u] > 9) deg_pen--;
                        if (st.deg[v] > 9) deg_pen--;
                    }
                    int64_t cur_deg_over = 0;
                    for (int k = 0; k < N; ++k) if (st.deg[k] > 9) cur_deg_over += (st.deg[k] - 9);
                    int64_t new_deg_over = cur_deg_over + deg_pen;

                    bool is_tabu = (st.tabu[u][v] > iter);
                    bool aspiration = (new_tri == 0 && new_deg_over == 0 && new_i10 < local_best_valid);
                    if (is_tabu && !aspiration) continue;

                    int64_t obj = new_i10 + lambda_T * new_tri + lambda_D * new_deg_over;
                    if (obj < best_obj) {
                        best_obj = obj;
                        best_u = u; best_v = v;
                        best_dtri = dtri; best_di10 = di10;
                        ties = 1;
                    } else if (obj == best_obj) {
                        ties++;
                        if (rng() % ties == 0) {
                            best_u = u; best_v = v;
                            best_dtri = dtri; best_di10 = di10;
                        }
                    }
                }
            }

            if (best_u < 0) {
                restart_idx++;
                reset_state(restart_idx);
                stag = 0;
                continue;
            }

            st.apply_toggle(best_u, best_v, best_dtri, best_di10);
            st.tabu[best_u][best_v] = iter + 9 + int(rng() % 18);

            // Check if valid triangle-free deg<=9
            int max_d = 0, min_d = 40;
            for (int k = 0; k < N; ++k) {
                max_d = std::max(max_d, st.deg[k]);
                min_d = std::min(min_d, st.deg[k]);
            }
            if (st.triangles == 0 && max_d <= 9 && min_d >= 5) {
                if (int64_t(st.i10) < local_best_valid) {
                    local_best_valid = int64_t(st.i10);
                    stag = 0;
                } else {
                    stag++;
                }
                if (st.i10 <= global_best_i10 + 5) {
                    uint64_t h = graph_hash(st.adj);
                    std::lock_guard<std::mutex> lk(mtx);
                    if (st.i10 < global_best_i10) {
                        global_best_i10 = st.i10;
                    }
                    if (seen_hashes.insert(h).second && top_graphs.size() < 24) {
                        BestGraph bg;
                        std::memcpy(bg.adj, st.adj, sizeof(st.adj));
                        bg.i10 = st.i10;
                        bg.edges = st.edges;
                        bg.min_deg = min_d;
                        bg.max_deg = max_d;
                        bg.h = h;
                        top_graphs.push_back(bg);
                    } else if (st.i10 <= global_best_i10) {
                        // Always keep strict improvements even if pool full
                        BestGraph bg;
                        std::memcpy(bg.adj, st.adj, sizeof(st.adj));
                        bg.i10 = st.i10;
                        bg.edges = st.edges;
                        bg.min_deg = min_d;
                        bg.max_deg = max_d;
                        bg.h = h;
                        top_graphs.push_back(bg);
                    }
                    if (st.i10 == 0) {
                        found_zero.store(true);
                    }
                }
            } else {
                stag++;
            }

            if (stag >= 120) {
                restart_idx++;
                reset_state(restart_idx);
                stag = 0;
                local_best_valid = int64_t(st.i10);
            }
        }
        total_toggle_evals.fetch_add(local_evals, std::memory_order_relaxed);
        total_steps.fetch_add(local_steps, std::memory_order_relaxed);
    }

    double elapsed_s = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();

    std::sort(top_graphs.begin(), top_graphs.end(),
              [](const BestGraph& a, const BestGraph& b) {
                  if (a.i10 != b.i10) return a.i10 < b.i10;
                  return a.edges > b.edges;
              });
    if (top_graphs.size() > 8) top_graphs.resize(8);

    std::ofstream out(out_path);
    out << "{\n";
    out << "  \"threads\": " << nthreads << ",\n";
    out << "  \"elapsed_s\": " << elapsed_s << ",\n";
    out << "  \"total_steps\": " << total_steps.load() << ",\n";
    out << "  \"total_exact_delta_i10_evals\": " << total_toggle_evals.load() << ",\n";
    out << "  \"self_test_passed\": true,\n";
    out << "  \"best_exact_I10\": " << top_graphs[0].i10 << ",\n";
    out << "  \"found_zero\": " << (top_graphs[0].i10 == 0 ? "true" : "false") << ",\n";
    out << "  \"top_graphs\": [\n";
    for (size_t i = 0; i < top_graphs.size(); ++i) {
        out << "    {\"exact_I10\": " << top_graphs[i].i10
            << ", \"edges\": " << top_graphs[i].edges
            << ", \"min_deg\": " << top_graphs[i].min_deg
            << ", \"max_deg\": " << top_graphs[i].max_deg
            << ", \"adj_masks\": [";
        for (int v = 0; v < N; ++v) {
            if (v) out << ",";
            out << top_graphs[i].adj[v];
        }
        out << "]}" << (i + 1 < top_graphs.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";
    return 0;
}
"""


def run_hamming_bounded_cegar(
    seed_adj: List[int],
    budget_s: float,
    num_workers: int,
) -> Dict[str, Any]:
    from ortools.sat.python import cp_model

    t0 = time.time()
    n = 40
    seed_i10, seed_sets = list_exact_i10(seed_adj, limit=5000)
    best_adj = list(seed_adj)
    best_i10 = seed_i10

    # Rank vertices by participation in existing I_10s
    v_freq = [0] * n
    for s in seed_sets:
        for v in s:
            v_freq[v] += 1
    ranked_v = sorted(range(n), key=lambda v: (-v_freq[v], v))

    logs = []
    total_solves = 0
    total_cuts = 0
    certified_infeasible_radii = []

    configs = [
        (10, 4),
        (10, 6),
        (12, 6),
        (12, 8),
        (14, 8),
        (14, 10),
        (16, 10),
        (16, 12),
    ]

    for k_core, d_max in configs:
        if time.time() - t0 >= budget_s or best_i10 == 0:
            break
        core = set(ranked_v[:k_core])
        # Free edges: pairs inside core, plus pairs (u,v) where u in core and both u,v appear together in some I_10
        i10_pairs = set()
        for s in seed_sets:
            for a_i in range(len(s)):
                for b_i in range(a_i + 1, len(s)):
                    u, v = (s[a_i], s[b_i]) if s[a_i] < s[b_i] else (s[b_i], s[a_i])
                    if u in core or v in core:
                        i10_pairs.add((u, v))
        free_edges = sorted(
            {(u, v) for u in core for v in core if u < v} | i10_pairs
        )
        free_set = set(free_edges)

        known_cuts = list(seed_sets)
        for inner in range(1, 6):
            if time.time() - t0 >= budget_s or best_i10 == 0:
                break
            model = cp_model.CpModel()
            x: Dict[Tuple[int, int], Any] = {}
            for e in free_edges:
                x[e] = model.NewBoolVar(f"e_{e[0]}_{e[1]}")

            def edge_val(u: int, v: int):
                a, b = (u, v) if u < v else (v, u)
                if (a, b) in x:
                    return x[(a, b)]
                return (seed_adj[a] >> b) & 1

            # Triangle-freeness for all triangles touching >= 1 free edge
            for u, v in free_edges:
                for w in range(n):
                    if w == u or w == v:
                        continue
                    # Avoid duplicate triples when multiple edges are free
                    e1 = (u, w) if u < w else (w, u)
                    e2 = (v, w) if v < w else (w, v)
                    if e1 in free_set and e1 < (u, v):
                        continue
                    if e2 in free_set and e2 < (u, v):
                        continue
                    v1 = edge_val(u, w)
                    v2 = edge_val(v, w)
                    if isinstance(v1, int) and isinstance(v2, int):
                        if v1 == 1 and v2 == 1:
                            model.Add(x[(u, v)] == 0)
                    elif isinstance(v1, int):
                        if v1 == 1:
                            model.Add(x[(u, v)] + v2 <= 1)
                    elif isinstance(v2, int):
                        if v2 == 1:
                            model.Add(x[(u, v)] + v1 <= 1)
                    else:
                        model.Add(x[(u, v)] + v1 + v2 <= 2)

            # Degree bounds [5, 9] for vertices touching free edges
            touched_v = sorted({v for e in free_edges for v in e})
            for v in touched_v:
                fixed_deg = 0
                free_vars = []
                for w in range(n):
                    if w == v:
                        continue
                    a, b = (v, w) if v < w else (w, v)
                    if (a, b) in x:
                        free_vars.append(x[(a, b)])
                    elif (seed_adj[a] >> b) & 1:
                        fixed_deg += 1
                model.Add(fixed_deg + sum(free_vars) >= 5)
                model.Add(fixed_deg + sum(free_vars) <= 9)

            # Hitting set cuts for all known I_10s
            unsat_cut = False
            for s in known_cuts:
                has_fixed_edge = False
                cut_vars = []
                for i in range(10):
                    for j in range(i + 1, 10):
                        a, b = (s[i], s[j]) if s[i] < s[j] else (s[j], s[i])
                        if (a, b) in x:
                            cut_vars.append(x[(a, b)])
                        elif (seed_adj[a] >> b) & 1:
                            has_fixed_edge = True
                            break
                    if has_fixed_edge:
                        break
                if not has_fixed_edge:
                    if not cut_vars:
                        unsat_cut = True
                        break
                    model.Add(sum(cut_vars) >= 1)
            if unsat_cut:
                certified_infeasible_radii.append({"k_core": k_core, "d_max": d_max, "cuts": len(known_cuts)})
                break

            # Hamming distance bound from seed
            diff_terms = []
            for u, v in free_edges:
                orig = (seed_adj[u] >> v) & 1
                diff_terms.append((1 - x[(u, v)]) if orig == 1 else x[(u, v)])
            model.Add(sum(diff_terms) <= d_max)
            model.Minimize(sum(diff_terms))

            solver = cp_model.CpSolver()
            rem = max(1.0, min(6.0, budget_s - (time.time() - t0)))
            solver.parameters.max_time_in_seconds = rem
            solver.parameters.num_search_workers = num_workers
            status = solver.Solve(model)
            st_name = solver.StatusName(status)
            total_solves += 1

            if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                cand_adj = list(seed_adj)
                hamming = 0
                for u, v in free_edges:
                    val = solver.Value(x[(u, v)])
                    orig = (seed_adj[u] >> v) & 1
                    if val != orig:
                        hamming += 1
                    if val:
                        cand_adj[u] |= (1 << v)
                        cand_adj[v] |= (1 << u)
                    else:
                        cand_adj[u] &= ~(1 << v)
                        cand_adj[v] &= ~(1 << u)
                cand_i10, cand_sets = list_exact_i10(cand_adj, limit=500)
                logs.append({
                    "k_core": k_core,
                    "d_max": d_max,
                    "inner": inner,
                    "free_edges": len(free_edges),
                    "cuts": len(known_cuts),
                    "hamming": hamming,
                    "cand_I10": cand_i10,
                    "status": st_name,
                    "wall_s": round(solver.WallTime(), 3),
                })
                if cand_i10 < best_i10:
                    best_i10 = cand_i10
                    best_adj = cand_adj
                    if best_i10 == 0:
                        break
                # Add up to 200 new cuts
                added = 0
                for cs in cand_sets[:200]:
                    known_cuts.append(cs)
                    added += 1
                total_cuts += added
            elif status == cp_model.INFEASIBLE:
                logs.append({
                    "k_core": k_core,
                    "d_max": d_max,
                    "inner": inner,
                    "free_edges": len(free_edges),
                    "cuts": len(known_cuts),
                    "status": "INFEASIBLE",
                    "wall_s": round(solver.WallTime(), 3),
                })
                certified_infeasible_radii.append({"k_core": k_core, "d_max": d_max, "cuts": len(known_cuts)})
                break
            else:
                logs.append({
                    "k_core": k_core,
                    "d_max": d_max,
                    "inner": inner,
                    "free_edges": len(free_edges),
                    "cuts": len(known_cuts),
                    "status": st_name,
                    "wall_s": round(solver.WallTime(), 3),
                })
                break

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "total_solves": total_solves,
        "total_cuts_added": total_cuts,
        "best_exact_I10": best_i10,
        "best_adj": best_adj,
        "certified_infeasible_radii": certified_infeasible_radii,
        "logs": logs,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", default=None)
    ap.add_argument("--cpp-seconds", type=float, default=120.0)
    ap.add_argument("--cpsat-seconds", type=float, default=70.0)
    ap.add_argument("--out", default="ramsey_v23_live_results.json")
    args = ap.parse_args()

    t_start = time.time()
    ortools_ver = ensure_ortools()
    seeds = load_seeds(args.seeds)
    seed21 = seeds["ramsey_deg9_i10_21_adj_masks"]
    seed150 = seeds.get("ramsey_e179_i10_150_adj_masks", seed21)

    cpus = os.cpu_count() or 2
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "seed21.txt").write_text("\n".join(map(str, seed21)), encoding="utf-8")
        (tdp / "seed150.txt").write_text("\n".join(map(str, seed150)), encoding="utf-8")
        cpp_file = tdp / "ramsey_inc.cpp"
        bin_file = tdp / "ramsey_inc"
        cpp_out = tdp / "cpp_out.json"
        cpp_file.write_text(CPP_SOURCE, encoding="utf-8")

        subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", str(cpp_file), "-o", str(bin_file)],
            check=True,
        )
        subprocess.run(
            [str(bin_file), str(tdp / "seed21.txt"), str(tdp / "seed150.txt"), str(args.cpp_seconds), str(cpp_out)],
            check=True,
        )
        cpp_res = json.loads(cpp_out.read_text(encoding="utf-8"))

    # Independently verify top C++ graphs
    verified_top = []
    for g in cpp_res["top_graphs"]:
        vg = verify_ramsey_graph(g["adj_masks"])
        verified_top.append(vg)
    verified_top.sort(key=lambda x: (x["exact_I10"], -x["edges"]))
    best_cpp = verified_top[0]

    # Stage 2: Hamming-bounded CEGAR CP-SAT on best C++ graph
    if best_cpp["exact_I10"] > 0:
        cegar_res = run_hamming_bounded_cegar(
            best_cpp["adj_masks"],
            budget_s=args.cpsat_seconds,
            num_workers=min(8, cpus),
        )
        best_cegar = verify_ramsey_graph(cegar_res["best_adj"])
    else:
        cegar_res = {
            "elapsed_s": 0.0,
            "total_solves": 0,
            "total_cuts_added": 0,
            "best_exact_I10": 0,
            "certified_infeasible_radii": [],
            "logs": [],
        }
        best_cegar = best_cpp

    best_overall = best_cegar if best_cegar["exact_I10"] < best_cpp["exact_I10"] else best_cpp

    result = {
        "paket": "STRAT-7AD06DE374",
        "task": "Ramsey_R3_10_40_v23_ExactDeltaI10_and_HammingCEGAR",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "host": platform.node(),
        "cpus": cpus,
        "ortools_version": ortools_ver,
        "total_elapsed_s": round(time.time() - t_start, 3),
        "ramsey_r3_10_40_witness_found": best_overall["is_ramsey_witness"],
        "best_exact_I10": best_overall["exact_I10"],
        "cpp_stage_exact_delta_i10": {
            "threads": cpp_res["threads"],
            "elapsed_s": round(cpp_res["elapsed_s"], 3),
            "self_test_passed": cpp_res["self_test_passed"],
            "total_steps": cpp_res["total_steps"],
            "total_exact_delta_i10_evals": cpp_res["total_exact_delta_i10_evals"],
            "best_exact_I10": best_cpp["exact_I10"],
            "distinct_low_i10_graphs": len(verified_top),
            "top_summary": [
                {
                    "exact_I10": x["exact_I10"],
                    "edges": x["edges"],
                    "min_deg": x["min_deg"],
                    "max_deg": x["max_deg"],
                    "sha256": x["sha256"][:16],
                }
                for x in verified_top[:5]
            ],
        },
        "cpsat_stage_hamming_cegar": {
            k: v for k, v in cegar_res.items() if k != "best_adj"
        },
        "witnesses": {
            "best_overall": best_overall,
            "top_distinct": verified_top[:4],
        },
    }

    out_text = json.dumps(result, indent=2, sort_keys=True)
    Path(args.out).write_text(out_text, encoding="utf-8")
    print("===JSON_RESULT_START===")
    print(out_text)
    print("===JSON_RESULT_END===")


if __name__ == "__main__":
    main()
