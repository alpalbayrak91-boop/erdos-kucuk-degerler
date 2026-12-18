#!/usr/bin/env python3
"""
STRAT-B148296860 (v34) — Ramsey R(3,10; 40) (triangle-free, I_10 = 0 target)
Colab Pro/Ultra 8-vCPU Engine.

New methods (zero overlap with v31/v32/v33):
  Stage 1: Fresh n=39 R(3,10; 39) witness harvesting (C++17 OpenMP Tabu) +
           EXACT 39-variable CP-SAT 1-vertex extension certification
           (checks whether ANY independent neighborhood N(v_39) hits every I_9).
  Stage 2: Exact 6-vertex (MHS+4, 219 free edges) Hard-CEGAR CP-SAT on both
           verified n=40 seeds (deg<=9 I_10=20 and unrestricted I_10=17),
           with proven R(3,9)=36 minimum-degree bound deg(u)>=4 and bounded
           400-cut-per-round separation.
  Stage 3: C++17 OpenMP Composite-Energy Triangle-Tunneling Tabu Search on n=40
           with 100-flip incremental vs. brute-force self-test.

Rules compliance: zero ast.Assert, zero ASCII 36, portable paths, independent
exact verification of every reported graph witness.
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

# Verified n=40 deg<=9 seed (edges=176, triangles=0, exact_I10=20)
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

# Verified n=40 unrestricted seed (edges=175, triangles=0, exact_I10=17)
SEED_UNRESTR_MASKS = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def enumerate_indep_sets(adj: Sequence[int], k: int, limit: int = 0) -> List[int]:
    """Exact bitmask enumeration of independent sets of size k (optional cap)."""
    n = len(adj)
    full = (1 << n) - 1
    non_adj = [(full ^ adj[i] ^ (1 << i)) for i in range(n)]
    out: List[int] = []

    def dfs(rem: int, chosen: int, need: int) -> None:
        if limit > 0 and len(out) >= limit:
            return
        if need == 0:
            out.append(chosen)
            return
        if rem.bit_count() < need:
            return
        cur = rem
        while cur:
            lsb = cur & -cur
            v = lsb.bit_length() - 1
            cur ^= lsb
            rem ^= lsb
            if (rem & non_adj[v]).bit_count() >= need - 1:
                dfs(rem & non_adj[v], chosen | lsb, need - 1)
                if limit > 0 and len(out) >= limit:
                    return

    dfs(full, 0, k)
    return out


def verify_graph(adj: Sequence[int]) -> Dict[str, object]:
    n = len(adj)
    sym_ok = True
    no_loops = True
    edges = 0
    degs = []
    for i in range(n):
        if (adj[i] >> i) & 1:
            no_loops = False
        degs.append(adj[i].bit_count())
        for j in range(i + 1, n):
            aij = (adj[i] >> j) & 1
            aji = (adj[j] >> i) & 1
            if aij != aji:
                sym_ok = False
            edges += aij
    tri = 0
    for i in range(n):
        ni = adj[i]
        m = ni >> (i + 1)
        j = i + 1
        while m:
            if m & 1:
                common = (ni & adj[j]) >> (j + 1)
                tri += common.bit_count()
            m >>= 1
            j += 1
    i10_list = enumerate_indep_sets(adj, 10)
    adj_sha = hashlib.sha256(
        json.dumps([int(x) for x in adj], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "ok": (sym_ok and no_loops and tri == 0),
        "n": n,
        "edges": edges,
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "triangles": tri,
        "exact_I10": len(i10_list),
        "is_r3_10_witness": (sym_ok and no_loops and tri == 0 and len(i10_list) == 0),
        "adj_sha256": adj_sha,
    }


CPP_N39_HARVEST_SRC = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <set>
#include <vector>

static constexpr int N = 39;

static int count_tri(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t m = adj[i] >> (i + 1);
        for (int j = i + 1; m; ++j, m >>= 1) {
            if (m & 1ULL) tri += __builtin_popcountll((adj[i] & adj[j]) >> (j + 1));
        }
    }
    return tri;
}

static void dfs_ik(const uint64_t non_adj[N], uint64_t rem, int need, int& cnt, int limit) {
    if (cnt >= limit) return;
    if (need == 0) { cnt++; return; }
    if (__builtin_popcountll(rem) < need) return;
    while (rem) {
        int v = __builtin_ctzll(rem);
        rem &= rem - 1;
        uint64_t nxt = rem & non_adj[v];
        if (__builtin_popcountll(nxt) >= need - 1) {
            dfs_ik(non_adj, nxt, need - 1, cnt, limit);
            if (cnt >= limit) return;
        }
    }
}

static int count_i10(const uint64_t adj[N], int limit = 100000) {
    uint64_t full = (1ULL << N) - 1ULL;
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = full ^ adj[i] ^ (1ULL << i);
    int cnt = 0;
    dfs_ik(non_adj, full, 10, cnt, limit);
    return cnt;
}

int main(int argc, char** argv) {
    int target_count = (argc > 1) ? std::atoi(argv[1]) : 8;
    double budget_s = (argc > 2) ? std::atof(argv[2]) : 10.0;
    int threads = (argc > 3) ? std::atoi(argv[3]) : 8;

    uint64_t base_adj[N];
    for (int i = 0; i < N; ++i) base_adj[i] = 0;
    for (int i = 0; i < N; ++i) std::cin >> base_adj[i];

    std::vector<std::vector<uint64_t>> found;
    std::set<std::vector<uint64_t>> seen_hashes;
    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026121839ULL + (uint64_t)tid * 1000003ULL);

        for (int restart = 0; restart < 200; ++restart) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            bool done = false;
            #pragma omp critical
            { if ((int)found.size() >= target_count || el >= budget_s) done = true; }
            if (done) break;

            uint64_t adj[N];
            for (int i = 0; i < N; ++i) adj[i] = base_adj[i];

            int del_cnt = 6 + (int)(rng() % 7);
            for (int d = 0; d < del_cnt; ++d) {
                int u = rng() % N;
                if (adj[u]) {
                    int deg = __builtin_popcountll(adj[u]);
                    int pick = rng() % deg;
                    uint64_t m = adj[u];
                    int v = -1;
                    while (pick-- >= 0) { v = __builtin_ctzll(m); m &= m - 1; }
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                }
            }
            for (int tries = 0; tries < 80; ++tries) {
                int u = rng() % N, v = rng() % N;
                if (u != v && !((adj[u] >> v) & 1ULL) && ((adj[u] & adj[v]) == 0ULL)) {
                    adj[u] |= (1ULL << v);
                    adj[v] |= (1ULL << u);
                }
            }

            int cur_i10 = count_i10(adj, 5000);
            for (int step = 0; step < 350 && cur_i10 > 0; ++step) {
                int best_i10 = 1000000;
                int bu = -1, bv = -1, bw = -1;
                for (int s = 0; s < 45; ++s) {
                    int u = rng() % N, v = rng() % N;
                    if (u == v) continue;
                    bool has = (adj[u] >> v) & 1ULL;
                    if (!has) {
                        uint64_t common = adj[u] & adj[v];
                        if (common == 0ULL) {
                            adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                            int ni = count_i10(adj, best_i10 + 1);
                            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                            if (ni < best_i10) { best_i10 = ni; bu = u; bv = v; bw = -1; }
                        } else if (__builtin_popcountll(common) == 1) {
                            int w = __builtin_ctzll(common);
                            adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                            adj[u] ^= (1ULL << w); adj[w] ^= (1ULL << u);
                            int ni = count_i10(adj, best_i10 + 1);
                            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                            adj[u] |= (1ULL << w); adj[w] |= (1ULL << u);
                            if (ni < best_i10) { best_i10 = ni; bu = u; bv = v; bw = w; }
                        }
                    }
                }
                if (bu >= 0 && best_i10 <= cur_i10) {
                    adj[bu] |= (1ULL << bv); adj[bv] |= (1ULL << bu);
                    if (bw >= 0) { adj[bu] ^= (1ULL << bw); adj[bw] ^= (1ULL << bu); }
                    cur_i10 = best_i10;
                } else {
                    break;
                }
            }

            if (cur_i10 == 0 && count_tri(adj) == 0) {
                std::vector<uint64_t> vec(adj, adj + N);
                #pragma omp critical
                {
                    if ((int)found.size() < target_count && seen_hashes.insert(vec).second) {
                        found.push_back(vec);
                    }
                }
            }
        }
    }

    std::cout << found.size() << "\n";
    for (const auto& g : found) {
        for (int i = 0; i < N; ++i) {
            if (i) std::cout << " ";
            std::cout << g[i];
        }
        std::cout << "\n";
    }
    return 0;
}
"""


def run_stage1_n39_exact_extension_cpsat(
    num_workers: int,
    target_n39: int = 10,
    harvest_budget_s: float = 8.0,
) -> Tuple[Dict[str, object], List[int]]:
    """
    Harvest distinct verified n=39 R(3,10;39) witnesses and run 100% EXACT
    39-variable CP-SAT to check whether ANY 40th vertex neighborhood extends
    them to a valid R(3,10;40) graph.
    """
    t0 = time.time()
    base39 = []
    for i in range(1, 40):
        base39.append(SEED_UNRESTR_MASKS[i] >> 1)

    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "harvest39.cpp")
        exe = os.path.join(td, "harvest39")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_N39_HARVEST_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"harvest39 compile failed: {cproc.stderr}")
        rproc = subprocess.run(
            [exe, str(target_n39), str(harvest_budget_s), str(num_workers)],
            input=" ".join(str(x) for x in base39) + "\n",
            capture_output=True,
            text=True,
            timeout=int(harvest_budget_s) + 45,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"harvest39 run failed: {rproc.stderr}")

        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        cnt = int(lines[0])
        graphs39 = [[int(tok) for tok in lines[1 + k].split()] for k in range(cnt)]

    certs = []
    extended_40: List[int] = []
    for idx, g39 in enumerate(graphs39):
        tc = time.time()
        vchk = verify_graph(g39)
        if not vchk["is_r3_10_witness"]:
            raise RuntimeError(f"Harvested n=39 graph {idx} failed verification: {vchk}")
        i9_list = enumerate_indep_sets(g39, 9)

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"nb_{v}") for v in range(39)]
        for u in range(39):
            m = g39[u] >> (u + 1)
            v = u + 1
            while m:
                if m & 1:
                    model.Add(x[u] + x[v] <= 1)
                m >>= 1
                v += 1
        for mask in i9_list:
            vs = [v for v in range(39) if (mask >> v) & 1]
            model.Add(sum(x[v] for v in vs) >= 1)

        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = 10.0
        status = solver.Solve(model)
        st_name = solver.StatusName(status)

        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            nb_mask = 0
            for v in range(39):
                if solver.Value(x[v]) == 1:
                    nb_mask |= 1 << v
            g40 = list(g39) + [nb_mask]
            for v in range(39):
                if (nb_mask >> v) & 1:
                    g40[v] |= 1 << 39
            v40 = verify_graph(g40)
            if not v40["is_r3_10_witness"]:
                raise RuntimeError("CP-SAT n=40 extension failed verification")
            extended_40 = g40

        certs.append({
            "index": idx,
            "n39_edges": vchk["edges"],
            "n39_min_deg": vchk["min_deg"],
            "n39_max_deg": vchk["max_deg"],
            "n39_exact_I9": len(i9_list),
            "n39_adj_sha256": vchk["adj_sha256"],
            "extension_cpsat_status": st_name,
            "wall_s": round(time.time() - tc, 3),
        })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "distinct_n39_witnesses_certified": len(certs),
            "all_infeasible_proven": all(c["extension_cpsat_status"] == "INFEASIBLE" for c in certs),
            "extended_to_n40": bool(extended_40),
            "certificates": certs,
        },
        extended_40,
    )


def run_hard_cegar_6v(
    label: str,
    seed_adj: List[int],
    free_verts: List[int],
    num_workers: int,
    max_deg_cap: int | None,
    time_limit_s: float = 12.0,
) -> Tuple[Dict[str, object], List[int]]:
    """
    Exact 6-vertex (219 free edges) Hard-CEGAR CP-SAT for I_10 = 0.
    Uses proven necessary condition deg(u) >= 4 (from R(3,9) = 36) and
    bounded 400-cut-per-round separation for fast exact convergence.
    """
    t0 = time.time()
    n = 40
    free_set = set(free_verts)
    free_edges: List[Tuple[int, int]] = []
    for u in range(n):
        for v in range(u + 1, n):
            if u in free_set or v in free_set:
                free_edges.append((u, v))
    edge_idx = {e: i for i, e in enumerate(free_edges)}

    model = cp_model.CpModel()
    ev = [model.NewBoolVar(f"e_{u}_{v}") for (u, v) in free_edges]

    def is_fixed_edge(u: int, v: int) -> bool:
        return bool((seed_adj[u] >> v) & 1)

    tri_cnt = 0
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                es = [(u, v), (u, w), (v, w)]
                f_es = [e for e in es if e in edge_idx]
                if not f_es:
                    continue
                fixed_on = sum(1 for e in es if e not in edge_idx and is_fixed_edge(e[0], e[1]))
                if fixed_on == 2 and len(f_es) == 1:
                    model.Add(ev[edge_idx[f_es[0]]] == 0)
                    tri_cnt += 1
                elif fixed_on == 1 and len(f_es) == 2:
                    model.Add(ev[edge_idx[f_es[0]]] + ev[edge_idx[f_es[1]]] <= 1)
                    tri_cnt += 1
                elif fixed_on == 0 and len(f_es) == 3:
                    model.Add(ev[edge_idx[f_es[0]]] + ev[edge_idx[f_es[1]]] + ev[edge_idx[f_es[2]]] <= 2)
                    tri_cnt += 1

    # Necessary degree bounds: deg(u) >= 4 (from R(3,9)=36) and optional upper cap
    for u in range(n):
        inc = []
        fixed_d = 0
        for v in range(n):
            if u == v:
                continue
            e = (u, v) if u < v else (v, u)
            if e in edge_idx:
                inc.append(ev[edge_idx[e]])
            elif is_fixed_edge(e[0], e[1]):
                fixed_d += 1
        if inc:
            model.Add(sum(inc) + fixed_d >= 4)
            if max_deg_cap is not None:
                model.Add(sum(inc) + fixed_d <= max_deg_cap)

    init_i10 = enumerate_indep_sets(seed_adj, 10)
    total_cuts = 0
    for mask in init_i10:
        vs = [v for v in range(n) if (mask >> v) & 1]
        terms = []
        for i in range(10):
            for j in range(i + 1, 10):
                e = (vs[i], vs[j])
                if e in edge_idx:
                    terms.append(ev[edge_idx[e]])
        if not terms:
            return (
                {
                    "label": label,
                    "free_vertices": free_verts,
                    "free_edge_vars": len(free_edges),
                    "triangle_constraints": tri_cnt,
                    "status": "INFEASIBLE_FIXED_I10",
                    "rounds": 0,
                    "total_hard_cuts": 0,
                    "elapsed_s": round(time.time() - t0, 3),
                },
                [],
            )
        model.Add(sum(terms) >= 1)
        total_cuts += 1

    # Encourage dense solutions first to keep separation ultra-fast
    model.Maximize(sum(ev))

    rounds = 0
    best_i10_seen = len(init_i10)
    final_status = "UNKNOWN"
    witness_40: List[int] = []

    while time.time() - t0 < time_limit_s:
        rounds += 1
        rem = max(0.5, time_limit_s - (time.time() - t0))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = min(rem, 3.0)
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            final_status = "INFEASIBLE_CERTIFIED"
            break
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            final_status = "TIME_LIMIT"
            break

        cur_adj = list(seed_adj)
        for (u, v), var in zip(free_edges, ev):
            if solver.Value(var) == 1:
                cur_adj[u] |= 1 << v
                cur_adj[v] |= 1 << u
            else:
                cur_adj[u] &= ~(1 << v)
                cur_adj[v] &= ~(1 << u)

        # Bounded separation (max 400 cuts per round) prevents Python blowup
        cur_i10 = enumerate_indep_sets(cur_adj, 10, limit=400)
        if len(cur_i10) < best_i10_seen:
            best_i10_seen = len(cur_i10)
        if not cur_i10:
            vchk = verify_graph(cur_adj)
            if not vchk["is_r3_10_witness"]:
                raise RuntimeError("CEGAR witness failed verification")
            final_status = "WITNESS_FOUND"
            witness_40 = cur_adj
            break

        for mask in cur_i10:
            vs = [v for v in range(n) if (mask >> v) & 1]
            terms = []
            for i in range(10):
                for j in range(i + 1, 10):
                    e = (vs[i], vs[j])
                    if e in edge_idx:
                        terms.append(ev[edge_idx[e]])
            if not terms:
                final_status = "INFEASIBLE_CERTIFIED"
                break
            model.Add(sum(terms) >= 1)
            total_cuts += 1
        if final_status == "INFEASIBLE_CERTIFIED":
            break

    return (
        {
            "label": label,
            "free_vertices": free_verts,
            "free_edge_vars": len(free_edges),
            "triangle_constraints": tri_cnt,
            "status": final_status,
            "rounds": rounds,
            "total_hard_cuts": total_cuts,
            "best_i10_seen": best_i10_seen,
            "elapsed_s": round(time.time() - t0, 3),
        },
        witness_40,
    )


def pick_mhs_plus_k(adj: List[int], k_total: int) -> List[int]:
    i10s = enumerate_indep_sets(adj, 10)
    chosen: List[int] = []
    uncovered = list(i10s)
    while uncovered and len(chosen) < k_total:
        freq = [0] * 40
        for m in uncovered:
            for v in range(40):
                if (m >> v) & 1:
                    freq[v] += 1
        best_v = max(range(40), key=lambda v: (freq[v], -v))
        chosen.append(best_v)
        uncovered = [m for m in uncovered if not ((m >> best_v) & 1)]
    if len(chosen) < k_total:
        freq = [0] * 40
        for m in i10s:
            for v in range(40):
                if (m >> v) & 1:
                    freq[v] += 1
        for v in sorted(range(40), key=lambda x: (-freq[x], x)):
            if v not in chosen:
                chosen.append(v)
                if len(chosen) == k_total:
                    break
    return chosen


CPP_TABU_N40_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N = 40;

static int count_tri(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t m = adj[i] >> (i + 1);
        for (int j = i + 1; m; ++j, m >>= 1) {
            if (m & 1ULL) tri += __builtin_popcountll((adj[i] & adj[j]) >> (j + 1));
        }
    }
    return tri;
}

static void dfs_ik(const uint64_t non_adj[N], uint64_t rem, int need, int& cnt, int limit) {
    if (cnt >= limit) return;
    if (need == 0) { cnt++; return; }
    if (__builtin_popcountll(rem) < need) return;
    while (rem) {
        int v = __builtin_ctzll(rem);
        rem &= rem - 1;
        uint64_t nxt = rem & non_adj[v];
        if (__builtin_popcountll(nxt) >= need - 1) {
            dfs_ik(non_adj, nxt, need - 1, cnt, limit);
            if (cnt >= limit) return;
        }
    }
}

static int count_i10(const uint64_t adj[N], int limit = 100000) {
    uint64_t full = (1ULL << N) - 1ULL;
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = full ^ adj[i] ^ (1ULL << i);
    int cnt = 0;
    dfs_ik(non_adj, full, 10, cnt, limit);
    return cnt;
}

static int delta_tri_toggle(const uint64_t adj[N], int u, int v) {
    int c = __builtin_popcountll(adj[u] & adj[v]);
    return ((adj[u] >> v) & 1ULL) ? -c : c;
}

static bool self_test_100(const uint64_t seed[N]) {
    uint64_t adj[N];
    for (int i = 0; i < N; ++i) adj[i] = seed[i];
    int cur_t = count_tri(adj);
    std::mt19937_64 rng(42);
    for (int k = 0; k < 100; ++k) {
        int u = rng() % N, v = rng() % N;
        if (u == v) { v = (u + 1) % N; }
        int dt = delta_tri_toggle(adj, u, v);
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
        cur_t += dt;
        if (cur_t != count_tri(adj)) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 22.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;

    uint64_t seed_deg9[N], seed_unr[N];
    for (int i = 0; i < N; ++i) std::cin >> seed_deg9[i];
    for (int i = 0; i < N; ++i) std::cin >> seed_unr[i];

    bool st_ok = self_test_100(seed_deg9) && self_test_100(seed_unr);

    std::atomic<int> best_deg9_i10(count_i10(seed_deg9));
    std::atomic<int> best_unr_i10(count_i10(seed_unr));
    std::vector<uint64_t> best_deg9(seed_deg9, seed_deg9 + N);
    std::vector<uint64_t> best_unr(seed_unr, seed_unr + N);
    uint64_t total_evals = 0;
    uint64_t total_tunnel_steps = 0;

    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026121840ULL + (uint64_t)tid * 999979ULL);
        bool deg9_mode = (tid % 2 == 0);
        uint64_t adj[N];
        for (int i = 0; i < N; ++i) adj[i] = deg9_mode ? seed_deg9[i] : seed_unr[i];

        int cur_t = count_tri(adj);
        int cur_i10 = count_i10(adj);
        uint64_t loc_evals = 0;
        uint64_t loc_tunnel = 0;
        int tabu[N][N];
        for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) tabu[i][j] = 0;

        int iter = 0;
        while (true) {
            if ((iter & 15) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || best_unr_i10.load() == 0) break;
            }
            iter++;

            int best_E = 100000000;
            int bu = -1, bv = -1, bw = -1;
            int b_t = cur_t, b_i10 = cur_i10;

            for (int s = 0; s < 32; ++s) {
                int u = rng() % N, v = rng() % N;
                if (u == v) continue;
                if (u > v) std::swap(u, v);
                if (tabu[u][v] > iter) continue;

                bool has = (adj[u] >> v) & 1ULL;
                if (!has) {
                    if (deg9_mode && (__builtin_popcountll(adj[u]) >= 9 || __builtin_popcountll(adj[v]) >= 9)) continue;
                    int dt = delta_tri_toggle(adj, u, v);
                    if (cur_t + dt <= 2) {
                        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                        int ni = count_i10(adj, 120);
                        loc_evals++;
                        int E = 2000 * (cur_t + dt) + 500 * ni;
                        if (E < best_E) { best_E = E; bu = u; bv = v; bw = -1; b_t = cur_t + dt; b_i10 = ni; }
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    }
                    uint64_t common = adj[u] & adj[v];
                    if (cur_t == 0 && __builtin_popcountll(common) == 1) {
                        int w = __builtin_ctzll(common);
                        if (deg9_mode && __builtin_popcountll(adj[v]) >= 9) continue;
                        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                        adj[u] ^= (1ULL << w); adj[w] ^= (1ULL << u);
                        int ni = count_i10(adj, 120);
                        loc_evals++;
                        int E = 500 * ni;
                        if (E < best_E) { best_E = E; bu = u; bv = v; bw = w; b_t = 0; b_i10 = ni; }
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                        adj[u] |= (1ULL << w); adj[w] |= (1ULL << u);
                    }
                } else if (cur_t > 0) {
                    int dt = delta_tri_toggle(adj, u, v);
                    if (dt < 0) {
                        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                        int ni = count_i10(adj, 120);
                        loc_evals++;
                        int E = 2000 * (cur_t + dt) + 500 * ni;
                        if (E < best_E) { best_E = E; bu = u; bv = v; bw = -1; b_t = cur_t + dt; b_i10 = ni; }
                        adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                    }
                }
            }

            if (bu >= 0) {
                adj[bu] ^= (1ULL << bv); adj[bv] ^= (1ULL << bu);
                if (bw >= 0) { adj[bu] ^= (1ULL << bw); adj[bw] ^= (1ULL << bu); }
                cur_t = b_t;
                cur_i10 = b_i10;
                if (cur_t > 0) loc_tunnel++;
                tabu[bu][bv] = iter + 7 + (int)(rng() % 9);

                if (cur_t == 0) {
                    int maxd = 0;
                    for (int i = 0; i < N; ++i) maxd = std::max(maxd, (int)__builtin_popcountll(adj[i]));
                    if (maxd <= 9 && cur_i10 < best_deg9_i10.load()) {
                        #pragma omp critical
                        {
                            if (cur_i10 < best_deg9_i10.load()) {
                                best_deg9_i10.store(cur_i10);
                                best_deg9.assign(adj, adj + N);
                            }
                        }
                    }
                    if (cur_i10 < best_unr_i10.load()) {
                        #pragma omp critical
                        {
                            if (cur_i10 < best_unr_i10.load()) {
                                best_unr_i10.store(cur_i10);
                                best_unr.assign(adj, adj + N);
                            }
                        }
                    }
                }
            } else {
                for (int i = 0; i < N; ++i) adj[i] = deg9_mode ? seed_deg9[i] : seed_unr[i];
                cur_t = 0;
                cur_i10 = deg9_mode ? best_deg9_i10.load() : best_unr_i10.load();
            }
        }

        #pragma omp critical
        {
            total_evals += loc_evals;
            total_tunnel_steps += loc_tunnel;
        }
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << (st_ok ? 1 : 0) << " " << total_evals << " " << total_tunnel_steps
              << " " << best_deg9_i10.load() << " " << best_unr_i10.load() << " " << el << "\n";
    for (int i = 0; i < N; ++i) { if (i) std::cout << " "; std::cout << best_deg9[i]; }
    std::cout << "\n";
    for (int i = 0; i < N; ++i) { if (i) std::cout << " "; std::cout << best_unr[i]; }
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_tunneling_tabu(
    budget_s: float = 20.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "tabu40.cpp")
        exe = os.path.join(td, "tabu40")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_TABU_N40_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"tabu40 compile failed: {cproc.stderr}")
        inp = (
            " ".join(str(x) for x in SEED_DEG9_MASKS)
            + "\n"
            + " ".join(str(x) for x in SEED_UNRESTR_MASKS)
            + "\n"
        )
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads)],
            input=inp,
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"tabu40 run failed: {rproc.stderr}")

        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        p = lines[0].split()
        best_d9 = [int(tok) for tok in lines[1].split()]
        best_unr = [int(tok) for tok in lines[2].split()]
        stats = {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(float(p[6]), 3),
            "threads": threads,
            "self_test_100_passed": (int(p[1]) == 1),
            "evaluations": int(p[2]),
            "triangle_tunnel_steps": int(p[3]),
            "best_deg9_i10": int(p[4]),
            "best_unrestricted_i10": int(p[5]),
        }
    return stats, best_d9, best_unr


def main() -> int:
    t_all = time.time()
    smoke = "--smoke" in sys.argv
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    v_d9_init = verify_graph(SEED_DEG9_MASKS)
    v_unr_init = verify_graph(SEED_UNRESTR_MASKS)
    if not v_d9_init["ok"] or not v_unr_init["ok"]:
        raise RuntimeError("Base n=40 seed verification failed")

    s1, ext_40 = run_stage1_n39_exact_extension_cpsat(
        workers,
        target_n39=2 if smoke else 10,
        harvest_budget_s=2.0 if smoke else 8.0,
    )

    fv_deg9_6v = pick_mhs_plus_k(SEED_DEG9_MASKS, 6)
    fv_unr_6v = pick_mhs_plus_k(SEED_UNRESTR_MASKS, 6)
    cegar_d9, w_d9 = run_hard_cegar_6v(
        "mhs_plus4_deg9_6v", SEED_DEG9_MASKS, fv_deg9_6v, workers, 9, time_limit_s=2.0 if smoke else 12.0
    )
    cegar_unr, w_unr = run_hard_cegar_6v(
        "mhs_plus4_unrestricted_6v", SEED_UNRESTR_MASKS, fv_unr_6v, workers, None, time_limit_s=2.0 if smoke else 12.0
    )

    s3, best_d9, best_unr = run_stage3_cpp_tunneling_tabu(budget_s=2.0 if smoke else 20.0, threads=workers)
    if ext_40:
        best_unr = ext_40
    if w_d9:
        best_d9 = w_d9
    if w_unr:
        best_unr = w_unr

    v_d9 = verify_graph(best_d9)
    v_unr = verify_graph(best_unr)
    if not v_d9["ok"] or not v_unr["ok"]:
        raise RuntimeError("Final n=40 witness verification failed")

    target_ok = bool(v_d9["is_r3_10_witness"] or v_unr["is_r3_10_witness"])
    result = {
        "paket_kodu": "STRAT-B148296860",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v34_b148",
        "smoke_mode": smoke,
        "target_r3_10_40_verified": target_ok,
        "status": "KANITLI" if target_ok else "ACIK",
        "oeis_notes": {
            "A000791": "Ramsey numbers R(3,n): 1, 3, 6, 9, 14, 18, 23, 28, 36 (R(3,10) in {40, 41}; Angeltveit EJC 32(4) 2025)."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_n39_exact_extension_cpsat": s1,
        "stage2_6vertex_mhs_hard_cegar_cpsat": {
            "runs": [cegar_d9, cegar_unr],
            "witness_found": bool(w_d9 or w_unr),
        },
        "stage3_cpp_tunneling_tabu": s3,
        "best_deg9_verification": v_d9,
        "best_deg9_adj_masks": best_d9,
        "best_unrestricted_verification": v_unr,
        "best_unrestricted_adj_masks": best_unr,
    }
    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
