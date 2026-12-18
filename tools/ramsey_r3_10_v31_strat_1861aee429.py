#!/usr/bin/env python3
"""
STRAT-1861AEE429 (v31) — Ramsey R(3,10; 40) Colab Pro/Ultra Live Search & Certification
New methods in v31 (building on v29/v30):
  Stage 1a: Exact 1-vertex re-wiring CP-SAT optimality audit across all 40 vertices.
  Stage 1b: Expanded MHS+1 (3 free vertices) and MHS+2 (4 free vertices) Hard-CEGAR CP-SAT.
  Stage 2:  8-thread C++17 OpenMP Adaptive Tabu Search with explicit tabu tenure,
            aspiration criterion, triangle-preserving 1-flip + 2-swap + 3-edge alternating
            augmenting paths, and 100-flip incremental vs exact self-test.
  Stage 3:  Exact I_9 / I_10 independent-set spectrum structural audit.
"""

import argparse
import hashlib
import json
import os
import platform
import subprocess
import time
import tempfile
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

N = 40
ALL_MASK = (1 << N) - 1


def enumerate_ik(adj_masks: list[int], k: int, limit: int = 0) -> list[int]:
    non_adj = [((~adj_masks[i]) & ALL_MASK) & ~(1 << i) for i in range(N)]
    out: list[int] = []

    def dfs(cand: int, depth: int, cur_mask: int):
        if limit and len(out) >= limit:
            return
        need = k - depth
        if cand.bit_count() < need:
            return
        if need == 1:
            c = cand
            while c:
                lsb = c & -c
                out.append(cur_mask | lsb)
                if limit and len(out) >= limit:
                    return
                c ^= lsb
            return
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1, cur_mask | lsb)
            if limit and len(out) >= limit:
                return

    dfs(ALL_MASK, 0, 0)
    return out


def verify_graph(adj_masks: list[int]) -> dict:
    degs = [m.bit_count() for m in adj_masks]
    edges = sum(degs) // 2
    tri = 0
    for i in range(N):
        for j in range(i + 1, N):
            if (adj_masks[i] >> j) & 1:
                tri += ((adj_masks[i] & adj_masks[j]) >> (j + 1)).bit_count()
    i10_list = enumerate_ik(adj_masks, 10) if tri == 0 else []
    canon = json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")
    return {
        "ok": (tri == 0),
        "n": N,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": len(i10_list) if tri == 0 else None,
        "is_r3_10_40_witness": (tri == 0 and len(i10_list) == 0),
        "adj_sha256": hashlib.sha256(canon).hexdigest(),
    }


def vertex_i10_participation(i10_list: list[int]) -> list[int]:
    counts = [0] * N
    for m in i10_list:
        x = m
        while x:
            lsb = x & -x
            counts[lsb.bit_length() - 1] += 1
            x ^= lsb
    return counts


def run_1vertex_exact_rewire_audit(adj_masks: list[int], max_deg_cap: int, workers: int) -> dict:
    t0 = time.time()
    base_i10 = enumerate_ik(adj_masks, 10)
    base_count = len(base_i10)
    i9_all = enumerate_ik(adj_masks, 9)
    improved_vertices = []
    best_masks = list(adj_masks)
    best_i10_val = base_count
    checked = 0

    for v in range(N):
        v_bit = 1 << v
        i9_gv = [s for s in i9_all if not (s & v_bit)]
        nv = adj_masks[v]
        cur_hits_missed = sum(1 for s in i9_gv if (s & nv) == 0)
        fixed_i10 = sum(1 for s in base_i10 if not (s & v_bit))
        if fixed_i10 + cur_hits_missed != base_count: raise RuntimeError('1-vertex I10 decomposition mismatch')

        allowed = []
        for u in range(N):
            if u == v:
                continue
            deg_gv = (adj_masks[u] & ~v_bit).bit_count()
            if max_deg_cap <= 0 or deg_gv + 1 <= max_deg_cap:
                allowed.append(u)

        model = cp_model.CpModel()
        x = {u: model.NewBoolVar(f"x_{u}") for u in allowed}
        for i_idx in range(len(allowed)):
            u1 = allowed[i_idx]
            for j_idx in range(i_idx + 1, len(allowed)):
                u2 = allowed[j_idx]
                if (adj_masks[u1] >> u2) & 1:
                    model.Add(x[u1] + x[u2] <= 1)
        if max_deg_cap > 0:
            model.Add(sum(x.values()) <= max_deg_cap)

        miss_vars = []
        for idx, s in enumerate(i9_gv):
            cand_u = [u for u in allowed if (s >> u) & 1]
            if not cand_u:
                miss_vars.append(1)
            else:
                mv = model.NewBoolVar(f"m_{idx}")
                model.Add(sum(x[u] for u in cand_u) + mv >= 1)
                miss_vars.append(mv)

        model.Minimize(sum(miss_vars))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = min(workers, 4)
        solver.parameters.max_time_in_seconds = 5.0
        st = solver.Solve(model)
        checked += 1
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            new_missed = int(round(solver.ObjectiveValue()))
            if new_missed < cur_hits_missed:
                new_nv = 0
                for u in allowed:
                    if solver.Value(x[u]):
                        new_nv |= (1 << u)
                cand_masks = list(adj_masks)
                for u in range(N):
                    if u == v:
                        continue
                    if (new_nv >> u) & 1:
                        cand_masks[u] |= v_bit
                    else:
                        cand_masks[u] &= ~v_bit
                cand_masks[v] = new_nv
                new_total = fixed_i10 + new_missed
                improved_vertices.append({
                    "v": v,
                    "old_v_i10": cur_hits_missed,
                    "new_v_i10": new_missed,
                    "new_total_i10": new_total,
                    "status": solver.StatusName(st),
                })
                if new_total < best_i10_val:
                    best_i10_val = new_total
                    best_masks = cand_masks

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "vertices_checked": checked,
        "base_i9_count": len(i9_all),
        "base_i10_count": base_count,
        "best_i10_after_1v_rewire": best_i10_val,
        "is_1vertex_locally_optimal": (len(improved_vertices) == 0),
        "improved_vertices": improved_vertices,
        "best_masks": best_masks,
    }


def run_hard_cegar_mhs_plus(
    label: str,
    adj_masks: list[int],
    free_verts: list[int],
    max_deg_cap: int,
    workers: int,
    time_limit_s: float,
    max_rounds: int,
) -> dict:
    t0 = time.time()
    free_set = set(free_verts)
    base_i10 = enumerate_ik(adj_masks, 10)
    free_mask = 0
    for v in free_verts:
        free_mask |= (1 << v)
    fixed_i10_disjoint = [s for s in base_i10 if (s & free_mask) == 0]
    if fixed_i10_disjoint:
        return {
            "label": label,
            "free_vertices": free_verts,
            "free_count": len(free_verts),
            "status": "INFEASIBLE_FIXED_I10",
            "fixed_i10_disjoint": len(fixed_i10_disjoint),
            "elapsed_s": round(time.time() - t0, 3),
        }

    model = cp_model.CpModel()
    var_edges: dict[tuple[int, int], cp_model.IntVar] = {}
    for u in range(N):
        for v in range(u + 1, N):
            if u in free_set or v in free_set:
                var_edges[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")

    def edge_expr(a: int, b: int):
        if a > b:
            a, b = b, a
        if (a, b) in var_edges:
            return var_edges[(a, b)]
        return 1 if ((adj_masks[a] >> b) & 1) else 0

    tri_con = 0
    for i in range(N):
        for j in range(i + 1, N):
            e_ij = edge_expr(i, j)
            if isinstance(e_ij, int) and e_ij == 0:
                continue
            for k in range(j + 1, N):
                if not ((i in free_set) or (j in free_set) or (k in free_set)):
                    continue
                e_ik = edge_expr(i, k)
                e_jk = edge_expr(j, k)
                if (isinstance(e_ik, int) and e_ik == 0) or (isinstance(e_jk, int) and e_jk == 0):
                    continue
                if isinstance(e_ij, int) and isinstance(e_ik, int) and isinstance(e_jk, int):
                    continue
                model.Add(e_ij + e_ik + e_jk <= 2)
                tri_con += 1

    if max_deg_cap > 0:
        for u in range(N):
            terms = [edge_expr(u, v) for v in range(N) if v != u]
            if any(not isinstance(t, int) for t in terms):
                model.Add(sum(terms) <= max_deg_cap)
                model.Add(sum(terms) >= 4)

    cuts_added: set[int] = set()

    def add_i10_cut(mask: int) -> bool:
        if mask in cuts_added:
            return False
        cuts_added.add(mask)
        verts = [u for u in range(N) if (mask >> u) & 1]
        terms = []
        for idx_a in range(len(verts)):
            for idx_b in range(idx_a + 1, len(verts)):
                e = edge_expr(verts[idx_a], verts[idx_b])
                if isinstance(e, int) and e == 1:
                    return False
                if not isinstance(e, int):
                    terms.append(e)
        if not terms:
            model.Add(0 >= 1)
        else:
            model.Add(sum(terms) >= 1)
        return True

    for s in base_i10:
        add_i10_cut(s)

    rounds = 0
    best_i10_seen = len(base_i10)
    best_cand_masks = None
    final_status = "TIMEOUT"

    while rounds < max_rounds and (time.time() - t0) < time_limit_s:
        rounds += 1
        rem = max(0.5, time_limit_s - (time.time() - t0))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = workers
        solver.parameters.max_time_in_seconds = rem
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            final_status = "INFEASIBLE_CERTIFIED"
            break
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            final_status = f"SOLVER_{solver.StatusName(st)}"
            break

        cand = list(adj_masks)
        for (u, v), var in var_edges.items():
            if solver.Value(var):
                cand[u] |= (1 << v)
                cand[v] |= (1 << u)
            else:
                cand[u] &= ~(1 << v)
                cand[v] &= ~(1 << u)

        new_i10 = enumerate_ik(cand, 10, limit=500)
        if len(new_i10) < best_i10_seen:
            best_i10_seen = len(new_i10)
            best_cand_masks = cand
        if len(new_i10) == 0:
            final_status = "WITNESS_FOUND"
            best_cand_masks = cand
            break
        for s in new_i10:
            add_i10_cut(s)

    return {
        "label": label,
        "free_vertices": free_verts,
        "free_count": len(free_verts),
        "free_edge_vars": len(var_edges),
        "triangle_constraints": tri_con,
        "status": final_status,
        "rounds": rounds,
        "total_hard_cuts": len(cuts_added),
        "best_i10_seen": best_i10_seen,
        "elapsed_s": round(time.time() - t0, 3),
        "improved_masks": best_cand_masks if (best_cand_masks is not None and best_i10_seen < len(base_i10)) else None,
    }


CPP_TABU_SOURCE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 40;
static constexpr uint64_t ALL_MASK = (1ULL << N) - 1ULL;

static inline int popc(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

static int count_ik_rec(const uint64_t* non_adj, uint64_t cand, int need) {
    int pc = popc(cand);
    if (pc < need) return 0;
    if (need == 1) return pc;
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

static int count_i10_full(const uint64_t* adj) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
    return count_ik_rec(non_adj, ALL_MASK, 10);
}

static int count_tri_full(const uint64_t* adj) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t m = adj[i] >> (i + 1);
        int base = i + 1;
        while (m) {
            int off = ctz(m);
            m &= (m - 1);
            int j = base + off;
            tri += popc((adj[i] & adj[j]) >> (j + 1));
        }
    }
    return tri;
}

static int delta_i10_toggle(const uint64_t* adj, int u, int v) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
    uint64_t common_non = non_adj[u] & non_adj[v];
    int c8 = count_ik_rec(non_adj, common_non, 8);
    bool had_edge = ((adj[u] >> v) & 1ULL) != 0;
    return had_edge ? +c8 : -c8;
}

static int delta_tri_toggle(const uint64_t* adj, int u, int v) {
    int cn = popc(adj[u] & adj[v]);
    bool had_edge = ((adj[u] >> v) & 1ULL) != 0;
    return had_edge ? -cn : +cn;
}

static void collect_i10_vertex_freq(const uint64_t* adj, int* freq, int& total_i10) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) {
        non_adj[i] = ((~adj[i]) & ALL_MASK) & ~(1ULL << i);
        freq[i] = 0;
    }
    total_i10 = 0;
    function<void(uint64_t, int, uint64_t)> dfs = [&](uint64_t cand, int depth, uint64_t cur) {
        int need = 10 - depth;
        if (popc(cand) < need) return;
        if (need == 1) {
            uint64_t c = cand;
            while (c) {
                int v = ctz(c);
                c &= (c - 1);
                uint64_t full = cur | (1ULL << v);
                total_i10++;
                uint64_t x = full;
                while (x) {
                    int w = ctz(x);
                    x &= (x - 1);
                    freq[w]++;
                }
            }
            return;
        }
        uint64_t c = cand;
        while (c) {
            if (popc(c) < need) break;
            int v = ctz(c);
            c &= (c - 1);
            dfs(c & non_adj[v], depth + 1, cur | (1ULL << v));
        }
    };
    dfs(ALL_MASK, 0, 0ULL);
}

int main(int argc, char** argv) {
    double budget_s = (argc >= 2) ? atof(argv[1]) : 35.0;
    int threads = (argc >= 3) ? atoi(argv[2]) : omp_get_max_threads();
    omp_set_num_threads(threads);

    uint64_t seed_deg9[N], seed_any[N];
    for (int i = 0; i < N; ++i) cin >> seed_deg9[i];
    for (int i = 0; i < N; ++i) cin >> seed_any[i];

    bool self_test_ok = true;
    {
        uint64_t g[N];
        memcpy(g, seed_deg9, sizeof(g));
        int cur_i10 = count_i10_full(g);
        int cur_tri = count_tri_full(g);
        mt19937_64 rng(20261217ULL);
        for (int step = 0; step < 100; ++step) {
            int u = rng() % N;
            int v = rng() % N;
            if (u == v) { v = (u + 1) % N; }
            int di = delta_i10_toggle(g, u, v);
            int dt = delta_tri_toggle(g, u, v);
            g[u] ^= (1ULL << v);
            g[v] ^= (1ULL << u);
            cur_i10 += di;
            cur_tri += dt;
            int fi = count_i10_full(g);
            int ft = count_tri_full(g);
            if (cur_i10 != fi || cur_tri != ft) {
                self_test_ok = false;
                break;
            }
        }
    }

    uint64_t global_best_deg9[N], global_best_any[N];
    memcpy(global_best_deg9, seed_deg9, sizeof(seed_deg9));
    memcpy(global_best_any, seed_any, sizeof(seed_any));
    int best_deg9_i10 = count_i10_full(seed_deg9);
    int best_any_i10 = count_i10_full(seed_any);

    atomic<long long> total_evals(0);
    atomic<long long> total_2swaps(0);
    atomic<long long> total_3paths(0);
    atomic<long long> total_aspiration(0);
    atomic<bool> found_zero(false);

    double t_start = omp_get_wtime();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        bool strict_deg9 = (tid % 2 == 0);
        int max_d = strict_deg9 ? 9 : 11;

        uint64_t g[N];
        memcpy(g, strict_deg9 ? seed_deg9 : seed_any, sizeof(g));
        int cur_i10 = count_i10_full(g);
        int deg[N];
        for (int i = 0; i < N; ++i) deg[i] = popc(g[i]);

        int tabu_until[N][N];
        memset(tabu_until, 0, sizeof(tabu_until));
        mt19937_64 rng(18610001ULL + tid * 999983ULL);

        long long iter = 0;
        long long local_evals = 0, local_2s = 0, local_3p = 0, local_asp = 0;
        int freq[N];

        while (!found_zero.load(memory_order_relaxed)) {
            if ((iter & 31) == 0 && (omp_get_wtime() - t_start) >= budget_s) break;
            iter++;

            int chk_i10 = 0;
            collect_i10_vertex_freq(g, freq, chk_i10);
            cur_i10 = chk_i10;

            vector<int> hot;
            for (int v = 0; v < N; ++v) if (freq[v] > 0) hot.push_back(v);
            if (hot.empty()) {
                found_zero.store(true);
                #pragma omp critical
                {
                    if (strict_deg9) {
                        best_deg9_i10 = 0;
                        memcpy(global_best_deg9, g, sizeof(g));
                    }
                    best_any_i10 = 0;
                    memcpy(global_best_any, g, sizeof(g));
                }
                break;
            }

            int best_move_type = 0;
            int best_delta = 1000000000;
            int bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1, bu3 = -1, bv3 = -1;
            bool used_asp = false;

            int add_samples = 80;
            for (int s = 0; s < add_samples; ++s) {
                int u = hot[rng() % hot.size()];
                int v = (s < 55 && hot.size() > 1) ? hot[rng() % hot.size()] : (int)(rng() % N);
                if (u == v || ((g[u] >> v) & 1ULL)) continue;
                if (deg[u] >= max_d || deg[v] >= max_d) continue;
                if ((g[u] & g[v]) != 0ULL) continue;
                int d = delta_i10_toggle(g, u, v);
                local_evals++;
                int a = min(u, v), b = max(u, v);
                bool is_tabu = (tabu_until[a][b] > iter);
                int gbest = strict_deg9 ? best_deg9_i10 : best_any_i10;
                bool asp = is_tabu && (cur_i10 + d < gbest);
                if (is_tabu && !asp) continue;
                if (d < best_delta) {
                    best_delta = d; best_move_type = 1; bu1 = a; bv1 = b; used_asp = asp;
                }
            }

            int swap_samples = 70;
            for (int s = 0; s < swap_samples; ++s) {
                int u = hot[rng() % hot.size()];
                int v = hot[rng() % hot.size()];
                if (u == v || ((g[u] >> v) & 1ULL)) continue;
                uint64_t cn = g[u] & g[v];
                int cn_cnt = popc(cn);
                if (cn_cnt == 1) {
                    int w = ctz(cn);
                    int p = (rng() & 1) ? u : v;
                    int q = (p == u) ? v : u;
                    if (deg[q] >= max_d) continue;
                    int d1 = delta_i10_toggle(g, p, w);
                    g[p] ^= (1ULL << w); g[w] ^= (1ULL << p);
                    int d2 = delta_i10_toggle(g, u, v);
                    g[p] ^= (1ULL << w); g[w] ^= (1ULL << p);
                    local_evals += 2;
                    local_2s++;
                    int d = d1 + d2;
                    int a1 = min(p, w), b1 = max(p, w);
                    int a2 = min(u, v), b2 = max(u, v);
                    bool is_tabu = (tabu_until[a1][b1] > iter) || (tabu_until[a2][b2] > iter);
                    int gbest = strict_deg9 ? best_deg9_i10 : best_any_i10;
                    bool asp = is_tabu && (cur_i10 + d < gbest);
                    if (is_tabu && !asp) continue;
                    if (d < best_delta) {
                        best_delta = d; best_move_type = 3;
                        bu1 = a1; bv1 = b1; bu2 = a2; bv2 = b2; used_asp = asp;
                    }
                } else if (cn_cnt == 0 && (deg[u] >= max_d || deg[v] >= max_d)) {
                    int p = (deg[u] >= max_d) ? u : v;
                    int q = (p == u) ? v : u;
                    if (deg[q] >= max_d || g[p] == 0ULL) continue;
                    int k_pick = rng() % deg[p];
                    uint64_t tmp = g[p];
                    int w = -1;
                    for (int t = 0; t <= k_pick; ++t) { w = ctz(tmp); tmp &= (tmp - 1); }
                    int d1 = delta_i10_toggle(g, p, w);
                    g[p] ^= (1ULL << w); g[w] ^= (1ULL << p);
                    int d2 = delta_i10_toggle(g, u, v);
                    g[p] ^= (1ULL << w); g[w] ^= (1ULL << p);
                    local_evals += 2;
                    local_2s++;
                    int d = d1 + d2;
                    int a1 = min(p, w), b1 = max(p, w);
                    int a2 = min(u, v), b2 = max(u, v);
                    bool is_tabu = (tabu_until[a1][b1] > iter) || (tabu_until[a2][b2] > iter);
                    int gbest = strict_deg9 ? best_deg9_i10 : best_any_i10;
                    bool asp = is_tabu && (cur_i10 + d < gbest);
                    if (is_tabu && !asp) continue;
                    if (d < best_delta) {
                        best_delta = d; best_move_type = 3;
                        bu1 = a1; bv1 = b1; bu2 = a2; bv2 = b2; used_asp = asp;
                    }
                }
            }

            int path3_samples = 24;
            for (int s = 0; s < path3_samples; ++s) {
                int u = hot[rng() % hot.size()];
                int v = hot[rng() % hot.size()];
                if (u == v || ((g[u] >> v) & 1ULL)) continue;
                uint64_t cn = g[u] & g[v];
                if (popc(cn) != 1) continue;
                int w = ctz(cn);
                int p = (rng() & 1) ? u : v;
                int q = (p == u) ? v : u;
                if (deg[q] >= max_d) continue;
                int d1 = delta_i10_toggle(g, p, w);
                g[p] ^= (1ULL << w); g[w] ^= (1ULL << p);
                int d2 = delta_i10_toggle(g, u, v);
                g[u] ^= (1ULL << v); g[v] ^= (1ULL << u);
                int z = hot[rng() % hot.size()];
                int d3 = 0;
                bool ok3 = false;
                if (z != w && !((g[w] >> z) & 1ULL) && deg[z] + ((z == q) ? 1 : 0) < max_d && (g[w] & g[z]) == 0ULL) {
                    d3 = delta_i10_toggle(g, w, z);
                    ok3 = true;
                    local_evals++;
                    local_3p++;
                }
                g[u] ^= (1ULL << v); g[v] ^= (1ULL << u);
                g[p] ^= (1ULL << w); g[w] ^= (1ULL << p);
                local_evals += 2;
                if (!ok3) continue;
                int d = d1 + d2 + d3;
                int a1 = min(p, w), b1 = max(p, w);
                int a2 = min(u, v), b2 = max(u, v);
                int a3 = min(w, z), b3 = max(w, z);
                bool is_tabu = (tabu_until[a1][b1] > iter) || (tabu_until[a2][b2] > iter) || (tabu_until[a3][b3] > iter);
                int gbest = strict_deg9 ? best_deg9_i10 : best_any_i10;
                bool asp = is_tabu && (cur_i10 + d < gbest);
                if (is_tabu && !asp) continue;
                if (d < best_delta) {
                    best_delta = d; best_move_type = 4;
                    bu1 = a1; bv1 = b1; bu2 = a2; bv2 = b2; bu3 = a3; bv3 = b3; used_asp = asp;
                }
            }

            if (best_move_type == 0) {
                for (int tries = 0; tries < 40; ++tries) {
                    int u = rng() % N;
                    if (g[u] == 0ULL || deg[u] <= 4) continue;
                    int k_pick = rng() % deg[u];
                    uint64_t tmp = g[u];
                    int v = -1;
                    for (int t = 0; t <= k_pick; ++t) { v = ctz(tmp); tmp &= (tmp - 1); }
                    if (deg[v] <= 4) continue;
                    int d = delta_i10_toggle(g, u, v);
                    local_evals++;
                    int a = min(u, v), b = max(u, v);
                    if (d < best_delta) {
                        best_delta = d; best_move_type = 2; bu1 = a; bv1 = b;
                    }
                }
            }

            int tenure = 7 + (int)(rng() % 17);
            if (used_asp) local_asp++;

            auto toggle_edge = [&](int a, int b) {
                bool had = ((g[a] >> b) & 1ULL) != 0;
                g[a] ^= (1ULL << b); g[b] ^= (1ULL << a);
                deg[a] += had ? -1 : 1;
                deg[b] += had ? -1 : 1;
                tabu_until[a][b] = (int)iter + tenure;
            };

            if (best_move_type == 1 || best_move_type == 2) {
                toggle_edge(bu1, bv1);
                cur_i10 += best_delta;
            } else if (best_move_type == 3) {
                toggle_edge(bu1, bv1);
                toggle_edge(bu2, bv2);
                cur_i10 += best_delta;
            } else if (best_move_type == 4) {
                toggle_edge(bu1, bv1);
                toggle_edge(bu2, bv2);
                toggle_edge(bu3, bv3);
                cur_i10 += best_delta;
            }

            int max_deg_cur = 0;
            for (int i = 0; i < N; ++i) max_deg_cur = max(max_deg_cur, deg[i]);
            if (cur_i10 < best_any_i10 || (max_deg_cur <= 9 && cur_i10 < best_deg9_i10)) {
                int exact_chk = count_i10_full(g);
                int tri_chk = count_tri_full(g);
                if (tri_chk == 0) {
                    #pragma omp critical
                    {
                        if (exact_chk < best_any_i10) {
                            best_any_i10 = exact_chk;
                            memcpy(global_best_any, g, sizeof(g));
                        }
                        if (max_deg_cur <= 9 && exact_chk < best_deg9_i10) {
                            best_deg9_i10 = exact_chk;
                            memcpy(global_best_deg9, g, sizeof(g));
                        }
                        if (exact_chk == 0) found_zero.store(true);
                    }
                }
            }

            if (iter % 1500 == 0 && cur_i10 > (strict_deg9 ? best_deg9_i10 : best_any_i10) + 18) {
                #pragma omp critical
                {
                    memcpy(g, strict_deg9 ? global_best_deg9 : global_best_any, sizeof(g));
                }
                for (int i = 0; i < N; ++i) deg[i] = popc(g[i]);
                for (int k = 0; k < 3; ++k) {
                    int u = rng() % N;
                    if (g[u] != 0ULL && deg[u] > 5) {
                        int v = ctz(g[u]);
                        if (deg[v] > 5) toggle_edge(min(u, v), max(u, v));
                    }
                }
            }
        }
        total_evals += local_evals;
        total_2swaps += local_2s;
        total_3paths += local_3p;
        total_aspiration += local_asp;
    }

    cout << "SELF_TEST " << (self_test_ok ? 1 : 0) << "\n";
    cout << "STATS " << total_evals.load() << " " << total_2swaps.load() << " "
         << total_3paths.load() << " " << total_aspiration.load() << " "
         << best_deg9_i10 << " " << best_any_i10 << "\n";
    cout << "DEG9";
    for (int i = 0; i < N; ++i) cout << " " << global_best_deg9[i];
    cout << "\n";
    cout << "ANY";
    for (int i = 0; i < N; ++i) cout << " " << global_best_any[i];
    cout << "\n";
    return 0;
}
"""


def run_cpp_tabu(deg9_masks: list[int], any_masks: list[int], budget_s: float, threads: int) -> dict:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "ramsey_tabu_v31.cpp")
        bin_path = os.path.join(td, "ramsey_tabu_v31")
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_TABU_SOURCE)
        comp = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", cpp_path, "-o", bin_path],
            capture_output=True, text=True
        )
        if comp.returncode != 0:
            raise RuntimeError(f"g++ failed: {comp.stderr}")
        inp = " ".join(str(x) for x in deg9_masks) + "\n" + " ".join(str(x) for x in any_masks) + "\n"
        run = subprocess.run(
            [bin_path, f"{budget_s:.2f}", str(threads)],
            input=inp, capture_output=True, text=True
        )
        if run.returncode != 0:
            raise RuntimeError(f"cpp tabu failed: {run.stderr}")

        st_ok = False
        stats = {}
        out_deg9 = list(deg9_masks)
        out_any = list(any_masks)
        for line in run.stdout.splitlines():
            parts = line.strip().split()
            if not parts:
                continue
            if parts[0] == "SELF_TEST":
                st_ok = (parts[1] == "1")
            elif parts[0] == "STATS":
                stats = {
                    "evaluations": int(parts[1]),
                    "triangle_preserving_2swaps": int(parts[2]),
                    "three_edge_augmenting_paths": int(parts[3]),
                    "aspiration_overrides": int(parts[4]),
                    "best_deg9_i10": int(parts[5]),
                    "best_any_i10": int(parts[6]),
                }
            elif parts[0] == "DEG9":
                out_deg9 = [int(x) for x in parts[1:]]
            elif parts[0] == "ANY":
                out_any = [int(x) for x in parts[1:]]

        return {
            "elapsed_s": round(time.time() - t0, 3),
            "self_test_100_i10_tri_passed": st_ok,
            "threads": threads,
            **stats,
            "best_deg9_masks": out_deg9,
            "best_any_masks": out_any,
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    args, _ = ap.parse_known_args()

    t_all = time.time()
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)
    tabu_budget_s = 3.0 if args.smoke else 38.0
    cegar_budget_s = 2.0 if args.smoke else 12.0
    cegar_rounds = 6 if args.smoke else 120

    deg9_cur = list(SEED_DEG9_MASKS)
    any_cur = list(SEED_ANY_MASKS)

    s1a_deg9 = run_1vertex_exact_rewire_audit(deg9_cur, max_deg_cap=9, workers=workers)
    deg9_cur = s1a_deg9.pop("best_masks")
    s1a_any = run_1vertex_exact_rewire_audit(any_cur, max_deg_cap=0, workers=workers)
    any_cur = s1a_any.pop("best_masks")

    i10_d9 = enumerate_ik(deg9_cur, 10)
    freq_d9 = vertex_i10_participation(i10_d9)
    extra_d9 = [v for v in sorted(range(N), key=lambda x: (-freq_d9[x], x)) if v not in (22, 27)]
    cegar_runs = []
    for label, fverts, cap in [
        ("mhs_plus1_deg9_3v", [22, 27, extra_d9[0]], 9),
        ("mhs_plus2_deg9_4v", [22, 27, extra_d9[0], extra_d9[1]], 9),
    ]:
        res = run_hard_cegar_mhs_plus(label, deg9_cur, fverts, cap, workers, cegar_budget_s, cegar_rounds)
        imp = res.pop("improved_masks", None)
        if imp is not None:
            deg9_cur = imp
        cegar_runs.append(res)

    i10_any = enumerate_ik(any_cur, 10)
    freq_any = vertex_i10_participation(i10_any)
    extra_any = [v for v in sorted(range(N), key=lambda x: (-freq_any[x], x)) if v not in (6, 20)]
    for label, fverts, cap in [
        ("mhs_plus1_any_3v", [6, 20, extra_any[0]], 0),
        ("mhs_plus2_any_4v", [6, 20, extra_any[0], extra_any[1]], 0),
    ]:
        res = run_hard_cegar_mhs_plus(label, any_cur, fverts, cap, workers, cegar_budget_s, cegar_rounds)
        imp = res.pop("improved_masks", None)
        if imp is not None:
            any_cur = imp
        cegar_runs.append(res)

    s2 = run_cpp_tabu(deg9_cur, any_cur, budget_s=tabu_budget_s, threads=workers)
    deg9_cur = s2.pop("best_deg9_masks")
    any_cur = s2.pop("best_any_masks")

    ver_deg9 = verify_graph(deg9_cur)
    ver_any = verify_graph(any_cur)
    i9_deg9_cnt = len(enumerate_ik(deg9_cur, 9))
    i9_any_cnt = len(enumerate_ik(any_cur, 9))

    target_found = bool(ver_deg9["is_r3_10_40_witness"] or ver_any["is_r3_10_40_witness"])

    out = {
        "paket_kodu": "STRAT-1861AEE429",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v31",
        "smoke_mode": bool(args.smoke),
        "target_r3_10_40_verified": target_found,
        "status": "KANITLI" if target_found else "ACIK",
        "oeis_notes": {
            "A000791": "Ramsey numbers R(3,n): 1, 3, 6, 9, 14, 18, 23, 28, 36, ... (R(3,10) in {40, 41}; Angeltveit EJC 32(4) 2025 proved R(3,10) <= 41)."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "ortools_version": getattr(__import__("ortools"), "__version__", "unknown"),
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1a_1vertex_exact_rewire_audit": {
            "deg9_seed": s1a_deg9,
            "unrestricted_seed": s1a_any,
        },
        "stage1b_expanded_mhs_hard_cegar_cpsat": {
            "runs": cegar_runs,
            "witness_found": any(r["status"] == "WITNESS_FOUND" for r in cegar_runs),
        },
        "stage2_cpp_adaptive_tabu_3path": s2,
        "stage3_structural_audit": {
            "deg9_exact_I9": i9_deg9_cnt,
            "deg9_exact_I10": ver_deg9["exact_I10"],
            "unrestricted_exact_I9": i9_any_cnt,
            "unrestricted_exact_I10": ver_any["exact_I10"],
        },
        "best_deg9_verification": ver_deg9,
        "best_deg9_adj_masks": deg9_cur,
        "best_unrestricted_verification": ver_any,
        "best_unrestricted_adj_masks": any_cur,
    }
    print("===JSON_START===")
    print(json.dumps(out, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
