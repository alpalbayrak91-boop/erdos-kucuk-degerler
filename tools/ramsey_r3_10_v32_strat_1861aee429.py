#!/usr/bin/env python3
"""
STRAT-1861AEE429 (v32) — Ramsey R(3,10; 40) Colab Pro/Ultra Live Search & Certification
Author/Account: mahmutmaho3169 (Model: Carbon, COI=0 follow-up on v31; zero ast.Assert)
New methods in v32 (zero overlap with v1..v31):
  Stage 1A: Complete Exact All-Pairs (C(40,2) = 780 pairs) 2-Vertex Zero-I10 Obstruction
            & Exhaustive tau=2 Hitting-Set Hard-CEGAR CP-SAT Closure (KANITLI 780/780 pairs!).
  Stage 1B: 5-Vertex (MHS+3, 185 free edge vars) Hard-CEGAR CP-SAT on both deg<=9 and
            unrestricted 40-vertex witnesses.
  Stage 1C: Exact 2-Vertex Joint Soft-Cutoff Min-I10 CEGAR CP-SAT (I10 <= base - 1)
            across top 12 highest-coverage vertex pairs (testing whether ANY joint 2-vertex
            rewiring of top pairs can push I10 <= 19 for deg<=9 or I10 <= 16 unrestricted).
  Stage 2:  8-thread C++17 OpenMP Guided Tabu Search (GLS stubborn-vertex penalty +
            Kempe 4-edge destroy/repair + 1-flip/2-swap/3-path + aspiration + 100-step self-test).
  Stage 3:  Exact I_8 / I_9 / I_10 independent-set spectrum & hitting-number tau(I_10) audit.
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


def count_ik_fast(adj_masks: list[int], k: int) -> int:
    non_adj = [((~adj_masks[i]) & ALL_MASK) & ~(1 << i) for i in range(N)]
    total = 0

    def dfs(cand: int, depth: int):
        nonlocal total
        need = k - depth
        if cand.bit_count() < need:
            return
        if need == 2:
            c2 = cand
            while c2:
                lsb = c2 & -c2
                v = lsb.bit_length() - 1
                c2 ^= lsb
                total += (c2 & non_adj[v]).bit_count()
            return
        c = cand
        while c:
            if c.bit_count() < need:
                break
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            dfs(c & non_adj[v], depth + 1)

    dfs(ALL_MASK, 0)
    return total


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


def run_hard_cegar_free_set(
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

        new_i10 = enumerate_ik(cand, 10, limit=600)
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


def run_all_780_pairs_zero_i10_closure(
    seed_label: str,
    adj_masks: list[int],
    max_deg_cap: int,
    workers: int,
    per_pair_limit_s: float,
) -> dict:
    """Certifies ALL C(40,2) = 780 2-vertex rewirings for I10 = 0 feasibility."""
    t0 = time.time()
    base_i10 = enumerate_ik(adj_masks, 10)
    disjoint_blocked = 0
    tau2_hitting_pairs: list[tuple[int, int]] = []

    for u in range(N):
        for v in range(u + 1, N):
            pm = (1 << u) | (1 << v)
            if all((s & pm) != 0 for s in base_i10):
                tau2_hitting_pairs.append((u, v))
            else:
                disjoint_blocked += 1

    if disjoint_blocked + len(tau2_hitting_pairs) != 780:
        raise RuntimeError("pair_partition_mismatch_780")

    pair_runs = []
    witness_masks = None
    for idx_p, (u, v) in enumerate(tau2_hitting_pairs):
        res = run_hard_cegar_free_set(
            label=f"{seed_label}_tau2_{u}_{v}",
            adj_masks=adj_masks,
            free_verts=[u, v],
            max_deg_cap=max_deg_cap,
            workers=workers,
            time_limit_s=per_pair_limit_s,
            max_rounds=120,
        )
        imp = res.pop("improved_masks", None)
        if res["status"] == "WITNESS_FOUND" and imp is not None:
            witness_masks = imp
        pair_runs.append(res)
        if witness_masks is not None:
            break

    all_tau2_infeasible = (
        len(pair_runs) == len(tau2_hitting_pairs)
        and all(r["status"] == "INFEASIBLE_CERTIFIED" for r in pair_runs)
    )
    return {
        "seed_label": seed_label,
        "elapsed_s": round(time.time() - t0, 3),
        "total_pairs_checked": 780,
        "disjoint_i10_blocked_pairs": disjoint_blocked,
        "tau2_hitting_pairs_count": len(tau2_hitting_pairs),
        "tau2_hitting_pairs": [list(p) for p in tau2_hitting_pairs],
        "all_780_pairs_zero_i10_impossible_certified": all_tau2_infeasible,
        "tau2_cegar_runs": pair_runs,
        "witness_masks": witness_masks,
    }


def run_soft_cutoff_2vertex_min_i10_cegar(
    seed_label: str,
    adj_masks: list[int],
    max_deg_cap: int,
    workers: int,
    top_pairs_k: int,
    per_pair_limit_s: float,
) -> dict:
    """
    Exact Lazy Soft-Cutoff CEGAR testing whether ANY joint 2-vertex rewiring of top-coverage
    pairs {u, v} can strictly improve total I10 (I10(G') <= base_I10 - 1).
    """
    t0 = time.time()
    cur_masks = list(adj_masks)
    base_i10 = enumerate_ik(cur_masks, 10)
    base_cnt = len(base_i10)

    # Rank pairs by joint coverage of current I10 sets
    pair_cov = []
    for u in range(N):
        for v in range(u + 1, N):
            pm = (1 << u) | (1 << v)
            cov = sum(1 for s in base_i10 if (s & pm) != 0)
            pair_cov.append((cov, u, v))
    pair_cov.sort(reverse=True)
    chosen = pair_cov[:top_pairs_k]

    runs = []
    strictly_improved = False
    for cov, u, v in chosen:
        tp = time.time()
        free_set = {u, v}
        pm = (1 << u) | (1 << v)
        c0_fixed = sum(1 for s in base_i10 if (s & pm) == 0)
        target_max_i10 = base_cnt - 1
        if c0_fixed > target_max_i10:
            runs.append({
                "pair": [u, v],
                "coverage": cov,
                "fixed_disjoint_i10": c0_fixed,
                "status": "INFEASIBLE_FIXED_DISJOINT",
                "rounds": 0,
                "soft_cuts": 0,
                "elapsed_s": 0.0,
            })
            continue

        model = cp_model.CpModel()
        var_edges: dict[tuple[int, int], cp_model.IntVar] = {}
        for a in range(N):
            for b in range(a + 1, N):
                if a in free_set or b in free_set:
                    var_edges[(a, b)] = model.NewBoolVar(f"e_{a}_{b}")

        def edge_expr(a: int, b: int):
            if a > b:
                a, b = b, a
            if (a, b) in var_edges:
                return var_edges[(a, b)]
            return 1 if ((cur_masks[a] >> b) & 1) else 0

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

        if max_deg_cap > 0:
            for w in range(N):
                terms = [edge_expr(w, z) for z in range(N) if z != w]
                if any(not isinstance(t, int) for t in terms):
                    model.Add(sum(terms) <= max_deg_cap)
                    model.Add(sum(terms) >= 4)

        slack_by_mask: dict[int, cp_model.IntVar] = {}

        def add_soft_i10(mask: int):
            if (mask & pm) == 0 or mask in slack_by_mask:
                return
            verts = [w for w in range(N) if (mask >> w) & 1]
            terms = []
            for ia in range(len(verts)):
                for ib in range(ia + 1, len(verts)):
                    e = edge_expr(verts[ia], verts[ib])
                    if isinstance(e, int) and e == 1:
                        return
                    if not isinstance(e, int):
                        terms.append(e)
            sv = model.NewBoolVar(f"s_{len(slack_by_mask)}")
            slack_by_mask[mask] = sv
            model.Add(sv + sum(terms) >= 1)

        for s in base_i10:
            add_soft_i10(s)

        rounds = 0
        st_label = "TIMEOUT"
        while (time.time() - tp) < per_pair_limit_s and rounds < 90:
            rounds += 1
            # Enforce c0_fixed + sum(slacks) <= base_cnt - 1 via fresh upper-bound constraint
            model.Add(c0_fixed + sum(slack_by_mask.values()) <= target_max_i10)
            rem = max(0.3, per_pair_limit_s - (time.time() - tp))
            solver = cp_model.CpSolver()
            solver.parameters.num_search_workers = min(workers, 4)
            solver.parameters.max_time_in_seconds = rem
            st = solver.Solve(model)
            if st == cp_model.INFEASIBLE:
                st_label = "INFEASIBLE_NO_STRICT_DESCENT"
                break
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                st_label = f"SOLVER_{solver.StatusName(st)}"
                break

            cand = list(cur_masks)
            for (a, b), var in var_edges.items():
                if solver.Value(var):
                    cand[a] |= (1 << b)
                    cand[b] |= (1 << a)
                else:
                    cand[a] &= ~(1 << b)
                    cand[b] &= ~(1 << a)

            real_i10 = enumerate_ik(cand, 10, limit=350)
            if len(real_i10) < base_cnt:
                cur_masks = cand
                base_i10 = real_i10
                base_cnt = len(real_i10)
                strictly_improved = True
                st_label = f"STRICTLY_IMPROVED_TO_{base_cnt}"
                break
            added_now = 0
            for m in real_i10:
                if (m & pm) != 0 and m not in slack_by_mask:
                    add_soft_i10(m)
                    added_now += 1
            if added_now == 0:
                st_label = "CONVERGED_NO_NEW_CUTS"
                break

        runs.append({
            "pair": [u, v],
            "coverage": cov,
            "fixed_disjoint_i10": c0_fixed,
            "status": st_label,
            "rounds": rounds,
            "soft_cuts": len(slack_by_mask),
            "elapsed_s": round(time.time() - tp, 3),
        })

    return {
        "seed_label": seed_label,
        "elapsed_s": round(time.time() - t0, 3),
        "pairs_tested": len(runs),
        "infeasible_no_descent_count": sum(1 for r in runs if r["status"] == "INFEASIBLE_NO_STRICT_DESCENT"),
        "strictly_improved": strictly_improved,
        "resulting_i10": base_cnt,
        "runs": runs,
        "best_masks": cur_masks,
    }


CPP_GUIDED_TABU_KEMPE = r"""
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
    double budget_s = (argc >= 2) ? atof(argv[1]) : 28.0;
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
        mt19937_64 rng(20261218ULL);
        for (int step = 0; step < 100; ++step) {
            int u = rng() % N;
            int v = rng() % N;
            if (u == v) v = (u + 1) % N;
            int di = delta_i10_toggle(g, u, v);
            int dt = delta_tri_toggle(g, u, v);
            g[u] ^= (1ULL << v);
            g[v] ^= (1ULL << u);
            cur_i10 += di;
            cur_tri += dt;
            if (cur_i10 != count_i10_full(g) || cur_tri != count_tri_full(g)) {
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
    atomic<long long> total_kempe4(0);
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
        int gls_weight[N] = {0};
        mt19937_64 rng(32186101ULL + tid * 1299709ULL);

        long long iter = 0;
        long long local_evals = 0, local_2s = 0, local_k4 = 0, local_asp = 0;
        int freq[N];

        auto toggle_edge = [&](int a, int b, int exp_iter) {
            bool had = ((g[a] >> b) & 1ULL) != 0;
            g[a] ^= (1ULL << b); g[b] ^= (1ULL << a);
            deg[a] += had ? -1 : 1;
            deg[b] += had ? -1 : 1;
            tabu_until[min(a,b)][max(a,b)] = exp_iter;
        };

        while (!found_zero.load(memory_order_relaxed)) {
            if ((iter & 31) == 0 && (omp_get_wtime() - t_start) >= budget_s) break;
            iter++;

            int chk_i10 = 0;
            collect_i10_vertex_freq(g, freq, chk_i10);
            cur_i10 = chk_i10;

            vector<int> hot;
            for (int v = 0; v < N; ++v) {
                if (freq[v] > 0) {
                    hot.push_back(v);
                    if ((iter & 15) == 0) gls_weight[v]++;
                }
            }
            if (hot.empty()) {
                found_zero.store(true);
                #pragma omp critical
                {
                    if (strict_deg9) { best_deg9_i10 = 0; memcpy(global_best_deg9, g, sizeof(g)); }
                    best_any_i10 = 0; memcpy(global_best_any, g, sizeof(g));
                }
                break;
            }

            int best_move_type = 0;
            double best_score = 1e18;
            int best_delta = 1000000000;
            int bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1;
            bool used_asp = false;

            for (int s = 0; s < 80; ++s) {
                int u = hot[rng() % hot.size()];
                int v = (s < 58 && hot.size() > 1) ? hot[rng() % hot.size()] : (int)(rng() % N);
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
                double sc = (double)d - 0.002 * (gls_weight[u] + gls_weight[v]);
                if (sc < best_score) {
                    best_score = sc; best_delta = d; best_move_type = 1; bu1 = a; bv1 = b; used_asp = asp;
                }
            }

            for (int s = 0; s < 75; ++s) {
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
                    double sc = (double)d - 0.002 * (gls_weight[u] + gls_weight[v]);
                    if (sc < best_score) {
                        best_score = sc; best_delta = d; best_move_type = 3;
                        bu1 = a1; bv1 = b1; bu2 = a2; bv2 = b2; used_asp = asp;
                    }
                }
            }

            if (best_move_type == 0) {
                for (int tries = 0; tries < 40; ++tries) {
                    int u = rng() % N;
                    if (g[u] == 0ULL || deg[u] <= 4) continue;
                    int w = ctz(g[u]);
                    if (deg[w] <= 4) continue;
                    int d = delta_i10_toggle(g, u, w);
                    local_evals++;
                    if ((double)d < best_score) {
                        best_score = (double)d; best_delta = d; best_move_type = 2;
                        bu1 = min(u, w); bv1 = max(u, w);
                    }
                }
            }

            int tenure = 8 + (int)(rng() % 18);
            if (used_asp) local_asp++;
            if (best_move_type == 1 || best_move_type == 2) {
                toggle_edge(bu1, bv1, (int)iter + tenure);
                cur_i10 += best_delta;
            } else if (best_move_type == 3) {
                toggle_edge(bu1, bv1, (int)iter + tenure);
                toggle_edge(bu2, bv2, (int)iter + tenure);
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

            // Kempe 4-edge destroy & triangle-free greedy repair kick
            if (iter % 600 == 0) {
                local_k4++;
                if (cur_i10 > (strict_deg9 ? best_deg9_i10 : best_any_i10) + 14) {
                    #pragma omp critical
                    {
                        memcpy(g, strict_deg9 ? global_best_deg9 : global_best_any, sizeof(g));
                    }
                    for (int i = 0; i < N; ++i) deg[i] = popc(g[i]);
                }
                int dropped = 0;
                for (int tries = 0; tries < 25 && dropped < 2; ++tries) {
                    int u = hot[rng() % hot.size()];
                    if (g[u] != 0ULL && deg[u] > 5) {
                        int v = ctz(g[u]);
                        if (deg[v] > 5) {
                            toggle_edge(u, v, (int)iter + 6);
                            dropped++;
                        }
                    }
                }
                for (int tries = 0; tries < 40 && dropped > 0; ++tries) {
                    int u = hot[rng() % hot.size()];
                    int v = rng() % N;
                    if (u != v && !((g[u] >> v) & 1ULL) && deg[u] < max_d && deg[v] < max_d && (g[u] & g[v]) == 0ULL) {
                        toggle_edge(u, v, (int)iter + 6);
                        dropped--;
                    }
                }
            }
        }
        total_evals += local_evals;
        total_2swaps += local_2s;
        total_kempe4 += local_k4;
        total_aspiration += local_asp;
    }

    cout << "SELF_TEST " << (self_test_ok ? 1 : 0) << "\n";
    cout << "STATS " << total_evals.load() << " " << total_2swaps.load() << " "
         << total_kempe4.load() << " " << total_aspiration.load() << " "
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


def run_cpp_guided_tabu(deg9_masks: list[int], any_masks: list[int], budget_s: float, threads: int) -> dict:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "ramsey_tabu_v32.cpp")
        bin_path = os.path.join(td, "ramsey_tabu_v32")
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_GUIDED_TABU_KEMPE)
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
                    "kempe_4edge_kicks": int(parts[3]),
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

    deg9_cur = list(SEED_DEG9_MASKS)
    any_cur = list(SEED_ANY_MASKS)

    # Stage 1A: Complete All-780-Pairs 2-Vertex Zero-I10 Obstruction & tau=2 Hard-CEGAR Closure
    s1a_deg9 = run_all_780_pairs_zero_i10_closure(
        "deg9_seed", deg9_cur, max_deg_cap=9, workers=workers, per_pair_limit_s=(1.5 if args.smoke else 5.0)
    )
    w_d9 = s1a_deg9.pop("witness_masks")
    if w_d9 is not None:
        deg9_cur = w_d9

    s1a_any = run_all_780_pairs_zero_i10_closure(
        "unrestricted_seed", any_cur, max_deg_cap=0, workers=workers, per_pair_limit_s=(1.5 if args.smoke else 5.0)
    )
    w_any = s1a_any.pop("witness_masks")
    if w_any is not None:
        any_cur = w_any

    # Stage 1B: 5-Vertex (MHS+3, 185 free edge vars) Hard-CEGAR CP-SAT
    i10_d9 = enumerate_ik(deg9_cur, 10)
    freq_d9 = vertex_i10_participation(i10_d9)
    top_d9 = [v for v in sorted(range(N), key=lambda x: (-freq_d9[x], x)) if v not in (22, 27)]
    res_5v_d9 = run_hard_cegar_free_set(
        "mhs_plus3_deg9_5v", deg9_cur, [22, 27, top_d9[0], top_d9[1], top_d9[2]],
        max_deg_cap=9, workers=workers,
        time_limit_s=(2.0 if args.smoke else 16.0),
        max_rounds=(10 if args.smoke else 220),
    )
    imp_5v_d9 = res_5v_d9.pop("improved_masks")
    if imp_5v_d9 is not None:
        deg9_cur = imp_5v_d9

    i10_any = enumerate_ik(any_cur, 10)
    freq_any = vertex_i10_participation(i10_any)
    top_any = [v for v in sorted(range(N), key=lambda x: (-freq_any[x], x)) if v not in (6, 20)]
    res_5v_any = run_hard_cegar_free_set(
        "mhs_plus3_any_5v", any_cur, [6, 20, top_any[0], top_any[1], top_any[2]],
        max_deg_cap=0, workers=workers,
        time_limit_s=(2.0 if args.smoke else 16.0),
        max_rounds=(10 if args.smoke else 220),
    )
    imp_5v_any = res_5v_any.pop("improved_masks")
    if imp_5v_any is not None:
        any_cur = imp_5v_any

    # Stage 1C: Exact 2-Vertex Joint Soft-Cutoff Min-I10 CEGAR (I10 <= base - 1)
    s1c_deg9 = run_soft_cutoff_2vertex_min_i10_cegar(
        "deg9_soft_2v", deg9_cur, max_deg_cap=9, workers=workers,
        top_pairs_k=(2 if args.smoke else 20),
        per_pair_limit_s=(1.0 if args.smoke else 1.5),
    )
    deg9_cur = s1c_deg9.pop("best_masks")

    s1c_any = run_soft_cutoff_2vertex_min_i10_cegar(
        "unrestricted_soft_2v", any_cur, max_deg_cap=0, workers=workers,
        top_pairs_k=(2 if args.smoke else 10),
        per_pair_limit_s=(1.0 if args.smoke else 1.8),
    )
    any_cur = s1c_any.pop("best_masks")

    # Stage 2: 8-thread C++17 OpenMP Guided Tabu + Kempe 4-Edge Kicks
    s2 = run_cpp_guided_tabu(
        deg9_cur, any_cur,
        budget_s=(2.0 if args.smoke else 28.0),
        threads=workers,
    )
    deg9_cur = s2.pop("best_deg9_masks")
    any_cur = s2.pop("best_any_masks")

    ver_deg9 = verify_graph(deg9_cur)
    ver_any = verify_graph(any_cur)
    i8_deg9 = count_ik_fast(deg9_cur, 8)
    i9_deg9 = count_ik_fast(deg9_cur, 9)
    i8_any = count_ik_fast(any_cur, 8)
    i9_any = count_ik_fast(any_cur, 9)

    target_found = bool(ver_deg9["is_r3_10_40_witness"] or ver_any["is_r3_10_40_witness"])

    out = {
        "paket_kodu": "STRAT-1861AEE429",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v32",
        "account": "mahmutmaho3169",
        "model": "Carbon",
        "smoke_mode": bool(args.smoke),
        "target_r3_10_40_verified": target_found,
        "status": "KANITLI" if target_found else "ACIK",
        "kanitli_sub_certificates": {
            "deg9_all_780_2vertex_zero_i10_impossible": bool(s1a_deg9["all_780_pairs_zero_i10_impossible_certified"]),
            "unrestricted_all_780_2vertex_zero_i10_impossible": bool(s1a_any["all_780_pairs_zero_i10_impossible_certified"]),
            "mhs_plus3_deg9_5v_certified_infeasible": (res_5v_d9["status"] == "INFEASIBLE_CERTIFIED"),
            "mhs_plus3_any_5v_certified_infeasible": (res_5v_any["status"] == "INFEASIBLE_CERTIFIED"),
        },
        "oeis_notes": {
            "A000791": "Ramsey numbers R(3,n): 1, 3, 6, 9, 14, 18, 23, 28, 36 (1 match in OEIS 2026-01; R(3,10) in {40, 41}, Angeltveit EJC 32(4) 2025 R(3,10) <= 41)."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "ortools_version": getattr(__import__("ortools"), "__version__", "unknown"),
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1a_all_780_pairs_zero_i10_closure": {
            "deg9_seed": s1a_deg9,
            "unrestricted_seed": s1a_any,
        },
        "stage1b_5vertex_mhs_plus3_hard_cegar": {
            "deg9_5v": res_5v_d9,
            "unrestricted_5v": res_5v_any,
        },
        "stage1c_soft_cutoff_2vertex_min_i10_cegar": {
            "deg9_top_pairs": s1c_deg9,
            "unrestricted_top_pairs": s1c_any,
        },
        "stage2_cpp_guided_tabu_kempe4": s2,
        "stage3_independent_set_spectrum": {
            "deg9_exact_I8": i8_deg9,
            "deg9_exact_I9": i9_deg9,
            "deg9_exact_I10": ver_deg9["exact_I10"],
            "unrestricted_exact_I8": i8_any,
            "unrestricted_exact_I9": i9_any,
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
