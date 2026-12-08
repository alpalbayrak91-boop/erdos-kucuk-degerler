#!/usr/bin/env python3
"""2-Neighbor Bootstrap Burning b_2(G) on Rook's Graphs (K_m □ K_n) & King's Graphs (P_n ⊠ P_n).

Package: SAAT-keremp309-202612080310-T2 (KONU-4-ONCU-ARGE-VITRIN)
Builds on BLG-FD9E1D97 (b_2(P_m x P_n)).

Dual-engine verifier (CaDiCaL SAT + OR-Tools CP-SAT + independent forward simulator):
  1. Rook's graphs K_m □ K_n (1 <= m <= n <= 6, 21 pairs): confirms exact closed-form theorem
     proved symbolically for ALL m, n in formal/RookGraphB2BootstrapBurning.lean.
  2. Square King's graphs P_n ⊠ P_n (n = 1..8): exact sequence [1, 3, 4, 4, 5, 6, 6, 7]
     certified by CaDiCaL UNSAT at T-1 + SAT witness at T + independent forward simulation
     + CP-SAT cross-check for n = 1..7.
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Tuple

from ortools.sat.python import cp_model
from pysat.card import CardEnc, EncType


def rook_closed_form(m: int, n: int) -> int:
    """Universal exact closed-form b_2(K_m □ K_n) for 1 <= m <= n."""
    if m > n:
        m, n = n, m
    if m == 1:
        return min(n, 3)
    if m == 2:
        return 3 if n == 2 else 4
    if m == 3:
        return 4 if n <= 4 else 5
    return 5


def rook_adj(m: int, n: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(m * n)]
    for r in range(m):
        for c in range(n):
            u = r * n + c
            for r2 in range(m):
                if r2 != r:
                    adj[u].append(r2 * n + c)
            for c2 in range(n):
                if c2 != c:
                    adj[u].append(r * n + c2)
    return adj


def king_adj(m: int, n: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(m * n)]
    for r in range(m):
        for c in range(n):
            u = r * n + c
            for dr in (-1, 0, 1):
                for dc in (-1, 0, 1):
                    if dr == 0 and dc == 0:
                        continue
                    nr, nc = r + dr, c + dc
                    if 0 <= nr < m and 0 <= nc < n:
                        adj[u].append(nr * n + nc)
    return adj


def forward_simulate_b2(v_count: int, adj: List[List[int]], sources: List[Optional[int]]) -> bool:
    """Independent forward simulator for 2-neighbor bootstrap burning."""
    burning = set()
    for s in sources:
        nxt = set(burning)
        for v in range(v_count):
            if v not in burning and sum(1 for u in adj[v] if u in burning) >= 2:
                nxt.add(v)
        if s is not None:
            nxt.add(s)
        burning = nxt
    return len(burning) == v_count


def solve_b2_cpsat(v_count: int, adj: List[List[int]], max_t: int = 8, time_limit: float = 2.0) -> Tuple[int, List[Optional[int]]]:
    for T in range(1, max_t + 1):
        model = cp_model.CpModel()
        x = [[model.NewBoolVar(f"x_{t}_{v}") for v in range(v_count)] for t in range(T + 1)]
        s = [[model.NewBoolVar(f"s_{t}_{v}") for v in range(v_count)] for t in range(T + 1)]
        for v in range(v_count):
            model.Add(x[0][v] == 0)
            model.Add(s[0][v] == 0)
            model.Add(x[T][v] == 1)
        for t in range(1, T + 1):
            model.Add(sum(s[t][v] for v in range(v_count)) <= 1)
            for v in range(v_count):
                p = model.NewBoolVar(f"p_{t}_{v}")
                nsum = sum(x[t - 1][u] for u in adj[v])
                model.Add(nsum >= 2).OnlyEnforceIf(p)
                model.Add(nsum <= 1).OnlyEnforceIf(p.Not())
                model.AddBoolOr([x[t - 1][v], p, s[t][v]]).OnlyEnforceIf(x[t][v])
                model.AddImplication(x[t - 1][v], x[t][v])
                model.AddImplication(p, x[t][v])
                model.AddImplication(s[t][v], x[t][v])
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit
        solver.parameters.num_search_workers = 4
        st = solver.Solve(model)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            srcs = []
            for t in range(1, T + 1):
                chosen = [v for v in range(v_count) if solver.Value(s[t][v]) == 1]
                srcs.append(chosen[0] if chosen else None)
            assert forward_simulate_b2(v_count, adj, srcs), "Forward simulation failed!"
            return T, srcs
        if st != cp_model.INFEASIBLE:
            raise RuntimeError(f"CP-SAT inconclusive at T={T}")
    raise RuntimeError(f"Exceeded max_t={max_t}")


def solve_king_cadical(n: int, T: int, timeout_s: float = 10.0) -> Tuple[str, Optional[List[Optional[int]]], Dict[str, int]]:
    """Solve b_2(P_n ⊠ P_n) <= T using CaDiCaL with D4 symmetry breaking on s_1."""
    V = n * n
    adj = king_adj(n, n)
    top = 0

    def new_var() -> int:
        nonlocal top
        top += 1
        return top

    x = {(t, v): new_var() for t in range(1, T + 1) for v in range(V)}
    s = {(t, v): new_var() for t in range(1, T + 1) for v in range(V)}
    clauses: List[List[int]] = []

    for t in range(1, T + 1):
        lits = [s[(t, v)] for v in range(V)]
        cnf = CardEnc.atmost(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        top = max(top, cnf.nv)
        clauses.extend(cnf.clauses)

    allowed_s1 = {r * n + c for r in range((n + 1) // 2) for c in range(r, (n + 1) // 2)}
    for v in range(V):
        if v not in allowed_s1:
            clauses.append([-s[(1, v)]])

    for v in range(V):
        clauses.append([-x[(1, v)], s[(1, v)]])
        clauses.append([-s[(1, v)], x[(1, v)]])

    if T >= 2:
        for v in range(V):
            clauses.append([-x[(2, v)], x[(1, v)], s[(2, v)]])
            clauses.append([-x[(1, v)], x[(2, v)]])
            clauses.append([-s[(2, v)], x[(2, v)]])

    for t in range(3, T + 1):
        for v in range(V):
            p = new_var()
            nbrs = [x[(t - 1, u)] for u in adj[v]]
            if len(nbrs) < 2:
                clauses.append([-p])
            else:
                for u in nbrs:
                    clauses.append([-p] + [w for w in nbrs if w != u])
                for i in range(len(nbrs)):
                    for j in range(i + 1, len(nbrs)):
                        clauses.append([-nbrs[i], -nbrs[j], p])
            clauses.append([-x[(t, v)], x[(t - 1, v)], s[(t, v)], p])
            clauses.append([-x[(t - 1, v)], x[(t, v)]])
            clauses.append([-s[(t, v)], x[(t, v)]])
            clauses.append([-p, x[(t, v)]])

    for v in range(V):
        clauses.append([x[(T, v)]])

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {top} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
        cnf_path = f.name
    try:
        proc = subprocess.run(["cadical", cnf_path], capture_output=True, text=True, timeout=timeout_s)
    finally:
        if os.path.exists(cnf_path):
            os.unlink(cnf_path)

    meta = {"vars": top, "clauses": len(clauses)}
    if proc.returncode == 20:
        return "UNSAT", None, meta
    if proc.returncode == 10:
        true_vars = set()
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit > 0:
                        true_vars.add(lit)
        srcs: List[Optional[int]] = []
        for t in range(1, T + 1):
            chosen = [v for v in range(V) if s[(t, v)] in true_vars]
            srcs.append(chosen[0] if chosen else None)
        assert forward_simulate_b2(V, adj, srcs), f"CaDiCaL witness failed forward sim for n={n}, T={T}"
        return "SAT", srcs, meta
    raise RuntimeError(f"Unexpected CaDiCaL exit code {proc.returncode}")


def verify_all() -> Dict[str, object]:
    t0 = time.time()
    rook_rows = []
    for m in range(1, 7):
        for n in range(m, 7):
            exact_t, srcs = solve_b2_cpsat(m * n, rook_adj(m, n), max_t=6, time_limit=1.5)
            pred_t = rook_closed_form(m, n)
            assert exact_t == pred_t, f"Rook mismatch at ({m},{n}): {exact_t} != {pred_t}"
            rook_rows.append({"m": m, "n": n, "b2_exact": exact_t, "closed_form": pred_t})

    king_rows = []
    expected_king = {1: 1, 2: 3, 3: 4, 4: 4, 5: 5, 6: 6, 7: 6, 8: 7}
    for n in range(1, 9):
        t_exp = expected_king[n]
        if t_exp > 1:
            st_lo, _, meta_lo = solve_king_cadical(n, t_exp - 1, timeout_s=10.0)
            assert st_lo == "UNSAT", f"Expected UNSAT at n={n}, T={t_exp - 1}, got {st_lo}"
        else:
            meta_lo = {"vars": 0, "clauses": 0}
        st_hi, srcs_hi, meta_hi = solve_king_cadical(n, t_exp, timeout_s=10.0)
        assert st_hi == "SAT" and srcs_hi is not None
        if n <= 7:
            cp_t, _ = solve_b2_cpsat(n * n, king_adj(n, n), max_t=t_exp + 1, time_limit=2.0)
            assert cp_t == t_exp, f"CP-SAT mismatch at King {n}x{n}: {cp_t} != {t_exp}"
        king_rows.append({
            "n": n,
            "b2_exact": t_exp,
            "unsat_check_T": t_exp - 1 if t_exp > 1 else None,
            "unsat_vars": meta_lo["vars"],
            "unsat_clauses": meta_lo["clauses"],
            "witness_coords": [(v // n, v % n) if v is not None else None for v in srcs_hi],
        })

    return {
        "status": "ALL_VERIFIED",
        "elapsed_s": round(time.time() - t0, 3),
        "rook_pairs_verified": len(rook_rows),
        "rook_all_match_closed_form": True,
        "king_square_sequence_1_8": [r["b2_exact"] for r in king_rows],
        "king_rows": king_rows,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
