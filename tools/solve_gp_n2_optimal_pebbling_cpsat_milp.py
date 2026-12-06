"""Exact CP-SAT, MILP, and CaDiCaL195 DRAT solver for optimal pebbling pi*(GP(n, 2)).

Completes and corrects the draft formulation from dorg5525@gmail.com:
- Uses exact integer flow conservation (p[x] + in(x) - 2*out(x) >= 1_{x=r}),
  which is exact without extra DAG constraints because directed cycles strictly
  increase net pebble loss.
- Adds dihedral D_n symmetry breaking and valid 2^{-dist} weight cuts.
- Provides OR-Tools CP-SAT exact feasibility/UNSAT solver (including max-pebble
  case splitting for n=11), SciPy HiGHS MILP solver, CPLEX .lp exporter,
  PySAT CaDiCaL195 DRAT proof emitter for UNSAT instances, and an independent
  exact witness verifier.
"""

from __future__ import annotations

from collections import deque
import hashlib
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

import numpy as np
from ortools.sat.python import cp_model
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195
from scipy.optimize import LinearConstraint, milp
from scipy.sparse import csc_matrix


def build_gp_n2_adj(n: int) -> List[List[int]]:
    """Return adjacency list for Generalized Petersen graph GP(n, 2), n >= 5."""
    if n < 5:
        raise ValueError(f"GP(n, 2) requires n >= 5, got {n}")
    adj = [set() for _ in range(2 * n)]
    for i in range(n):
        u_i = i
        v_i = n + i
        adj[u_i].update([(i + 1) % n, (i - 1) % n, v_i])
        adj[v_i].update([u_i, n + ((i + 2) % n), n + ((i - 2) % n)])
    return [sorted(s) for s in adj]


def all_pairs_dist(adj: List[List[int]]) -> List[List[int]]:
    """Compute all-pairs shortest-path distance matrix via BFS."""
    nv = len(adj)
    dists: List[List[int]] = []
    for s in range(nv):
        d = [-1] * nv
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        dists.append(d)
    return dists


def verify_pebbling_witness(
    n: int, p_map: Dict[int, int], time_limit_per_root: float = 2.0
) -> Dict[str, object]:
    """Independently verify that pebble distribution p_map reaches every vertex of GP(n, 2)."""
    adj = build_gp_n2_adj(n)
    nv = 2 * n
    p_vec = [int(p_map.get(x, 0)) for x in range(nv)]
    if any(v < 0 for v in p_vec):
        return {"valid": False, "reason": "negative pebble count"}
    total_k = sum(p_vec)
    max_flow = total_k // 2
    unreachable: List[int] = []

    for r in range(nv):
        if p_vec[r] >= 1:
            continue
        model = cp_model.CpModel()
        f = {}
        for x in range(nv):
            if x == r:
                continue
            for y in adj[x]:
                f[(x, y)] = model.NewIntVar(0, max_flow, f"f_{x}_{y}")
        model.Add(sum(f.values()) <= max(0, total_k - 1))
        for x in range(nv):
            in_f = sum(f[(y, x)] for y in adj[x] if (y, x) in f)
            out_f = sum(f[(x, y)] for y in adj[x] if (x, y) in f)
            model.Add(p_vec[x] + in_f - 2 * out_f >= (1 if x == r else 0))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit_per_root
        solver.parameters.num_search_workers = 1
        st = solver.Solve(model)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            unreachable.append(r)

    return {
        "n": n,
        "total_pebbles": total_k,
        "valid": len(unreachable) == 0,
        "unreachable_roots": unreachable,
        "support": [(x, v) for x, v in enumerate(p_vec) if v > 0],
    }


def export_gp_n2_lp(n: int, target_k: int, lp_path: Path) -> Path:
    """Write the exact integer-flow MILP formulation for GP(n, 2) with sum(p) <= target_k in CPLEX .lp format."""
    adj = build_gp_n2_adj(n)
    nv = 2 * n
    dists = all_pairs_dist(adj)
    diam = max(max(row) for row in dists)
    scale = 1 << diam

    lines: List[str] = [
        f"\\ Exact Optimal Pebbling MILP for GP({n}, 2), target_k={target_k}",
        "Minimize",
        " obj: " + " + ".join(f"p_{x}" for x in range(nv)),
        "Subject To",
        " total_k: " + " + ".join(f"p_{x}" for x in range(nv)) + f" <= {target_k}",
    ]
    for i in range(1, n):
        lines.append(f" sym_rot_{i}: p_0 + p_{n} - p_{i} - p_{n + i} >= 0")
    lines.append(f" sym_ref: p_1 + p_{n + 1} - p_{n - 1} - p_{2 * n - 1} >= 0")

    for r in range(nv):
        terms = [f"{1 << (diam - dists[r][x])} p_{x}" for x in range(nv)]
        lines.append(f" weight_{r}: " + " + ".join(terms) + f" >= {scale}")

    flow_vars: List[str] = []
    for r in range(nv):
        for x in range(nv):
            if x != r:
                for y in adj[x]:
                    flow_vars.append(f"f_{r}_{x}_{y}")
        for x in range(nv):
            lhs_parts = [f"p_{x}"]
            for y in adj[x]:
                if y != r:
                    lhs_parts.append(f"+ f_{r}_{y}_{x}")
            if x != r:
                for y in adj[x]:
                    lhs_parts.append(f"- 2 f_{r}_{x}_{y}")
            rhs = 1 if x == r else 0
            lines.append(f" flow_{r}_{x}: " + " ".join(lhs_parts) + f" >= {rhs}")

    lines.append("Bounds")
    for x in range(nv):
        lines.append(f" 0 <= p_{x} <= {target_k}")
    max_f = target_k // 2
    for fv in flow_vars:
        lines.append(f" 0 <= {fv} <= {max_f}")

    lines.append("General")
    all_vars = [f"p_{x}" for x in range(nv)] + flow_vars
    for i in range(0, len(all_vars), 12):
        lines.append(" " + " ".join(all_vars[i : i + 12]))
    lines.append("End")

    lp_path.parent.mkdir(parents=True, exist_ok=True)
    lp_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return lp_path


def solve_optimal_pebbling_milp(
    n: int, target_k: Optional[int] = None, time_limit: float = 15.0
) -> Dict[str, object]:
    """Solve GP(n, 2) optimal pebbling via SciPy HiGHS MILP."""
    t0 = time.time()
    adj = build_gp_n2_adj(n)
    nv = 2 * n
    dists = all_pairs_dist(adj)
    diam = max(max(row) for row in dists)

    dir_edges: List[Tuple[int, int]] = []
    edge_idx: Dict[Tuple[int, int], int] = {}
    for x in range(nv):
        for y in adj[x]:
            edge_idx[(x, y)] = len(dir_edges)
            dir_edges.append((x, y))
    ne = len(dir_edges)
    total_vars = nv + nv * ne

    c = np.zeros(total_vars)
    c[:nv] = 1.0

    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    lbs: List[float] = []
    ubs: List[float] = []
    row_id = 0

    if target_k is not None:
        for x in range(nv):
            rows.append(row_id)
            cols.append(x)
            vals.append(1.0)
        lbs.append(-np.inf)
        ubs.append(float(target_k))
        row_id += 1

    for i in range(1, n):
        rows.extend([row_id] * 4)
        cols.extend([0, n, i, n + i])
        vals.extend([1.0, 1.0, -1.0, -1.0])
        lbs.append(0.0)
        ubs.append(np.inf)
        row_id += 1
    rows.extend([row_id] * 4)
    cols.extend([1, n + 1, n - 1, 2 * n - 1])
    vals.extend([1.0, 1.0, -1.0, -1.0])
    lbs.append(0.0)
    ubs.append(np.inf)
    row_id += 1

    scale = float(1 << diam)
    for r in range(nv):
        for x in range(nv):
            rows.append(row_id)
            cols.append(x)
            vals.append(float(1 << (diam - dists[r][x])))
        lbs.append(scale)
        ubs.append(np.inf)
        row_id += 1

    for r in range(nv):
        base_f = nv + r * ne
        for x in range(nv):
            rows.append(row_id)
            cols.append(x)
            vals.append(1.0)
            for y in adj[x]:
                rows.append(row_id)
                cols.append(base_f + edge_idx[(y, x)])
                vals.append(1.0)
                rows.append(row_id)
                cols.append(base_f + edge_idx[(x, y)])
                vals.append(-2.0)
            lbs.append(1.0 if x == r else 0.0)
            ubs.append(np.inf)
            row_id += 1

    A = csc_matrix((vals, (rows, cols)), shape=(row_id, total_vars))
    res = milp(
        c=c,
        integrality=np.ones(total_vars),
        constraints=LinearConstraint(A, lbs, ubs),
        options={"time_limit": time_limit},
    )
    dt = round(time.time() - t0, 3)
    if res.success and res.x is not None:
        p_sol = [int(round(val)) for val in res.x[:nv]]
        return {
            "n": n,
            "solver": "scipy_highs_milp",
            "status": "SAT",
            "opt_k": sum(p_sol),
            "p_u": p_sol[:n],
            "p_v": p_sol[n:],
            "support": [(i, v) for i, v in enumerate(p_sol) if v > 0],
            "time_s": dt,
        }
    status_str = "UNSAT" if res.status == 2 else "UNKNOWN"
    return {
        "n": n,
        "solver": "scipy_highs_milp",
        "status": status_str,
        "target_k": target_k,
        "message": res.message,
        "time_s": dt,
    }


def solve_optimal_pebbling_cpsat(
    n: int,
    target_k: Optional[int] = None,
    max_k: int = 16,
    time_limit: float = 30.0,
    num_workers: int = 2,
    fixed_eq: Optional[Dict[int, int]] = None,
    upper_bounds: Optional[List[int]] = None,
    use_dihedral_sym: bool = True,
) -> Dict[str, object]:
    """Solve GP(n, 2) optimal pebbling or K-feasibility via OR-Tools CP-SAT."""
    t0 = time.time()
    adj = build_gp_n2_adj(n)
    nv = 2 * n
    dists = all_pairs_dist(adj)
    diam = max(max(row) for row in dists)

    model = cp_model.CpModel()
    ub_k = target_k if target_k is not None else max_k
    if upper_bounds is not None:
        p = [model.NewIntVar(0, upper_bounds[x], f"p_{x}") for x in range(nv)]
    else:
        p = [model.NewIntVar(0, ub_k, f"p_{x}") for x in range(nv)]

    if fixed_eq:
        for x, val in fixed_eq.items():
            model.Add(p[x] == val)

    if target_k is not None:
        model.Add(sum(p) <= target_k)
    else:
        model.Minimize(sum(p))

    if use_dihedral_sym and not fixed_eq:
        for i in range(1, n):
            model.Add(p[0] + p[n] >= p[i] + p[n + i])
        model.Add(p[1] + p[n + 1] >= p[n - 1] + p[2 * n - 1])

    scale = 1 << diam
    for r in range(nv):
        model.Add(sum(p[x] * (scale >> dists[r][x]) for x in range(nv)) >= scale)

    max_flow = ub_k // 2
    for r in range(nv):
        f = {}
        for x in range(nv):
            if x == r:
                continue
            for y in adj[x]:
                f[(x, y)] = model.NewIntVar(0, max_flow, f"f_{r}_{x}_{y}")
        model.Add(sum(f.values()) <= max(0, ub_k - 1))
        for x in range(nv):
            in_flow = sum(f[(y, x)] for y in adj[x] if (y, x) in f)
            out_flow = sum(f[(x, y)] for y in adj[x] if (x, y) in f)
            model.Add(p[x] + in_flow - 2 * out_flow >= (1 if x == r else 0))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    dt = round(time.time() - t0, 3)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        p_sol = [solver.Value(p[x]) for x in range(nv)]
        return {
            "n": n,
            "solver": "ortools_cpsat",
            "status": "SAT" if target_k is not None else solver.StatusName(status),
            "opt_k": sum(p_sol),
            "p_u": p_sol[:n],
            "p_v": p_sol[n:],
            "support": [(i, v) for i, v in enumerate(p_sol) if v > 0],
            "time_s": dt,
        }
    if status == cp_model.INFEASIBLE:
        return {
            "n": n,
            "solver": "ortools_cpsat",
            "status": "UNSAT",
            "target_k": target_k,
            "time_s": dt,
        }
    return {
        "n": n,
        "solver": "ortools_cpsat",
        "status": "UNKNOWN",
        "target_k": target_k,
        "time_s": dt,
    }


def _add_pb_atmost(cnf: CNF, vpool: IDPool, terms: List[Tuple[int, int]], bound: int) -> None:
    """Exact sequential-counter DP encoding for sum(w_i * lit_i) <= bound (w_i > 0)."""
    if bound < 0:
        cnf.append([])
        return
    if sum(w for _, w in terms) <= bound:
        return
    cur: Dict[int, int] = {}
    prefix_w = 0
    for idx, (lit, w) in enumerate(terms):
        prefix_w += w
        need_prev = bound + 1 - w
        if need_prev <= 0:
            cnf.append([-lit])
        elif need_prev in cur:
            cnf.append([-cur[need_prev], -lit])
        if idx == len(terms) - 1:
            break
        nxt: Dict[int, int] = {}
        max_j = min(bound, prefix_w)
        for j in range(1, max_j + 1):
            v = vpool.id()
            nxt[j] = v
            if j in cur:
                cnf.append([-cur[j], v])
            if j <= w:
                cnf.append([-lit, v])
            elif (j - w) in cur:
                cnf.append([-cur[j - w], -lit, v])
        cur = nxt


def solve_optimal_pebbling_sat_drat(
    n: int, k: int, drat_path: Optional[Path] = None
) -> Dict[str, object]:
    """Solve GP(n, 2) K-feasibility with PySAT CaDiCaL195 and emit a DRAT proof when UNSAT."""
    t0 = time.time()
    adj = build_gp_n2_adj(n)
    nv = 2 * n
    vpool = IDPool()
    cnf = CNF()

    p_ge = [[0] + [vpool.id(f"p_{x}_{j}") for j in range(1, k + 1)] for x in range(nv)]
    for x in range(nv):
        for j in range(2, k + 1):
            cnf.append([-p_ge[x][j], p_ge[x][j - 1]])

    all_p_lits = [p_ge[x][j] for x in range(nv) for j in range(1, k + 1)]
    cnf.extend(CardEnc.atmost(lits=all_p_lits, bound=k, vpool=vpool, encoding=EncType.seqcounter))

    for i in range(1, n):
        terms = (
            [(p_ge[i][j], 1) for j in range(1, k + 1)]
            + [(p_ge[n + i][j], 1) for j in range(1, k + 1)]
            + [(-p_ge[0][j], 1) for j in range(1, k + 1)]
            + [(-p_ge[n][j], 1) for j in range(1, k + 1)]
        )
        _add_pb_atmost(cnf, vpool, terms, 2 * k)

    max_f = k // 2
    for r in range(nv):
        f_ge: Dict[Tuple[int, int], List[int]] = {}
        for x in range(nv):
            if x == r:
                continue
            for y in adj[x]:
                f_ge[(x, y)] = [0] + [vpool.id(f"f_{r}_{x}_{y}_{j}") for j in range(1, max_f + 1)]
                for j in range(2, max_f + 1):
                    cnf.append([-f_ge[(x, y)][j], f_ge[(x, y)][j - 1]])
        for x in range(nv):
            terms = [(-p_ge[x][j], 1) for j in range(1, k + 1)]
            in_cnt = 0
            for y in adj[x]:
                if (y, x) in f_ge:
                    for j in range(1, max_f + 1):
                        terms.append((-f_ge[(y, x)][j], 1))
                        in_cnt += 1
            if x != r:
                for y in adj[x]:
                    for j in range(1, max_f + 1):
                        terms.append((f_ge[(x, y)][j], 2))
            rhs = 1 if x == r else 0
            _add_pb_atmost(cnf, vpool, terms, k + in_cnt - rhs)

    with Cadical195(bootstrap_with=cnf.clauses, with_proof=True) as solver:
        sat = solver.solve()
        dt = round(time.time() - t0, 3)
        if sat:
            model_set = set(solver.get_model())
            p_sol = [sum(1 for j in range(1, k + 1) if p_ge[x][j] in model_set) for x in range(nv)]
            return {
                "n": n,
                "solver": "cadical195",
                "status": "SAT",
                "opt_k": sum(p_sol),
                "support": [(i, v) for i, v in enumerate(p_sol) if v > 0],
                "vars": cnf.nv,
                "clauses": len(cnf.clauses),
                "time_s": dt,
            }
        proof_lines = solver.get_proof() or []
        proof_text = "\n".join(proof_lines) + "\n"
        proof_sha256 = hashlib.sha256(proof_text.encode("utf-8")).hexdigest()
        if drat_path is not None:
            drat_path.parent.mkdir(parents=True, exist_ok=True)
            drat_path.write_text(proof_text, encoding="utf-8")
        return {
            "n": n,
            "solver": "cadical195",
            "status": "UNSAT",
            "target_k": k,
            "vars": cnf.nv,
            "clauses": len(cnf.clauses),
            "drat_steps": len(proof_lines),
            "drat_sha256": proof_sha256,
            "drat_path": str(drat_path) if drat_path is not None else None,
            "time_s": dt,
        }
