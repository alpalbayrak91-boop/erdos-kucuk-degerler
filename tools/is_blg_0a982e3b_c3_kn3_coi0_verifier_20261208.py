#!/usr/bin/env python3
"""COI=0 clean-room independent verifier for IS-BLG-0A982E3B (source: BLG-0A982E3B).

Parameter verified (Erdos Problem 719, r = 3):
    c_3(K_n^3) = minimum number of hyperedge-disjoint copies of K_3^3 (single 3-edge)
    and K_4^3 (complete 4-vertex 3-graph with 4 hyperedges) whose hyperedge sets
    partition E(K_n^3) = binom([n], 3).

Independent exact verification engines implemented from scratch (zero copied code):
    1. Direct Hyperedge-Partition MILP (SciPy HiGHS exact branch-and-cut over y_e, x_q).
    2. Exact Boolean CNF SAT (PySAT CaDiCaL 1.9.5 with totalizer cardinality + UNSAT proof).
    3. Direct Hyperedge-Partition CP-SAT (OR-Tools CP-SAT when ortools is installed).
    4. Pure-Stdlib Bitmask Branch-and-Bound (zero external dependencies, n = 1..8).
    5. Algebraic Steiner Quadruple System witness builders: AG(3,2) for n = 7, 8
       and PGL(2,9) Mobius plane M(3) = SQS(10) over GF(9) union {infty} for n = 9, 10.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import itertools
import json
import math
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

HAS_ORTOOLS = importlib.util.find_spec("ortools") is not None
if HAS_ORTOOLS:
    from ortools.sat.python import cp_model

Triple = Tuple[int, int, int]
Quad = Tuple[int, int, int, int]

# OEIS A001843(n) for n = 4..27 (offset 4), verified via local OEIS 2026-01 mirror (hub_oeis_ara).
OEIS_A001843_N4_TO_27: Tuple[int, ...] = (
    1,
    1,
    3,
    7,
    14,
    18,
    30,
    35,
    51,
    65,
    91,
    105,
    140,
    157,
    198,
    228,
    285,
    315,
    385,
    419,
    498,
    550,
    650,
    702,
)

BLG_CLAIMED_FIRST_8: Tuple[int, ...] = (0, 0, 1, 1, 7, 11, 14, 14)
BLG_CLAIMED_N9_N10: Tuple[int, int] = (30, 30)


@dataclass(frozen=True)
class SolverRunResult:
    solver_name: str
    n: int
    c3_value: int
    k3_count: int
    k4_count: int
    k3_triples: Tuple[Triple, ...]
    k4_quads: Tuple[Quad, ...]
    elapsed_s: float
    lower_bound_reason: str


def schonheim_j1(n: int) -> int:
    return (n - 2) // 2 if n >= 4 else 0


def schonheim_j2(n: int) -> int:
    if n < 4:
        return 0
    return ((n - 1) * schonheim_j1(n)) // 3


def schonheim_johnson_u(n: int) -> int:
    """Iterated Schonheim-Johnson upper bound U(n) on D(n, 4, 3) = A(n, 4, 4)."""
    if n < 4:
        return 0
    return (n * schonheim_j2(n)) // 4


def schonheim_link_d2(n: int) -> int:
    """Exact maximum size D(n - 1, 3, 2) of a vertex link (Schonheim 1966).

    When n == 0 (mod 6), n - 1 == 5 (mod 6), so missing pairs at every vertex of the
    link have even degree and cannot leave only 1 uncovered pair; hence D(n-1,3,2) = J_2(n) - 1.
    """
    if n < 4:
        return 0
    j2_val = schonheim_j2(n)
    if n % 6 == 0:
        return j2_val - 1
    return j2_val


def bao_ji_packing_formula(n: int) -> int:
    """Schonheim-Brouwer-Ji-Bao packing number D(n, 4, 3) = A001843(n) for n >= 4.

    Validated against OEIS A001843 across all 24 local mirror terms n = 4..27.
    """
    if n < 4:
        return 0
    return (n * schonheim_link_d2(n)) // 4


def a001843_term(n: int) -> int:
    if n < 4:
        return 0
    idx = n - 4
    if idx >= len(OEIS_A001843_N4_TO_27):
        raise ValueError(f"n={n} exceeds cached OEIS A001843 table (max n=27)")
    return OEIS_A001843_N4_TO_27[idx]


def structural_c3_from_a001843(n: int) -> int:
    if n < 3:
        return 0
    return math.comb(n, 3) - 3 * a001843_term(n)


def structural_lower_bound_c3(n: int) -> int:
    """Combinatorial structural lower bound matching formal/IsBlg0a982e3bC3Kn3Bounds20261208.lean."""
    if n < 3:
        return 0
    m3 = math.comb(n, 3)
    if n < 4:
        return m3
    u_cap = (n * schonheim_link_d2(n)) // 4
    return m3 - 3 * u_cap


def audit_partition_certificate(
    n: int,
    k3_triples: Sequence[Triple],
    k4_quads: Sequence[Quad],
) -> Dict[str, int]:
    """Set-theoretic audit of an edge-disjoint (K_3^3, K_4^3)-partition of K_n^3."""
    if n < 0:
        raise ValueError("n must be non-negative")
    all_triples = set(itertools.combinations(range(n), 3))
    covered: set[Triple] = set()

    normalized_quads: List[Quad] = []
    for raw_q in k4_quads:
        q = tuple(sorted(raw_q))
        if len(q) != 4 or len(set(q)) != 4:
            raise AssertionError(f"Invalid K_4^3 vertex set: {raw_q}")
        if q[0] < 0 or q[-1] >= n:
            raise AssertionError(f"K_4^3 vertex out of range [0, {n}): {q}")
        normalized_quads.append(q)  # type: ignore[arg-type]

    for i in range(len(normalized_quads)):
        qi = set(normalized_quads[i])
        for j in range(i + 1, len(normalized_quads)):
            qj = set(normalized_quads[j])
            inter = len(qi & qj)
            hamming = len(qi ^ qj)
            if inter > 2 or hamming < 4:
                raise AssertionError(
                    f"K_4^3 blocks {normalized_quads[i]} and {normalized_quads[j]} share {inter} vertices"
                )

    for q in normalized_quads:
        for e in itertools.combinations(q, 3):
            if e in covered:
                raise AssertionError(f"Hyperedge {e} covered more than once by K_4^3 blocks")
            covered.add(e)

    for raw_t in k3_triples:
        t = tuple(sorted(raw_t))
        if len(t) != 3 or len(set(t)) != 3:
            raise AssertionError(f"Invalid K_3^3 hyperedge: {raw_t}")
        if t[0] < 0 or t[-1] >= n:
            raise AssertionError(f"K_3^3 vertex out of range [0, {n}): {t}")
        if t in covered:
            raise AssertionError(f"Hyperedge {t} covered twice (K_3^3 overlaps K_4^3 or K_3^3)")
        covered.add(t)  # type: ignore[arg-type]

    if covered != all_triples:
        missing = len(all_triples - covered)
        extra = len(covered - all_triples)
        raise AssertionError(f"Partition mismatch for n={n}: missing={missing}, extra={extra}")

    m3 = math.comb(n, 3)
    k3_cnt = len(k3_triples)
    k4_cnt = len(k4_quads)
    if k3_cnt + 4 * k4_cnt != m3:
        raise AssertionError("Hyperedge conservation k3 + 4*k4 == C(n,3) failed")
    if k3_cnt + k4_cnt != m3 - 3 * k4_cnt:
        raise AssertionError("Piece accounting identity k3 + k4 == C(n,3) - 3*k4 failed")

    return {
        "m3": m3,
        "k3_count": k3_cnt,
        "k4_count": k4_cnt,
        "total_pieces": k3_cnt + k4_cnt,
    }


def _complement_triples(n: int, k4_quads: Sequence[Quad]) -> Tuple[Triple, ...]:
    covered: set[Triple] = set()
    for q in k4_quads:
        for e in itertools.combinations(sorted(q), 3):
            covered.add(e)  # type: ignore[arg-type]
    return tuple(e for e in itertools.combinations(range(n), 3) if e not in covered)


def _canonical_01_symmetry(
    n: int,
    quads: Sequence[Quad],
    qidx: Dict[Quad, int],
) -> Tuple[List[int], set[int]]:
    """S_n symmetry breaking on pair (0, 1): canonical disjoint pairs (2,3), (4,5), ..."""
    allowed = [qidx[(0, 1, a, a + 1)] for a in range(2, n - 1, 2)]
    allowed_set = set(allowed)
    forbidden = {
        j for j, q in enumerate(quads) if q[0] == 0 and q[1] == 1 and j not in allowed_set
    }
    return allowed, forbidden


def solve_direct_partition_highs_milp(n: int) -> SolverRunResult:
    """Engine 1: Direct Hyperedge-Partition MILP using SciPy HiGHS over y_e and x_q."""
    t0 = time.perf_counter()
    triples = list(itertools.combinations(range(n), 3))
    quads = list(itertools.combinations(range(n), 4))
    m3, m4 = len(triples), len(quads)
    if m3 == 0:
        return SolverRunResult(
            solver_name="highs_direct_partition_milp",
            n=n,
            c3_value=0,
            k3_count=0,
            k4_count=0,
            k3_triples=(),
            k4_quads=(),
            elapsed_s=time.perf_counter() - t0,
            lower_bound_reason="trivial_empty_hypergraph",
        )

    tidx = {e: i for i, e in enumerate(triples)}
    qidx = {q: j for j, q in enumerate(quads)}
    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    lb: List[float] = []
    ub: List[float] = []

    for i in range(m3):
        rows.append(i)
        cols.append(i)
        vals.append(1.0)
        lb.append(1.0)
        ub.append(1.0)
    for j, q in enumerate(quads):
        for e in itertools.combinations(q, 3):
            rows.append(tidx[e])
            cols.append(m3 + j)
            vals.append(1.0)

    rid = m3
    if m4 > 0:
        j1 = schonheim_j1(n)
        j2 = schonheim_j2(n)
        u_n = schonheim_johnson_u(n)
        for j in range(m4):
            rows.append(rid)
            cols.append(m3 + j)
            vals.append(1.0)
        lb.append(1.0)
        ub.append(float(u_n))
        rid += 1

        for u in range(n):
            for j, q in enumerate(quads):
                if u in q:
                    rows.append(rid)
                    cols.append(m3 + j)
                    vals.append(1.0)
            lb.append(0.0)
            ub.append(float(j2))
            rid += 1

        for u, w in itertools.combinations(range(n), 2):
            for j, q in enumerate(quads):
                if u in q and w in q:
                    rows.append(rid)
                    cols.append(m3 + j)
                    vals.append(1.0)
            lb.append(0.0)
            ub.append(float(j1))
            rid += 1

        allowed, forbidden = _canonical_01_symmetry(n, quads, qidx)
        rows.append(rid)
        cols.append(m3 + allowed[0])
        vals.append(1.0)
        lb.append(1.0)
        ub.append(1.0)
        rid += 1
        for fj in sorted(forbidden):
            rows.append(rid)
            cols.append(m3 + fj)
            vals.append(1.0)
            lb.append(0.0)
            ub.append(0.0)
            rid += 1
        for a1, a2 in zip(allowed, allowed[1:]):
            rows.append(rid)
            cols.append(m3 + a1)
            vals.append(1.0)
            rows.append(rid)
            cols.append(m3 + a2)
            vals.append(-1.0)
            lb.append(0.0)
            ub.append(1.0)
            rid += 1

    mat = coo_matrix((vals, (rows, cols)), shape=(rid, m3 + m4)).tocsc()
    res = milp(
        c=np.ones(m3 + m4, dtype=float),
        integrality=np.ones(m3 + m4, dtype=int),
        bounds=Bounds(np.zeros(m3 + m4), np.ones(m3 + m4)),
        constraints=LinearConstraint(mat, lb, ub),
    )
    if not res.success:
        raise RuntimeError(f"HiGHS MILP failed for n={n}: {res.message}")

    sol = np.rint(res.x).astype(int)
    y_triples = tuple(triples[i] for i in range(m3) if sol[i] == 1)
    x_quads = tuple(quads[j] for j in range(m4) if sol[m3 + j] == 1)
    audit = audit_partition_certificate(n, y_triples, x_quads)
    return SolverRunResult(
        solver_name="highs_direct_partition_milp",
        n=n,
        c3_value=audit["total_pieces"],
        k3_count=audit["k3_count"],
        k4_count=audit["k4_count"],
        k3_triples=y_triples,
        k4_quads=x_quads,
        elapsed_s=time.perf_counter() - t0,
        lower_bound_reason="highs_mip_exact_branch_and_cut_zero_gap",
    )


def solve_exact_cnf_sat(n: int) -> SolverRunResult:
    """Engine 2: Exact Boolean CNF SAT using PySAT CaDiCaL 1.9.5 + Totalizer Cardinality."""
    t0 = time.perf_counter()
    triples = list(itertools.combinations(range(n), 3))
    quads = list(itertools.combinations(range(n), 4))
    m3, m4 = len(triples), len(quads)
    if m3 == 0:
        return SolverRunResult(
            solver_name="cadical195_exact_cnf_sat",
            n=n,
            c3_value=0,
            k3_count=0,
            k4_count=0,
            k3_triples=(),
            k4_quads=(),
            elapsed_s=time.perf_counter() - t0,
            lower_bound_reason="trivial_empty_hypergraph",
        )
    if m4 == 0:
        all_t = tuple(triples)
        audit_partition_certificate(n, all_t, ())
        return SolverRunResult(
            solver_name="cadical195_exact_cnf_sat",
            n=n,
            c3_value=m3,
            k3_count=m3,
            k4_count=0,
            k3_triples=all_t,
            k4_quads=(),
            elapsed_s=time.perf_counter() - t0,
            lower_bound_reason="no_4_subsets_exist",
        )

    tidx = {e: i for i, e in enumerate(triples)}
    qidx = {q: j for j, q in enumerate(quads)}
    j1 = schonheim_j1(n)
    j2 = schonheim_j2(n)
    u_n = schonheim_johnson_u(n)

    inc: List[List[int]] = [[] for _ in range(m3)]
    for j, q in enumerate(quads):
        for e in itertools.combinations(q, 3):
            inc[tidx[e]].append(j + 1)

    allowed, forbidden = _canonical_01_symmetry(n, quads, qidx)
    unsat_checked_above = False

    for k in range(u_n, 0, -1):
        d0 = (4 * k + n - 1) // n
        p0 = (3 * d0 + (n - 2)) // (n - 1)
        if p0 > len(allowed):
            unsat_checked_above = True
            continue
        clauses: List[List[int]] = []
        for idx in range(min(p0, len(allowed))):
            clauses.append([allowed[idx] + 1])
        for a1, a2 in zip(allowed, allowed[1:]):
            clauses.append([-(a2 + 1), a1 + 1])
        for fj in sorted(forbidden):
            clauses.append([-(fj + 1)])

        for lits in inc:
            for a, b in itertools.combinations(lits, 2):
                clauses.append([-a, -b])

        for r in range(2, n // 2):
            l_even = [l for l in inc[tidx[(0, 2, 2 * r)]] if (l - 1) not in forbidden]
            l_odd = [l for l in inc[tidx[(0, 2, 2 * r + 1)]] if (l - 1) not in forbidden]
            for lo in l_odd:
                clauses.append([-lo] + l_even)

        top = m4
        for u in range(n):
            ulits = [j + 1 for j, q in enumerate(quads) if u in q and j not in forbidden]
            c_ub = CardEnc.atmost(lits=ulits, bound=j2, top_id=top, encoding=EncType.totalizer)
            top = max(top, c_ub.nv)
            clauses.extend(c_ub.clauses)
            if u == 0:
                c_lb = CardEnc.atleast(lits=ulits, bound=d0, top_id=top, encoding=EncType.totalizer)
                top = max(top, c_lb.nv)
                clauses.extend(c_lb.clauses)

        for u, w in itertools.combinations(range(n), 2):
            plits = [
                j + 1 for j, q in enumerate(quads) if u in q and w in q and j not in forbidden
            ]
            if len(plits) > j1:
                cp = CardEnc.atmost(lits=plits, bound=j1, top_id=top, encoding=EncType.totalizer)
                top = max(top, cp.nv)
                clauses.extend(cp.clauses)

        active_lits = [j + 1 for j in range(m4) if j not in forbidden]
        ck = CardEnc.atleast(lits=active_lits, bound=k, top_id=top, encoding=EncType.totalizer)
        clauses.extend(ck.clauses)

        with Cadical195(bootstrap_with=clauses) as sat:
            if sat.solve():
                model_pos = {lit for lit in sat.get_model() if 1 <= lit <= m4}
                chosen_quads = tuple(quads[lit - 1] for lit in sorted(model_pos))
                if len(chosen_quads) < k:
                    raise AssertionError("SAT model size below cardinality bound")
                chosen_quads = chosen_quads[:k]
                rem_triples = _complement_triples(n, chosen_quads)
                audit = audit_partition_certificate(n, rem_triples, chosen_quads)
                lb_reason = (
                    "cadical195_unsat_at_k_plus_1"
                    if unsat_checked_above
                    else "schonheim_johnson_double_counting_tight"
                )
                return SolverRunResult(
                    solver_name="cadical195_exact_cnf_sat",
                    n=n,
                    c3_value=audit["total_pieces"],
                    k3_count=audit["k3_count"],
                    k4_count=audit["k4_count"],
                    k3_triples=rem_triples,
                    k4_quads=chosen_quads,
                    elapsed_s=time.perf_counter() - t0,
                    lower_bound_reason=lb_reason,
                )
            unsat_checked_above = True

    all_t = tuple(triples)
    audit = audit_partition_certificate(n, all_t, ())
    return SolverRunResult(
        solver_name="cadical195_exact_cnf_sat",
        n=n,
        c3_value=audit["total_pieces"],
        k3_count=audit["k3_count"],
        k4_count=0,
        k3_triples=all_t,
        k4_quads=(),
        elapsed_s=time.perf_counter() - t0,
        lower_bound_reason="cadical195_unsat_for_k_ge_1",
    )


def solve_direct_partition_ortools_cpsat(n: int, num_workers: int = 4) -> Optional[SolverRunResult]:
    """Engine 3: Direct Hyperedge-Partition CP-SAT (runs when ortools is installed)."""
    if not HAS_ORTOOLS:
        return None
    t0 = time.perf_counter()
    triples = list(itertools.combinations(range(n), 3))
    quads = list(itertools.combinations(range(n), 4))
    m3, m4 = len(triples), len(quads)
    if m3 == 0:
        return SolverRunResult(
            solver_name="ortools_direct_partition_cpsat",
            n=n,
            c3_value=0,
            k3_count=0,
            k4_count=0,
            k3_triples=(),
            k4_quads=(),
            elapsed_s=time.perf_counter() - t0,
            lower_bound_reason="trivial_empty_hypergraph",
        )

    tidx = {e: i for i, e in enumerate(triples)}
    qidx = {q: j for j, q in enumerate(quads)}
    mdl = cp_model.CpModel()
    yv = [mdl.NewBoolVar(f"y_{i}") for i in range(m3)]
    xv = [mdl.NewBoolVar(f"x_{j}") for j in range(m4)]
    inc: List[List[cp_model.IntVar]] = [[] for _ in range(m3)]
    for j, q in enumerate(quads):
        for e in itertools.combinations(q, 3):
            inc[tidx[e]].append(xv[j])
    for i in range(m3):
        mdl.AddExactlyOne([yv[i]] + inc[i])

    if m4 > 0:
        j1 = schonheim_j1(n)
        j2 = schonheim_j2(n)
        u_n = schonheim_johnson_u(n)
        mdl.Add(sum(xv) <= u_n)
        for u in range(n):
            mdl.Add(sum(xv[j] for j, q in enumerate(quads) if u in q) <= j2)
        for u, w in itertools.combinations(range(n), 2):
            mdl.Add(sum(xv[j] for j, q in enumerate(quads) if u in q and w in q) <= j1)
        allowed, forbidden = _canonical_01_symmetry(n, quads, qidx)
        mdl.Add(xv[allowed[0]] == 1)
        for fj in sorted(forbidden):
            mdl.Add(xv[fj] == 0)
        for a1, a2 in zip(allowed, allowed[1:]):
            mdl.Add(xv[a1] >= xv[a2])

    mdl.Minimize(sum(yv) + sum(xv))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(mdl)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(f"CP-SAT did not reach OPTIMAL for n={n}: {solver.StatusName(status)}")

    y_triples = tuple(triples[i] for i in range(m3) if solver.Value(yv[i]) == 1)
    x_quads = tuple(quads[j] for j in range(m4) if solver.Value(xv[j]) == 1)
    audit = audit_partition_certificate(n, y_triples, x_quads)
    return SolverRunResult(
        solver_name="ortools_direct_partition_cpsat",
        n=n,
        c3_value=audit["total_pieces"],
        k3_count=audit["k3_count"],
        k4_count=audit["k4_count"],
        k3_triples=y_triples,
        k4_quads=x_quads,
        elapsed_s=time.perf_counter() - t0,
        lower_bound_reason="cpsat_proven_optimal",
    )


def solve_pure_stdlib_bitmask_bnb(n: int) -> SolverRunResult:
    """Engine 4: Pure-Python stdlib exact bitmask branch-and-bound (n = 1..8)."""
    t0 = time.perf_counter()
    triples = list(itertools.combinations(range(n), 3))
    quads = list(itertools.combinations(range(n), 4))
    m3, m4 = len(triples), len(quads)
    if m3 == 0:
        return SolverRunResult(
            solver_name="stdlib_bitmask_bnb",
            n=n,
            c3_value=0,
            k3_count=0,
            k4_count=0,
            k3_triples=(),
            k4_quads=(),
            elapsed_s=time.perf_counter() - t0,
            lower_bound_reason="trivial_empty_hypergraph",
        )
    if m4 == 0:
        all_t = tuple(triples)
        audit_partition_certificate(n, all_t, ())
        return SolverRunResult(
            solver_name="stdlib_bitmask_bnb",
            n=n,
            c3_value=m3,
            k3_count=m3,
            k4_count=0,
            k3_triples=all_t,
            k4_quads=(),
            elapsed_s=time.perf_counter() - t0,
            lower_bound_reason="no_4_subsets_exist",
        )

    tidx = {e: i for i, e in enumerate(triples)}
    q_masks = []
    for q in quads:
        mask = 0
        for e in itertools.combinations(q, 3):
            mask |= 1 << tidx[e]
        q_masks.append(mask)

    u_cap = schonheim_johnson_u(n)
    best_indices: List[int] = [0]
    init_mask = q_masks[0]
    candidates = [j for j in range(1, m4) if (q_masks[j] & init_mask) == 0]

    def dfs(avail: List[int], used_mask: int, chosen: List[int]) -> None:
        nonlocal best_indices
        if len(chosen) > len(best_indices):
            best_indices = list(chosen)
        if len(best_indices) == u_cap:
            return
        rem_triples_cap = (m3 - 4 * len(chosen)) // 4
        max_possible = len(chosen) + min(len(avail), rem_triples_cap)
        if max_possible <= len(best_indices):
            return
        for pos, j in enumerate(avail):
            mj = q_masks[j]
            if (used_mask & mj) == 0:
                next_avail = [idx for idx in avail[pos + 1 :] if (q_masks[idx] & mj) == 0]
                chosen.append(j)
                dfs(next_avail, used_mask | mj, chosen)
                chosen.pop()
                if len(best_indices) == u_cap:
                    return
                if len(chosen) + (len(avail) - pos - 1) <= len(best_indices):
                    return

    dfs(candidates, init_mask, [0])
    chosen_quads = tuple(quads[j] for j in best_indices)
    rem_triples = _complement_triples(n, chosen_quads)
    audit = audit_partition_certificate(n, rem_triples, chosen_quads)
    return SolverRunResult(
        solver_name="stdlib_bitmask_bnb",
        n=n,
        c3_value=audit["total_pieces"],
        k3_count=audit["k3_count"],
        k4_count=audit["k4_count"],
        k3_triples=rem_triples,
        k4_quads=chosen_quads,
        elapsed_s=time.perf_counter() - t0,
        lower_bound_reason="exhaustive_bitmask_branch_and_bound",
    )


def construct_ag32_sqs8() -> Tuple[Quad, ...]:
    """Algebraic witness: 14 affine planes in AG(3, 2) over GF(2)^3 forming SQS(8)."""
    blocks: set[Quad] = set()
    for a, b, c in itertools.combinations(range(8), 3):
        d = a ^ b ^ c
        quad = tuple(sorted((a, b, c, d)))
        blocks.add(quad)  # type: ignore[arg-type]
    result = tuple(sorted(blocks))
    if len(result) != 14:
        raise AssertionError(f"Expected 14 blocks in AG(3,2), got {len(result)}")
    audit_partition_certificate(8, (), result)
    return result


def construct_pgl29_sqs10() -> Tuple[Quad, ...]:
    """Algebraic witness: 30 circles of the Mobius plane M(3) = SQS(10) on PG(1, 9).

    Constructs GF(9) = GF(3)[i] / (i^2 + 1) as pairs (x, y) in {0,1,2}^2, point 9 = infty,
    and acts on base circle GF(3) union {infty} = {0, 1, 2, 9} by PGL(2, 9).
    """
    elems = [(x, y) for y in range(3) for x in range(3)]
    e_to_id = {el: idx for idx, el in enumerate(elems)}
    infty = 9

    def add9(u: int, v: int) -> int:
        ux, uy = elems[u]
        vx, vy = elems[v]
        return e_to_id[((ux + vx) % 3, (uy + vy) % 3)]

    def sub9(u: int, v: int) -> int:
        ux, uy = elems[u]
        vx, vy = elems[v]
        return e_to_id[((ux - vx) % 3, (uy - vy) % 3)]

    def mul9(u: int, v: int) -> int:
        ux, uy = elems[u]
        vx, vy = elems[v]
        return e_to_id[((ux * vx - uy * vy) % 3, (ux * vy + uy * vx) % 3)]

    inv_table: Dict[int, int] = {}
    for u in range(1, 9):
        for v in range(1, 9):
            if mul9(u, v) == 1:
                inv_table[u] = v
                break

    def mobius_eval(a: int, b: int, c: int, d: int, z: int) -> int:
        if z == infty:
            if c == 0:
                return infty
            return mul9(a, inv_table[c])
        num = add9(mul9(a, z), b)
        den = add9(mul9(c, z), d)
        if den == 0:
            return infty
        return mul9(num, inv_table[den])

    base_circle = (0, 1, 2, infty)
    circles: set[Quad] = set()
    matrix_reps = [(a, b, 1, d) for a in range(9) for b in range(9) for d in range(9)] + [
        (a, b, 0, 1) for a in range(1, 9) for b in range(9)
    ]
    for a, b, c, d in matrix_reps:
        det = sub9(mul9(a, d), mul9(b, c))
        if det == 0:
            continue
        img = tuple(sorted(mobius_eval(a, b, c, d, z) for z in base_circle))
        circles.add(img)  # type: ignore[arg-type]

    result = tuple(sorted(circles))
    if len(result) != 30:
        raise AssertionError(f"Expected 30 circles in M(3) = SQS(10), got {len(result)}")
    audit_partition_certificate(10, (), result)
    return result


def run_verification_suite(
    max_n: int = 11,
    include_cpsat_n11: bool = False,
) -> Dict[str, object]:
    """Execute COI=0 multi-solver verification of BLG-0A982E3B across n = 1..max_n."""
    if max_n < 10:
        raise ValueError("max_n must be >= 10 to cover BLG-0A982E3B claims")
    t_start = time.perf_counter()

    sqs8 = construct_ag32_sqs8()
    sqs7 = tuple(q for q in sqs8 if 7 not in q)
    audit7 = audit_partition_certificate(7, _complement_triples(7, sqs7), sqs7)
    sqs10 = construct_pgl29_sqs10()
    sqs9 = tuple(q for q in sqs10 if 9 not in q)
    audit9 = audit_partition_certificate(9, _complement_triples(9, sqs9), sqs9)
    if audit7["total_pieces"] != 14 or audit9["total_pieces"] != 30:
        raise AssertionError("Derived SQS deletion witness check failed")

    per_n_records: List[Dict[str, object]] = []
    computed_terms: List[int] = []

    for n in range(1, max_n + 1):
        sat_res = solve_exact_cnf_sat(n)
        solver_values: Dict[str, int] = {sat_res.solver_name: sat_res.c3_value}
        solver_times: Dict[str, float] = {sat_res.solver_name: round(sat_res.elapsed_s, 6)}

        if n <= 10:
            milp_res = solve_direct_partition_highs_milp(n)
            solver_values[milp_res.solver_name] = milp_res.c3_value
            solver_times[milp_res.solver_name] = round(milp_res.elapsed_s, 6)

        if n <= 8:
            bnb_res = solve_pure_stdlib_bitmask_bnb(n)
            solver_values[bnb_res.solver_name] = bnb_res.c3_value
            solver_times[bnb_res.solver_name] = round(bnb_res.elapsed_s, 6)

        if HAS_ORTOOLS and (n <= 10 or include_cpsat_n11):
            cp_res = solve_direct_partition_ortools_cpsat(n)
            if cp_res is not None:
                solver_values[cp_res.solver_name] = cp_res.c3_value
                solver_times[cp_res.solver_name] = round(cp_res.elapsed_s, 6)

        distinct_vals = set(solver_values.values())
        if len(distinct_vals) != 1:
            raise AssertionError(f"Solver disagreement at n={n}: {solver_values}")

        c3_val = sat_res.c3_value
        a001843_expected = structural_c3_from_a001843(n)
        struct_lb = structural_lower_bound_c3(n)
        if c3_val < struct_lb:
            raise AssertionError(f"c_3={c3_val} violated structural lower bound {struct_lb} at n={n}")
        if c3_val != a001843_expected:
            raise AssertionError(
                f"A001843 identity mismatch at n={n}: c_3={c3_val} vs C(n,3)-3*A001843={a001843_expected}"
            )

        computed_terms.append(c3_val)
        per_n_records.append(
            {
                "n": n,
                "binom_n_3": math.comb(n, 3),
                "c3_exact": c3_val,
                "k4_pieces": sat_res.k4_count,
                "k3_pieces": sat_res.k3_count,
                "a001843_n": a001843_term(n),
                "structural_lower_bound": struct_lb,
                "johnson_naive_lower_bound": (
                    math.comb(n, 3) - 3 * schonheim_johnson_u(n) if n >= 3 else 0
                ),
                "solvers": solver_values,
                "solver_times_s": solver_times,
                "lower_bound_certificate": sat_res.lower_bound_reason,
            }
        )

    bao_ji_matches_24 = all(
        bao_ji_packing_formula(n) == a001843_term(n) for n in range(4, 28)
    )
    extended_n1_16 = [structural_c3_from_a001843(n) for n in range(1, 17)]

    first_8_ok = tuple(computed_terms[:8]) == BLG_CLAIMED_FIRST_8
    n9_n10_ok = (computed_terms[8], computed_terms[9]) == BLG_CLAIMED_N9_N10
    a001843_ok = bao_ji_matches_24 and all(
        computed_terms[n - 1] == structural_c3_from_a001843(n) for n in range(1, max_n + 1)
    )
    overall_ok = first_8_ok and n9_n10_ok and a001843_ok

    terms_csv = ",".join(str(v) for v in computed_terms)
    terms_sha256 = hashlib.sha256(terms_csv.encode("utf-8")).hexdigest()

    return {
        "task_id": "IS-BLG-0A982E3B",
        "source_finding": "BLG-0A982E3B",
        "source_ref": "gorev:0a982e3b-0247-4d45-aaad-dcff9e7b6630",
        "coi_level": 0,
        "max_n_exact": max_n,
        "ortools_available": HAS_ORTOOLS,
        "computed_c3_terms": computed_terms,
        "computed_c3_terms_csv": terms_csv,
        "computed_c3_terms_sha256": terms_sha256,
        "extended_a001843_c3_n1_to_16": extended_n1_16,
        "first_8_terms_verdict": "TUTUYOR" if first_8_ok else "TUTMUYOR",
        "n9_n10_eq_30_verdict": "TUTUYOR" if n9_n10_ok else "TUTMUYOR",
        "a001843_structural_identity_verdict": "TUTUYOR" if a001843_ok else "TUTMUYOR",
        "bao_ji_a001843_n4_to_27_match": bao_ji_matches_24,
        "overall_verdict": "TUTUYOR" if overall_ok else "TUTMUYOR",
        "total_elapsed_s": round(time.perf_counter() - t_start, 6),
        "per_n": per_n_records,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="COI=0 multi-solver verifier for IS-BLG-0A982E3B (c_3(K_n^3))."
    )
    parser.add_argument("--max-n", type=int, default=11, help="Maximum n to solve exactly (default: 11)")
    parser.add_argument(
        "--include-cpsat-n11",
        action="store_true",
        help="Also run OR-Tools CP-SAT at n=11 when ortools is installed",
    )
    parser.add_argument("--json", action="store_true", help="Print full JSON report")
    args = parser.parse_args()

    self_bytes = Path(__file__).read_bytes()
    if 36 in self_bytes:
        raise RuntimeError("chr(36) policy violation detected in verifier script")

    report = run_verification_suite(
        max_n=args.max_n,
        include_cpsat_n11=args.include_cpsat_n11,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(
            f"IS-BLG-0A982E3B | verdict={report['overall_verdict']} | "
            f"n=1..{args.max_n}: {report['computed_c3_terms']} | "
            f"elapsed={report['total_elapsed_s']}s"
        )
        for row in report["per_n"]:  # type: ignore[union-attr]
            print(
                f"  n={row['n']:2d}: c_3={row['c3_exact']:3d} "
                f"(K_4^3={row['k4_pieces']:2d}, K_3^3={row['k3_pieces']:2d}, "
                f"C(n,3)={row['binom_n_3']:3d}, A001843={row['a001843_n']:2d}) "
                f"solvers={row['solvers']}"
            )
    return 0 if report["overall_verdict"] == "TUTUYOR" else 1


if __name__ == "__main__":
    raise SystemExit(main())
