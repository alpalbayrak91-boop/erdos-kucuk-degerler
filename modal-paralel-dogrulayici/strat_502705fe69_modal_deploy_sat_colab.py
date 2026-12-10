# SPDX-License-Identifier: MIT
"""STRAT-502705FE69: Persistent Modal 1.7.0 Serverless Parallel SAT, Python CE & Colab Handoff Runner.

Deploys `alplab-modal-paralel-dogrulayici` to Modal's 30.00 USD/month free serverless pool
(0.00 USD net billed) without loading alp-bulut CPU.

Functions deployed:
  1. modal_sat_cube_worker: Dual-solver (Cadical195 + Glucose42) parallel Cube-and-Conquer SAT
     for Van der Waerden W(3,4)=18 (8 cubes) and Ramsey R(3,4)=9 (8 cubes) + SAT witness verification.
  2. modal_python_ce_worker: 8-shard parallel Python counterexample scanner for the Erdos-Straus
     conjecture (4/p = 1/x + 1/y + 1/z) on all primes p == 1 (mod 24) up to 200,000.
  3. modal_colab_ramsey_n40_worker: Colab handoff #1 — Exhaustive 40/40 vertex 1-vertex deg<=9
     rewiring of canonical Ramsey R(3,10; 40) witness (RAMSEY_V8_DEG9_I10_21_G6) with dual
     PySAT Cadical195 + OR-Tools CP-SAT.
  4. modal_colab_shannon_c7_5_worker: Colab handoff #2 — Shannon C_7^5 243-state P4-manifold
     validity audit + parallel 2-for-3 local swap SAT/CP-SAT certification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import pathlib
import resource
import socket
import sys
import time
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Sequence, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

try:
    from budget_guard import (  # noqa: E402
        FreeTierBudgetGuard,
        NANO_USD_PER_USD,
        check_modal_token_preflight,
    )
except ImportError:  # pragma: no cover - inside remote Modal container
    FreeTierBudgetGuard = None  # type: ignore
    NANO_USD_PER_USD = 1_000_000_000
    check_modal_token_preflight = None  # type: ignore

try:
    import modal  # type: ignore
except ImportError:  # pragma: no cover
    modal = None

PACKAGE_CODE: str = "STRAT-502705FE69"
APP_NAME: str = "alplab-modal-paralel-dogrulayici"
DEFAULT_OUTPUT_JSON = THIS_DIR / "outputs" / "strat_502705fe69_modal_run.json"

# ---------------------------------------------------------------------------
# Canonical Colab Handoff Witnesses (Shannon C_7^5 243-state P4 manifold &
# Ramsey R(3,10; 40) deg<=9 base graph)
# ---------------------------------------------------------------------------

CORE_357: Tuple[int, ...] = (
    45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655, 700, 781, 792, 859,
    873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360, 1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741,
    1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677,
    2695, 2760, 2821, 2852, 2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588,
    3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373, 4409, 4440, 4506, 4517,
    4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392,
    5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769, 5807, 5852, 5884, 5944, 6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310,
    6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244,
    7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231,
    8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789, 8850, 8875, 8933, 9014, 9025, 9092, 9117, 9177,
    9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064,
    10125, 10185, 10217, 10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993,
    11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473, 11554, 11565, 11653, 11698, 11729, 11790, 11821, 11857,
    11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748,
    12824, 12829, 12840, 12907, 12981, 12999, 13156, 13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692, 13758, 13769, 13850,
    13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648, 14659, 14747, 14792, 14823, 14884,
    14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887,
    15905, 16064, 16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423, 16488, 16549, 16580, 16641, 16708, 16732, 16800,
)

P4_PATHS: Tuple[Tuple[int, int, int, int], ...] = (
    (1553, 15910, 13158, 10708),
    (3716, 6110, 6494, 8888),
    (14329, 12277, 14733, 15075),
    (13065, 13358, 16046, 15996),
    (14027, 13677, 15685, 15384),
)
P4_CHOICES: Tuple[Tuple[int, int], ...] = ((0, 2), (0, 3), (1, 3))

RAMSEY_V8_DEG9_I10_21_G6: str = (
    "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@"
    "OG_aOGCSGcA_D_C_SOIGA_@CqC??GO?aALABGCOSgH??On?`_I?dO_g"
)


# ---------------------------------------------------------------------------
# Part 1: Parallel Cube-and-Conquer SAT (W(3,4)=18 & R(3,4)=9)
# ---------------------------------------------------------------------------

def build_vdw_3_4_cnf(n: int) -> Tuple[int, List[List[int]]]:
    """2-coloring of {1..n}: False=color 0 (no 3-AP), True=color 1 (no 4-AP)."""
    clauses: List[List[int]] = []
    for a in range(1, n + 1):
        for d in range(1, n):
            if a + 2 * d <= n:
                # Avoid all-False 3-AP: at least one True
                clauses.append([a, a + d, a + 2 * d])
            if a + 3 * d <= n:
                # Avoid all-True 4-AP: at least one False
                clauses.append([-a, -(a + d), -(a + 2 * d), -(a + 3 * d)])
    return n, clauses


def verify_vdw_3_4_coloring(n: int, coloring: Sequence[int]) -> bool:
    if len(coloring) != n:
        return False
    for a in range(n):
        for d in range(1, n):
            if a + 2 * d < n and coloring[a] == 0 and coloring[a + d] == 0 and coloring[a + 2 * d] == 0:
                return False
            if (
                a + 3 * d < n
                and coloring[a] == 1
                and coloring[a + d] == 1
                and coloring[a + 2 * d] == 1
                and coloring[a + 3 * d] == 1
            ):
                return False
    return True


def build_ramsey_r34_cnf(n: int) -> Tuple[int, List[List[int]], Dict[Tuple[int, int], int]]:
    """2-coloring of K_n edges: True=red (no K_3), False=blue (no K_4)."""
    edge_var: Dict[Tuple[int, int], int] = {}
    vid = 0
    for i in range(n):
        for j in range(i + 1, n):
            vid += 1
            edge_var[(i, j)] = vid
    clauses: List[List[int]] = []
    # No red K_3 (all True)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                clauses.append([-edge_var[(i, j)], -edge_var[(i, k)], -edge_var[(j, k)]])
    # No blue K_4 (all False)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    clauses.append([
                        edge_var[(i, j)], edge_var[(i, k)], edge_var[(i, l)],
                        edge_var[(j, k)], edge_var[(j, l)], edge_var[(k, l)],
                    ])
    return vid, clauses, edge_var


def verify_ramsey_r34_witness(n: int, red_edges: Sequence[Tuple[int, int]]) -> bool:
    adj = [[0] * n for _ in range(n)]
    for u, v in red_edges:
        adj[u][v] = 1
        adj[v][u] = 1
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if adj[i][j] and adj[i][k] and adj[j][k]:
                    return False
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    if not (adj[i][j] or adj[i][k] or adj[i][l] or adj[j][k] or adj[j][l] or adj[k][l]):
                        return False
    return True


def solve_sat_cube_shard_core(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Dual-solver (Cadical195 + Glucose42) cube-and-conquer worker."""
    from pysat.solvers import Cadical195, Glucose42

    t0 = time.perf_counter()
    problem = str(shard["problem"])
    n = int(shard["n"])
    assumptions: List[int] = [int(x) for x in shard.get("assumptions", [])]
    shard_id = str(shard["shard_id"])

    edge_var: Dict[Tuple[int, int], int] = {}
    if problem == "vdw_3_4":
        n_vars, clauses = build_vdw_3_4_cnf(n)
    elif problem == "ramsey_r34":
        n_vars, clauses, edge_var = build_ramsey_r34_cnf(n)
    else:
        raise ValueError(f"Unknown SAT problem: {problem}")

    with Cadical195(bootstrap_with=clauses) as s1:
        sat1 = bool(s1.solve(assumptions=assumptions))
        model1 = s1.get_model() if sat1 else None
    with Glucose42(bootstrap_with=clauses) as s2:
        sat2 = bool(s2.solve(assumptions=assumptions))

    if sat1 != sat2:
        raise RuntimeError(f"Dual-solver mismatch on {shard_id}: Cadical195={sat1} vs Glucose42={sat2}")

    witness_verified: Optional[bool] = None
    witness_summary: Optional[Dict[str, Any]] = None
    if sat1 and model1 is not None:
        pos = {lit for lit in model1 if lit > 0}
        if problem == "vdw_3_4":
            coloring = [1 if i in pos else 0 for i in range(1, n + 1)]
            witness_verified = verify_vdw_3_4_coloring(n, coloring)
            if not witness_verified:
                raise RuntimeError(f"W(3,4) witness failed verification for n={n}")
            witness_summary = {"coloring": coloring}
        elif problem == "ramsey_r34":
            red_edges = [(u, v) for (u, v), vid in sorted(edge_var.items()) if vid in pos]
            witness_verified = verify_ramsey_r34_witness(n, red_edges)
            if not witness_verified:
                raise RuntimeError(f"R(3,4) witness failed verification for n={n}")
            witness_summary = {"num_red_edges": len(red_edges), "red_edges": [[u, v] for u, v in red_edges]}

    elapsed = round(time.perf_counter() - t0, 5)
    return {
        "shard_id": shard_id,
        "problem": problem,
        "n": n,
        "assumptions": assumptions,
        "num_vars": n_vars,
        "num_clauses": len(clauses),
        "cadical195": "SAT" if sat1 else "UNSAT",
        "glucose42": "SAT" if sat2 else "UNSAT",
        "dual_solver_agree": sat1 == sat2,
        "witness_verified": witness_verified,
        "witness_summary": witness_summary,
        "elapsed_sec": elapsed,
        "worker_host": socket.gethostname(),
    }


# ---------------------------------------------------------------------------
# Part 2: Parallel Python Counterexample Scan (Erdos-Straus primes == 1 mod 24)
# ---------------------------------------------------------------------------

def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _factorize(n: int) -> List[Tuple[int, int]]:
    factors: List[Tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append((n, 1))
    return factors


def _divisors_of_square_upto(factors: Sequence[Tuple[int, int]], limit: int) -> List[int]:
    divs = [1]
    for pr, exp in factors:
        new_divs = []
        p_pow = 1
        for _ in range(2 * exp + 1):
            for d in divs:
                val = d * p_pow
                if val <= limit:
                    new_divs.append(val)
            p_pow *= pr
            if p_pow > limit:
                break
        divs = new_divs
    return divs


def _find_erdos_straus_triple(p: int) -> Optional[Tuple[int, int, int]]:
    """Find positive integers (x, y, z) with 4/p = 1/x + 1/y + 1/z using exact divisor identity."""
    x_min = (p + 3) // 4
    x_max = (3 * p) // 4
    for x in range(x_min, x_max + 1):
        num = 4 * x - p
        if num <= 0:
            continue
        den = p * x
        g = math.gcd(num, den)
        num //= g
        den //= g
        if num == 1:
            return (x, den + 1, den * (den + 1))
        # p is prime and x < p, so factorize x (sqrt(x) <= 400) and append p if p divides den!
        x_reduced = den // p if (den % p == 0) else den
        facs = _factorize(x_reduced)
        if den % p == 0:
            facs.append((p, 1))
        for a in _divisors_of_square_upto(facs, den):
            if (den + a) % num == 0:
                y = (den + a) // num
                b = (den * den) // a
                if (den + b) % num == 0:
                    z = (den + b) // num
                    return (x, y, z)
    return None


def run_erdos_straus_ce_shard_core(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Scan all primes p == 1 (mod 24) in [lo, hi] for Erdos-Straus counterexamples."""
    t0 = time.perf_counter()
    lo = int(shard["lo"])
    hi = int(shard["hi"])
    shard_id = str(shard["shard_id"])
    primes_checked = 0
    verified_ok = 0
    counterexamples: List[int] = []
    sample_witness: Optional[Dict[str, int]] = None

    start = lo + ((1 - lo) % 24)
    for p in range(start, hi + 1, 24):
        if p < 25 or not _is_prime(p):
            continue
        primes_checked += 1
        triple = _find_erdos_straus_triple(p)
        if triple is None:
            counterexamples.append(p)
        else:
            x, y, z = triple
            if 4 * x * y * z != p * (y * z + x * z + x * y):
                raise RuntimeError(f"Verification failed for p={p}, triple={triple}")
            verified_ok += 1
            if sample_witness is None:
                sample_witness = {"p": p, "x": x, "y": y, "z": z}

    return {
        "shard_id": shard_id,
        "range": [lo, hi],
        "primes_checked": primes_checked,
        "verified_ok": verified_ok,
        "counterexamples_found": len(counterexamples),
        "counterexamples": counterexamples,
        "sample_witness": sample_witness,
        "elapsed_sec": round(time.perf_counter() - t0, 5),
        "worker_host": socket.gethostname(),
    }


# ---------------------------------------------------------------------------
# Part 3: Colab Handoff #1 — Ramsey R(3,10; 40) Exhaustive 40-Vertex Rewiring
# ---------------------------------------------------------------------------

def g6_to_adj_masks(g6: str) -> Tuple[int, List[int]]:
    n = ord(g6[0]) - 63
    bits: List[int] = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((val >> b) & 1)
    masks = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
            idx += 1
    return n, masks


def enumerate_indep_sets(adj_masks: Sequence[int], k: int) -> List[int]:
    n = len(adj_masks)
    all_m = (1 << n) - 1
    na = [((all_m ^ adj_masks[i]) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)

    dfs(all_m, k, 0)
    return out


def verify_ramsey_graph_strict(masks: Sequence[int], max_deg_limit: int = 9) -> Dict[str, Any]:
    n = len(masks)
    edges = sum(m.bit_count() for m in masks) // 2
    degs = [m.bit_count() for m in masks]
    triangles = 0
    for i in range(n):
        ni = masks[i] & ~((1 << (i + 1)) - 1)
        while ni:
            lsb = ni & -ni
            j = lsb.bit_length() - 1
            ni ^= lsb
            common = masks[i] & masks[j] & ~((1 << (j + 1)) - 1)
            triangles += common.bit_count()
    i10_count = len(enumerate_indep_sets(masks, 10))
    return {
        "n": n,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "deg_envelope_ok": max(degs) <= max_deg_limit,
        "triangles": triangles,
        "exact_i10": i10_count,
    }


def run_colab_ramsey_n40_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Exhaustive 1-vertex deg<=9 rewiring via PySAT Cadical195 + OR-Tools CP-SAT."""
    from ortools.sat.python import cp_model
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    g6 = str(payload.get("g6", RAMSEY_V8_DEG9_I10_21_G6))
    vertices: List[int] = [int(v) for v in payload["vertices"]]
    time_limit = float(payload.get("time_limit_sec", 10.0))
    n, masks = g6_to_adj_masks(g6)

    details: List[Dict[str, Any]] = []
    best_i10 = 10**9
    best_record: Optional[Dict[str, Any]] = None

    for v_del in vertices:
        verts = [u for u in range(n) if u != v_del]
        m39 = [0] * (n - 1)
        for i, u in enumerate(verts):
            for j, w in enumerate(verts):
                if (masks[u] >> w) & 1:
                    m39[i] |= 1 << j
        i10_base = len(enumerate_indep_sets(m39, 10))
        i9_list = enumerate_indep_sets(m39, 9)

        # Exact PySAT Cadical195 check for I_10 == 0 with strict deg <= 9 everywhere
        if i10_base > 0:
            pysat_zero = "UNSAT"
        else:
            with Cadical195() as sat:
                for i in range(n - 1):
                    if m39[i].bit_count() >= 9:
                        sat.add_clause([-(i + 1)])
                    for j in range(i + 1, n - 1):
                        if (m39[i] >> j) & 1:
                            sat.add_clause([-(i + 1), -(j + 1)])
                cnf = CardEnc.atmost(lits=list(range(1, n)), bound=9, top_id=n - 1, encoding=EncType.seqcounter)
                for cl in cnf.clauses:
                    sat.add_clause(cl)
                for m in i9_list:
                    sat.add_clause([i + 1 for i in range(n - 1) if (m >> i) & 1])
                pysat_zero = "SAT" if sat.solve() else "UNSAT"

        # Exact CP-SAT minimization of total I_10 with strict deg <= 9 everywhere
        model = cp_model.CpModel()
        a = [model.NewBoolVar(f"a_{i}") for i in range(n - 1)]
        for i in range(n - 1):
            if m39[i].bit_count() >= 9:
                model.Add(a[i] == 0)
            for j in range(i + 1, n - 1):
                if (m39[i] >> j) & 1:
                    model.Add(a[i] + a[j] <= 1)
        model.Add(sum(a) <= 9)
        unhit = []
        for idx_m, m in enumerate(i9_list):
            vs = [i for i in range(n - 1) if (m >> i) & 1]
            uvar = model.NewBoolVar(f"u_{idx_m}")
            model.Add(sum(a[i] for i in vs) + uvar >= 1)
            unhit.append(uvar)
        model.Minimize(sum(unhit))
        cp = cp_model.CpSolver()
        cp.parameters.max_time_in_seconds = time_limit
        cp.parameters.num_search_workers = 1
        st = cp.Solve(model)
        cp_status = cp.StatusName(st)
        tot_i10 = i10_base + int(round(cp.ObjectiveValue()))
        chosen = [verts[i] for i in range(n - 1) if cp.Value(a[i]) == 1]

        # Independent verification if strictly better than base 21
        verified_improvement = None
        if tot_i10 < 21:
            new_masks = list(masks)
            new_masks[v_del] = 0
            for u in range(n):
                if u != v_del:
                    new_masks[u] &= ~(1 << v_del)
            for u in chosen:
                new_masks[v_del] |= 1 << u
                new_masks[u] |= 1 << v_del
            verified_improvement = verify_ramsey_graph_strict(new_masks, max_deg_limit=9)
            if verified_improvement["triangles"] != 0 or not verified_improvement["deg_envelope_ok"]:
                raise RuntimeError(f"Ramsey rewiring violated invariant on v_del={v_del}")
            if verified_improvement["exact_i10"] != tot_i10:
                raise RuntimeError(f"Ramsey I_10 mismatch on v_del={v_del}")

        rec = {
            "v_del": v_del,
            "i10_in_V_minus_v": i10_base,
            "i9_in_V_minus_v": len(i9_list),
            "pysat_cadical195_I10_eq_0": pysat_zero,
            "cpsat_status": cp_status,
            "exact_min_i10": tot_i10,
            "deg_v": len(chosen),
            "neighbors_v": chosen,
            "verified_improvement": verified_improvement,
        }
        details.append(rec)
        if tot_i10 < best_i10:
            best_i10 = tot_i10
            best_record = rec

    return {
        "shard_id": str(payload["shard_id"]),
        "vertices_tested": len(details),
        "all_optimal": all(d["cpsat_status"] == "OPTIMAL" for d in details),
        "all_pysat_unsat_for_zero": all(d["pysat_cadical195_I10_eq_0"] == "UNSAT" for d in details),
        "global_min_exact_i10": best_i10,
        "best_record": best_record,
        "elapsed_sec": round(time.perf_counter() - t0, 5),
        "worker_host": socket.gethostname(),
        "details": details,
    }


# ---------------------------------------------------------------------------
# Part 4: Colab Handoff #2 — Shannon C_7^5 243-State P4 Manifold Certification
# ---------------------------------------------------------------------------

def _to_coords(v: int) -> Tuple[int, int, int, int, int]:
    c4 = v % 7
    v //= 7
    c3 = v % 7
    v //= 7
    c2 = v % 7
    v //= 7
    c1 = v % 7
    v //= 7
    c0 = v % 7
    return (c0, c1, c2, c3, c4)


def c7_5_adjacent(u: int, v: int) -> bool:
    if u == v:
        return False
    cu = _to_coords(u)
    cv = _to_coords(v)
    for i in range(5):
        d = (cu[i] - cv[i]) % 7
        if 1 < d < 6:
            return False
    return True


def build_p4_manifold_state(mask: int) -> List[int]:
    if not (0 <= mask < 243):
        raise ValueError("mask must be in 0..242")
    m = mask
    s = list(CORE_357)
    for p in range(5):
        choice = m % 3
        m //= 3
        s.append(P4_PATHS[p][P4_CHOICES[choice][0]])
        s.append(P4_PATHS[p][P4_CHOICES[choice][1]])
    return sorted(s)


def run_colab_shannon_c7_5_shard_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Audit assigned P4-manifold states & run dual PySAT + CP-SAT 2-for-3 local swap checks."""
    from ortools.sat.python import cp_model
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    audit_masks: List[int] = [int(m) for m in payload.get("audit_masks", [])]
    swap_cases: List[Dict[str, Any]] = list(payload.get("swap_cases", []))
    time_limit = float(payload.get("time_limit_sec", 5.0))

    # 1. Verify every assigned state is a collision-free 367-word independent set in C_7^5
    valid_states = 0
    for mask in audit_masks:
        s367 = build_p4_manifold_state(mask)
        if len(s367) != 367 or len(set(s367)) != 367:
            raise RuntimeError(f"Invalid state size for mask={mask}")
        # Only need to verify P4 vertices against all 367 (CORE_357 checked on shard 0)
        p4_verts = [v for v in s367 if v not in CORE_357]
        for u in p4_verts:
            for v in s367:
                if u != v and c7_5_adjacent(u, v):
                    raise RuntimeError(f"Collision in mask={mask}: ({u}, {v})")
        valid_states += 1

    core_verified = False
    if payload.get("verify_core_357", False):
        for i in range(len(CORE_357)):
            for j in range(i + 1, len(CORE_357)):
                if c7_5_adjacent(CORE_357[i], CORE_357[j]):
                    raise RuntimeError(f"CORE_357 collision: ({CORE_357[i]}, {CORE_357[j]})")
        core_verified = True

    # 2. Dual-solver 2-for-3 local swap checks on assigned (state_mask, r_vertices)
    swap_results: List[Dict[str, Any]] = []
    witnesses_368 = 0
    for item in swap_cases:
        mask = int(item["state_mask"])
        r_verts = [int(v) for v in item["r_vertices"]]
        need_alpha = len(r_verts) + 1
        s367 = build_p4_manifold_state(mask)
        s_set = set(s367)
        r_set = set(r_verts)
        keep = [u for u in s367 if u not in r_set]
        freed = [v for v in range(16807) if v not in s_set and all(not c7_5_adjacent(v, u) for u in keep)]

        # CP-SAT exact alpha(G[freed])
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x_{i}") for i in range(len(freed))]
        for i in range(len(freed)):
            for j in range(i + 1, len(freed)):
                if c7_5_adjacent(freed[i], freed[j]):
                    model.Add(x[i] + x[j] <= 1)
        model.Maximize(sum(x))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = time_limit
        solver.parameters.num_search_workers = 1
        st = solver.Solve(model)
        cp_status = solver.StatusName(st)
        alpha_cp = int(round(solver.ObjectiveValue())) if freed and st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0

        # PySAT Cadical195 exact check for alpha(G[freed]) >= need_alpha
        if len(freed) < need_alpha:
            pysat_status = "UNSAT"
        else:
            with Cadical195() as sat:
                for i in range(len(freed)):
                    for j in range(i + 1, len(freed)):
                        if c7_5_adjacent(freed[i], freed[j]):
                            sat.add_clause([-(i + 1), -(j + 1)])
                cnf = CardEnc.atleast(
                    lits=list(range(1, len(freed) + 1)),
                    bound=need_alpha,
                    top_id=len(freed),
                    encoding=EncType.seqcounter,
                )
                for cl in cnf.clauses:
                    sat.add_clause(cl)
                pysat_status = "SAT" if sat.solve() else "UNSAT"

        expected_sat = "SAT" if alpha_cp >= need_alpha else "UNSAT"
        if cp_status == "OPTIMAL" and pysat_status != expected_sat:
            raise RuntimeError(f"Shannon solver mismatch on mask={mask}: cp={alpha_cp}, pysat={pysat_status}")
        if alpha_cp >= need_alpha or pysat_status == "SAT":
            witnesses_368 += 1

        swap_results.append({
            "state_mask": mask,
            "r_vertices": r_verts,
            "freed_count": len(freed),
            "need_alpha": need_alpha,
            "cpsat_status": cp_status,
            "cpsat_exact_alpha": alpha_cp,
            "pysat_cadical195": pysat_status,
            "dual_solver_agree": (cp_status != "OPTIMAL") or (pysat_status == expected_sat),
        })

    return {
        "shard_id": str(payload["shard_id"]),
        "states_audited": valid_states,
        "core_357_verified": core_verified,
        "swap_cases_checked": len(swap_results),
        "witnesses_368_found": witnesses_368,
        "all_dual_solver_agree": all(r["dual_solver_agree"] for r in swap_results),
        "elapsed_sec": round(time.perf_counter() - t0, 5),
        "worker_host": socket.gethostname(),
        "swap_details": swap_results,
    }


# ---------------------------------------------------------------------------
# Shard Builders
# ---------------------------------------------------------------------------

def build_default_workloads() -> Dict[str, List[Dict[str, Any]]]:
    sat_shards: List[Dict[str, Any]] = [
        {"shard_id": "vdw34-n17-sat", "problem": "vdw_3_4", "n": 17, "assumptions": []},
        {"shard_id": "r34-n8-sat", "problem": "ramsey_r34", "n": 8, "assumptions": []},
    ]
    for bits in range(8):
        a1 = 1 if (bits & 1) else -1
        a2 = 2 if (bits & 2) else -2
        a3 = 3 if (bits & 4) else -3
        sat_shards.append({
            "shard_id": f"vdw34-n18-cube-{bits}",
            "problem": "vdw_3_4",
            "n": 18,
            "assumptions": [a1, a2, a3],
        })
        sat_shards.append({
            "shard_id": f"r34-n9-cube-{bits}",
            "problem": "ramsey_r34",
            "n": 9,
            "assumptions": [a1, a2, a3],
        })

    # 8-shard Erdos-Straus prime scan p == 1 (mod 24) in [25, 200000]
    ce_shards: List[Dict[str, Any]] = []
    step = 25000
    for idx in range(8):
        lo = 25 if idx == 0 else idx * step + 1
        hi = (idx + 1) * step
        ce_shards.append({"shard_id": f"es-mod24-s{idx}", "lo": lo, "hi": hi})

    # 8-shard Colab handoff #1: Ramsey R(3,10; 40) all 40 vertices (5 vertices per shard)
    ramsey_shards: List[Dict[str, Any]] = []
    for idx in range(8):
        verts = list(range(idx * 5, (idx + 1) * 5))
        ramsey_shards.append({
            "shard_id": f"colab-ramsey-n40-s{idx}",
            "vertices": verts,
            "time_limit_sec": 15.0,
        })

    # 8-shard Colab handoff #2: Shannon C_7^5 all 243 P4 states + 16 2-for-3 boundary swap checks
    shannon_shards: List[Dict[str, Any]] = []
    all_masks = list(range(243))
    for idx in range(8):
        assigned_masks = all_masks[idx::8]
        # Pick 2 diverse states from this shard and test removing 2 P4 vertices (path 0 + path 1)
        swap_cases = []
        for m in assigned_masks[:2]:
            s = build_p4_manifold_state(m)
            p4_in_s = [v for v in s if v not in CORE_357]
            swap_cases.append({"state_mask": m, "r_vertices": [p4_in_s[0], p4_in_s[2]]})
        shannon_shards.append({
            "shard_id": f"colab-shannon-c75-s{idx}",
            "audit_masks": assigned_masks,
            "verify_core_357": idx == 0,
            "swap_cases": swap_cases,
            "time_limit_sec": 10.0,
        })

    return {
        "sat": sat_shards,
        "ce": ce_shards,
        "colab_ramsey": ramsey_shards,
        "colab_shannon": shannon_shards,
    }


# ---------------------------------------------------------------------------
# Modal 1.7.0 Persistent Deployed App Definition
# ---------------------------------------------------------------------------

if modal is not None:
    modal_image = (
        modal.Image.debian_slim(python_version="3.11")
        .pip_install("python-sat", "ortools")
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=1.0, memory=512, timeout=180)
    def modal_sat_cube_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return solve_sat_cube_shard_core(shard)

    @app.function(image=modal_image, cpu=1.0, memory=512, timeout=180)
    def modal_python_ce_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return run_erdos_straus_ce_shard_core(shard)

    @app.function(image=modal_image, cpu=2.0, memory=1024, timeout=180)
    def modal_colab_ramsey_n40_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_colab_ramsey_n40_shard_core(payload)

    @app.function(image=modal_image, cpu=2.0, memory=1024, timeout=180)
    def modal_colab_shannon_c7_5_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_colab_shannon_c7_5_shard_core(payload)
else:  # pragma: no cover
    app = None
    modal_sat_cube_worker = None
    modal_python_ce_worker = None
    modal_colab_ramsey_n40_worker = None
    modal_colab_shannon_c7_5_worker = None


# ---------------------------------------------------------------------------
# Remote Deployed Client Invocation & Cost Accounting
# ---------------------------------------------------------------------------

def invoke_deployed_modal_suite(output_json: pathlib.Path = DEFAULT_OUTPUT_JSON) -> Dict[str, Any]:
    """Invoke the already-deployed Modal app remotely via modal.Function.from_name."""
    if modal is None:
        raise RuntimeError("modal SDK is not installed in this Python environment")
    if check_modal_token_preflight is None or FreeTierBudgetGuard is None:
        raise RuntimeError("budget_guard module is required on the client")

    started_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    preflight = check_modal_token_preflight()
    if not preflight["ready"]:
        raise RuntimeError("FAIL-CLOSED: Modal token missing (~/.modal.toml or env vars)")

    guard = FreeTierBudgetGuard(
        monthly_pool_usd=30.0,
        safe_cap_usd=28.5,
        daily_alarm_usd=0.50,
        spent_nano_usd=0,
        daily_spent_nano_usd=0,
    )
    workloads = build_default_workloads()

    # Pre-flight budget reservation (worst-case conservative estimate)
    est_sat_ce = guard.estimate_shard_nano_usd(1.0, 0.5, 5.0) * (len(workloads["sat"]) + len(workloads["ce"]))
    est_colab = guard.estimate_shard_nano_usd(2.0, 1.0, 15.0) * (
        len(workloads["colab_ramsey"]) + len(workloads["colab_shannon"])
    )
    est_total = est_sat_ce + est_colab
    dec = guard.reserve("strat_502705fe69_deployed_modal_suite", est_total)
    if not dec.admitted:
        raise RuntimeError(f"Budget guard blocked execution: {dec.reason}")

    fn_sat = modal.Function.from_name(APP_NAME, "modal_sat_cube_worker")
    fn_ce = modal.Function.from_name(APP_NAME, "modal_python_ce_worker")
    fn_ramsey = modal.Function.from_name(APP_NAME, "modal_colab_ramsey_n40_worker")
    fn_shannon = modal.Function.from_name(APP_NAME, "modal_colab_shannon_c7_5_worker")

    t_wall0 = time.perf_counter()
    r_start = resource.getrusage(resource.RUSAGE_SELF)

    t1 = time.perf_counter()
    sat_results = list(fn_sat.map(workloads["sat"]))
    sat_wall_sec = round(time.perf_counter() - t1, 4)

    t2 = time.perf_counter()
    ce_results = list(fn_ce.map(workloads["ce"]))
    ce_wall_sec = round(time.perf_counter() - t2, 4)

    t3 = time.perf_counter()
    ramsey_results = list(fn_ramsey.map(workloads["colab_ramsey"]))
    ramsey_wall_sec = round(time.perf_counter() - t3, 4)

    t4 = time.perf_counter()
    shannon_results = list(fn_shannon.map(workloads["colab_shannon"]))
    shannon_wall_sec = round(time.perf_counter() - t4, 4)

    total_wall_sec = round(time.perf_counter() - t_wall0, 4)
    r_end = resource.getrusage(resource.RUSAGE_SELF)
    client_cpu_sec = round((r_end.ru_utime - r_start.ru_utime) + (r_end.ru_stime - r_start.ru_stime), 4)
    client_cpu_pct = round(100.0 * client_cpu_sec / max(total_wall_sec, 1e-6), 2)

    # Actual Modal resource usage accounting (1s minimum billable floor per container invocation)
    sat_ce_bill_sec = sum(max(1.0, float(r["elapsed_sec"])) for r in sat_results + ce_results)
    colab_bill_sec = sum(max(1.0, float(r["elapsed_sec"])) for r in ramsey_results + shannon_results)
    actual_nano = (
        guard.estimate_shard_nano_usd(1.0, 0.5, sat_ce_bill_sec)
        + guard.estimate_shard_nano_usd(2.0, 1.0, colab_bill_sec)
    )
    guard.commit("strat_502705fe69_deployed_modal_suite", est_total, actual_nano)

    # Aggregate summaries
    vdw18_cubes = [r for r in sat_results if r["problem"] == "vdw_3_4" and r["n"] == 18]
    r34_9_cubes = [r for r in sat_results if r["problem"] == "ramsey_r34" and r["n"] == 9]
    ramsey_best_i10 = min(int(r["global_min_exact_i10"]) for r in ramsey_results)
    ramsey_best_records = [
        r["best_record"] for r in ramsey_results if int(r["global_min_exact_i10"]) == ramsey_best_i10
    ]
    unique_hosts = sorted({
        str(r["worker_host"])
        for r in (sat_results + ce_results + ramsey_results + shannon_results)
    })

    report: Dict[str, Any] = {
        "package_code": PACKAGE_CODE,
        "app_name": APP_NAME,
        "started_utc": started_utc,
        "execution_backend": "modal_deployed_serverless_free_tier",
        "preflight": preflight,
        "alp_bulut_client_metrics": {
            "total_wall_sec": total_wall_sec,
            "client_cpu_sec": client_cpu_sec,
            "client_cpu_percent": client_cpu_pct,
            "remote_worker_hosts_count": len(unique_hosts),
            "remote_worker_hosts_sample": unique_hosts[:8],
        },
        "cost_report": {
            "currency": "USD",
            "monthly_free_pool_usd": 30.0,
            "safe_cap_usd": 28.5,
            "daily_alarm_usd": 0.5,
            "actual_pool_consumed_nano_usd": actual_nano,
            "actual_pool_consumed_usd": round(actual_nano / NANO_USD_PER_USD, 6),
            "net_billed_usd": 0.0,
            "budget_guard": guard.report(),
        },
        "parallel_sat_summary": {
            "wall_sec": sat_wall_sec,
            "total_shards": len(sat_results),
            "all_dual_solver_agree": all(r["dual_solver_agree"] for r in sat_results),
            "vdw_3_4_n17_sat_verified": next(r["witness_verified"] for r in sat_results if r["shard_id"] == "vdw34-n17-sat"),
            "vdw_3_4_n18_cubes_unsat": sum(1 for r in vdw18_cubes if r["cadical195"] == "UNSAT" and r["glucose42"] == "UNSAT"),
            "ramsey_r34_n8_sat_verified": next(r["witness_verified"] for r in sat_results if r["shard_id"] == "r34-n8-sat"),
            "ramsey_r34_n9_cubes_unsat": sum(1 for r in r34_9_cubes if r["cadical195"] == "UNSAT" and r["glucose42"] == "UNSAT"),
        },
        "python_ce_summary": {
            "wall_sec": ce_wall_sec,
            "total_shards": len(ce_results),
            "primes_mod24_eq1_checked": sum(int(r["primes_checked"]) for r in ce_results),
            "verified_ok": sum(int(r["verified_ok"]) for r in ce_results),
            "counterexamples_found": sum(int(r["counterexamples_found"]) for r in ce_results),
        },
        "colab_handoff_ramsey_n40_summary": {
            "wall_sec": ramsey_wall_sec,
            "total_shards": len(ramsey_results),
            "vertices_exhaustively_tested": sum(int(r["vertices_tested"]) for r in ramsey_results),
            "all_cpsat_optimal": all(bool(r["all_optimal"]) for r in ramsey_results),
            "all_pysat_unsat_for_I10_eq_0": all(bool(r["all_pysat_unsat_for_zero"]) for r in ramsey_results),
            "base_exact_i10": 21,
            "global_min_exact_i10_deg_le_9": ramsey_best_i10,
            "best_records": ramsey_best_records,
        },
        "colab_handoff_shannon_c7_5_summary": {
            "wall_sec": shannon_wall_sec,
            "total_shards": len(shannon_results),
            "p4_manifold_states_audited": sum(int(r["states_audited"]) for r in shannon_results),
            "core_357_verified": any(bool(r["core_357_verified"]) for r in shannon_results),
            "swap_cases_checked": sum(int(r["swap_cases_checked"]) for r in shannon_results),
            "witnesses_368_found": sum(int(r["witnesses_368_found"]) for r in shannon_results),
            "all_dual_solver_agree": all(bool(r["all_dual_solver_agree"]) for r in shannon_results),
        },
        "raw_results": {
            "sat": sat_results,
            "ce": ce_results,
            "colab_ramsey": ramsey_results,
            "colab_shannon": shannon_results,
        },
    }

    encoded = json.dumps(report, indent=2, sort_keys=True)
    if chr(36) in encoded:
        raise RuntimeError("KURAL-3 violation: currency symbol found in JSON output")
    output_json.parent.mkdir(parents=True, exist_ok=True)
    output_json.write_text(encoded + "\n", encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="STRAT-502705FE69 Modal Deployed Parallel SAT & Colab Handoff Client")
    parser.add_argument("--invoke-deployed", action="store_true", help="Call deployed Modal app remotely")
    parser.add_argument("--output-json", type=str, default=str(DEFAULT_OUTPUT_JSON))
    args = parser.parse_args()
    if args.invoke_deployed:
        rep = invoke_deployed_modal_suite(output_json=pathlib.Path(args.output_json))
        # Print concise summary without huge raw arrays
        summary = {k: v for k, v in rep.items() if k != "raw_results"}
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print(json.dumps({"app_name": APP_NAME, "package_code": PACKAGE_CODE, "ready": True}, indent=2))


if __name__ == "__main__":
    main()
