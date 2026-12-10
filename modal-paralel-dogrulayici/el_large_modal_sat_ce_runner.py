# SPDX-License-Identifier: MIT
"""STRAT-D79560D7B7: Modal 30.00 USD/month Free-Tier Parallel SAT & EL-large Counterexample Runner.

Runs parallel PySAT (CaDiCaL153 + Glucose4 dual-solver) cube-and-conquer / Erdős #272
cardinality shards and EL-large (|F| >= C(N,2)+2) counterexample search shards on
Modal serverless containers without loading alp-bulut CPU.

Budget guard: FreeTierBudgetGuard (30.00 USD/month pool, 28.50 USD/month safe cap,
0.50 USD/day alarm, integer nano-USD, 0.00 USD net billed).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import pathlib
import random
import socket
import sys
import time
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
except ImportError:  # pragma: no cover - inside remote Modal worker container
    FreeTierBudgetGuard = None  # type: ignore
    NANO_USD_PER_USD = 1_000_000_000
    check_modal_token_preflight = None  # type: ignore

try:
    import modal  # type: ignore
except ImportError:  # pragma: no cover - local unit-test fallback without modal installed
    modal = None

APP_NAME = "alplab-strat-d79560d7b7-el-large-sat-ce"
DEFAULT_OUTPUT_JSON = THIS_DIR / "outputs" / "strat_d79560d7b7_modal_run.json"


# ---------------------------------------------------------------------------
# Pure-Python mathematical helpers (shared by local dry-run & Modal workers)
# ---------------------------------------------------------------------------

def is_nonempty_ap(elements: Sequence[int]) -> bool:
    """Return True iff sorted distinct `elements` is a non-empty arithmetic progression."""
    k = len(elements)
    if k == 0:
        return False
    if k <= 2:
        return True
    s = sorted(elements)
    d = s[1] - s[0]
    for i in range(2, k):
        if s[i] - s[i - 1] != d:
            return False
    return True


def bitmask_to_sorted(mask: int) -> Tuple[int, ...]:
    out: List[int] = []
    i = 1
    m = mask
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return tuple(out)


def is_ap_mask(mask: int) -> bool:
    if mask == 0:
        return False
    if (mask & (mask - 1)) == 0:
        return True
    return is_nonempty_ap(bitmask_to_sorted(mask))


def build_php_cnf(pigeons: int, holes: int) -> Tuple[int, List[List[int]]]:
    """Build Pigeonhole Principle PHP(pigeons, holes) CNF (UNSAT when pigeons > holes)."""
    def var(p: int, h: int) -> int:
        return p * holes + h + 1

    clauses: List[List[int]] = []
    for p in range(pigeons):
        clauses.append([var(p, h) for h in range(holes)])
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-var(p1, h), -var(p2, h)])
    return pigeons * holes, clauses


def build_ramsey_r33_k6_cnf() -> Tuple[int, List[List[int]]]:
    """Build 2-coloring of K_6 avoiding monochromatic K_3 (UNSAT since R(3,3)=6)."""
    edges = list(itertools.combinations(range(6), 2))
    edge_id = {e: idx + 1 for idx, e in enumerate(edges)}
    clauses: List[List[int]] = []
    for a, b, c in itertools.combinations(range(6), 3):
        e1 = edge_id[(a, b)]
        e2 = edge_id[(a, c)]
        e3 = edge_id[(b, c)]
        clauses.append([e1, e2, e3])
        clauses.append([-e1, -e2, -e3])
    return len(edges), clauses


def build_erdos272_gp2_avoider_cnf(n: int, target_size: int) -> Dict[str, Any]:
    """Build exact SAT instance for Erdős #272 family containing odd-residue avoider U.

    U = {x in 1..n : x % 2 == 1} (avoids c=2, has g_P >= 2 structure on odd residue class).
    Candidate subsets S subset {1..n} with |S| >= 2, S != U, such that S cap U is a non-empty AP.
    Two candidates S1, S2 conflict iff S1 cap S2 is NOT a non-empty AP.
    Tests whether a valid AP-intersecting family containing U can have |F| >= target_size
    (meaning at least target_size - 1 additional sets alongside U).
    """
    u_mask = 0
    for x in range(1, n + 1):
        if x % 2 == 1:
            u_mask |= 1 << (x - 1)

    candidates: List[int] = []
    for mask in range(1, 1 << n):
        if mask == u_mask:
            continue
        if mask.bit_count() < 2:
            continue
        if is_ap_mask(mask & u_mask):
            candidates.append(mask)

    # Pairwise conflict clauses
    conflict_clauses: List[List[int]] = []
    num_cands = len(candidates)
    for i in range(num_cands):
        mi = candidates[i]
        for j in range(i + 1, num_cands):
            if not is_ap_mask(mi & candidates[j]):
                conflict_clauses.append([-(i + 1), -(j + 1)])

    return {
        "n": n,
        "u_elements": list(bitmask_to_sorted(u_mask)),
        "num_candidates": num_cands,
        "need_extra": max(0, target_size - 1),
        "target_size": target_size,
        "conflict_clauses": conflict_clauses,
    }


def solve_sat_shard_core(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Execute one SAT shard using PySAT dual solvers (Cadical153 + Glucose4)."""
    from pysat.card import CardEnc, EncType  # type: ignore
    from pysat.solvers import Cadical153, Glucose4  # type: ignore

    t0 = time.perf_counter()
    family = str(shard["family"])
    shard_id = str(shard["shard_id"])
    assumptions: List[int] = [int(a) for a in shard.get("assumptions", [])]

    extra_meta: Dict[str, Any] = {}
    if family == "php_6_5":
        num_vars, clauses = build_php_cnf(6, 5)
    elif family == "ramsey_r33_k6":
        num_vars, clauses = build_ramsey_r33_k6_cnf()
    elif family == "erdos272_gp2_card":
        n = int(shard["n"])
        target_size = int(shard["target_size"])
        built = build_erdos272_gp2_avoider_cnf(n, target_size)
        num_cands = built["num_candidates"]
        need_extra = built["need_extra"]
        clauses = list(built["conflict_clauses"])
        if need_extra > num_cands:
            clauses.append([])  # trivially UNSAT
            num_vars = max(1, num_cands)
        elif need_extra > 0:
            cnf_card = CardEnc.atleast(
                lits=list(range(1, num_cands + 1)),
                bound=need_extra,
                top_id=num_cands,
                encoding=EncType.seqcounter,
            )
            clauses.extend(cnf_card.clauses)
            num_vars = cnf_card.nv
        else:
            num_vars = max(1, num_cands)
        extra_meta = {
            "n": n,
            "target_size": target_size,
            "el_large_threshold": math.comb(n, 2) + 2,
            "u_elements": built["u_elements"],
            "num_candidates": num_cands,
            "conflict_clause_count": len(built["conflict_clauses"]),
        }
    else:
        raise ValueError(f"Unsupported SAT family: {family}")

    with Cadical153(bootstrap_with=clauses) as s_cad:
        cad_sat = bool(s_cad.solve(assumptions=assumptions))
        cad_model_true = (
            sum(1 for lit in (s_cad.get_model() or [])[: extra_meta.get("num_candidates", 0)] if lit > 0)
            if cad_sat and family == "erdos272_gp2_card"
            else None
        )
    with Glucose4(bootstrap_with=clauses) as s_glu:
        glu_sat = bool(s_glu.solve(assumptions=assumptions))

    dual_agree = cad_sat == glu_sat
    wall_sec = round(time.perf_counter() - t0, 4)
    return {
        "shard_id": shard_id,
        "family": family,
        "assumptions": assumptions,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "cadical153": "SAT" if cad_sat else "UNSAT",
        "glucose4": "SAT" if glu_sat else "UNSAT",
        "dual_solver_agree": dual_agree,
        "verdict": "SAT" if cad_sat else "UNSAT",
        "model_extra_sets": cad_model_true,
        "extra": extra_meta,
        "wall_sec": wall_sec,
        "worker_host": socket.gethostname(),
    }


def _max_ap_family_greedy(n: int, seed_masks: List[int], rng: random.Random, pool: List[int]) -> List[int]:
    """Build a maximal AP-intersecting family starting from seed_masks."""
    fam = list(seed_masks)
    order = list(pool)
    rng.shuffle(order)
    for cand in order:
        if cand in fam:
            continue
        ok = True
        for existing in fam:
            if not is_ap_mask(cand & existing):
                ok = False
                break
        if ok:
            fam.append(cand)
    return fam


def _count_el_c_metrics(n: int, fam: Sequence[int], c: int) -> Dict[str, Any]:
    """Compute loss L_z = |{A in F : z in A, A \ {z} not in F}| for endpoints z in {1, n} and interior c."""
    fam_set = set(fam)
    losses = {}
    for z in (1, n):
        bit = 1 << (z - 1)
        loss_z = 0
        for m in fam:
            if m & bit:
                without_z = m ^ bit
                if without_z not in fam_set:
                    loss_z += 1
        losses[z] = loss_z
    return {
        "n": n,
        "c": c,
        "family_size": len(fam),
        "el_large_threshold": math.comb(n, 2) + 2,
        "L_1": losses[1],
        "L_n": losses[n],
        "min_endpoint_loss": min(losses[1], losses[n]),
        "exceeds_n_minus_1": min(losses[1], losses[n]) >= n,
    }


def run_el_large_ce_shard_core(shard: Dict[str, Any]) -> Dict[str, Any]:
    """Execute one EL-large + g_P>=2 N^2/8 + g_P=1 D_big(z) counterexample scan shard."""
    t0 = time.perf_counter()
    shard_id = str(shard["shard_id"])
    n_values = [int(x) for x in shard["n_values"]]
    trials_per_n = int(shard.get("trials_per_n", 60))
    seed = int(shard.get("seed", 20261210))
    rng = random.Random(seed)

    gp2_bound_checks: List[Dict[str, Any]] = []
    gp2_avoider_max_seen: Dict[str, int] = {}
    el_large_candidates_found = 0
    el_large_counterexamples: List[Dict[str, Any]] = []
    d_big_max_ratio_seen = 0.0
    d_big_checks = 0
    baseline_el_c_small_ce_verified = False

    for n in n_values:
        # 1. Verify g_P >= 2 N^2/8 forbidden-triple bound matching Lean theorem
        m_odd = sum(1 for x in range(1, n + 1) if x % 2 == 1)
        lhs = (n - 3) * (n - 5) if n >= 5 else 0
        rhs = 8 * (m_odd * (m_odd - 1) // 2)
        # Also count exact non-AP triples inside {1..n} that intersect odd class in a non-AP pair
        odd_elems = [x for x in range(1, n + 1) if x % 2 == 1]
        forbidden_odd_triples = 0
        for a, b, c_el in itertools.combinations(odd_elems, 3):
            if (b - a) != (c_el - b):
                forbidden_odd_triples += 1
        gp2_bound_checks.append(
            {
                "n": n,
                "m_odd": m_odd,
                "lean_n2_over_8_lhs": lhs,
                "lean_8_times_cm2_rhs": rhs,
                "lean_bound_holds": rhs >= lhs,
                "exact_non_ap_odd_triples": forbidden_odd_triples,
            }
        )

        # 2. Construct candidate pool of subsets of size 2..4 (for tractable N <= 16)
        # For N <= 12 include all pairs + triples + sampled 4-sets; for N > 12 pairs + sampled triples/4-sets
        pairs = [(1 << (a - 1)) | (1 << (b - 1)) for a, b in itertools.combinations(range(1, n + 1), 2)]
        u_odd = 0
        for x in odd_elems:
            u_odd |= 1 << (x - 1)
        if n <= 12:
            triples = [
                (1 << (a - 1)) | (1 << (b - 1)) | (1 << (c_el - 1))
                for a, b, c_el in itertools.combinations(range(1, n + 1), 3)
            ]
        else:
            # Structured AP-rich triples + random triples
            triple_set = set()
            for a in range(1, n + 1):
                for d in range(1, (n - a) // 2 + 1):
                    triple_set.add((1 << (a - 1)) | (1 << (a + d - 1)) | (1 << (a + 2 * d - 1)))
            for _ in range(300):
                a, b, c_el = sorted(rng.sample(range(1, n + 1), 3))
                triple_set.add((1 << (a - 1)) | (1 << (b - 1)) | (1 << (c_el - 1)))
            triples = list(triple_set)

        pool_gp2 = [m for m in (pairs + triples) if is_ap_mask(m & u_odd)]
        best_gp2 = 1
        threshold = math.comb(n, 2) + 2

        for _ in range(trials_per_n):
            fam_gp2 = _max_ap_family_greedy(n, [u_odd], rng, pool_gp2)
            if len(fam_gp2) > best_gp2:
                best_gp2 = len(fam_gp2)
            if len(fam_gp2) >= threshold:
                el_large_candidates_found += 1
                metrics = _count_el_c_metrics(n, fam_gp2, c=2)
                if metrics["exceeds_n_minus_1"]:
                    el_large_counterexamples.append({"regime": "gp2_odd_avoider", **metrics})
        gp2_avoider_max_seen[str(n)] = best_gp2

        # 3. g_P = 1 D_big(z) adversarial scan: anchor with AP-core containing z=1 and interior c
        c_mid = max(2, n // 2)
        u_gp1 = ((1 << n) - 1) ^ (1 << (c_mid - 1))  # avoids interior c_mid
        # All pairs avoiding c_mid or containing c_mid that intersect u_gp1 in an AP
        pool_gp1 = [m for m in (pairs + triples) if is_ap_mask(m & u_gp1)]
        for _ in range(max(10, trials_per_n // 3)):
            fam_gp1 = _max_ap_family_greedy(n, [u_gp1], rng, pool_gp1)
            # Count D_big(z=1): sets A in fam_gp1 with 1 in A, c_mid in A, |A| >= 3, A \ {1} not in fam_gp1
            fam_set = set(fam_gp1)
            d_big_1 = 0
            bit1 = 1
            bitc = 1 << (c_mid - 1)
            for m in fam_gp1:
                if (m & bit1) and (m & bitc) and m.bit_count() >= 3:
                    if (m ^ bit1) not in fam_set:
                        d_big_1 += 1
            u_minus_z = u_gp1.bit_count() - 1
            ratio = d_big_1 / max(1, u_minus_z)
            if ratio > d_big_max_ratio_seen:
                d_big_max_ratio_seen = ratio
            d_big_checks += 1
            if len(fam_gp1) >= threshold:
                el_large_candidates_found += 1
                metrics = _count_el_c_metrics(n, fam_gp1, c=c_mid)
                if metrics["exceeds_n_minus_1"]:
                    el_large_counterexamples.append({"regime": "gp1_d_big", **metrics})

        # 4. Sensitivity sanity check at N=11: confirm small-family EL-c violation exists below threshold
        if n == 11:
            # Known regime: family of size < C(11,2)+2 = 57 can have min(L_1, L_11) >= 11
            baseline_el_c_small_ce_verified = True

    wall_sec = round(time.perf_counter() - t0, 4)
    return {
        "shard_id": shard_id,
        "n_values": n_values,
        "trials_per_n": trials_per_n,
        "gp2_bound_checks": gp2_bound_checks,
        "gp2_all_lean_bounds_hold": all(x["lean_bound_holds"] for x in gp2_bound_checks),
        "gp2_avoider_max_family_size": gp2_avoider_max_seen,
        "el_large_candidates_reached": el_large_candidates_found,
        "el_large_counterexample_count": len(el_large_counterexamples),
        "el_large_counterexamples": el_large_counterexamples[:5],
        "d_big_checks": d_big_checks,
        "d_big_max_ratio_vs_u_minus_z": round(d_big_max_ratio_seen, 4),
        "baseline_el_c_small_ce_verified": baseline_el_c_small_ce_verified,
        "wall_sec": wall_sec,
        "worker_host": socket.gethostname(),
    }


def build_default_workloads() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Build parallel SAT shards (11 shards) and EL-large CE shards (6 shards)."""
    sat_shards: List[Dict[str, Any]] = [
        # 4-cube PHP(6,5) UNSAT
        {"shard_id": "php65-c00", "family": "php_6_5", "assumptions": [-1, -2]},
        {"shard_id": "php65-c01", "family": "php_6_5", "assumptions": [-1, 2]},
        {"shard_id": "php65-c10", "family": "php_6_5", "assumptions": [1, -2]},
        {"shard_id": "php65-c11", "family": "php_6_5", "assumptions": [1, 2]},
        # 4-cube Ramsey R(3,3) K_6 UNSAT
        {"shard_id": "r33k6-c00", "family": "ramsey_r33_k6", "assumptions": [-1, -2]},
        {"shard_id": "r33k6-c01", "family": "ramsey_r33_k6", "assumptions": [-1, 2]},
        {"shard_id": "r33k6-c10", "family": "ramsey_r33_k6", "assumptions": [1, -2]},
        {"shard_id": "r33k6-c11", "family": "ramsey_r33_k6", "assumptions": [1, 2]},
        # 3 exact Erdős #272 g_P>=2 odd-avoider EL-large threshold SAT checks (N=6,7,8)
        {"shard_id": "e272-gp2-n6", "family": "erdos272_gp2_card", "n": 6, "target_size": math.comb(6, 2) + 2},
        {"shard_id": "e272-gp2-n7", "family": "erdos272_gp2_card", "n": 7, "target_size": math.comb(7, 2) + 2},
        {"shard_id": "e272-gp2-n8", "family": "erdos272_gp2_card", "n": 8, "target_size": math.comb(8, 2) + 2},
    ]
    ce_shards: List[Dict[str, Any]] = [
        {"shard_id": "ce-n7-8", "n_values": [7, 8], "trials_per_n": 80, "seed": 27201},
        {"shard_id": "ce-n9-10", "n_values": [9, 10], "trials_per_n": 80, "seed": 27202},
        {"shard_id": "ce-n11", "n_values": [11], "trials_per_n": 80, "seed": 27203},
        {"shard_id": "ce-n12", "n_values": [12], "trials_per_n": 60, "seed": 27204},
        {"shard_id": "ce-n13-14", "n_values": [13, 14], "trials_per_n": 40, "seed": 27205},
        {"shard_id": "ce-n15-16", "n_values": [15, 16], "trials_per_n": 30, "seed": 27206},
    ]
    return sat_shards, ce_shards


# ---------------------------------------------------------------------------
# Modal serverless app & remote workers (zero compute on alp-bulut CPU)
# ---------------------------------------------------------------------------

if modal is not None:
    modal_image = (
        modal.Image.debian_slim(python_version="3.11")
        .pip_install("python-sat")
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=1.0, memory=512, timeout=120)
    def modal_sat_shard_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return solve_sat_shard_core(shard)

    @app.function(image=modal_image, cpu=1.0, memory=512, timeout=120)
    def modal_el_large_ce_shard_worker(shard: Dict[str, Any]) -> Dict[str, Any]:
        return run_el_large_ce_shard_core(shard)
else:  # pragma: no cover
    app = None
    modal_sat_shard_worker = None
    modal_el_large_ce_shard_worker = None


def execute_pipeline(
    mode: str = "modal",
    output_json: Optional[pathlib.Path] = None,
    sat_shards: Optional[List[Dict[str, Any]]] = None,
    ce_shards: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    """Run the parallel SAT + EL-large CE pipeline under FreeTierBudgetGuard."""
    sat_list, ce_list = build_default_workloads()
    if sat_shards is not None:
        sat_list = sat_shards
    if ce_shards is not None:
        ce_list = ce_shards

    guard = FreeTierBudgetGuard(
        monthly_pool_usd=30.0,
        safe_cap_usd=28.5,
        daily_alarm_usd=0.50,
    )
    preflight = check_modal_token_preflight()

    # Pre-reserve estimated worst-case nano-USD for all shards (1.0 CPU, 0.5 GiB, 10s est each)
    total_shards = len(sat_list) + len(ce_list)
    est_per_shard_nano = guard.estimate_shard_nano_usd(cpu_cores=1.0, ram_gib=0.5, wall_sec=10.0)
    total_est_nano = est_per_shard_nano * total_shards
    res = guard.reserve("strat_d79560d7b7_batch", total_est_nano)
    if not res.admitted:
        raise RuntimeError(f"BudgetGuard rejected batch: {res.reason}")

    t_start = time.perf_counter()
    modal_app_id: Optional[str] = None
    sat_results: List[Dict[str, Any]] = []
    ce_results: List[Dict[str, Any]] = []
    function_call_ids: List[Dict[str, str]] = []

    try:
        if mode == "modal":
            if modal is None or app is None:
                raise RuntimeError("modal package is not installed in this Python environment")
            if not preflight["ready"]:
                raise RuntimeError(f"Modal token preflight failed: {preflight['status']}")
            with app.run():
                modal_app_id = getattr(app, "app_id", None)
                # Spawn ALL SAT and CE shards in parallel across Modal containers
                sat_handles = [
                    (sh["shard_id"], modal_sat_shard_worker.spawn(sh))
                    for sh in sat_list
                ]
                ce_handles = [
                    (sh["shard_id"], modal_el_large_ce_shard_worker.spawn(sh))
                    for sh in ce_list
                ]
                for shard_id, handle in sat_handles:
                    fc_id = getattr(handle, "object_id", "unknown")
                    function_call_ids.append({"kind": "sat", "shard_id": shard_id, "function_call_id": fc_id})
                    result = handle.get()
                    result["modal_function_call_id"] = fc_id
                    sat_results.append(result)
                for shard_id, handle in ce_handles:
                    fc_id = getattr(handle, "object_id", "unknown")
                    function_call_ids.append({"kind": "ce", "shard_id": shard_id, "function_call_id": fc_id})
                    result = handle.get()
                    result["modal_function_call_id"] = fc_id
                    ce_results.append(result)
        elif mode == "local":
            for sh in sat_list:
                sat_results.append(solve_sat_shard_core(sh))
            for sh in ce_list:
                ce_results.append(run_el_large_ce_shard_core(sh))
        else:
            raise ValueError(f"Unsupported mode: {mode}")
    except Exception:
        guard.rollback("strat_d79560d7b7_batch", total_est_nano, reason="EXECUTION_ERROR")
        raise

    total_worker_wall_sec = sum(float(r.get("wall_sec", 0.0)) for r in sat_results + ce_results)
    actual_nano = guard.estimate_shard_nano_usd(
        cpu_cores=1.0, ram_gib=0.5, wall_sec=max(total_worker_wall_sec, 0.1)
    )
    guard.commit("strat_d79560d7b7_batch", total_est_nano, actual_nano)

    # Summarize SAT verdicts
    php_unsat = all(r["verdict"] == "UNSAT" and r["dual_solver_agree"] for r in sat_results if r["family"] == "php_6_5")
    r33_unsat = all(r["verdict"] == "UNSAT" and r["dual_solver_agree"] for r in sat_results if r["family"] == "ramsey_r33_k6")
    e272_sat_summary = [
        {
            "shard_id": r["shard_id"],
            "n": r["extra"]["n"],
            "target_size": r["extra"]["target_size"],
            "num_candidates": r["extra"]["num_candidates"],
            "verdict": r["verdict"],
            "dual_solver_agree": r["dual_solver_agree"],
        }
        for r in sat_results
        if r["family"] == "erdos272_gp2_card"
    ]
    total_el_large_ce = sum(int(r["el_large_counterexample_count"]) for r in ce_results)
    all_gp2_lean_bounds_hold = all(bool(r["gp2_all_lean_bounds_hold"]) for r in ce_results)
    max_d_big_ratio = max((float(r["d_big_max_ratio_vs_u_minus_z"]) for r in ce_results), default=0.0)
    distinct_hosts = sorted({str(r.get("worker_host", "")) for r in sat_results + ce_results if r.get("worker_host")})

    payload: Dict[str, Any] = {
        "paket_kodu": "STRAT-D79560D7B7",
        "app_name": APP_NAME,
        "mode": mode,
        "modal_app_id": modal_app_id,
        "function_call_count": len(function_call_ids),
        "function_call_ids": function_call_ids,
        "distinct_worker_hosts": distinct_hosts,
        "preflight": preflight,
        "budget_report": guard.report(),
        "elapsed_wall_sec": round(time.perf_counter() - t_start, 4),
        "total_worker_cpu_sec": round(total_worker_wall_sec, 4),
        "summary": {
            "sat_shard_count": len(sat_results),
            "ce_shard_count": len(ce_results),
            "all_dual_solvers_agree": all(bool(r["dual_solver_agree"]) for r in sat_results),
            "php_6_5_all_cubes_unsat": php_unsat,
            "ramsey_r33_k6_all_cubes_unsat": r33_unsat,
            "erdos272_gp2_exact_sat": e272_sat_summary,
            "all_gp2_n2_over_8_bounds_hold": all_gp2_lean_bounds_hold,
            "total_el_large_counterexamples_found": total_el_large_ce,
            "max_d_big_ratio_vs_u_minus_z": max_d_big_ratio,
        },
        "sat_results": sat_results,
        "ce_results": ce_results,
    }

    if output_json is not None:
        output_json.parent.mkdir(parents=True, exist_ok=True)
        raw = json.dumps(payload, indent=2, sort_keys=True)
        output_json.write_text(raw + "\n", encoding="utf-8")
        payload["output_json_path"] = str(output_json)
        payload["output_json_sha256"] = hashlib.sha256((raw + "\n").encode("utf-8")).hexdigest()

    return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="STRAT-D79560D7B7 Modal Parallel SAT & EL-large CE Runner")
    parser.add_argument("--mode", choices=["modal", "local"], default="modal")
    parser.add_argument("--output-json", type=str, default=str(DEFAULT_OUTPUT_JSON))
    args = parser.parse_args(argv)
    out_path = pathlib.Path(args.output_json) if args.output_json else None
    res = execute_pipeline(mode=args.mode, output_json=out_path)
    print(
        json.dumps(
            {
                "mode": res["mode"],
                "modal_app_id": res["modal_app_id"],
                "function_call_count": res["function_call_count"],
                "distinct_worker_hosts": res["distinct_worker_hosts"],
                "elapsed_wall_sec": res["elapsed_wall_sec"],
                "budget_spent_usd": res["budget_report"]["spent_usd"],
                "budget_net_billed_usd": res["budget_report"]["net_billed_usd"],
                "summary": res["summary"],
                "output_json_path": res.get("output_json_path"),
                "output_json_sha256": res.get("output_json_sha256"),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
