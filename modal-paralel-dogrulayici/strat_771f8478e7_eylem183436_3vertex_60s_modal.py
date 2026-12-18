# SPDX-License-Identifier: MIT
"""STRAT-771F8478E7 (EYLEM-183436): 3-Vertex Simultaneous CP-SAT 60s Closure,
6-Branch Channelled Exact E(T) Decomposition + 7th-Branch e(T)=0 Dual-SAT/CP-SAT
Closure, and STRAT-F04365F0EB v6 Remaining 3-Triple Closure on Modal Free Tier.

Account: mulayimabi98 | Active Model: Gemini 4 Carbon | Topic: KONU-4-ONCU-ARGE-VITRIN

Workloads executed 100% on Modal serverless containers (0.00 USD net external spend,
preserving alp-bulut CPU):
  0. Remote Modal Container Unittest Gate (ortools + python-sat):
     Executes tests/test_strat_771f8478e7_eylem183436_3vertex_60s.py inside Modal.
  1. EYLEM-183436 Faithful 60.0s Monolithic 3-Vertex CP-SAT Closure (16 parallel 4-vCPU shards):
     Runs the exact STRAT-F04365F0EB v5 3-vertex CP-SAT model (1 <= e(T) <= 2, deg <= 9)
     for 60.0s per triple (1 triple per 4-vCPU container, up from 2 triples / 18s / 2-vCPU),
     capturing structured search progress logs and reconstructing + verifying the n=40
     witness graph for all 16/16 zero-remainder triples of v25_deg9_I10_20.
  2. Independent Second-Method 6-Branch Channelled Exact E(T) Case-Split + e(T)=0 Closure
     (16 parallel 4-vCPU shards):
     Eliminates the monolithic fractional e(T) LP relaxation collapse by solving all 6
     non-empty triangle-free topologies on T={u,v,w} ((1,1,0),(1,0,1),(0,1,1),(1,0,0),
     (0,1,0),(0,0,1)) with channelled pair-cover indicators p_xy[i] <=> (a_x[i] OR a_y[i]),
     followed by pure-feasibility threshold refutation (obj <= best_ub - 1) to certify
     tighter lower bounds / exact OPTIMAL status, PLUS 7th-branch e(T)=0 Dual-SAT
     (CaDiCaL 1.9.5 + Glucose 4.2 for I_10 == 0) and CP-SAT (I_10 <= 19 record test).
  3. STRAT-F04365F0EB v6 Remaining 3 FEASIBLE Triples Closure (3 parallel 4-vCPU shards):
     Closes [0,17,37], [0,14,20], and [0,17,23] on v25_unrestricted_I10_17 (pin_v0_to_deg9)
     via both 60.0s monolithic CP-SAT and 6-branch channelled decomposition.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import pathlib
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Sequence, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent
PROJECTS_DIR = THIS_DIR.parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

try:
    from budget_guard import (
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

PACKAGE_CODE: str = "STRAT-771F8478E7"
EYLEM_ID: int = 183436
GOREV_ID: str = "92e1d7bb-0161-4589-a7bd-0770e5c1a129"
TOPIC_CODE: str = "KONU-4-ONCU-ARGE-VITRIN"
ACCOUNT_NAME: str = "mulayimabi98"
MODEL_NAME: str = "Gemini 4 Carbon"
APP_NAME: str = "alplab-strat-771f8478e7-eylem183436-3vertex-60s"


def resolve_modal_bin() -> str:
    found = shutil.which("modal")
    if found:
        return found
    candidate = pathlib.Path.home() / ".venvs" / "modal" / "bin" / "modal"
    return str(candidate)


def sanitize_host_paths(obj: Any) -> Any:
    home_str = str(pathlib.Path.home())
    proj_str = str(PROJECTS_DIR)
    if isinstance(obj, str):
        out = obj.replace(proj_str, "<PROJECTS_ROOT>")
        out = out.replace(home_str, "~")
        return out
    if isinstance(obj, list):
        return [sanitize_host_paths(x) for x in obj]
    if isinstance(obj, dict):
        return {str(k): sanitize_host_paths(v) for k, v in obj.items()}
    return obj


DEFAULT_OUTPUT_JSON = (
    THIS_DIR / "outputs" / "strat_771f8478e7_eylem183436_60s_live_run.json"
)
DEFAULT_OUTPUT_REPORT_MD = (
    THIS_DIR / "outputs" / "strat_771f8478e7_eylem183436_60s_rapor.md"
)
DEFAULT_ERDOS_WITNESS_JSON = (
    PROJECTS_DIR
    / "erdos-kucuk-degerler"
    / "data"
    / "verified_witnesses"
    / "strat_771f8478e7_eylem183436_3vertex_60s_closure.json"
)
V25_RAMSEY_PATH = (
    PROJECTS_DIR
    / "erdos-kucuk-degerler"
    / "data"
    / "verified_witnesses"
    / "strat_a1b1d0aa25_ramsey_r3_10_v25_colab_live.json"
)
V5_BASELINE_JSON_PATH = (
    THIS_DIR / "outputs" / "strat_f04365f0eb_modal_live_run.json"
)
V6_BASELINE_JSON_PATH = (
    THIS_DIR / "outputs" / "strat_f04365f0eb_modal_v6_veira_live_run.json"
)
TEST_FILE_PATH = (
    THIS_DIR / "tests" / "test_strat_771f8478e7_eylem183436_3vertex_60s.py"
)

EXPECTED_DEG9_SEED_SHA256: str = (
    "64907c7ec99068c34a34b20869202e40a47f961c28e43be0807da6b061c9483c"
)
EXPECTED_UNRES_SEED_SHA256: str = (
    "85b3a983685bdff8e9b6f08d032168a09feacda834ce7c073e6a940559038a21"
)

EXPECTED_V5_16_TRIPLES: List[Tuple[int, int, int]] = [
    (22, 27, 29),
    (22, 27, 36),
    (20, 22, 29),
    (27, 29, 36),
    (0, 22, 27),
    (0, 20, 22),
    (0, 27, 29),
    (0, 20, 29),
    (9, 22, 27),
    (4, 22, 29),
    (9, 27, 29),
    (6, 22, 29),
    (15, 22, 27),
    (9, 20, 22),
    (15, 27, 29),
    (9, 20, 29),
]

V5_18S_BASELINE_BY_TRIPLE: Dict[Tuple[int, int, int], Dict[str, Any]] = {
    (22, 27, 29): {"status": "OPTIMAL", "ub": 81, "lb": 81, "i9": 2517, "i8": 14662, "wall_s": 17.4686},
    (22, 27, 36): {"status": "FEASIBLE", "ub": 81, "lb": 0, "i9": 2332, "i8": 13867, "wall_s": 19.2813},
    (20, 22, 29): {"status": "FEASIBLE", "ub": 137, "lb": 0, "i9": 2871, "i8": 16022, "wall_s": 19.7121},
    (27, 29, 36): {"status": "FEASIBLE", "ub": 83, "lb": 0, "i9": 2368, "i8": 14203, "wall_s": 19.335},
    (0, 22, 27): {"status": "FEASIBLE", "ub": 81, "lb": 1, "i9": 2468, "i8": 14476, "wall_s": 19.768},
    (0, 20, 22): {"status": "OPTIMAL", "ub": 20, "lb": 20, "i9": 2608, "i8": 14967, "wall_s": 8.1607},
    (0, 27, 29): {"status": "FEASIBLE", "ub": 89, "lb": 0, "i9": 2466, "i8": 14474, "wall_s": 19.6607},
    (0, 20, 29): {"status": "OPTIMAL", "ub": 20, "lb": 20, "i9": 2483, "i8": 14508, "wall_s": 7.1963},
    (9, 22, 27): {"status": "FEASIBLE", "ub": 81, "lb": 0, "i9": 2503, "i8": 14504, "wall_s": 19.4254},
    (4, 22, 29): {"status": "OPTIMAL", "ub": 20, "lb": 20, "i9": 2728, "i8": 15220, "wall_s": 9.7163},
    (9, 27, 29): {"status": "FEASIBLE", "ub": 89, "lb": 0, "i9": 2568, "i8": 14912, "wall_s": 19.5775},
    (6, 22, 29): {"status": "FEASIBLE", "ub": 20, "lb": 0, "i9": 2709, "i8": 15265, "wall_s": 19.3901},
    (15, 22, 27): {"status": "FEASIBLE", "ub": 81, "lb": 0, "i9": 2424, "i8": 14393, "wall_s": 19.3667},
    (9, 20, 22): {"status": "FEASIBLE", "ub": 20, "lb": 0, "i9": 2640, "i8": 14986, "wall_s": 19.2143},
    (15, 27, 29): {"status": "FEASIBLE", "ub": 96, "lb": 0, "i9": 2363, "i8": 14210, "wall_s": 20.0521},
    (9, 20, 29): {"status": "FEASIBLE", "ub": 20, "lb": 1, "i9": 2654, "i8": 15184, "wall_s": 20.1735},
}

V6_OPEN_3_TRIPLES: List[Tuple[int, int, int]] = [
    (0, 17, 37),
    (0, 14, 20),
    (0, 17, 23),
]

V6_20S_BASELINE_BY_TRIPLE: Dict[Tuple[int, int, int], Dict[str, Any]] = {
    (0, 17, 37): {"status": "FEASIBLE", "i10_base_37": 1, "ub": 122, "lb": 1, "i9": 2955, "i8": 16485, "wall_s": 21.7179},
    (0, 14, 20): {"status": "FEASIBLE", "i10_base_37": 0, "ub": 26, "lb": 0, "i9": 2875, "i8": 16025, "wall_s": 21.5519},
    (0, 17, 23): {"status": "FEASIBLE", "i10_base_37": 0, "ub": 26, "lb": 0, "i9": 2636, "i8": 15177, "wall_s": 21.7894},
}

SIX_BRANCH_TOPOLOGIES: List[Tuple[str, Tuple[int, int, int]]] = [
    ("P3_center_u", (1, 1, 0)),
    ("P3_center_v", (1, 0, 1)),
    ("P3_center_w", (0, 1, 1)),
    ("K2_uv_plus_w", (1, 0, 0)),
    ("K2_uw_plus_v", (0, 1, 0)),
    ("K2_vw_plus_u", (0, 0, 1)),
]


# ---------------------------------------------------------------------------
# Pure-Python Exact Graph & Independent-Set Verifiers
# ---------------------------------------------------------------------------

def enumerate_indep_sets_bitmask(
    adj_masks: Sequence[int], k: int, cutoff: int = 250000
) -> List[int]:
    """Exact bitmask backtracking enumeration of k-vertex independent sets."""
    if k < 0:
        raise ValueError("k must be non-negative")
    if k == 0:
        return [0]
    n = len(adj_masks)
    if k > n:
        return []
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj_masks[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if len(out) > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)
            if len(out) > cutoff:
                return

    dfs(all_m, k, 0)
    return out


def verify_ramsey_graph_exact(
    adj_masks: Sequence[int], indep_k: int = 10, cutoff: int = 250000
) -> Dict[str, Any]:
    """Independently verify symmetry, irreflexivity, triangle count, degrees, and exact I_k."""
    n = len(adj_masks)
    adj = [int(x) for x in adj_masks]
    sym_ok = True
    for u in range(n):
        if (adj[u] >> u) & 1:
            sym_ok = False
        if adj[u] < 0 or adj[u] >= (1 << n):
            sym_ok = False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                sym_ok = False
    tri_3x = 0
    for u in range(n):
        bu = adj[u]
        for v in range(u + 1, n):
            if (bu >> v) & 1:
                tri_3x += (bu & adj[v]).bit_count()
    triangles = tri_3x // 3
    ik_list = enumerate_indep_sets_bitmask(adj, indep_k, cutoff=cutoff)
    cutoff_exceeded = len(ik_list) > cutoff
    degs = [x.bit_count() for x in adj]
    edges = sum(degs) // 2
    deg_hist: Dict[str, int] = {}
    for d in degs:
        deg_hist[str(d)] = deg_hist.get(str(d), 0) + 1
    sha = hashlib.sha256(
        json.dumps(adj, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    out: Dict[str, Any] = {
        "ok": sym_ok and (not cutoff_exceeded),
        "n": n,
        "edges": edges,
        "triangles": triangles,
        "indep_k": indep_k,
        "exact_Ik": len(ik_list),
        "cutoff_exceeded": cutoff_exceeded,
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "deg_hist": deg_hist,
        "sha256": sha,
    }
    if indep_k == 10:
        out["exact_I10"] = len(ik_list)
        out["is_ramsey_r3_10_witness"] = (
            sym_ok and (not cutoff_exceeded) and triangles == 0 and len(ik_list) == 0
        )
    return out


def reconstruct_rewired_graph(
    base_masks: Sequence[int],
    triple: Tuple[int, int, int],
    verts_rem: Sequence[int],
    e_vals: Tuple[int, int, int],
    au_vals: Sequence[int],
    av_vals: Sequence[int],
    aw_vals: Sequence[int],
) -> List[int]:
    """Build full n-vertex adjacency bitmasks after rewiring T = (u, v, w)."""
    n = len(base_masks)
    u_del, v_del, w_del = triple
    new_masks = [int(x) for x in base_masks]
    clear_bits = ~((1 << u_del) | (1 << v_del) | (1 << w_del))
    for x in range(n):
        new_masks[x] &= clear_bits
    new_masks[u_del] = 0
    new_masks[v_del] = 0
    new_masks[w_del] = 0
    e_uv_v, e_uw_v, e_vw_v = e_vals
    if e_uv_v == 1:
        new_masks[u_del] |= 1 << v_del
        new_masks[v_del] |= 1 << u_del
    if e_uw_v == 1:
        new_masks[u_del] |= 1 << w_del
        new_masks[w_del] |= 1 << u_del
    if e_vw_v == 1:
        new_masks[v_del] |= 1 << w_del
        new_masks[w_del] |= 1 << v_del
    for i, vi in enumerate(verts_rem):
        if au_vals[i] == 1:
            new_masks[u_del] |= 1 << vi
            new_masks[vi] |= 1 << u_del
        if av_vals[i] == 1:
            new_masks[v_del] |= 1 << vi
            new_masks[vi] |= 1 << v_del
        if aw_vals[i] == 1:
            new_masks[w_del] |= 1 << vi
            new_masks[vi] |= 1 << w_del
    return new_masks


def extract_induced_complement_triple(
    masks: Sequence[int], triple: Tuple[int, int, int]
) -> Tuple[List[int], List[int], List[int], Tuple[int, int, int]]:
    """Extract (verts_rem, m_sub, deg_sub, seed_internal_edges) for G - T."""
    n = len(masks)
    u_del, v_del, w_del = triple
    if not (0 <= u_del < n and 0 <= v_del < n and 0 <= w_del < n):
        raise ValueError(f"Triple out of range for n={n}: {triple}")
    if len({u_del, v_del, w_del}) != 3:
        raise ValueError(f"Triple vertices must be distinct: {triple}")
    del_set = {u_del, v_del, w_del}
    verts = [x for x in range(n) if x not in del_set]
    m = len(verts)
    m_sub = [0] * m
    for i, vi in enumerate(verts):
        row_vi = int(masks[vi])
        acc = 0
        for j, vj in enumerate(verts):
            if (row_vi >> vj) & 1:
                acc |= 1 << j
        m_sub[i] = acc
    deg_sub = [x.bit_count() for x in m_sub]
    seed_e = (
        (int(masks[u_del]) >> v_del) & 1,
        (int(masks[u_del]) >> w_del) & 1,
        (int(masks[v_del]) >> w_del) & 1,
    )
    return verts, m_sub, deg_sub, seed_e


# ---------------------------------------------------------------------------
# Workload 0: Remote Modal Unittest Gate
# ---------------------------------------------------------------------------

def run_remote_unittest_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Execute test_strat_771f8478e7_eylem183436_3vertex_60s.py inside Modal."""
    import ortools  # type: ignore
    import pysat  # type: ignore

    t0 = time.perf_counter()
    mod_src = str(payload["module_source"])
    test_src = str(payload["test_source"])
    budget_src = str(payload["budget_guard_source"])
    mod_sha = hashlib.sha256(mod_src.encode("utf-8")).hexdigest()
    test_sha = hashlib.sha256(test_src.encode("utf-8")).hexdigest()

    with tempfile.TemporaryDirectory(prefix="modal_eylem183436_test_") as td:
        root = pathlib.Path(td)
        (root / "tests").mkdir(parents=True, exist_ok=True)
        (root / "budget_guard.py").write_text(budget_src, encoding="utf-8")
        (root / "strat_771f8478e7_eylem183436_3vertex_60s_modal.py").write_text(
            mod_src, encoding="utf-8"
        )
        (
            root / "tests" / "test_strat_771f8478e7_eylem183436_3vertex_60s.py"
        ).write_text(test_src, encoding="utf-8")
        if str(root) not in sys.path:
            sys.path.insert(0, str(root))
        for mname in (
            "strat_771f8478e7_eylem183436_3vertex_60s_modal",
            "test_strat_771f8478e7_eylem183436_3vertex_60s",
            "budget_guard",
        ):
            sys.modules.pop(mname, None)
        loader = unittest.TestLoader()
        suite = loader.discover(
            str(root / "tests"),
            pattern="test_strat_771f8478e7_eylem183436_3vertex_60s.py",
        )
        buf = io.StringIO()
        runner = unittest.TextTestRunner(stream=buf, verbosity=2)
        res = runner.run(suite)
        log_text = buf.getvalue()

    return {
        "worker_host": socket.gethostname(),
        "ortools_version": str(getattr(ortools, "__version__", "unknown")),
        "pysat_version": str(getattr(pysat, "__version__", "unknown")),
        "module_sha256": mod_sha,
        "test_sha256": test_sha,
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "skipped": len(res.skipped),
        "was_successful": res.wasSuccessful(),
        "unittest_output": log_text,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Workload 1: Faithful Monolithic 3-Vertex CP-SAT Solver (60.0s Closure)
# Exact 1-to-1 formulation of STRAT-F04365F0EB v5 with structured progress log
# and mandatory 40-vertex witness reconstruction + verification on EVERY triple.
# ---------------------------------------------------------------------------

def solve_monolithic_3vertex_60s_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Faithful monolithic 3-vertex simultaneous CP-SAT rewiring (1 <= e(T) <= 2)."""
    from ortools.sat.python import cp_model  # type: ignore

    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    graph_label = str(payload["graph_label"])
    masks = [int(x) for x in payload["adj_masks"]]
    u_del, v_del, w_del = (
        int(payload["triple"][0]),
        int(payload["triple"][1]),
        int(payload["triple"][2]),
    )
    triple = (u_del, v_del, w_del)
    max_deg_cap = int(payload.get("max_deg_cap", 9))
    indep_k = int(payload.get("indep_k", 10))
    time_limit_sec = float(payload.get("time_limit_sec", 60.0))
    num_workers = int(payload.get("num_workers", 4))

    if indep_k < 3:
        raise ValueError("indep_k must be >= 3")

    verts, m_sub, deg_sub, seed_e = extract_induced_complement_triple(masks, triple)
    m = len(verts)

    ik_list = enumerate_indep_sets_bitmask(m_sub, indep_k, cutoff=250000)
    ik1_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 1, cutoff=250000)
    ik2_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 2, cutoff=250000)
    if len(ik_list) > 250000 or len(ik1_list) > 250000 or len(ik2_list) > 250000:
        raise RuntimeError("Independent set enumeration cutoff exceeded in monolithic core")
    ik_base = len(ik_list)

    model = cp_model.CpModel()
    e_uv = model.NewBoolVar("e_uv")
    e_uw = model.NewBoolVar("e_uw")
    e_vw = model.NewBoolVar("e_vw")
    model.Add(e_uv + e_uw + e_vw <= 2)
    model.Add(e_uv + e_uw + e_vw >= 1)

    a_u = [model.NewBoolVar(f"au_{i}") for i in range(m)]
    a_v = [model.NewBoolVar(f"av_{i}") for i in range(m)]
    a_w = [model.NewBoolVar(f"aw_{i}") for i in range(m)]

    infeasible_deg_complement = False
    for i in range(m):
        model.Add(e_uv + a_u[i] + a_v[i] <= 2)
        model.Add(e_uw + a_u[i] + a_w[i] <= 2)
        model.Add(e_vw + a_v[i] + a_w[i] <= 2)
        rem_cap = max_deg_cap - deg_sub[i]
        if rem_cap < 0:
            infeasible_deg_complement = True
            model.Add(e_uv + e_uw + e_vw <= 0)
        elif rem_cap == 0:
            model.Add(a_u[i] == 0)
            model.Add(a_v[i] == 0)
            model.Add(a_w[i] == 0)
        elif rem_cap < 3:
            model.Add(a_u[i] + a_v[i] + a_w[i] <= rem_cap)
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                model.Add(a_u[i] + a_u[j] <= 1)
                model.Add(a_v[i] + a_v[j] <= 1)
                model.Add(a_w[i] + a_w[j] <= 1)

    model.Add(e_uv + e_uw + sum(a_u) <= max_deg_cap)
    model.Add(e_uv + e_vw + sum(a_v) <= max_deg_cap)
    model.Add(e_uw + e_vw + sum(a_w) <= max_deg_cap)

    unhit_vars = []
    for idx_s, smask in enumerate(ik1_list):
        vs = [i for i in range(m) if (smask >> i) & 1]
        uu = model.NewBoolVar(f"u9u_{idx_s}")
        uv = model.NewBoolVar(f"u9v_{idx_s}")
        uw = model.NewBoolVar(f"u9w_{idx_s}")
        model.Add(sum(a_u[i] for i in vs) + uu >= 1)
        model.Add(sum(a_v[i] for i in vs) + uv >= 1)
        model.Add(sum(a_w[i] for i in vs) + uw >= 1)
        unhit_vars.extend((uu, uv, uw))

    for idx_s, smask in enumerate(ik2_list):
        vs = [i for i in range(m) if (smask >> i) & 1]
        u8_uv = model.NewBoolVar(f"u8uv_{idx_s}")
        u8_uw = model.NewBoolVar(f"u8uw_{idx_s}")
        u8_vw = model.NewBoolVar(f"u8vw_{idx_s}")
        model.Add(e_uv + sum(a_u[i] for i in vs) + sum(a_v[i] for i in vs) + u8_uv >= 1)
        model.Add(e_uw + sum(a_u[i] for i in vs) + sum(a_w[i] for i in vs) + u8_uw >= 1)
        model.Add(e_vw + sum(a_v[i] for i in vs) + sum(a_w[i] for i in vs) + u8_vw >= 1)
        unhit_vars.extend((u8_uv, u8_uw, u8_vw))

    warm_masks = payload.get("warm_start_masks")
    if warm_masks is not None:
        wm = [int(x) for x in warm_masks]
        model.AddHint(e_uv, (wm[u_del] >> v_del) & 1)
        model.AddHint(e_uw, (wm[u_del] >> w_del) & 1)
        model.AddHint(e_vw, (wm[v_del] >> w_del) & 1)
        for idx_i, vi in enumerate(verts):
            model.AddHint(a_u[idx_i], (wm[u_del] >> vi) & 1)
            model.AddHint(a_v[idx_i], (wm[v_del] >> vi) & 1)
            model.AddHint(a_w[idx_i], (wm[w_del] >> vi) & 1)

    model.Minimize(sum(unhit_vars))

    progress_events: List[Dict[str, Any]] = []

    class ProgressRecorder(cp_model.CpSolverSolutionCallback):
        def __init__(self, base_cnt: int, t_start: float) -> None:
            super().__init__()
            self._base = base_cnt
            self._t_start = t_start

        def on_solution_callback(self) -> None:
            if len(progress_events) < 32:
                progress_events.append({
                    "t_s": round(time.perf_counter() - self._t_start, 4),
                    "ub_ik": self._base + int(round(self.ObjectiveValue())),
                    "lb_ik": self._base + int(round(self.BestObjectiveBound())),
                })

    cp = cp_model.CpSolver()
    cp.parameters.max_time_in_seconds = time_limit_sec
    cp.parameters.num_search_workers = num_workers
    t_solve0 = time.perf_counter()
    cb = ProgressRecorder(ik_base, t_solve0)
    st = cp.Solve(model, cb)
    solve_wall = round(time.perf_counter() - t_solve0, 4)
    cp_status = cp.StatusName(st)

    tot_ik = -1
    best_lb = -1
    witness_ver: Optional[Dict[str, Any]] = None
    witness_masks: Optional[List[int]] = None
    chosen_e_T: Optional[List[int]] = None

    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        tot_ik = ik_base + int(round(cp.ObjectiveValue()))
        best_lb = ik_base + int(round(cp.BestObjectiveBound()))
        e_vals = (int(cp.Value(e_uv)), int(cp.Value(e_uw)), int(cp.Value(e_vw)))
        chosen_e_T = [e_vals[0], e_vals[1], e_vals[2]]
        au_vals = [int(cp.Value(a_u[i])) for i in range(m)]
        av_vals = [int(cp.Value(a_v[i])) for i in range(m)]
        aw_vals = [int(cp.Value(a_w[i])) for i in range(m)]
        new_masks = reconstruct_rewired_graph(
            masks, triple, verts, e_vals, au_vals, av_vals, aw_vals
        )
        ver = verify_ramsey_graph_exact(new_masks, indep_k=indep_k)
        if (
            (not ver["ok"])
            or ver["triangles"] != 0
            or ver["max_deg"] > max_deg_cap
            or ver["exact_Ik"] != tot_ik
        ):
            raise RuntimeError(
                f"Monolithic witness verification mismatch on {triple}: "
                f"solver={tot_ik}, ver={ver}"
            )
        witness_ver = ver
        witness_masks = new_masks

    return {
        "shard_id": shard_id,
        "graph_label": graph_label,
        "worker_host": socket.gethostname(),
        "triple": [u_del, v_del, w_del],
        "seed_internal_edges": [seed_e[0], seed_e[1], seed_e[2]],
        "seed_e_T_sum": sum(seed_e),
        "max_deg_cap": max_deg_cap,
        "indep_k": indep_k,
        "time_limit_sec": time_limit_sec,
        "num_workers": num_workers,
        "infeasible_deg_complement": infeasible_deg_complement,
        "ik_base_sub": ik_base,
        "i10_base_37": ik_base if indep_k == 10 else ik_base,
        "i9_count_37": len(ik1_list),
        "i8_count_37": len(ik2_list),
        "cpsat_status": cp_status,
        "exact_min_i10_deg_le_9": tot_ik,
        "cpsat_lower_bound": best_lb,
        "chosen_e_T": chosen_e_T,
        "solver_stats": {
            "solve_wall_s": solve_wall,
            "cp_wall_time_s": round(float(cp.WallTime()), 4),
            "cp_user_time_s": round(float(cp.UserTime()), 4),
            "num_booleans": int(cp.NumBooleans()),
            "num_branches": int(cp.NumBranches()),
            "num_conflicts": int(cp.NumConflicts()),
            "incumbent_milestones": progress_events,
        },
        "witness_verification": witness_ver,
        "witness_adj_masks": witness_masks,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Workload 2: Independent Second-Method 6-Branch Channelled Exact E(T) CP-SAT
# + Threshold Refutation + 7th-Branch e(T)=0 Dual-SAT & CP-SAT Closure
# ---------------------------------------------------------------------------

def _build_fixed_branch_channelled_cpsat(
    m_sub: Sequence[int],
    deg_sub: Sequence[int],
    ik1_sets_tuples: Sequence[Tuple[int, ...]],
    ik2_sets_tuples: Sequence[Tuple[int, ...]],
    e_fixed: Tuple[int, int, int],
    max_deg_cap: int,
    upper_cutoff_unhit: Optional[int] = None,
    hint_cross: Optional[Tuple[Sequence[int], Sequence[int], Sequence[int]]] = None,
) -> Any:
    """Construct channelled fixed-E(T) CP-SAT model for a single topology e_fixed."""
    from ortools.sat.python import cp_model  # type: ignore

    m = len(m_sub)
    e_uv_c, e_uw_c, e_vw_c = e_fixed
    deg_t_u = e_uv_c + e_uw_c
    deg_t_v = e_uv_c + e_vw_c
    deg_t_w = e_uw_c + e_vw_c
    cap_u = max_deg_cap - deg_t_u
    cap_v = max_deg_cap - deg_t_v
    cap_w = max_deg_cap - deg_t_w

    model = cp_model.CpModel()
    a_u = [model.NewBoolVar(f"au_{i}") for i in range(m)]
    a_v = [model.NewBoolVar(f"av_{i}") for i in range(m)]
    a_w = [model.NewBoolVar(f"aw_{i}") for i in range(m)]

    if cap_u < 0 or cap_v < 0 or cap_w < 0:
        model.Add(a_u[0] >= 2)
        return model, a_u, a_v, a_w, []

    for i in range(m):
        if e_uv_c == 1:
            model.Add(a_u[i] + a_v[i] <= 1)
        if e_uw_c == 1:
            model.Add(a_u[i] + a_w[i] <= 1)
        if e_vw_c == 1:
            model.Add(a_v[i] + a_w[i] <= 1)
        rem_cap = max_deg_cap - deg_sub[i]
        if rem_cap < 0:
            model.Add(a_u[i] >= 2)
            return model, a_u, a_v, a_w, []
        elif rem_cap == 0:
            model.Add(a_u[i] == 0)
            model.Add(a_v[i] == 0)
            model.Add(a_w[i] == 0)
        elif rem_cap < 3:
            model.Add(a_u[i] + a_v[i] + a_w[i] <= rem_cap)
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                model.Add(a_u[i] + a_u[j] <= 1)
                model.Add(a_v[i] + a_v[j] <= 1)
                model.Add(a_w[i] + a_w[j] <= 1)

    model.Add(sum(a_u) <= cap_u)
    model.Add(sum(a_v) <= cap_v)
    model.Add(sum(a_w) <= cap_w)

    if hint_cross is not None:
        hu, hv, hw = hint_cross
        for i in range(m):
            model.AddHint(a_u[i], int(hu[i]))
            model.AddHint(a_v[i], int(hv[i]))
            model.AddHint(a_w[i], int(hw[i]))

    unhit_vars = []
    u9_by_vert_u: List[List[Any]] = [[] for _ in range(m)]
    u9_by_vert_v: List[List[Any]] = [[] for _ in range(m)]
    u9_by_vert_w: List[List[Any]] = [[] for _ in range(m)]

    for idx_s, vs in enumerate(ik1_sets_tuples):
        uu = model.NewBoolVar(f"u9u_{idx_s}")
        uv = model.NewBoolVar(f"u9v_{idx_s}")
        uw = model.NewBoolVar(f"u9w_{idx_s}")
        model.AddBoolOr([a_u[i] for i in vs] + [uu])
        model.AddBoolOr([a_v[i] for i in vs] + [uv])
        model.AddBoolOr([a_w[i] for i in vs] + [uw])
        for i in vs:
            u9_by_vert_u[i].append(uu.Not())
            u9_by_vert_v[i].append(uv.Not())
            u9_by_vert_w[i].append(uw.Not())
        unhit_vars.extend((uu, uv, uw))

    for i in range(m):
        if u9_by_vert_u[i]:
            model.AddBoolAnd(u9_by_vert_u[i]).OnlyEnforceIf(a_u[i])
        if u9_by_vert_v[i]:
            model.AddBoolAnd(u9_by_vert_v[i]).OnlyEnforceIf(a_v[i])
        if u9_by_vert_w[i]:
            model.AddBoolAnd(u9_by_vert_w[i]).OnlyEnforceIf(a_w[i])

    pair_specs = []
    if e_uv_c == 0:
        pair_specs.append(("uv", a_u, a_v, cap_u + cap_v))
    if e_uw_c == 0:
        pair_specs.append(("uw", a_u, a_w, cap_u + cap_w))
    if e_vw_c == 0:
        pair_specs.append(("vw", a_v, a_w, cap_v + cap_w))

    for pname, ax, ay, pair_cap in pair_specs:
        p_xy = [model.NewBoolVar(f"p_{pname}_{i}") for i in range(m)]
        for i in range(m):
            model.AddBoolOr([ax[i], ay[i], p_xy[i].Not()])
            model.AddImplication(ax[i], p_xy[i])
            model.AddImplication(ay[i], p_xy[i])
        model.Add(sum(p_xy) <= min(m, pair_cap))
        u8_by_vert: List[List[Any]] = [[] for _ in range(m)]
        for idx_s, vs in enumerate(ik2_sets_tuples):
            u8 = model.NewBoolVar(f"u8_{pname}_{idx_s}")
            model.AddBoolOr([p_xy[i] for i in vs] + [u8])
            for i in vs:
                u8_by_vert[i].append(u8.Not())
            unhit_vars.append(u8)
        for i in range(m):
            if u8_by_vert[i]:
                model.AddBoolAnd(u8_by_vert[i]).OnlyEnforceIf(p_xy[i])

    if upper_cutoff_unhit is not None:
        if upper_cutoff_unhit < 0:
            model.Add(a_u[0] >= 2)
        else:
            model.Add(sum(unhit_vars) <= upper_cutoff_unhit)
    else:
        model.Minimize(sum(unhit_vars))

    return model, a_u, a_v, a_w, unhit_vars


def solve_e0_zero_ik_dualsat(
    masks: Sequence[int],
    triple: Tuple[int, int, int],
    verts: Sequence[int],
    m_sub: Sequence[int],
    deg_sub: Sequence[int],
    ik_base: int,
    ik1_sets_tuples: Sequence[Tuple[int, ...]],
    ik2_sets_tuples: Sequence[Tuple[int, ...]],
    ik3_sets_tuples: Sequence[Tuple[int, ...]],
    max_deg_cap: int,
    indep_k: int,
) -> Dict[str, Any]:
    """Dual-SAT (CaDiCaL 1.9.5 + Glucose 4.2) check for I_k(G') == 0 under e(T) = 0."""
    from pysat.card import CardEnc, EncType  # type: ignore
    from pysat.solvers import Solver  # type: ignore

    t0 = time.perf_counter()
    if ik_base > 0:
        return {
            "tested": True,
            "reason": "BASE_SUBGRAPH_ALREADY_HAS_IK",
            "cadical195_status": "UNSAT",
            "glucose42_status": "UNSAT",
            "engines_agree": True,
            "vars": 0,
            "clauses": 0,
            "wall_s": round(time.perf_counter() - t0, 4),
        }
    m = len(m_sub)
    for i in range(m):
        if max_deg_cap - deg_sub[i] < 0:
            return {
                "tested": True,
                "reason": "COMPLEMENT_DEG_EXCEEDS_CAP",
                "cadical195_status": "UNSAT",
                "glucose42_status": "UNSAT",
                "engines_agree": True,
                "vars": 0,
                "clauses": 0,
                "wall_s": round(time.perf_counter() - t0, 4),
            }

    def v_au(idx: int) -> int:
        return idx + 1

    def v_av(idx: int) -> int:
        return m + idx + 1

    def v_aw(idx: int) -> int:
        return 2 * m + idx + 1

    top_id = 3 * m
    clauses: List[List[int]] = []

    # Triangle-free cross-edges with E(G - T)
    for i in range(m):
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                clauses.append([-v_au(i), -v_au(j)])
                clauses.append([-v_av(i), -v_av(j)])
                clauses.append([-v_aw(i), -v_aw(j)])
        rem = max_deg_cap - deg_sub[i]
        lits_i = [v_au(i), v_av(i), v_aw(i)]
        if rem == 0:
            for lit in lits_i:
                clauses.append([-lit])
        elif rem < 3:
            enc = CardEnc.atmost(lits=lits_i, bound=rem, top_id=top_id, encoding=EncType.pairwise)
            clauses.extend(enc.clauses)
            top_id = max(top_id, enc.nv)

    # Degree caps on u, v, w (e(T) = 0 -> deg_T = 0)
    for fn in (v_au, v_av, v_aw):
        lits_x = [fn(i) for i in range(m)]
        if max_deg_cap < m:
            enc = CardEnc.atmost(
                lits=lits_x,
                bound=max_deg_cap,
                top_id=top_id,
                encoding=EncType.seqcounter,
            )
            clauses.extend(enc.clauses)
            top_id = max(top_id, enc.nv)

    # Stratum 1: all I_{k-1} sets hit by u, v, w
    for vs in ik1_sets_tuples:
        clauses.append([v_au(i) for i in vs])
        clauses.append([v_av(i) for i in vs])
        clauses.append([v_aw(i) for i in vs])

    # Stratum 2: all I_{k-2} sets hit by {u,v}, {u,w}, {v,w}
    for vs in ik2_sets_tuples:
        clauses.append([v_au(i) for i in vs] + [v_av(i) for i in vs])
        clauses.append([v_au(i) for i in vs] + [v_aw(i) for i in vs])
        clauses.append([v_av(i) for i in vs] + [v_aw(i) for i in vs])

    # Stratum 3: all I_{k-3} sets hit by {u,v,w}
    for vs in ik3_sets_tuples:
        clauses.append(
            [v_au(i) for i in vs] + [v_av(i) for i in vs] + [v_aw(i) for i in vs]
        )

    with Solver(name="cadical195", bootstrap_with=clauses) as sc:
        sat_cad = bool(sc.solve())
        mod_cad = list(sc.get_model() or []) if sat_cad else []
    with Solver(name="glucose42", bootstrap_with=clauses) as sg:
        sat_glu = bool(sg.solve())

    if sat_cad != sat_glu:
        raise RuntimeError(
            f"Dual-SAT disagreement on e(T)=0 {triple}: cadical195={sat_cad}, glucose42={sat_glu}"
        )

    witness_ver = None
    witness_masks = None
    if sat_cad:
        pos = {x for x in mod_cad if x > 0}
        au_vals = [1 if v_au(i) in pos else 0 for i in range(m)]
        av_vals = [1 if v_av(i) in pos else 0 for i in range(m)]
        aw_vals = [1 if v_aw(i) in pos else 0 for i in range(m)]
        w_masks = reconstruct_rewired_graph(
            masks, triple, verts, (0, 0, 0), au_vals, av_vals, aw_vals
        )
        ver = verify_ramsey_graph_exact(w_masks, indep_k=indep_k)
        if (not ver["ok"]) or ver["triangles"] != 0 or ver["max_deg"] > max_deg_cap or ver["exact_Ik"] != 0:
            raise RuntimeError(f"Invalid e(T)=0 SAT witness on {triple}: {ver}")
        witness_ver = ver
        witness_masks = w_masks

    return {
        "tested": True,
        "cadical195_status": "SAT" if sat_cad else "UNSAT",
        "glucose42_status": "SAT" if sat_glu else "UNSAT",
        "engines_agree": True,
        "vars": top_id,
        "clauses": len(clauses),
        "witness_verification": witness_ver,
        "witness_adj_masks": witness_masks,
        "wall_s": round(time.perf_counter() - t0, 4),
    }


def solve_e0_record_threshold_cpsat(
    masks: Sequence[int],
    triple: Tuple[int, int, int],
    verts: Sequence[int],
    m_sub: Sequence[int],
    deg_sub: Sequence[int],
    ik_base: int,
    ik1_sets_tuples: Sequence[Tuple[int, ...]],
    ik2_sets_tuples: Sequence[Tuple[int, ...]],
    ik3_sets_tuples: Sequence[Tuple[int, ...]],
    max_deg_cap: int,
    indep_k: int,
    target_max_ik: int,
    time_limit_sec: float = 8.0,
    num_workers: int = 4,
) -> Dict[str, Any]:
    """Test whether e(T)=0 admits ANY triangle-free deg<=cap rewiring with I_k <= target_max_ik."""
    from ortools.sat.python import cp_model  # type: ignore

    t0 = time.perf_counter()
    rem_budget = target_max_ik - ik_base
    if rem_budget < 0:
        return {
            "target_max_ik": target_max_ik,
            "cpsat_status": "INFEASIBLE",
            "certified_min_ik_when_e0": target_max_ik + 1,
            "found_improvement": False,
            "wall_s": round(time.perf_counter() - t0, 4),
        }
    m = len(m_sub)
    for i in range(m):
        if max_deg_cap - deg_sub[i] < 0:
            return {
                "target_max_ik": target_max_ik,
                "cpsat_status": "INFEASIBLE",
                "certified_min_ik_when_e0": -1,
                "found_improvement": False,
                "wall_s": round(time.perf_counter() - t0, 4),
            }

    model = cp_model.CpModel()
    a_u = [model.NewBoolVar(f"au_{i}") for i in range(m)]
    a_v = [model.NewBoolVar(f"av_{i}") for i in range(m)]
    a_w = [model.NewBoolVar(f"aw_{i}") for i in range(m)]

    for i in range(m):
        rem_cap = max_deg_cap - deg_sub[i]
        if rem_cap == 0:
            model.Add(a_u[i] == 0)
            model.Add(a_v[i] == 0)
            model.Add(a_w[i] == 0)
        elif rem_cap < 3:
            model.Add(a_u[i] + a_v[i] + a_w[i] <= rem_cap)
        for j in range(i + 1, m):
            if (m_sub[i] >> j) & 1:
                model.Add(a_u[i] + a_u[j] <= 1)
                model.Add(a_v[i] + a_v[j] <= 1)
                model.Add(a_w[i] + a_w[j] <= 1)

    model.Add(sum(a_u) <= max_deg_cap)
    model.Add(sum(a_v) <= max_deg_cap)
    model.Add(sum(a_w) <= max_deg_cap)

    unhit_vars = []
    u9_u: List[List[Any]] = [[] for _ in range(m)]
    u9_v: List[List[Any]] = [[] for _ in range(m)]
    u9_w: List[List[Any]] = [[] for _ in range(m)]
    for idx_s, vs in enumerate(ik1_sets_tuples):
        uu = model.NewBoolVar(f"u9u_{idx_s}")
        uv = model.NewBoolVar(f"u9v_{idx_s}")
        uw = model.NewBoolVar(f"u9w_{idx_s}")
        model.AddBoolOr([a_u[i] for i in vs] + [uu])
        model.AddBoolOr([a_v[i] for i in vs] + [uv])
        model.AddBoolOr([a_w[i] for i in vs] + [uw])
        for i in vs:
            u9_u[i].append(uu.Not())
            u9_v[i].append(uv.Not())
            u9_w[i].append(uw.Not())
        unhit_vars.extend((uu, uv, uw))
    for i in range(m):
        if u9_u[i]:
            model.AddBoolAnd(u9_u[i]).OnlyEnforceIf(a_u[i])
        if u9_v[i]:
            model.AddBoolAnd(u9_v[i]).OnlyEnforceIf(a_v[i])
        if u9_w[i]:
            model.AddBoolAnd(u9_w[i]).OnlyEnforceIf(a_w[i])

    for pname, ax, ay in (("uv", a_u, a_v), ("uw", a_u, a_w), ("vw", a_v, a_w)):
        p_xy = [model.NewBoolVar(f"p_{pname}_{i}") for i in range(m)]
        for i in range(m):
            model.AddBoolOr([ax[i], ay[i], p_xy[i].Not()])
            model.AddImplication(ax[i], p_xy[i])
            model.AddImplication(ay[i], p_xy[i])
        model.Add(sum(p_xy) <= min(m, 2 * max_deg_cap))
        u8_by_v: List[List[Any]] = [[] for _ in range(m)]
        for idx_s, vs in enumerate(ik2_sets_tuples):
            u8 = model.NewBoolVar(f"u8_{pname}_{idx_s}")
            model.AddBoolOr([p_xy[i] for i in vs] + [u8])
            for i in vs:
                u8_by_v[i].append(u8.Not())
            unhit_vars.append(u8)
        for i in range(m):
            if u8_by_v[i]:
                model.AddBoolAnd(u8_by_v[i]).OnlyEnforceIf(p_xy[i])

    q_uvw = [model.NewBoolVar(f"q_uvw_{i}") for i in range(m)]
    for i in range(m):
        model.AddBoolOr([a_u[i], a_v[i], a_w[i], q_uvw[i].Not()])
        model.AddImplication(a_u[i], q_uvw[i])
        model.AddImplication(a_v[i], q_uvw[i])
        model.AddImplication(a_w[i], q_uvw[i])
    model.Add(sum(q_uvw) <= min(m, 3 * max_deg_cap))
    u7_by_v: List[List[Any]] = [[] for _ in range(m)]
    for idx_s, vs in enumerate(ik3_sets_tuples):
        u7 = model.NewBoolVar(f"u7_{idx_s}")
        model.AddBoolOr([q_uvw[i] for i in vs] + [u7])
        for i in vs:
            u7_by_v[i].append(u7.Not())
        unhit_vars.append(u7)
    for i in range(m):
        if u7_by_v[i]:
            model.AddBoolAnd(u7_by_v[i]).OnlyEnforceIf(q_uvw[i])

    model.Add(sum(unhit_vars) <= rem_budget)

    cp = cp_model.CpSolver()
    cp.parameters.max_time_in_seconds = time_limit_sec
    cp.parameters.num_search_workers = num_workers
    st = cp.Solve(model)
    st_name = cp.StatusName(st)

    found_imp = False
    witness_ver = None
    witness_masks = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        found_imp = True
        au_vals = [int(cp.Value(a_u[i])) for i in range(m)]
        av_vals = [int(cp.Value(a_v[i])) for i in range(m)]
        aw_vals = [int(cp.Value(a_w[i])) for i in range(m)]
        w_masks = reconstruct_rewired_graph(
            masks, triple, verts, (0, 0, 0), au_vals, av_vals, aw_vals
        )
        ver = verify_ramsey_graph_exact(w_masks, indep_k=indep_k)
        if (not ver["ok"]) or ver["triangles"] != 0 or ver["max_deg"] > max_deg_cap or ver["exact_Ik"] > target_max_ik:
            raise RuntimeError(f"Invalid e(T)=0 CP-SAT improvement witness on {triple}: {ver}")
        witness_ver = ver
        witness_masks = w_masks

    return {
        "target_max_ik": target_max_ik,
        "i7_count_sub": len(ik3_sets_tuples),
        "cpsat_status": st_name,
        "certified_min_ik_when_e0": (target_max_ik + 1) if st == cp_model.INFEASIBLE else None,
        "found_improvement": found_imp,
        "witness_verification": witness_ver,
        "witness_adj_masks": witness_masks,
        "wall_s": round(time.perf_counter() - t0, 4),
    }


def solve_decomposed_6branch_plus_e0_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Independent 2nd-method solver: exact 6-branch E(T) case-split + threshold refutation + e(T)=0."""
    from ortools.sat.python import cp_model  # type: ignore

    t0 = time.perf_counter()
    shard_id = int(payload["shard_id"])
    graph_label = str(payload["graph_label"])
    masks = [int(x) for x in payload["adj_masks"]]
    u_del, v_del, w_del = (
        int(payload["triple"][0]),
        int(payload["triple"][1]),
        int(payload["triple"][2]),
    )
    triple = (u_del, v_del, w_del)
    max_deg_cap = int(payload.get("max_deg_cap", 9))
    indep_k = int(payload.get("indep_k", 10))
    branch_opt_sec = float(payload.get("branch_opt_sec", 9.0))
    branch_refute_sec = float(payload.get("branch_refute_sec", 6.0))
    e0_cpsat_sec = float(payload.get("e0_cpsat_sec", 8.0))
    e0_target_max_ik = int(payload.get("e0_target_max_ik", 19))
    run_e0_checks = bool(payload.get("run_e0_checks", True))
    num_workers = int(payload.get("num_workers", 4))

    verts, m_sub, deg_sub, seed_e = extract_induced_complement_triple(masks, triple)
    m = len(verts)

    ik_list = enumerate_indep_sets_bitmask(m_sub, indep_k, cutoff=250000)
    ik1_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 1, cutoff=250000)
    ik2_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 2, cutoff=250000)
    if len(ik_list) > 250000 or len(ik1_list) > 250000 or len(ik2_list) > 250000:
        raise RuntimeError("Independent set enumeration cutoff exceeded in 6-branch core")
    ik_base = len(ik_list)

    ik1_tuples = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in ik1_list]
    ik2_tuples = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in ik2_list]

    # Extract seed cross-edges if seed itself satisfies max_deg <= max_deg_cap
    seed_degs_ok = all(int(x).bit_count() <= max_deg_cap for x in masks)
    seed_cross = (
        [(int(masks[u_del]) >> vi) & 1 for vi in verts],
        [(int(masks[v_del]) >> vi) & 1 for vi in verts],
        [(int(masks[w_del]) >> vi) & 1 for vi in verts],
    )

    # Order branches so seed-matching branch (if 1<=e<=2) and P3 branches run first
    ordered_topologies = sorted(
        SIX_BRANCH_TOPOLOGIES,
        key=lambda item: (
            0 if (seed_degs_ok and item[1] == seed_e) else 1,
            -sum(item[1]),
            item[0],
        ),
    )

    branch_records: List[Dict[str, Any]] = []
    best_ub = 10**9
    best_witness_masks: Optional[List[int]] = None
    best_witness_ver: Optional[Dict[str, Any]] = None
    best_branch_name: Optional[str] = None

    for bname, e_fixed in ordered_topologies:
        tb0 = time.perf_counter()
        hint = seed_cross if (seed_degs_ok and seed_e == e_fixed) else None
        model, a_u, a_v, a_w, _ = _build_fixed_branch_channelled_cpsat(
            m_sub=m_sub,
            deg_sub=deg_sub,
            ik1_sets_tuples=ik1_tuples,
            ik2_sets_tuples=ik2_tuples,
            e_fixed=e_fixed,
            max_deg_cap=max_deg_cap,
            upper_cutoff_unhit=None,
            hint_cross=hint,
        )
        cp = cp_model.CpSolver()
        cp.parameters.max_time_in_seconds = branch_opt_sec
        cp.parameters.num_search_workers = num_workers
        st = cp.Solve(model)
        st_name = cp.StatusName(st)

        b_ub: Optional[int] = None
        b_lb: Optional[int] = None
        b_feasible = False
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            b_feasible = True
            b_ub = ik_base + int(round(cp.ObjectiveValue()))
            b_lb = ik_base + int(round(cp.BestObjectiveBound()))
            au_vals = [int(cp.Value(a_u[i])) for i in range(m)]
            av_vals = [int(cp.Value(a_v[i])) for i in range(m)]
            aw_vals = [int(cp.Value(a_w[i])) for i in range(m)]
            cand_masks = reconstruct_rewired_graph(
                masks, triple, verts, e_fixed, au_vals, av_vals, aw_vals
            )
            ver = verify_ramsey_graph_exact(cand_masks, indep_k=indep_k)
            if (
                (not ver["ok"])
                or ver["triangles"] != 0
                or ver["max_deg"] > max_deg_cap
                or ver["exact_Ik"] != b_ub
            ):
                raise RuntimeError(
                    f"6-branch witness mismatch on {triple} {bname}: ub={b_ub}, ver={ver}"
                )
            if b_ub < best_ub:
                best_ub = b_ub
                best_witness_masks = cand_masks
                best_witness_ver = ver
                best_branch_name = bname

        branch_records.append({
            "branch": bname,
            "e_T": [e_fixed[0], e_fixed[1], e_fixed[2]],
            "e_T_sum": sum(e_fixed),
            "opt_status": st_name,
            "feasible": b_feasible,
            "opt_ub": b_ub,
            "opt_lb": b_lb,
            "effective_lb": b_lb,
            "threshold_refutation_status": None,
            "threshold_refuted_lt_best_ub": False,
            "opt_wall_s": round(time.perf_counter() - tb0, 4),
            "refute_wall_s": 0.0,
        })

    # Stage 2: Pure-feasibility threshold refutation on any branch with effective_lb < best_ub
    if best_ub < 10**9 and branch_refute_sec > 0.0:
        improved_during_refute = True
        rounds = 0
        while improved_during_refute and rounds < 2:
            improved_during_refute = False
            rounds += 1
            for rec in branch_records:
                if rec["opt_status"] == "INFEASIBLE":
                    continue
                cur_eff_lb = int(rec["effective_lb"]) if rec["effective_lb"] is not None else 0
                if cur_eff_lb >= best_ub:
                    continue
                target_unhit = (best_ub - 1) - ik_base
                if target_unhit < 0:
                    rec["effective_lb"] = max(cur_eff_lb, best_ub)
                    rec["threshold_refutation_status"] = "TRIVIAL_BASE_BOUND"
                    rec["threshold_refuted_lt_best_ub"] = True
                    continue
                tr0 = time.perf_counter()
                e_fixed = (int(rec["e_T"][0]), int(rec["e_T"][1]), int(rec["e_T"][2]))
                rmodel, a_u, a_v, a_w, unhit_v = _build_fixed_branch_channelled_cpsat(
                    m_sub=m_sub,
                    deg_sub=deg_sub,
                    ik1_sets_tuples=ik1_tuples,
                    ik2_sets_tuples=ik2_tuples,
                    e_fixed=e_fixed,
                    max_deg_cap=max_deg_cap,
                    upper_cutoff_unhit=target_unhit,
                    hint_cross=None,
                )
                rcp = cp_model.CpSolver()
                rcp.parameters.max_time_in_seconds = branch_refute_sec
                rcp.parameters.num_search_workers = num_workers
                rst = rcp.Solve(rmodel)
                rst_name = rcp.StatusName(rst)
                rec["refute_wall_s"] = round(
                    float(rec["refute_wall_s"]) + (time.perf_counter() - tr0), 4
                )
                rec["threshold_refutation_status"] = rst_name
                if rst == cp_model.INFEASIBLE:
                    rec["effective_lb"] = max(cur_eff_lb, best_ub)
                    rec["threshold_refuted_lt_best_ub"] = True
                elif rst in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                    au_vals = [int(rcp.Value(a_u[i])) for i in range(m)]
                    av_vals = [int(rcp.Value(a_v[i])) for i in range(m)]
                    aw_vals = [int(rcp.Value(a_w[i])) for i in range(m)]
                    cand_masks = reconstruct_rewired_graph(
                        masks, triple, verts, e_fixed, au_vals, av_vals, aw_vals
                    )
                    ver = verify_ramsey_graph_exact(cand_masks, indep_k=indep_k)
                    new_val = int(ver["exact_Ik"])
                    if (
                        (not ver["ok"])
                        or ver["triangles"] != 0
                        or ver["max_deg"] > max_deg_cap
                        or new_val >= best_ub
                    ):
                        raise RuntimeError(
                            f"Threshold refutation FEASIBLE mismatch on {triple}: {ver} vs {best_ub}"
                        )
                    rec["feasible"] = True
                    rec["opt_ub"] = new_val if rec["opt_ub"] is None else min(int(rec["opt_ub"]), new_val)
                    best_ub = new_val
                    best_witness_masks = cand_masks
                    best_witness_ver = ver
                    best_branch_name = str(rec["branch"])
                    improved_during_refute = True
                    break

    non_infeasible_lbs = [
        int(rec["effective_lb"]) if rec["effective_lb"] is not None else ik_base
        for rec in branch_records
        if rec["opt_status"] != "INFEASIBLE"
    ]
    all_infeasible = all(rec["opt_status"] == "INFEASIBLE" for rec in branch_records)
    if all_infeasible:
        composite_status = "INFEASIBLE"
        composite_ub = -1
        composite_lb = -1
    elif best_ub < 10**9:
        composite_ub = best_ub
        composite_lb = min(non_infeasible_lbs) if non_infeasible_lbs else ik_base
        composite_status = "OPTIMAL" if composite_lb == composite_ub else "FEASIBLE_BOUNDED"
    else:
        composite_status = "UNKNOWN"
        composite_ub = -1
        composite_lb = min(non_infeasible_lbs) if non_infeasible_lbs else ik_base

    e0_dualsat_res: Optional[Dict[str, Any]] = None
    e0_cpsat_res: Optional[Dict[str, Any]] = None
    if run_e0_checks:
        ik3_list = enumerate_indep_sets_bitmask(m_sub, indep_k - 3, cutoff=250000)
        if len(ik3_list) > 250000:
            e0_dualsat_res = {"tested": False, "reason": "I7_CUTOFF_EXCEEDED"}
            e0_cpsat_res = {"tested": False, "reason": "I7_CUTOFF_EXCEEDED"}
        else:
            ik3_tuples = [tuple(i for i in range(m) if (sm >> i) & 1) for sm in ik3_list]
            e0_dualsat_res = solve_e0_zero_ik_dualsat(
                masks=masks,
                triple=triple,
                verts=verts,
                m_sub=m_sub,
                deg_sub=deg_sub,
                ik_base=ik_base,
                ik1_sets_tuples=ik1_tuples,
                ik2_sets_tuples=ik2_tuples,
                ik3_sets_tuples=ik3_tuples,
                max_deg_cap=max_deg_cap,
                indep_k=indep_k,
            )
            e0_cpsat_res = solve_e0_record_threshold_cpsat(
                masks=masks,
                triple=triple,
                verts=verts,
                m_sub=m_sub,
                deg_sub=deg_sub,
                ik_base=ik_base,
                ik1_sets_tuples=ik1_tuples,
                ik2_sets_tuples=ik2_tuples,
                ik3_sets_tuples=ik3_tuples,
                max_deg_cap=max_deg_cap,
                indep_k=indep_k,
                target_max_ik=e0_target_max_ik,
                time_limit_sec=e0_cpsat_sec,
                num_workers=num_workers,
            )

    return {
        "shard_id": shard_id,
        "graph_label": graph_label,
        "worker_host": socket.gethostname(),
        "triple": [u_del, v_del, w_del],
        "seed_internal_edges": [seed_e[0], seed_e[1], seed_e[2]],
        "max_deg_cap": max_deg_cap,
        "indep_k": indep_k,
        "ik_base_sub": ik_base,
        "i9_count_37": len(ik1_list),
        "i8_count_37": len(ik2_list),
        "composite_status": composite_status,
        "composite_min_ub": composite_ub,
        "composite_certified_lb": composite_lb,
        "best_branch": best_branch_name,
        "best_witness_verification": best_witness_ver,
        "best_witness_adj_masks": best_witness_masks,
        "branches_6": branch_records,
        "branch_7_e0_zero_ik_dualsat": e0_dualsat_res,
        "branch_7_e0_record_threshold_cpsat": e0_cpsat_res,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Workload 3: Combined 60s Monolithic + 6-Branch Closure for STRAT-F04365F0EB v6
# ---------------------------------------------------------------------------

def solve_v6_open_triple_closure_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Run both 60s monolithic CP-SAT and 6-branch decomposition on a v6 triple."""
    t0 = time.perf_counter()
    mono_res = solve_monolithic_3vertex_60s_core(payload)
    decomp_payload = dict(payload)
    decomp_payload.setdefault("branch_opt_sec", 9.0)
    decomp_payload.setdefault("branch_refute_sec", 6.0)
    decomp_payload.setdefault("e0_cpsat_sec", 8.0)
    decomp_payload.setdefault("e0_target_max_ik", 19)
    decomp_payload.setdefault("run_e0_checks", True)
    decomp_res = solve_decomposed_6branch_plus_e0_core(decomp_payload)

    # Cross-check monolithic vs 6-branch bounds
    mono_ub = int(mono_res["exact_min_i10_deg_le_9"])
    mono_lb = int(mono_res["cpsat_lower_bound"])
    dec_ub = int(decomp_res["composite_min_ub"])
    dec_lb = int(decomp_res["composite_certified_lb"])
    joint_ub = min(x for x in (mono_ub, dec_ub) if x >= 0)
    joint_lb = max(mono_lb, dec_lb)
    if joint_lb > joint_ub:
        raise RuntimeError(
            f"Soundness conflict between monolithic ({mono_lb}..{mono_ub}) and "
            f"6-branch ({dec_lb}..{dec_ub}) on {payload['triple']}"
        )

    return {
        "shard_id": int(payload["shard_id"]),
        "triple": list(payload["triple"]),
        "monolithic_60s": mono_res,
        "decomposed_6branch_plus_e0": decomp_res,
        "joint_certified_lb": joint_lb,
        "joint_min_ub": joint_ub,
        "joint_status": "OPTIMAL" if joint_lb == joint_ub else "FEASIBLE_BOUNDED",
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Seed Loading, Triple Extraction & Billing Helpers
# ---------------------------------------------------------------------------

def load_ramsey_v25_seeds(seed_path: pathlib.Path = V25_RAMSEY_PATH) -> Dict[str, Any]:
    doc = json.loads(seed_path.read_text(encoding="utf-8"))
    deg9_masks = [int(x) for x in doc["best_deg9_witness"]["adj_masks"]]
    unres_masks = [int(x) for x in doc["best_unrestricted_witness"]["adj_masks"]]
    ver_deg9 = verify_ramsey_graph_exact(deg9_masks, indep_k=10)
    ver_unres = verify_ramsey_graph_exact(unres_masks, indep_k=10)
    if (
        (not ver_deg9["ok"])
        or ver_deg9["triangles"] != 0
        or ver_deg9["max_deg"] != 9
        or ver_deg9["exact_I10"] != 20
        or ver_deg9["sha256"] != EXPECTED_DEG9_SEED_SHA256
    ):
        raise RuntimeError(f"Seed v25_deg9_I10_20 integrity failure: {ver_deg9}")
    if (
        (not ver_unres["ok"])
        or ver_unres["triangles"] != 0
        or ver_unres["max_deg"] != 10
        or ver_unres["exact_I10"] != 17
        or ver_unres["sha256"] != EXPECTED_UNRES_SEED_SHA256
    ):
        raise RuntimeError(f"Seed v25_unrestricted_I10_17 integrity failure: {ver_unres}")
    return {
        "deg9_masks": deg9_masks,
        "deg9_verification": ver_deg9,
        "unres_masks": unres_masks,
        "unres_verification": ver_unres,
    }


def build_eylem183436_16_triples(
    adj_masks_deg9_20: Sequence[int],
) -> List[Tuple[int, int, int]]:
    """Deterministically select the exact 16 zero-remainder triples of STRAT-F04365F0EB v5."""
    i10 = enumerate_indep_sets_bitmask(adj_masks_deg9_20, 10, cutoff=500)
    n = len(adj_masks_deg9_20)
    v_freq = [sum(1 for s in i10 if (s >> v) & 1) for v in range(n)]
    zero_triples: List[Tuple[int, Tuple[int, int, int]]] = []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                m = (1 << u) | (1 << v) | (1 << w)
                if all((s & m) != 0 for s in i10):
                    score = v_freq[u] + v_freq[v] + v_freq[w]
                    zero_triples.append((-score, (u, v, w)))
    zero_triples.sort()
    top16 = [t for _, t in zero_triples[:16]]
    chosen = [top16[idx] for sid in range(8) for idx in range(len(top16)) if idx % 8 == sid]
    if chosen != EXPECTED_V5_16_TRIPLES:
        raise RuntimeError(
            f"Selected 16 triples {chosen} do not match EXPECTED_V5_16_TRIPLES"
        )
    return chosen


def query_modal_spend_usd(start_date: str) -> Dict[str, Any]:
    cmd = [resolve_modal_bin(), "billing", "report", "--start", start_date, "--json"]
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=20, check=False
        )
        if proc.returncode != 0:
            return {
                "ok": False,
                "start_date": start_date,
                "total_usd": 0.0,
                "total_nano_usd": 0,
                "entry_count": 0,
                "error": proc.stderr.strip()[:200],
            }
        rows = json.loads(proc.stdout)
        total = sum(float(r.get("cost", 0.0)) for r in rows)
        return {
            "ok": True,
            "start_date": start_date,
            "total_usd": round(total, 8),
            "total_nano_usd": int(round(total * NANO_USD_PER_USD)),
            "entry_count": len(rows),
        }
    except Exception as exc:  # pragma: no cover
        return {
            "ok": False,
            "start_date": start_date,
            "total_usd": 0.0,
            "total_nano_usd": 0,
            "entry_count": 0,
            "error": str(exc),
        }


def render_comparison_markdown_report(report: Dict[str, Any]) -> str:
    lines: List[str] = [
        f"# {PACKAGE_CODE} — EYLEM-{EYLEM_ID} 3-Kose CP-SAT 60s ve 6-Dal + e(T)=0 Kapanis Raporu",
        "",
        f"- **Gorev / Paket**: `{PACKAGE_CODE}` (`{GOREV_ID}`, `EYLEM-{EYLEM_ID}`)",
        f"- **Hesap / Model**: `{ACCOUNT_NAME}` | `{MODEL_NAME}`",
        f"- **Modal App ID**: `{report.get('modal_run_id', 'DRY_RUN')}`",
        f"- **Baslangic / Bitis (UTC)**: `{report.get('started_utc')}` -> `{report.get('completed_utc')}`",
        f"- **Maliyet / Faturalanan Dis Harcama**: `{report['cost_protection_audit']['estimated_run_compute_usd']:.6f} USD` ucretsiz Modal havuz tuketimi (`0.00 USD` net faturalanan dis harcama)",
        f"- **alp-bulut Istemci CPU Yuku**: `%{report['alp_bulut_client_metrics']['client_cpu_percent']}` (`{report['alp_bulut_client_metrics']['client_cpu_sec']} s` / `{report['alp_bulut_client_metrics']['total_wall_sec']} s`)",
        "",
        "## 1. EYLEM-183436 (`v25_deg9_I10_20`, 16 Sifir-Kalanli Uclu): 18s vs 60s Monolitik vs 6-Dal + e(T)=0 Karsilastirma Tablosu",
        "",
        "| # | Uclu T | e_G(T) | 18s Durum | 18s [LB, UB] | 60s Monolitik Durum | 60s [LB, UB] | 6-Dal Kanal Durum | 6-Dal [LB, UB] | Birlesik Kanitli [LB, UB] | Birlesik Durum | e(T)=0 I10=0 (Dual-SAT) | e(T)=0 I10<=19 (CP-SAT) | 40-Kose Tanik SHA-256 (Ilk 16) |",
        "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|",
    ]
    for row in report["eylem183436_16_triple_comparison"]:
        idx = row["index"]
        tr = row["triple"]
        eg = row["seed_e_T_sum"]
        s18 = row["baseline_18s"]["status"]
        b18 = f"[{row['baseline_18s']['lb']}, {row['baseline_18s']['ub']}]"
        s60 = row["monolithic_60s"]["status"]
        b60 = f"[{row['monolithic_60s']['lb']}, {row['monolithic_60s']['ub']}]"
        s6b = row["decomposed_6branch"]["status"]
        b6b = f"[{row['decomposed_6branch']['lb']}, {row['decomposed_6branch']['ub']}]"
        jb = f"[{row['joint_certified']['lb']}, {row['joint_certified']['ub']}]"
        jst = row["joint_certified"]["status"]
        e0_0 = row["e0_branch"]["i10_eq_0_dualsat"]
        e0_19 = row["e0_branch"]["i10_le_19_cpsat"]
        wsha = str(row["verified_40v_witness_sha256"])[:16]
        lines.append(
            f"| {idx} | `{tr}` | {eg} | {s18} | {b18} | {s60} | {b60} | {s6b} | {b6b} | **{jb}** | **{jst}** | {e0_0} | {e0_19} | `{wsha}` |"
        )
    lines.extend([
        "",
        "## 2. STRAT-F04365F0EB v6 (`v25_unrestricted_I10_17` -> `deg<=9` Tamiri) Kalan 3 FEASIBLE Uclunun Kapanisi",
        "",
        "| # | Uclu T | i10_base_37 | 20s Durum | 20s [LB, UB] | 60s Monolitik [LB, UB] (Durum) | 6-Dal Kanal [LB, UB] (Durum) | Birlesik Kanitli [LB, UB] | Birlesik Durum | e(T)=0 I10<=19 |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ])
    for idx, row in enumerate(report["v6_remaining_3_triple_closure"], start=1):
        tr = row["triple"]
        ib = row["i10_base_37"]
        s20 = row["baseline_20s"]["status"]
        b20 = f"[{row['baseline_20s']['lb']}, {row['baseline_20s']['ub']}]"
        m60 = f"[{row['monolithic_60s']['lb']}, {row['monolithic_60s']['ub']}] ({row['monolithic_60s']['status']})"
        d6b = f"[{row['decomposed_6branch']['lb']}, {row['decomposed_6branch']['ub']}] ({row['decomposed_6branch']['status']})"
        jb = f"[{row['joint_certified']['lb']}, {row['joint_certified']['ub']}]"
        jst = row["joint_certified"]["status"]
        e0_19 = row["e0_branch"]["i10_le_19_cpsat"]
        lines.append(
            f"| {idx} | `{tr}` | {ib} | {s20} | {b20} | {m60} | {d6b} | **{jb}** | **{jst}** | {e0_19} |"
        )
    lines.append("")
    text = "\n".join(lines)
    if chr(36) in text:
        raise RuntimeError("KURAL-3 violation in rendered markdown report")
    return text


# ---------------------------------------------------------------------------
# Modal 1.7.0 Serverless App Definition
# ---------------------------------------------------------------------------

if modal is not None:
    modal_image = (
        modal.Image.debian_slim(python_version="3.11")
        .pip_install("python-sat", "ortools")
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=2.0, memory=1024, timeout=180)
    def modal_eylem183436_unittest_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_remote_unittest_core(payload)

    @app.function(image=modal_image, cpu=4.0, memory=2048, timeout=240)
    def modal_monolithic_60s_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return solve_monolithic_3vertex_60s_core(payload)

    @app.function(image=modal_image, cpu=4.0, memory=2048, timeout=360)
    def modal_decomposed_6branch_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return solve_decomposed_6branch_plus_e0_core(payload)

    @app.function(image=modal_image, cpu=4.0, memory=2048, timeout=420)
    def modal_v6_closure_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return solve_v6_open_triple_closure_core(payload)

    @app.function(image=modal_image, cpu=8.0, memory=3072, timeout=300)
    def modal_monolithic_8vcpu_tiebreak_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return solve_monolithic_3vertex_60s_core(payload)


def run_eylem183436_modal_campaign(
    output_json: pathlib.Path = DEFAULT_OUTPUT_JSON,
    output_report_md: pathlib.Path = DEFAULT_OUTPUT_REPORT_MD,
    erdos_witness_json: pathlib.Path = DEFAULT_ERDOS_WITNESS_JSON,
    dry_run: bool = False,
) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    t_cpu0 = time.process_time()
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    month_start = now_utc.strftime("%Y-%m-01")
    today_str = now_utc.strftime("%Y-%m-%d")

    raw_preflight = (
        check_modal_token_preflight()
        if check_modal_token_preflight is not None
        else {"ready": False, "status": "ALP_GEREKLI"}
    )
    preflight = sanitize_host_paths(raw_preflight)
    billing_month_before = query_modal_spend_usd(month_start)
    billing_day_before = query_modal_spend_usd(today_str)

    guard = FreeTierBudgetGuard(
        monthly_pool_usd=30.0,
        safe_cap_usd=28.5,
        daily_alarm_usd=0.50,
        spent_nano_usd=int(billing_month_before.get("total_nano_usd", 0)),
        daily_spent_nano_usd=int(billing_day_before.get("total_nano_usd", 0)),
    )

    est_test_nano = guard.estimate_shard_nano_usd(2.0, 1.0, 12.0)
    est_w1_nano = guard.estimate_shard_nano_usd(4.0, 2.0, 65.0) * 16
    est_w2_nano = guard.estimate_shard_nano_usd(4.0, 2.0, 65.0) * 16
    est_w3_nano = guard.estimate_shard_nano_usd(4.0, 2.0, 90.0) * 3
    est_total_nano = est_test_nano + est_w1_nano + est_w2_nano + est_w3_nano
    decision = guard.reserve(PACKAGE_CODE, est_total_nano)

    if not decision.admitted:
        guard.rollback(PACKAGE_CODE, est_total_nano, reason=decision.reason)
        return {
            "package_code": PACKAGE_CODE,
            "eylem_id": EYLEM_ID,
            "status": "BLOCKED_BUDGET",
            "reason": decision.reason,
            "preflight": preflight,
            "billing_month_before": billing_month_before,
            "billing_day_before": billing_day_before,
            "budget_report": guard.report(),
        }

    if not preflight.get("ready") or modal is None:
        guard.rollback(PACKAGE_CODE, est_total_nano, reason="MODAL_TOKEN_OR_SDK_MISSING")
        return {
            "package_code": PACKAGE_CODE,
            "eylem_id": EYLEM_ID,
            "status": "ALP_GEREKLI",
            "preflight": preflight,
            "billing_month_before": billing_month_before,
            "billing_day_before": billing_day_before,
            "budget_report": guard.report(),
        }

    seeds = load_ramsey_v25_seeds()
    triples_16 = build_eylem183436_16_triples(seeds["deg9_masks"])

    # Verify on-disk v5 baseline matches our embedded baseline if file exists
    if V5_BASELINE_JSON_PATH.is_file():
        v5_disk = json.loads(V5_BASELINE_JSON_PATH.read_text(encoding="utf-8"))
        disk_rows = [
            d
            for sh in v5_disk["raw_results"]["ramsey_3vertex_cpsat"]
            for d in sh["details"]
        ]
        if len(disk_rows) != 16:
            raise RuntimeError(f"Expected 16 v5 triples on disk, got {len(disk_rows)}")
        for d in disk_rows:
            tk = (int(d["triple"][0]), int(d["triple"][1]), int(d["triple"][2]))
            exp = V5_18S_BASELINE_BY_TRIPLE[tk]
            if (
                d["cpsat_status"] != exp["status"]
                or int(d["exact_min_i10_deg_le_9"]) != exp["ub"]
                or int(d["cpsat_lower_bound"]) != exp["lb"]
            ):
                raise RuntimeError(f"v5 baseline mismatch on {tk}: {d} vs {exp}")

    w1_payloads: List[Dict[str, Any]] = [
        {
            "shard_id": idx,
            "graph_label": "v25_deg9_I10_20_eylem183436_60s_monolithic",
            "adj_masks": seeds["deg9_masks"],
            "triple": [t[0], t[1], t[2]],
            "max_deg_cap": 9,
            "indep_k": 10,
            "time_limit_sec": 60.0,
            "num_workers": 4,
        }
        for idx, t in enumerate(triples_16)
    ]

    w2_payloads: List[Dict[str, Any]] = [
        {
            "shard_id": idx,
            "graph_label": "v25_deg9_I10_20_eylem183436_6branch_plus_e0",
            "adj_masks": seeds["deg9_masks"],
            "triple": [t[0], t[1], t[2]],
            "max_deg_cap": 9,
            "indep_k": 10,
            "branch_opt_sec": 9.0,
            "branch_refute_sec": 6.0,
            "e0_cpsat_sec": 8.0,
            "e0_target_max_ik": 19,
            "run_e0_checks": True,
            "num_workers": 4,
        }
        for idx, t in enumerate(triples_16)
    ]

    w3_payloads: List[Dict[str, Any]] = [
        {
            "shard_id": idx,
            "graph_label": "v25_unrestricted_I10_17_pin_v0_to_deg9_60s_closure",
            "adj_masks": seeds["unres_masks"],
            "triple": [t[0], t[1], t[2]],
            "max_deg_cap": 9,
            "indep_k": 10,
            "time_limit_sec": 60.0,
            "branch_opt_sec": 9.0,
            "branch_refute_sec": 6.0,
            "e0_cpsat_sec": 8.0,
            "e0_target_max_ik": 19,
            "run_e0_checks": True,
            "num_workers": 4,
        }
        for idx, t in enumerate(V6_OPEN_3_TRIPLES)
    ]

    test_payload = {
        "module_source": pathlib.Path(__file__).read_text(encoding="utf-8"),
        "test_source": TEST_FILE_PATH.read_text(encoding="utf-8"),
        "budget_guard_source": (THIS_DIR / "budget_guard.py").read_text(encoding="utf-8"),
    }

    if dry_run:
        guard.rollback(PACKAGE_CODE, est_total_nano, reason="DRY_RUN")
        return {
            "package_code": PACKAGE_CODE,
            "eylem_id": EYLEM_ID,
            "model": MODEL_NAME,
            "status": "DRY_RUN_READY",
            "preflight": preflight,
            "billing_month_before": billing_month_before,
            "billing_day_before": billing_day_before,
            "estimated_total_usd": round(est_total_nano / NANO_USD_PER_USD, 6),
            "shard_counts": {
                "workload_0_remote_unittest": 1,
                "workload_1_monolithic_60s_shards": len(w1_payloads),
                "workload_2_decomposed_6branch_e0_shards": len(w2_payloads),
                "workload_3_v6_open_3triple_shards": len(w3_payloads),
            },
            "budget_report": guard.report(),
        }

    with app.run():
        modal_run_id = str(app.app_id)
        t0_u = time.perf_counter()
        unittest_res = modal_eylem183436_unittest_worker.remote(test_payload)
        unittest_wall = round(time.perf_counter() - t0_u, 4)
        if not unittest_res.get("was_successful"):
            raise RuntimeError(f"Remote Modal unittest failed: {unittest_res}")

        def _run_w1():
            ts = time.perf_counter()
            return list(modal_monolithic_60s_worker.map(w1_payloads)), round(time.perf_counter() - ts, 4)

        def _run_w2():
            ts = time.perf_counter()
            return list(modal_decomposed_6branch_worker.map(w2_payloads)), round(time.perf_counter() - ts, 4)

        def _run_w3():
            ts = time.perf_counter()
            return list(modal_v6_closure_worker.map(w3_payloads)), round(time.perf_counter() - ts, 4)

        with ThreadPoolExecutor(max_workers=3) as pool:
            f1 = pool.submit(_run_w1)
            f2 = pool.submit(_run_w2)
            f3 = pool.submit(_run_w3)
            w1_res, w1_wall = f1.result()
            w2_res, w2_wall = f2.result()
            w3_res, w3_wall = f3.result()

    w_u_sec = float(unittest_res["elapsed_sec"])
    w1_sec = sum(float(r["elapsed_sec"]) for r in w1_res)
    w2_sec = sum(float(r["elapsed_sec"]) for r in w2_res)
    w3_sec = sum(float(r["elapsed_sec"]) for r in w3_res)
    total_worker_sec = w_u_sec + w1_sec + w2_sec + w3_sec

    actual_est_nano = guard.estimate_shard_nano_usd(
        2.0, 1.0, w_u_sec
    ) + guard.estimate_shard_nano_usd(4.0, 2.0, w1_sec + w2_sec + w3_sec)
    guard.commit(PACKAGE_CODE, est_total_nano, actual_est_nano)

    billing_month_after = query_modal_spend_usd(month_start)
    billing_day_after = query_modal_spend_usd(today_str)

    total_wall = round(time.perf_counter() - t_wall0, 4)
    client_cpu_sec = round(time.process_time() - t_cpu0, 4)
    client_cpu_pct = round(100.0 * client_cpu_sec / max(total_wall, 1e-6), 2)

    # Build unified 16-triple comparison table + cross-engine soundness audit
    comparison_16: List[Dict[str, Any]] = []
    witness_records_16: List[Dict[str, Any]] = []
    for idx, t in enumerate(triples_16):
        m_row = w1_res[idx]
        d_row = w2_res[idx]
        b18 = V5_18S_BASELINE_BY_TRIPLE[t]

        m_ub = int(m_row["exact_min_i10_deg_le_9"])
        m_lb = int(m_row["cpsat_lower_bound"])
        d_ub = int(d_row["composite_min_ub"])
        d_lb = int(d_row["composite_certified_lb"])
        joint_ub = min(m_ub, d_ub)
        joint_lb = max(m_lb, d_lb)
        if joint_lb > joint_ub:
            raise RuntimeError(
                f"Cross-engine LB > UB soundness conflict on {t}: "
                f"mono=[{m_lb},{m_ub}], decomp=[{d_lb},{d_ub}]"
            )
        joint_status = "OPTIMAL" if joint_lb == joint_ub else "FEASIBLE_CERTIFIED_LB"

        # Pick the verified 40-vertex witness achieving joint_ub
        if d_ub <= m_ub and d_row["best_witness_verification"] is not None:
            best_ver = d_row["best_witness_verification"]
            best_masks = d_row["best_witness_adj_masks"]
            best_src = f"6branch:{d_row['best_branch']}"
        else:
            best_ver = m_row["witness_verification"]
            best_masks = m_row["witness_adj_masks"]
            best_src = "monolithic_60s"

        e0_ds = d_row["branch_7_e0_zero_ik_dualsat"] or {}
        e0_cp = d_row["branch_7_e0_record_threshold_cpsat"] or {}

        comparison_16.append({
            "index": idx + 1,
            "triple": [t[0], t[1], t[2]],
            "was_18s_feasible_12": (b18["status"] == "FEASIBLE"),
            "seed_internal_edges": m_row["seed_internal_edges"],
            "seed_e_T_sum": m_row["seed_e_T_sum"],
            "i10_base_37": int(m_row["i10_base_37"]),
            "i9_count_37": int(m_row["i9_count_37"]),
            "i8_count_37": int(m_row["i8_count_37"]),
            "baseline_18s": b18,
            "monolithic_60s": {
                "status": m_row["cpsat_status"],
                "lb": m_lb,
                "ub": m_ub,
                "chosen_e_T": m_row["chosen_e_T"],
                "wall_s": m_row["solver_stats"]["solve_wall_s"],
                "num_branches": m_row["solver_stats"]["num_branches"],
                "num_conflicts": m_row["solver_stats"]["num_conflicts"],
            },
            "decomposed_6branch": {
                "status": d_row["composite_status"],
                "lb": d_lb,
                "ub": d_ub,
                "best_branch": d_row["best_branch"],
                "wall_s": d_row["elapsed_sec"],
                "per_branch": [
                    {
                        "branch": br["branch"],
                        "e_T": br["e_T"],
                        "opt_status": br["opt_status"],
                        "opt_lb": br["opt_lb"],
                        "opt_ub": br["opt_ub"],
                        "effective_lb": br["effective_lb"],
                        "threshold_refutation_status": br["threshold_refutation_status"],
                    }
                    for br in d_row["branches_6"]
                ],
            },
            "joint_certified": {
                "status": joint_status,
                "lb": joint_lb,
                "ub": joint_ub,
                "gap": joint_ub - joint_lb,
                "lb_gain_vs_18s": joint_lb - int(b18["lb"]),
                "ub_delta_vs_18s": joint_ub - int(b18["ub"]),
            },
            "e0_branch": {
                "i10_eq_0_dualsat": f"{e0_ds.get('cadical195_status')}/{e0_ds.get('glucose42_status')}",
                "i10_le_19_cpsat": str(e0_cp.get("cpsat_status")),
                "found_lt20_improvement": bool(e0_cp.get("found_improvement", False)),
            },
            "verified_40v_witness_source": best_src,
            "verified_40v_witness_sha256": best_ver["sha256"],
            "verified_40v_exact_I10": best_ver["exact_I10"],
            "verified_40v_edges": best_ver["edges"],
            "verified_40v_max_deg": best_ver["max_deg"],
        })
        witness_records_16.append({
            "triple": [t[0], t[1], t[2]],
            "source": best_src,
            "verification": best_ver,
            "adj_masks": best_masks,
        })

    v6_closure_rows: List[Dict[str, Any]] = []
    for r3 in w3_res:
        tk = (int(r3["triple"][0]), int(r3["triple"][1]), int(r3["triple"][2]))
        b20 = V6_20S_BASELINE_BY_TRIPLE[tk]
        mr = r3["monolithic_60s"]
        dr = r3["decomposed_6branch_plus_e0"]
        e0_ds = dr["branch_7_e0_zero_ik_dualsat"] or {}
        e0_cp = dr["branch_7_e0_record_threshold_cpsat"] or {}
        v6_closure_rows.append({
            "triple": [tk[0], tk[1], tk[2]],
            "i10_base_37": int(mr["i10_base_37"]),
            "i9_count_37": int(mr["i9_count_37"]),
            "i8_count_37": int(mr["i8_count_37"]),
            "baseline_20s": b20,
            "monolithic_60s": {
                "status": mr["cpsat_status"],
                "lb": int(mr["cpsat_lower_bound"]),
                "ub": int(mr["exact_min_i10_deg_le_9"]),
                "wall_s": mr["solver_stats"]["solve_wall_s"],
            },
            "decomposed_6branch": {
                "status": dr["composite_status"],
                "lb": int(dr["composite_certified_lb"]),
                "ub": int(dr["composite_min_ub"]),
                "best_branch": dr["best_branch"],
                "wall_s": dr["elapsed_sec"],
            },
            "joint_certified": {
                "status": r3["joint_status"],
                "lb": int(r3["joint_certified_lb"]),
                "ub": int(r3["joint_min_ub"]),
                "gap": int(r3["joint_min_ub"]) - int(r3["joint_certified_lb"]),
            },
            "e0_branch": {
                "i10_eq_0_dualsat": f"{e0_ds.get('cadical195_status')}/{e0_ds.get('glucose42_status')}",
                "i10_le_19_cpsat": str(e0_cp.get("cpsat_status")),
            },
            "verified_40v_witness_sha256": (
                dr["best_witness_verification"]["sha256"]
                if (
                    dr["best_witness_verification"] is not None
                    and int(dr["composite_min_ub"]) <= int(mr["exact_min_i10_deg_le_9"])
                )
                else mr["witness_verification"]["sha256"]
            ),
        })

    prev_12_rows = [r for r in comparison_16 if r["was_18s_feasible_12"]]
    mono_opt_16 = sum(1 for r in comparison_16 if r["monolithic_60s"]["status"] == "OPTIMAL")
    decomp_opt_16 = sum(1 for r in comparison_16 if r["decomposed_6branch"]["status"] == "OPTIMAL")
    joint_opt_16 = sum(1 for r in comparison_16 if r["joint_certified"]["status"] == "OPTIMAL")
    joint_opt_12 = sum(1 for r in prev_12_rows if r["joint_certified"]["status"] == "OPTIMAL")
    any_lt20 = any(
        int(r["joint_certified"]["ub"]) < 20 or bool(r["e0_branch"]["found_lt20_improvement"])
        for r in comparison_16
    ) or any(int(r["joint_certified"]["ub"]) < 20 for r in v6_closure_rows)

    # Strip bulky witness_adj_masks from raw_monolithic / raw_decomposed where already stored in verified_witnesses_16
    slim_w1 = [
        {k: v for k, v in r.items() if k != "witness_adj_masks"} for r in w1_res
    ]
    slim_w2 = [
        {k: v for k, v in r.items() if k != "best_witness_adj_masks"} for r in w2_res
    ]
    slim_w3 = []
    for r in w3_res:
        mr_s = {k: v for k, v in r["monolithic_60s"].items() if k != "witness_adj_masks"}
        dr_s = {
            k: v
            for k, v in r["decomposed_6branch_plus_e0"].items()
            if k != "best_witness_adj_masks"
        }
        slim_w3.append({
            **{k: v for k, v in r.items() if k not in ("monolithic_60s", "decomposed_6branch_plus_e0")},
            "monolithic_60s": mr_s,
            "decomposed_6branch_plus_e0": dr_s,
            "verified_witness_adj_masks": (
                r["decomposed_6branch_plus_e0"]["best_witness_adj_masks"]
                if (
                    r["decomposed_6branch_plus_e0"]["best_witness_adj_masks"] is not None
                    and int(r["decomposed_6branch_plus_e0"]["composite_min_ub"])
                    <= int(r["monolithic_60s"]["exact_min_i10_deg_le_9"])
                )
                else r["monolithic_60s"]["witness_adj_masks"]
            ),
        })

    report: Dict[str, Any] = sanitize_host_paths({
        "package_code": PACKAGE_CODE,
        "gorev_id": GOREV_ID,
        "eylem_id": EYLEM_ID,
        "topic": TOPIC_CODE,
        "account": ACCOUNT_NAME,
        "model": MODEL_NAME,
        "app_name": APP_NAME,
        "modal_run_id": modal_run_id,
        "started_utc": started_utc,
        "completed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "status": "OK_MODAL_LIVE",
        "currency": "USD",
        "net_billed_usd": 0.0,
        "deg9_lt20_new_record_found": any_lt20,
        "preflight": preflight,
        "seeds": {
            "v25_deg9_I10_20_sha256": seeds["deg9_verification"]["sha256"],
            "v25_unrestricted_I10_17_sha256": seeds["unres_verification"]["sha256"],
        },
        "alp_bulut_client_metrics": {
            "total_wall_sec": total_wall,
            "client_cpu_sec": client_cpu_sec,
            "client_cpu_percent": client_cpu_pct,
        },
        "cost_protection_audit": {
            "monthly_pool_usd": 30.0,
            "monthly_safe_cap_usd": 28.5,
            "daily_alarm_usd": 0.5,
            "billing_month_before_usd": billing_month_before.get("total_usd", 0.0),
            "billing_month_after_usd": billing_month_after.get("total_usd", 0.0),
            "billing_day_before_usd": billing_day_before.get("total_usd", 0.0),
            "billing_day_after_usd": billing_day_after.get("total_usd", 0.0),
            "estimated_run_compute_usd": round(actual_est_nano / NANO_USD_PER_USD, 6),
            "total_remote_worker_sec": round(total_worker_sec, 4),
            "budget_guard_report": guard.report(),
        },
        "workload_0_remote_unittest": {
            "modal_wall_sec": unittest_wall,
            **unittest_res,
        },
        "summary_eylem183436_16_triples": {
            "triples_total": 16,
            "baseline_18s_optimal": 4,
            "baseline_18s_feasible": 12,
            "monolithic_60s_wall_sec": w1_wall,
            "monolithic_60s_optimal": mono_opt_16,
            "monolithic_60s_feasible": 16 - mono_opt_16,
            "decomposed_6branch_wall_sec": w2_wall,
            "decomposed_6branch_optimal": decomp_opt_16,
            "joint_optimal_of_16": joint_opt_16,
            "joint_optimal_of_prior_12_feasible": joint_opt_12,
            "min_certified_lb_across_16": min(
                int(r["joint_certified"]["lb"]) for r in comparison_16
            ),
            "min_ub_across_16": min(
                int(r["joint_certified"]["ub"]) for r in comparison_16
            ),
            "e0_i10_eq_0_unsat_count": sum(
                1
                for r in comparison_16
                if r["e0_branch"]["i10_eq_0_dualsat"] == "UNSAT/UNSAT"
            ),
            "e0_i10_le_19_infeasible_count": sum(
                1
                for r in comparison_16
                if r["e0_branch"]["i10_le_19_cpsat"] == "INFEASIBLE"
            ),
        },
        "summary_v6_open_3_triples": {
            "triples_total": 3,
            "modal_wall_sec": w3_wall,
            "joint_optimal_of_3": sum(
                1 for r in v6_closure_rows if r["joint_certified"]["status"] == "OPTIMAL"
            ),
            "min_certified_lb_across_3": min(
                int(r["joint_certified"]["lb"]) for r in v6_closure_rows
            ),
            "min_ub_across_3": min(
                int(r["joint_certified"]["ub"]) for r in v6_closure_rows
            ),
        },
        "eylem183436_16_triple_comparison": comparison_16,
        "v6_remaining_3_triple_closure": v6_closure_rows,
        "verified_40v_witnesses_16": witness_records_16,
        "raw_workloads": {
            "workload_1_monolithic_60s": slim_w1,
            "workload_2_decomposed_6branch_e0": slim_w2,
            "workload_3_v6_open_3triples": slim_w3,
        },
    })

    encoded = json.dumps(report, indent=2, sort_keys=True)
    if chr(36) in encoded:
        raise RuntimeError("KURAL-3 violation: currency symbol found in JSON output")
    payload_text = encoded + "\n"
    sha_full = hashlib.sha256(payload_text.encode("utf-8")).hexdigest()
    line_count = payload_text.count("\n")

    for target_path in (output_json, erdos_witness_json):
        target_path.parent.mkdir(parents=True, exist_ok=True)
        target_path.write_text(payload_text, encoding="utf-8")
        sha_path = pathlib.Path(str(target_path) + ".sha256")
        sha_path.write_text(f"{sha_full}  {target_path.name}\n", encoding="utf-8")

    md_text = render_comparison_markdown_report(report)
    output_report_md.parent.mkdir(parents=True, exist_ok=True)
    output_report_md.write_text(md_text, encoding="utf-8")
    md_sha = hashlib.sha256(md_text.encode("utf-8")).hexdigest()
    pathlib.Path(str(output_report_md) + ".sha256").write_text(
        f"{md_sha}  {output_report_md.name}\n", encoding="utf-8"
    )

    report["output_json_sha256"] = sha_full
    report["output_json_lines"] = line_count
    report["output_report_md_sha256"] = md_sha
    return report



def run_finisher_pass(
    output_json: pathlib.Path = DEFAULT_OUTPUT_JSON,
    output_report_md: pathlib.Path = DEFAULT_OUTPUT_REPORT_MD,
    erdos_witness_json: pathlib.Path = DEFAULT_ERDOS_WITNESS_JSON,
) -> Dict[str, Any]:
    """Repair v6 optimal witness masks + run 120s 8-vCPU tiebreak on [20,22,29]."""
    t_wall0 = time.perf_counter()
    t_cpu0 = time.process_time()
    doc = json.loads(output_json.read_text(encoding="utf-8"))
    seeds = load_ramsey_v25_seeds()
    warm_20_22_29 = doc["verified_40v_witnesses_16"][2]["adj_masks"]

    tb_payload = {
        "shard_id": 2,
        "graph_label": "v25_deg9_I10_20_eylem183436_120s_8vcpu_tiebreak",
        "adj_masks": seeds["deg9_masks"],
        "triple": [20, 22, 29],
        "max_deg_cap": 9,
        "indep_k": 10,
        "time_limit_sec": 120.0,
        "num_workers": 8,
        "warm_start_masks": warm_20_22_29,
    }
    v6_mono_payloads = [
        {
            "shard_id": idx,
            "graph_label": "v25_unrestricted_I10_17_pin_v0_to_deg9_60s_witness_extract",
            "adj_masks": seeds["unres_masks"],
            "triple": [t[0], t[1], t[2]],
            "max_deg_cap": 9,
            "indep_k": 10,
            "time_limit_sec": 60.0,
            "num_workers": 4,
        }
        for idx, t in enumerate(V6_OPEN_3_TRIPLES)
    ]

    with app.run():
        finisher_app_id = str(app.app_id)
        with ThreadPoolExecutor(max_workers=2) as pool:
            f_tb = pool.submit(modal_monolithic_8vcpu_tiebreak_worker.remote, tb_payload)
            f_v6 = pool.submit(lambda: list(modal_monolithic_60s_worker.map(v6_mono_payloads)))
            tb_res = f_tb.result()
            v6_mono_res = f_v6.result()

    # Update v6 witness masks and SHA-256s with exact OPTIMAL monolithic witnesses
    for idx, mr in enumerate(v6_mono_res):
        ver = mr["witness_verification"]
        wmasks = mr["witness_adj_masks"]
        doc["v6_remaining_3_triple_closure"][idx]["verified_40v_witness_sha256"] = ver["sha256"]
        doc["raw_workloads"]["workload_3_v6_open_3triples"][idx]["verified_witness_adj_masks"] = wmasks
        doc["raw_workloads"]["workload_3_v6_open_3triples"][idx]["monolithic_60s"]["witness_verification"] = ver

    # Record [20,22,29] 120s 8-vCPU tie-breaker while keeping 60s monolithic untouched
    row3 = doc["eylem183436_16_triple_comparison"][2]
    tb_ub = int(tb_res["exact_min_i10_deg_le_9"])
    tb_lb = int(tb_res["cpsat_lower_bound"])
    row3["tiebreak_120s_8vcpu"] = {
        "modal_run_id": finisher_app_id,
        "status": tb_res["cpsat_status"],
        "lb": tb_lb,
        "ub": tb_ub,
        "chosen_e_T": tb_res["chosen_e_T"],
        "wall_s": tb_res["solver_stats"]["solve_wall_s"],
        "num_branches": tb_res["solver_stats"]["num_branches"],
        "num_conflicts": tb_res["solver_stats"]["num_conflicts"],
    }
    new_joint_ub = min(int(row3["joint_certified"]["ub"]), tb_ub)
    new_joint_lb = max(int(row3["joint_certified"]["lb"]), tb_lb)
    if new_joint_lb > new_joint_ub:
        raise RuntimeError(f"Tiebreak soundness conflict on [20,22,29]: {new_joint_lb} > {new_joint_ub}")
    row3["joint_certified"]["lb"] = new_joint_lb
    row3["joint_certified"]["ub"] = new_joint_ub
    row3["joint_certified"]["gap"] = new_joint_ub - new_joint_lb
    row3["joint_certified"]["status"] = (
        "OPTIMAL" if new_joint_lb == new_joint_ub else "FEASIBLE_CERTIFIED_LB"
    )
    row3["joint_certified"]["lb_gain_vs_18s"] = new_joint_lb - int(row3["baseline_18s"]["lb"])
    row3["joint_certified"]["ub_delta_vs_18s"] = new_joint_ub - int(row3["baseline_18s"]["ub"])
    if tb_ub <= int(row3["verified_40v_exact_I10"]):
        ver3 = tb_res["witness_verification"]
        row3["verified_40v_witness_source"] = "tiebreak_120s_8vcpu"
        row3["verified_40v_witness_sha256"] = ver3["sha256"]
        row3["verified_40v_exact_I10"] = ver3["exact_I10"]
        row3["verified_40v_edges"] = ver3["edges"]
        row3["verified_40v_max_deg"] = ver3["max_deg"]
        doc["verified_40v_witnesses_16"][2] = {
            "triple": [20, 22, 29],
            "source": "tiebreak_120s_8vcpu",
            "verification": ver3,
            "adj_masks": tb_res["witness_adj_masks"],
        }

    comp_16 = doc["eylem183436_16_triple_comparison"]
    prev_12 = [r for r in comp_16 if r["was_18s_feasible_12"]]
    doc["summary_eylem183436_16_triples"]["joint_optimal_of_16"] = sum(
        1 for r in comp_16 if r["joint_certified"]["status"] == "OPTIMAL"
    )
    doc["summary_eylem183436_16_triples"]["joint_optimal_of_prior_12_feasible"] = sum(
        1 for r in prev_12 if r["joint_certified"]["status"] == "OPTIMAL"
    )
    doc["finisher_modal_run_id"] = finisher_app_id
    doc["finisher_client_metrics"] = {
        "wall_sec": round(time.perf_counter() - t_wall0, 4),
        "client_cpu_sec": round(time.process_time() - t_cpu0, 4),
    }
    doc.pop("output_json_sha256", None)
    doc.pop("output_json_lines", None)
    doc.pop("output_report_md_sha256", None)

    doc = sanitize_host_paths(doc)
    encoded = json.dumps(doc, indent=2, sort_keys=True)
    if chr(36) in encoded:
        raise RuntimeError("KURAL-3 violation in finisher JSON")
    payload_text = encoded + "\n"
    sha_full = hashlib.sha256(payload_text.encode("utf-8")).hexdigest()
    for target_path in (output_json, erdos_witness_json):
        target_path.write_text(payload_text, encoding="utf-8")
        pathlib.Path(str(target_path) + ".sha256").write_text(
            f"{sha_full}  {target_path.name}\n", encoding="utf-8"
        )
    md_text = render_comparison_markdown_report(doc)
    output_report_md.write_text(md_text, encoding="utf-8")
    md_sha = hashlib.sha256(md_text.encode("utf-8")).hexdigest()
    pathlib.Path(str(output_report_md) + ".sha256").write_text(
        f"{md_sha}  {output_report_md.name}\n", encoding="utf-8"
    )
    return {
        "finisher_modal_run_id": finisher_app_id,
        "tiebreak_20_22_29": row3["tiebreak_120s_8vcpu"],
        "joint_certified_20_22_29": row3["joint_certified"],
        "joint_optimal_of_16": doc["summary_eylem183436_16_triples"]["joint_optimal_of_16"],
        "output_json_sha256": sha_full,
        "output_report_md_sha256": md_sha,
    }

def main() -> None:
    parser = argparse.ArgumentParser(
        description="STRAT-771F8478E7 (EYLEM-183436) 3-Vertex CP-SAT 60s Modal Closure"
    )
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--run-finisher", action="store_true")
    parser.add_argument("--output-json", type=str, default=str(DEFAULT_OUTPUT_JSON))
    parser.add_argument(
        "--output-report-md", type=str, default=str(DEFAULT_OUTPUT_REPORT_MD)
    )
    parser.add_argument(
        "--erdos-json", type=str, default=str(DEFAULT_ERDOS_WITNESS_JSON)
    )
    args = parser.parse_args()
    if args.run_finisher:
        res_fin = run_finisher_pass(
            output_json=pathlib.Path(args.output_json),
            output_report_md=pathlib.Path(args.output_report_md),
            erdos_witness_json=pathlib.Path(args.erdos_json),
        )
        print(json.dumps(res_fin, indent=2, sort_keys=True))
        return
    if args.run_live or args.dry_run:
        rep = run_eylem183436_modal_campaign(
            output_json=pathlib.Path(args.output_json),
            output_report_md=pathlib.Path(args.output_report_md),
            erdos_witness_json=pathlib.Path(args.erdos_json),
            dry_run=args.dry_run,
        )
        summary = {
            k: v
            for k, v in rep.items()
            if k not in ("raw_workloads", "verified_40v_witnesses_16")
        }
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print(
            json.dumps(
                {
                    "package_code": PACKAGE_CODE,
                    "eylem_id": EYLEM_ID,
                    "model": MODEL_NAME,
                    "app_name": APP_NAME,
                    "ready": True,
                },
                indent=2,
            )
        )


if __name__ == "__main__":
    main()
