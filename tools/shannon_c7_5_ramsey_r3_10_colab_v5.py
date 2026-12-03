#!/usr/bin/env python3
"""STRAT-3ECA3601CF (KONU-4-ONCU-ARGE-VITRIN):
Shannon C7^5 (>=368) & Ramsey R(3,10) n=40 CP-SAT / Conflict-Directed 2-Opt Tabu
Colab v5 engine, independent exact verifiers, verified/unverified folder router,
and wall-clock + Colab Compute Unit (CU) telemetry.

CI-safe: zero top-level third-party imports (ortools imported lazily inside CP-SAT functions).
Currency rule: USD only.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import random
import time
from itertools import product
from typing import Any, Dict, List, Optional, Sequence, Tuple

# Reference Colab CU/hour burn rates (configurable; measured 2024-2026 community benchmarks)
COLAB_CU_PER_HOUR: Dict[str, float] = {
    "cpu_highram": 0.50,
    "tpu_96core": 1.76,
    "t4_gpu": 1.96,
    "a100_gpu": 14.00,
}


def get_ortools_version() -> Optional[str]:
    if importlib.util.find_spec("ortools") is None:
        return None
    import ortools  # type: ignore

    return getattr(ortools, "__version__", "unknown")


def estimate_colab_cu(elapsed_sec: float, profile: str = "tpu_96core") -> float:
    rate = COLAB_CU_PER_HOUR.get(profile, 1.76)
    return round((max(0.0, elapsed_sec) / 3600.0) * rate, 6)


def c7_confusable(u: Sequence[int], v: Sequence[int]) -> bool:
    for a, b in zip(u, v):
        d = (a - b) % 7
        if d not in (0, 1, 6):
            return False
    return True


def verify_c7_code(codewords: Sequence[Sequence[int]], dim: int) -> bool:
    seen = set()
    for w in codewords:
        if len(w) != dim:
            return False
        t = tuple(int(x) % 7 for x in w)
        if t in seen:
            return False
        seen.add(t)
    pts = list(seen)
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if c7_confusable(pts[i], pts[j]):
                return False
    return True


def count_edges(adj: Sequence[int]) -> int:
    return sum(int(m).bit_count() for m in adj) // 2


def count_triangles(adj: Sequence[int]) -> int:
    n = len(adj)
    tot = 0
    for u in range(n):
        nu = adj[u] & ~((1 << (u + 1)) - 1)
        while nu:
            lsb = nu & -nu
            v = lsb.bit_length() - 1
            nu ^= lsb
            tot += (adj[u] & adj[v] & ~((1 << (v + 1)) - 1)).bit_count()
    return tot


def count_independent_sets_of_size_k(adj: Sequence[int], k: int) -> int:
    n = len(adj)
    all_mask = (1 << n) - 1
    non_adj = [all_mask ^ adj[u] ^ (1 << u) for u in range(n)]

    def rec(cand: int, need: int) -> int:
        if need == 0:
            return 1
        if cand.bit_count() < need:
            return 0
        if need == 1:
            return cand.bit_count()
        tot = 0
        rem = cand
        while rem.bit_count() >= need:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            tot += rec(rem & non_adj[v], need - 1)
        return tot

    return rec(all_mask, k)


def list_independent_sets_of_size_k(adj: Sequence[int], k: int, cap: int = 5000) -> List[int]:
    n = len(adj)
    all_mask = (1 << n) - 1
    non_adj = [all_mask ^ adj[u] ^ (1 << u) for u in range(n)]
    out: List[int] = []

    def rec(cand: int, need: int, mask: int) -> None:
        if len(out) >= cap:
            return
        if need == 0:
            out.append(mask)
            return
        if cand.bit_count() < need:
            return
        if need == 1:
            rem = cand
            while rem and len(out) < cap:
                lsb = rem & -rem
                rem ^= lsb
                out.append(mask | lsb)
            return
        rem = cand
        while rem.bit_count() >= need and len(out) < cap:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            rec(rem & non_adj[v], need - 1, mask | lsb)

    rec(all_mask, k, 0)
    return out


def verify_ramsey_witness(adj: Sequence[int], k: int) -> Dict[str, Any]:
    n = len(adj)
    sym_ok = all(((adj[u] >> u) & 1) == 0 for u in range(n))
    if sym_ok:
        for u in range(n):
            for v in range(u + 1, n):
                if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                    sym_ok = False
                    break
    tris = count_triangles(adj)
    ik = count_independent_sets_of_size_k(adj, k)
    return {
        "n": n,
        "k": k,
        "edges": count_edges(adj),
        "symmetric_loopless": sym_ok,
        "triangles": tris,
        "exact_Ik": ik,
        "valid_ramsey_witness": bool(sym_ok and tris == 0 and ik == 0),
    }


def conflict_directed_2opt_tabu_r3_10_n40(
    adj_init: Sequence[int],
    steps: int = 40,
    max_seconds: float = 8.0,
    tabu_tenure: int = 8,
    seed: int = 20261203,
) -> Dict[str, Any]:
    """I10-targeted 2-opt triangle-free Tabu search for Ramsey R(3,10) n=40."""
    t0 = time.perf_counter()
    n = len(adj_init)
    adj = list(adj_init)
    cur_list = list_independent_sets_of_size_k(adj, 10)
    init_i10 = len(cur_list)
    best_i10 = init_i10
    best_adj = list(adj)
    tabu: Dict[Tuple[int, int], int] = {}
    moves_eval = 0
    _ = random.Random(seed)

    for step in range(1, steps + 1):
        if time.perf_counter() - t0 > max_seconds or best_i10 == 0:
            break
        hit_scores: List[Tuple[int, int, int, int, int]] = []
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    continue
                common = adj[u] & adj[v]
                c_cnt = common.bit_count()
                if c_cnt > 2:
                    continue
                uv_mask = (1 << u) | (1 << v)
                hits = sum(1 for m in cur_list if (m & uv_mask) == uv_mask)
                if hits > 0:
                    hit_scores.append((hits, -c_cnt, u, v, common))
        hit_scores.sort(reverse=True)
        best_move = None
        best_val = 10**9
        for _hits, _nc, u, v, common in hit_scores[:18]:
            if tabu.get((u, v), 0) > step and best_i10 > 0:
                continue
            rem_opts: List[List[Tuple[int, int]]] = []
            if common == 0:
                rem_opts.append([])
            else:
                ws = [w for w in range(n) if (common >> w) & 1]
                rem_opts.append([(u, w) for w in ws])
                rem_opts.append([(v, w) for w in ws])
                if len(ws) == 2:
                    rem_opts.append([(u, ws[0]), (v, ws[1])])
                    rem_opts.append([(v, ws[0]), (u, ws[1])])
            for rems in rem_opts:
                cand = list(adj)
                for a, b in rems:
                    cand[a] ^= 1 << b
                    cand[b] ^= 1 << a
                cand[u] |= 1 << v
                cand[v] |= 1 << u
                val = count_independent_sets_of_size_k(cand, 10)
                moves_eval += 1
                if val < best_val:
                    best_val = val
                    best_move = (u, v, cand)
        if best_move is None:
            break
        u, v, cand = best_move
        adj = cand
        tabu[(u, v)] = step + tabu_tenure
        cur_list = list_independent_sets_of_size_k(adj, 10)
        if best_val < best_i10:
            best_i10 = best_val
            best_adj = list(adj)

    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "n": n,
        "initial_I10": init_i10,
        "best_I10": best_i10,
        "best_edges": count_edges(best_adj),
        "best_triangles": count_triangles(best_adj),
        "evaluated_moves": moves_eval,
        "elapsed_sec": elapsed,
        "verified_r3_10_n40_witness": (best_i10 == 0 and count_triangles(best_adj) == 0),
        "best_adj_masks": best_adj,
    }


def solve_c7_box_cpsat(dim: int, time_limit_sec: float = 12.0, workers: int = 2, seed: int = 20261203) -> Dict[str, Any]:
    """2^d-box clique cover CP-SAT formulation for alpha(C_7^dim)."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    t0 = time.perf_counter()
    pts = list(product(range(7), repeat=dim))
    idx_map = {p: i for i, p in enumerate(pts)}
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(len(pts))]
    model.Add(x[0] == 1)
    offsets = list(product((0, 1), repeat=dim))
    for p in pts:
        model.Add(sum(x[idx_map[tuple((p[k] + o[k]) % 7 for k in range(dim))]] for o in offsets) <= 1)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_sec
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    sol = [list(pts[i]) for i in range(len(pts)) if solver.Value(x[i]) == 1]
    verified = verify_c7_code(sol, dim)
    return {
        "dim": dim,
        "ortools_version": get_ortools_version(),
        "status": solver.StatusName(status),
        "size": len(sol),
        "verified": verified,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "sha256": hashlib.sha256(json.dumps(sol).encode()).hexdigest()[:16],
        "codewords": sol,
    }


def solve_ramsey_circulant_cpsat(n: int, k: int, time_limit_sec: float = 10.0) -> Dict[str, Any]:
    """Lazy-cut CP-SAT solver for triangle-free circulant R(3,k) witnesses on Z_n."""
    from ortools.sat.python import cp_model  # lazy import for CI safety

    t0 = time.perf_counter()
    half = n // 2
    model = cp_model.CpModel()
    dv = {d: model.NewBoolVar(f"d_{d}") for d in range(1, half + 1)}
    for a in range(1, half + 1):
        for b in range(a, half + 1):
            c = (a + b) % n
            if c != 0:
                c = min(c, n - c)
                model.Add(dv[a] + dv[b] + dv[c] <= 2)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_sec
    cuts = 0
    while True:
        st = solver.Solve(model)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return {
                "n": n,
                "k": k,
                "ortools_version": get_ortools_version(),
                "status": solver.StatusName(st),
                "cuts": cuts,
                "verified": False,
                "elapsed_sec": round(time.perf_counter() - t0, 4),
            }
        gens = [d for d in range(1, half + 1) if solver.Value(dv[d]) == 1]
        adj = [0] * n
        for u in range(n):
            for d in gens:
                adj[u] |= (1 << ((u + d) % n)) | (1 << ((u - d) % n))
        non_adj = [((1 << n) - 1) ^ adj[u] ^ (1 << u) for u in range(n)]
        found: Optional[List[int]] = None

        def dfs(cand: int, need: int, cur: List[int]) -> None:
            nonlocal found
            if found is not None:
                return
            if need == 0:
                found = list(cur)
                return
            if cand.bit_count() < need:
                return
            rem = cand
            while rem.bit_count() >= need and found is None:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                cur.append(v)
                dfs(rem & non_adj[v], need - 1, cur)
                cur.pop()

        dfs(non_adj[0], k - 1, [0])
        if found is None:
            ver = verify_ramsey_witness(adj, k)
            return {
                "n": n,
                "k": k,
                "ortools_version": get_ortools_version(),
                "status": "VERIFIED_WITNESS",
                "generators": gens,
                "cuts": cuts,
                "verified": ver["valid_ramsey_witness"],
                "edges": ver["edges"],
                "triangles": ver["triangles"],
                "exact_Ik": ver["exact_Ik"],
                "adj_masks": adj,
                "elapsed_sec": round(time.perf_counter() - t0, 4),
            }
        diffs = {
            min((found[i] - found[j]) % n, n - ((found[i] - found[j]) % n))
            for i in range(len(found))
            for j in range(i + 1, len(found))
        }
        model.Add(sum(dv[df] for df in diffs) >= 1)
        cuts += 1


def route_and_save_result(
    repo_root: pathlib.Path,
    package_code: str,
    name: str,
    payload: Dict[str, Any],
    is_verified: bool,
) -> pathlib.Path:
    """Strictly separates verified witnesses (data/verified_witnesses/) from unverified runs (unverified/<pkg>/)."""
    if is_verified:
        target = repo_root / "data" / "verified_witnesses" / f"{name}.json"
    else:
        target = repo_root / "unverified" / package_code / f"{name}.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return target
