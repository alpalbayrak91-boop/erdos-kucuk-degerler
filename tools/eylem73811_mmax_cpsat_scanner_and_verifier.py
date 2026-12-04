#!/usr/bin/env python3
"""
EYLEM-73811 (STRAT-193369AD01):
OR-Tools CP-SAT scanner and independent verifier for the modular Sidon
embedding threshold m_max(D) = max_{A subset [0,D] Sidon} m*(A), for D >= 17.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from pathlib import Path
from typing import Any

try:
    from ortools.sat.python import cp_model
except ImportError:
    cp_model = None


def is_sidon_z(A: list[int]) -> bool:
    seen: set[int] = set()
    n = len(A)
    for i in range(n):
        for j in range(i, n):
            s = A[i] + A[j]
            if s in seen:
                return False
            seen.add(s)
    return True


def is_sidon_mod(A: list[int], m: int) -> bool:
    if len({x % m for x in A}) < len(A):
        return False
    seen: set[int] = set()
    n = len(A)
    for i in range(n):
        for j in range(i, n):
            s = (A[i] + A[j]) % m
            if s in seen:
                return False
            seen.add(s)
    return True


def verify_forcing_witness(D: int, A: list[int]) -> tuple[bool, str]:
    """Independently verify that A subset [0, D] is Sidon in Z and has m*(A) = 2*D + 1."""
    if not A or A[0] != 0 or A[-1] != D:
        return False, f"endpoints_invalid: {A}"
    if any(A[i] >= A[i + 1] for i in range(len(A) - 1)):
        return False, "not_strictly_increasing"
    if not is_sidon_z(A):
        return False, "not_sidon_in_Z"
    for m in range(1, 2 * D + 1):
        if is_sidon_mod(A, m):
            return False, f"unexpected_sidon_mod_{m}"
    if not is_sidon_mod(A, 2 * D + 1):
        return False, f"fails_at_2D_plus_1={2 * D + 1}"
    return True, "ok"


def solve_cpsat_for_diameter(
    D: int,
    time_limit: float = 20.0,
    minimize_k: bool = False,
    workers: int = 2,
    seed: int = 42,
) -> dict[str, Any]:
    if cp_model is None:
        raise RuntimeError("ortools is required for CP-SAT solving")
    t0 = time.time()
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(D + 1)]
    model.Add(x[0] == 1)
    model.Add(x[D] == 1)

    z = [model.NewBoolVar(f"z_{s}") for s in range(2 * D + 1)]
    for s in range(2 * D + 1):
        terms = []
        for i in range(max(0, s - D), s // 2 + 1):
            j = s - i
            if i == j:
                terms.append(x[i])
            else:
                y = model.NewBoolVar(f"y_{i}_{j}")
                model.AddBoolAnd([x[i], x[j]]).OnlyEnforceIf(y)
                model.AddBoolOr([x[i].Not(), x[j].Not()]).OnlyEnforceIf(y.Not())
                terms.append(y)
        if terms:
            model.Add(sum(terms) == z[s])
        else:
            model.Add(z[s] == 0)

    for m in range(1, 2 * D + 1):
        if D % m == 0 or (2 * D) % m == 0:
            continue
        cands = []
        for r in range(m):
            idx = list(range(r, 2 * D + 1, m))
            if len(idx) >= 2:
                c = model.NewBoolVar(f"col_{m}_{r}")
                model.Add(sum(z[s] for s in idx) >= 2).OnlyEnforceIf(c)
                cands.append(c)
        model.AddBoolOr(cands)

    if minimize_k:
        model.Minimize(sum(x))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    dt = round(time.time() - t0, 4)
    st_name = solver.StatusName(status)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = [i for i in range(D + 1) if solver.Value(x[i]) == 1]
        ok, msg = verify_forcing_witness(D, A)
        if not ok:
            raise AssertionError(f"Independent verification failed at D={D}: {msg}")
        return {
            "D": D,
            "m_max": 2 * D + 1,
            "k": len(A),
            "k_optimal": bool(minimize_k and status == cp_model.OPTIMAL),
            "witness": A,
            "cpsat_status": st_name,
            "solve_seconds": dt,
            "independent_verified": True,
        }
    return {
        "D": D,
        "m_max": None,
        "k": None,
        "k_optimal": False,
        "witness": None,
        "cpsat_status": st_name,
        "solve_seconds": dt,
        "independent_verified": False,
    }


def verify_json_file(json_path: Path) -> tuple[bool, int, str]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    witnesses = data.get("witnesses", [])
    if not witnesses:
        return False, 0, "empty_witnesses"
    for row in witnesses:
        D = int(row["D"])
        A = [int(v) for v in row["witness"]]
        ok, msg = verify_forcing_witness(D, A)
        if not ok:
            return False, D, msg
        if int(row["m_max"]) != 2 * D + 1:
            return False, D, f"m_max_mismatch: {row['m_max']} != {2 * D + 1}"
    return True, len(witnesses), "all_verified"


def main() -> int:
    parser = argparse.ArgumentParser(description="EYLEM-73811 CP-SAT m_max(D) scanner & verifier")
    parser.add_argument("--verify", type=Path, default=None, help="Verify an existing witness JSON")
    parser.add_argument("--d-min", type=int, default=17)
    parser.add_argument("--d-max", type=int, default=64)
    parser.add_argument("--min-k-until", type=int, default=28)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()

    if args.verify is not None:
        ok, count, msg = verify_json_file(args.verify)
        print(f"VERIFY {args.verify}: ok={ok} count={count} msg={msg}")
        return 0 if ok else 1

    rows = []
    for D in range(args.d_min, args.d_max + 1):
        row = solve_cpsat_for_diameter(D, minimize_k=(D <= args.min_k_until))
        rows.append(row)
        print(f"D={D:2d} m_max={row['m_max']} k={row['k']} status={row['cpsat_status']} dt={row['solve_seconds']}s")

    payload = {
        "paket_kodu": "STRAT-193369AD01",
        "eylem_id": "EYLEM-73811",
        "solver": "OR-Tools CP-SAT",
        "range_D": [args.d_min, args.d_max],
        "count_verified": len(rows),
        "all_equal_2D_plus_1": all(r["m_max"] == 2 * r["D"] + 1 and r["independent_verified"] for r in rows),
        "m_max_seq_D1_to_16_ref": [3, 3, 7, 9, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33],
        "witnesses": rows,
    }
    if args.out is not None:
        args.out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        ok, cnt, msg = verify_json_file(args.out)
        sha = hashlib.sha256(args.out.read_bytes()).hexdigest()
        print(f"SAVED {args.out} sha256={sha} verify={ok} ({cnt} rows, {msg})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
