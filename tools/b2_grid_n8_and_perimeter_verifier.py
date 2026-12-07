#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent dual-simulator, perimeter-invariant, and Kissat+DRAT/CaDiCaL
verifier for the 2-burning number b_2(P_m x P_n) on the new column n = 8
(m = 1..7) and square grids, building on BLG-FD9E1D97 (Jacobs-Messinger-Trenk,
arXiv:2411.02050v2).

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye,
        ORCID 0009-0008-9737-4477)
Date: 2026-12-07
"""
from __future__ import annotations

import hashlib
import itertools
import json
import os
import shutil
import subprocess
import tempfile
from typing import Dict, List, Optional, Sequence, Tuple

Seed = Optional[Tuple[int, int]]

N8_WITNESSES: Dict[str, Dict[str, object]] = {
    "P_1xP_8": {
        "rows": 1,
        "cols": 8,
        "upper_bound": 5,
        "exact": True,
        "lower_bound_method": "Kissat+DRAT (drat-trim VERIFIED) & CaDiCaL UNSAT at T=4; perimeter LB=5",
        "seeds": [(0, 2), (0, 4), (0, 6), (0, 0), (0, 7)],
    },
    "P_2xP_8": {
        "rows": 2,
        "cols": 8,
        "upper_bound": 7,
        "exact": True,
        "lower_bound_method": "Kissat+DRAT (drat-trim VERIFIED) & CaDiCaL UNSAT at T=6",
        "seeds": [(0, 2), (0, 4), (1, 5), (1, 1), (0, 7), (0, 0), (1, 7)],
    },
    "P_3xP_8": {
        "rows": 3,
        "cols": 8,
        "upper_bound": 8,
        "exact": False,
        "lower_bound_method": "Perimeter LB=6; monotone from P_2xP_8=7 gives >=7; T=7 open",
        "seeds": [(1, 1), (0, 2), (1, 5), (2, 6), (2, 3), (0, 7), (1, 0), (2, 0)],
    },
    "P_4xP_8": {
        "rows": 4,
        "cols": 8,
        "upper_bound": 9,
        "exact": False,
        "lower_bound_method": "Perimeter LB=6; T=8 open",
        "seeds": [(1, 3), (2, 2), (1, 0), (3, 4), (1, 6), (0, 2), (0, 7), (3, 7), (3, 6)],
    },
    "P_5xP_8": {
        "rows": 5,
        "cols": 8,
        "upper_bound": 10,
        "exact": False,
        "lower_bound_method": "Perimeter LB=7; T=9 open",
        "seeds": [(2, 3), (3, 6), (3, 4), (1, 4), (1, 1), (0, 7), (0, 0), (4, 4), (4, 0), (4, 7)],
    },
    "P_6xP_8": {
        "rows": 6,
        "cols": 8,
        "upper_bound": 11,
        "exact": False,
        "lower_bound_method": "Perimeter LB=7; T=10 open",
        "seeds": [(2, 1), (5, 5), (3, 3), (3, 0), (4, 4), (0, 1), (2, 6), (1, 6), (3, 7), (0, 5), (0, 7)],
    },
    "P_7xP_8": {
        "rows": 7,
        "cols": 8,
        "upper_bound": 12,
        "exact": False,
        "lower_bound_method": "Perimeter LB=8; T=11 open",
        "seeds": [(2, 2), (3, 3), (1, 4), (6, 4), (4, 5), (1, 0), (0, 6), (3, 6), (0, 1), (4, 7), (1, 7), (6, 0)],
    },
    "P_8xP_8": {
        "rows": 8,
        "cols": 8,
        "upper_bound": 14,
        "exact": False,
        "lower_bound_method": "Perimeter LB=8; T=13 open",
        "seeds": [(1, 3), (2, 2), (6, 5), (3, 4), (4, 5), (2, 6), (0, 4), (3, 0), (7, 5), (7, 7), (6, 7), (7, 0), (0, 7), (2, 7)],
    },
}


def grid_perimeter(rows: int, cols: int, grid: List[List[bool]]) -> int:
    perim = 0
    for r in range(rows):
        for c in range(cols):
            if grid[r][c]:
                deg = 0
                for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                    nr, nc = r + dr, c + dc
                    if 0 <= nr < rows and 0 <= nc < cols and grid[nr][nc]:
                        deg += 1
                perim += 4 - deg
    return perim


def sim_2d_with_perimeter(rows: int, cols: int, round_seeds: Sequence[Seed]) -> Tuple[int, List[int]]:
    grid = [[False] * cols for _ in range(rows)]
    perims: List[int] = []
    for t, seed in enumerate(round_seeds, start=1):
        nxt = [row[:] for row in grid]
        for r in range(rows):
            for c in range(cols):
                if not grid[r][c]:
                    cnt = sum(
                        1
                        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
                        if 0 <= r + dr < rows and 0 <= c + dc < cols and grid[r + dr][c + dc]
                    )
                    if cnt >= 2:
                        nxt[r][c] = True
        p_after_auto = grid_perimeter(rows, cols, nxt)
        p_before = grid_perimeter(rows, cols, grid)
        assert p_after_auto <= p_before, f"Perimeter increased during auto spread at t={t}"
        if seed is not None:
            sr, sc = seed
            assert 0 <= sr < rows and 0 <= sc < cols
            nxt[sr][sc] = True
        p_after = grid_perimeter(rows, cols, nxt)
        assert p_after <= 4 * t, f"Perimeter bound 4*t violated at t={t}: {p_after} > {4*t}"
        perims.append(p_after)
        grid = nxt
    burned = sum(grid[r][c] for r in range(rows) for c in range(cols))
    if burned != rows * cols:
        return -1, perims
    assert perims[-1] == 2 * (rows + cols)
    return len(round_seeds), perims


def sim_bitmask(rows: int, cols: int, round_seeds: Sequence[Seed]) -> int:
    full_mask = (1 << (rows * cols)) - 1
    col0 = sum(1 << (r * cols) for r in range(rows))
    col_last = sum(1 << (r * cols + cols - 1) for r in range(rows))
    not_left = full_mask ^ col0
    not_right = full_mask ^ col_last
    mask = 0
    for seed in round_seeds:
        fr = (mask >> 1) & not_right
        fl = (mask << 1) & not_left
        fd = mask >> cols
        fu = (mask << cols) & full_mask
        ge2 = (fr & fl) | (fr & fd) | (fr & fu) | (fl & fd) | (fl & fu) | (fd & fu)
        mask |= ge2
        if seed is not None:
            r, c = seed
            mask |= 1 << (r * cols + c)
    return len(round_seeds) if mask == full_mask else -1


def build_b2_cnf(rows: int, cols: int, T: int, sym_break: bool = True) -> Tuple[int, List[List[int]]]:
    n = rows * cols
    adj: List[List[int]] = [[] for _ in range(n)]
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols:
                    adj[u].append(nr * cols + nc)

    def xv(v: int, t: int) -> int:
        return (t - 1) * n + v + 1

    def sv(v: int, t: int) -> int:
        return n * T + (t - 1) * n + v + 1

    nxt_var = 2 * n * T + 1
    clauses: List[List[int]] = []
    if n > 1:
        for t in range(1, T + 1):
            lits = [sv(v, t) for v in range(n)]
            r_vars = list(range(nxt_var, nxt_var + n - 1))
            nxt_var += n - 1
            clauses.append([-lits[0], r_vars[0]])
            for i in range(1, n - 1):
                clauses.append([-lits[i], r_vars[i]])
                clauses.append([-r_vars[i - 1], r_vars[i]])
                clauses.append([-lits[i], -r_vars[i - 1]])
            clauses.append([-lits[n - 1], -r_vars[n - 2]])
    if sym_break:
        for r in range(rows):
            for c in range(cols):
                keep = r <= (rows - 1) // 2 and c <= (cols - 1) // 2
                if rows == cols:
                    keep = keep and (r <= c)
                if not keep:
                    clauses.append([-sv(r * cols + c, 1)])
    for v in range(n):
        clauses.append([-xv(v, 1), sv(v, 1)])
        clauses.append([-sv(v, 1), xv(v, 1)])
    for t in range(2, T + 1):
        for v in range(n):
            clauses.append([-xv(v, t - 1), xv(v, t)])
            clauses.append([-sv(v, t), xv(v, t)])
            nbrs = adj[v]
            d = len(nbrs)
            if d < 2:
                clauses.append([-xv(v, t), xv(v, t - 1), sv(v, t)])
            else:
                for comb in itertools.combinations(nbrs, d - 1):
                    clauses.append([-xv(v, t), xv(v, t - 1), sv(v, t)] + [xv(u, t - 1) for u in comb])
            clauses.append([-sv(v, t), -xv(v, t - 1)])
    for v in range(n):
        clauses.append([xv(v, T)])
    return nxt_var - 1, clauses


def cnf_to_dimacs_bytes(nvars: int, clauses: Sequence[Sequence[int]]) -> bytes:
    lines = [f"p cnf {nvars} {len(clauses)}"]
    lines.extend(" ".join(str(lit) for lit in cl) + " 0" for cl in clauses)
    return ("\n".join(lines) + "\n").encode("ascii")


def verify_unsat_dual_solver(rows: int, cols: int, T: int, timeout_s: int = 15) -> Dict[str, object]:
    nvars, clauses = build_b2_cnf(rows, cols, T, sym_break=True)
    raw = cnf_to_dimacs_bytes(nvars, clauses)
    cnf_sha256 = hashlib.sha256(raw).hexdigest()
    kissat_bin = shutil.which("kissat") or "/home/alp/.local/bin/kissat"
    cadical_bin = shutil.which("cadical") or "/usr/bin/cadical"
    drat_trim_bin = shutil.which("drat-trim") or "/home/alp/.local/bin/drat-trim"
    with tempfile.TemporaryDirectory() as td:
        cnf_path = os.path.join(td, f"b2_{rows}x{cols}_T{T}.cnf")
        drat_path = os.path.join(td, f"b2_{rows}x{cols}_T{T}.drat")
        with open(cnf_path, "wb") as f:
            f.write(raw)
        pk = subprocess.run([kissat_bin, "-q", cnf_path, drat_path], capture_output=True, text=True, timeout=timeout_s)
        kissat_unsat = pk.returncode == 20
        drat_verified = False
        if kissat_unsat and os.path.exists(drat_path):
            pd = subprocess.run([drat_trim_bin, cnf_path, drat_path], capture_output=True, text=True, timeout=30)
            drat_verified = pd.returncode == 0 and "VERIFIED" in pd.stdout
        pc = subprocess.run([cadical_bin, "-q", cnf_path], capture_output=True, text=True, timeout=timeout_s)
        cadical_unsat = pc.returncode == 20
    return {
        "grid": f"P_{rows}xP_{cols}",
        "T": T,
        "vars": nvars,
        "clauses": len(clauses),
        "cnf_sha256": cnf_sha256,
        "kissat_unsat": kissat_unsat,
        "drat_trim_verified": drat_verified,
        "cadical_unsat": cadical_unsat,
    }


def run_all_checks() -> Dict[str, object]:
    witness_report = {}
    for key, rec in N8_WITNESSES.items():
        r, c, ub = int(rec["rows"]), int(rec["cols"]), int(rec["upper_bound"])
        seeds = rec["seeds"]
        t_2d, perims = sim_2d_with_perimeter(r, c, seeds)
        t_bm = sim_bitmask(r, c, seeds)
        assert t_2d == ub and t_bm == ub, f"Mismatch for {key}: {t_2d}, {t_bm}, {ub}"
        witness_report[key] = {
            "upper_bound": ub,
            "exact": rec["exact"],
            "perimeter_lb": (r + c + 1) // 2,
            "final_perimeter": perims[-1],
            "dual_sim_verified": True,
        }
    unsat_certs = [
        verify_unsat_dual_solver(1, 8, 4),
        verify_unsat_dual_solver(2, 8, 6),
    ]
    for cert in unsat_certs:
        assert cert["kissat_unsat"] and cert["drat_trim_verified"] and cert["cadical_unsat"]
    return {"witnesses": witness_report, "unsat_certificates": unsat_certs}


if __name__ == "__main__":
    print(json.dumps(run_all_checks(), indent=2))
