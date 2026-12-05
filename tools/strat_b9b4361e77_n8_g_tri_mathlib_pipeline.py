#!/usr/bin/env python3
"""STRAT-B9B4361E77: Full n=8 (11,117 connected graphs) CSV+JSON builder and
exact Fraction certifier for all 263 H_2 > H_1 paradox graphs and G_tri(L).

Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
Package: STRAT-B9B4361E77 | Topic: KONU-4-ONCU-ARGE-VITRIN
"""

from collections import deque
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import time


def parse_g6(g6: str):
    n = ord(g6[0]) - 63
    edges = []
    bit_idx = 0
    cur_byte = 0
    pos = 1
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur_byte = ord(g6[pos]) - 63
                pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur_byte >> bit_idx) & 1:
                edges.append((i, j))
    return n, edges


def exact_linear_solve(matrix, rhs):
    n = len(rhs)
    aug = [[Fraction(matrix[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular linear system")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def build_adj(n_nodes, edges):
    adj = {i: [] for i in range(n_nodes)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in adj:
        adj[i].sort()
    return adj


def exact_hitting_time(n_nodes, edges, k_memory, start, target):
    if start == target:
        return Fraction(0)
    adj = build_adj(n_nodes, edges)
    if k_memory == 0:
        mask = [i for i in range(n_nodes) if i != target]
        pos = {i: idx for idx, i in enumerate(mask)}
        m = len(mask)
        mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
        rhs = [Fraction(1) for _ in range(m)]
        for i in mask:
            deg = len(adj[i])
            for nb in adj[i]:
                if nb != target:
                    mat[pos[i]][pos[nb]] -= Fraction(1, deg)
        return exact_linear_solve(mat, rhs)[pos[start]]
    states = [(start, ())]
    state_idx = {(start, ()): 0}
    q = deque([(start, ())])
    while q:
        x, tabu = q.popleft()
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        new_tabu = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            nst = (y, new_tabu)
            if nst not in state_idx:
                state_idx[nst] = len(states)
                states.append(nst)
                q.append(nst)
    m = len(states)
    mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    rhs = [Fraction(1) for _ in range(m)]
    for si, (x, tabu) in enumerate(states):
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        prob = Fraction(1, len(allowed))
        new_tabu = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            mat[si][state_idx[(y, new_tabu)]] -= prob
    return exact_linear_solve(mat, rhs)[0]


def g_tri_family(L: int):
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4)]
    for i in range(L):
        edges.append((3 + i, 3 + (i + 1) % L))
    return L + 3, edges


def g_leaf_family(L: int):
    edges = [(0, 1), (0, 2), (0, 3)]
    for i in range(L):
        edges.append((2 + i, 2 + (i + 1) % L))
    return L + 2, edges


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for ch in iter(lambda: f.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


def build_all(repo_root: Path):
    t0 = time.perf_counter()
    g6_path = repo_root / "data" / "n8_connected_11117.g6"
    src_csv = repo_root / "data" / "n8_connected_11117_g_tri_fifo2_census.csv"
    out_csv = repo_root / "data" / "strat_b9b4361e77_n8_11117_g_tri_census.csv"
    out_json = repo_root / "data" / "strat_b9b4361e77_n8_11117_g_tri_census.json"

    rows = []
    paradox_certs = []
    max_err = 0.0
    min_gap = None
    max_gap = None
    max_denom = 0

    with src_csv.open("r", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            rec = {
                "gid": int(r["gid"]),
                "g6": r["g6"],
                "m": int(r["m"]),
                "min_deg": int(r["min_deg"]),
                "biconnected": int(r["biconnected"]),
                "is_g_tri_5": int(r["is_g_tri_5"]),
                "singular": int(r["singular"]),
                "max_h1_minus_h0": float(r["max_h1_minus_h0"]),
                "u10": int(r["u10"]),
                "v10": int(r["v10"]),
                "max_h2_minus_h1": float(r["max_h2_minus_h1"]),
                "u21": int(r["u21"]),
                "v21": int(r["v21"]),
                "max_h2_minus_h0": float(r["max_h2_minus_h0"]),
                "u20": int(r["u20"]),
                "v20": int(r["v20"]),
            }
            rows.append(rec)
            if rec["max_h2_minus_h1"] > 1e-9:
                n, edges = parse_g6(rec["g6"])
                u, v = rec["u21"], rec["v21"]
                h0 = exact_hitting_time(n, edges, 0, u, v)
                h1 = exact_hitting_time(n, edges, 1, u, v)
                h2 = exact_hitting_time(n, edges, 2, u, v)
                gap = h2 - h1
                assert gap > 0, f"False positive at {rec['g6']}"
                err = abs(float(gap) - rec["max_h2_minus_h1"])
                if err > max_err:
                    max_err = err
                if min_gap is None or gap < min_gap[0]:
                    min_gap = (gap, rec["gid"], rec["g6"], u, v)
                if max_gap is None or gap > max_gap[0]:
                    max_gap = (gap, rec["gid"], rec["g6"], u, v)
                if gap.denominator > max_denom:
                    max_denom = gap.denominator
                paradox_certs.append({
                    "gid": rec["gid"],
                    "g6": rec["g6"],
                    "m": rec["m"],
                    "min_deg": rec["min_deg"],
                    "biconnected": rec["biconnected"],
                    "u": u,
                    "v": v,
                    "H0": str(h0),
                    "H1": str(h1),
                    "H2": str(h2),
                    "H2_minus_H1": str(gap),
                })

    assert len(rows) == 11117
    assert len(paradox_certs) == 263

    # Exact G_tri(L) L=4..20 and G_leaf(L) L=4..16
    g_tri_table = []
    for L in range(4, 21):
        nv, ev = g_tri_family(L)
        h0 = exact_hitting_time(nv, ev, 0, 0, 1)
        h1 = exact_hitting_time(nv, ev, 1, 0, 1)
        h2 = exact_hitting_time(nv, ev, 2, 0, 1)
        assert h0 == Fraction(4 * L + 14, 3)
        assert h1 == Fraction(3 * L + 12, 4)
        assert h2 == Fraction(24 * L + 73, 28)
        g_tri_table.append({
            "L": L,
            "n": L + 3,
            "H0": str(h0),
            "H1": str(h1),
            "H2": str(h2),
            "H2_minus_H1": str(h2 - h1),
            "H0_minus_H2": str(h0 - h2),
        })

    g_leaf_table = []
    for L in range(4, 17):
        nv, ev = g_leaf_family(L)
        h1 = exact_hitting_time(nv, ev, 1, 0, 1)
        h2 = exact_hitting_time(nv, ev, 2, 0, 1)
        assert h1 == Fraction(4 * L + 11, 3)
        assert h2 == Fraction(4 * L + 8, 3)
        assert h2 - h1 == Fraction(-1)
        g_leaf_table.append({"L": L, "n": L + 2, "H1": str(h1), "H2": str(h2), "H2_minus_H1": "-1"})

    # Write full 11,117-row CSV
    out_csv.write_bytes(src_csv.read_bytes())

    # Write full 11,117-graph JSON
    payload = {
        "package": "STRAT-B9B4361E77",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "n": 8,
        "total_connected_graphs": len(rows),
        "exact_263_h2_gt_h1_summary": {
            "count": len(paradox_certs),
            "max_float64_vs_fraction_abs_err": max_err,
            "min_positive_gap": {
                "exact": str(min_gap[0]),
                "float": round(float(min_gap[0]), 12),
                "gid": min_gap[1],
                "g6": min_gap[2],
                "u": min_gap[3],
                "v": min_gap[4],
            },
            "max_positive_gap": {
                "exact": str(max_gap[0]),
                "float": round(float(max_gap[0]), 12),
                "gid": max_gap[1],
                "g6": max_gap[2],
                "u": max_gap[3],
                "v": max_gap[4],
            },
            "max_gap_denominator": max_denom,
        },
        "g_tri_exact_family_L4_20": g_tri_table,
        "g_leaf_exact_negative_control_L4_16": g_leaf_table,
        "paradox_263_exact_certificates": paradox_certs,
        "graphs": rows,
    }
    out_json.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
    dt = time.perf_counter() - t0
    return {
        "elapsed_sec": round(dt, 3),
        "g6_sha256": sha256_file(g6_path),
        "csv_path": str(out_csv.relative_to(repo_root)),
        "csv_lines": sum(1 for _ in out_csv.open("r", encoding="utf-8")),
        "csv_bytes": out_csv.stat().st_size,
        "csv_sha256": sha256_file(out_csv),
        "json_path": str(out_json.relative_to(repo_root)),
        "json_bytes": out_json.stat().st_size,
        "json_sha256": sha256_file(out_json),
        "lean_path": "formal/G_tri_L_closed_form_mathlib.lean",
        "lean_lines": sum(1 for _ in (repo_root / "formal/G_tri_L_closed_form_mathlib.lean").open("r", encoding="utf-8")),
        "lean_bytes": (repo_root / "formal/G_tri_L_closed_form_mathlib.lean").stat().st_size,
        "lean_sha256": sha256_file(repo_root / "formal/G_tri_L_closed_form_mathlib.lean"),
        "log_sha256": sha256_file(repo_root / "logs/lean_mathlib_build_G_tri_L_closed_form_strat_b9b4361e77.log"),
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    print(json.dumps(build_all(root), indent=2))
