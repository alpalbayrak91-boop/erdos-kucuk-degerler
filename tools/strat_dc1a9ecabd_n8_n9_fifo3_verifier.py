#!/usr/bin/env python3
"""Exact rational verifier for STRAT-DC1A9ECABD:
- G_tri(L) FIFO_3 memory plateau (L = 5..12) and L = 4 wrapping drop
- All 5 n = 9 H_2 > H_0 witnesses (including double-paradox H_0 < H_1 < H_2)
- Top n = 9 biconnected H_1 > H_0 and H_2 > H_1 witnesses

Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
Package: STRAT-DC1A9ECABD | Topic: KONU-4-ONCU-ARGE-VITRIN
"""

from collections import deque
from fractions import Fraction
import json
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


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


def exact_hitting_time(n_nodes, edges, k_memory, start, target):
    if start == target:
        return Fraction(0)
    adj = {i: [] for i in range(n_nodes)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in adj:
        adj[i].sort()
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


def verify_all(manifest_path: Path | None = None) -> dict:
    if manifest_path is None:
        manifest_path = REPO_ROOT / "data" / "strat_dc1a9ecabd_n8_n9_gtri_fifo3_witnesses.json"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))

    nv4, ev4 = g_tri_family(4)
    h3_4 = exact_hitting_time(nv4, ev4, 3, 0, 1)
    assert h3_4 == Fraction(179, 32), f"L=4 H_3 mismatch: {h3_4}"
    for L in range(5, 13):
        nv, ev = g_tri_family(L)
        h2 = exact_hitting_time(nv, ev, 2, 0, 1)
        h3 = exact_hitting_time(nv, ev, 3, 0, 1)
        expected = Fraction(24 * L + 73, 28)
        assert h2 == expected and h3 == expected, f"L={L} plateau mismatch: {h2}, {h3}"

    for w in data["n9_all_5_H2_gt_H0_exact_witnesses"]:
        nv, ev = parse_g6(w["g6"])
        assert nv == 9 and len(ev) == w["m"]
        h0 = exact_hitting_time(nv, ev, 0, w["u"], w["v"])
        h1 = exact_hitting_time(nv, ev, 1, w["u"], w["v"])
        h2 = exact_hitting_time(nv, ev, 2, w["u"], w["v"])
        assert h0 == Fraction(w["H0"])
        assert h1 == Fraction(w["H1"])
        assert h2 == Fraction(w["H2"])
        assert h2 - h0 == Fraction(w["H2_minus_H0"]) > 0
        assert h1 - h0 == Fraction(w["H1_minus_H0"])
        assert (h0 < h1 < h2) == w["strict_double_reversal_H0_lt_H1_lt_H2"]

    for key, w in data["n9_top_biconnected_and_extremal_witnesses"].items():
        nv, ev = parse_g6(w["g6"])
        assert nv == 9 and len(ev) == w["m"]
        h0 = exact_hitting_time(nv, ev, 0, w["u"], w["v"])
        h1 = exact_hitting_time(nv, ev, 1, w["u"], w["v"])
        h2 = exact_hitting_time(nv, ev, 2, w["u"], w["v"])
        assert h0 == Fraction(w["H0"]), f"{key} H0 mismatch"
        assert h1 == Fraction(w["H1"]), f"{key} H1 mismatch"
        assert h2 == Fraction(w["H2"]), f"{key} H2 mismatch"
        if "H1_minus_H0" in w:
            assert h1 - h0 == Fraction(w["H1_minus_H0"]) > 0
        if "H2_minus_H1" in w:
            assert h2 - h1 == Fraction(w["H2_minus_H1"]) > 0

    return {
        "status": "OK",
        "g_tri_fifo3_L4_to_12_verified": 9,
        "n9_H2_gt_H0_witnesses_verified": len(data["n9_all_5_H2_gt_H0_exact_witnesses"]),
        "n9_extremal_witnesses_verified": len(data["n9_top_biconnected_and_extremal_witnesses"]),
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
