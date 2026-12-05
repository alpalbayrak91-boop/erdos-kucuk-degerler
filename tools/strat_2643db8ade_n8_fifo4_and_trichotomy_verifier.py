#!/usr/bin/env python3
"""Exact rational verifier for STRAT-2643DB8ADE (EYLEM-74860):
- Exact Fraction verification of n=7 and n=8 FIFO_4 witnesses (including strict H1 < H2 < H3 < H4)
- Exact Fraction verification of G_leaf(L) (r=2) and G_{K_4}(L) (r=4) universal FIFO_k plateaus
- Hygiene check of formal/G_leaf_and_G_K4_fifoK_universal_plateau.lean (zero sorry, zero decide)

Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
Package: STRAT-2643DB8ADE | Topic: KONU-4-ONCU-ARGE-VITRIN
"""

from collections import deque
from fractions import Fraction
import json
from pathlib import Path
import re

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


def g_leaf_family(L: int):
    edges = [(0, 1), (0, 2), (0, 3)]
    for i in range(L):
        edges.append((2 + i, 2 + (i + 1) % L))
    return L + 2, edges


def g_k4_family(L: int):
    edges = [(i, j) for i in range(4) for j in range(i + 1, 4)] + [(0, 4), (0, 5)]
    for i in range(L):
        edges.append((4 + i, 4 + (i + 1) % L))
    return L + 4, edges


def verify_all(manifest_path: Path | None = None) -> dict:
    if manifest_path is None:
        manifest_path = REPO_ROOT / "data" / "strat_2643db8ade_n8_numpy_scipy_and_fifo4_witnesses.json"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify exact Fraction witnesses for n=7 and n=8
    for key, w in data["exact_fraction_witnesses"].items():
        nv, ev = parse_g6(w["g6"])
        assert nv == w["n"] and len(ev) == w["m"], f"{key} size mismatch"
        hs = [exact_hitting_time(nv, ev, k, w["u"], w["v"]) for k in range(5)]
        for k in range(5):
            assert hs[k] == Fraction(w[f"H{k}"]), f"{key} H{k} mismatch: {hs[k]}"
        if "H4_minus_H3" in w:
            assert hs[4] - hs[3] == Fraction(w["H4_minus_H3"]) > 0
        if "H4_minus_H1" in w:
            assert hs[4] - hs[1] == Fraction(w["H4_minus_H1"]) > 0
        if key == "n8_top_strict_H1_lt_H2_lt_H3_lt_H4":
            assert hs[1] < hs[2] < hs[3] < hs[4]

    # 2. Verify G_leaf(L) (r=2) and G_{K_4}(L) (r=4) plateaus for L=6,7,8 and k=1..4
    for L in (6, 7, 8):
        nv2, ev2 = g_leaf_family(L)
        h2s = [exact_hitting_time(nv2, ev2, k, 0, 1) for k in (1, 2, 3, 4)]
        assert h2s[0] == Fraction(4 * L + 11, 3)
        assert h2s[1] == h2s[2] == h2s[3] == Fraction(4 * L + 8, 3)

        nv4, ev4 = g_k4_family(L)
        h4s = [exact_hitting_time(nv4, ev4, k, 0, 1) for k in (1, 2, 3, 4)]
        assert h4s[0] == Fraction(136 * L + 757, 205)
        assert h4s[1] == h4s[2] == h4s[3] == Fraction(16 * L + 71, 25)

    # 3. Verify Lean file hygiene (no sorry, no decide, no Mathlib import)
    lean_path = REPO_ROOT / data["lean_verification"]["file"]
    lean_text = lean_path.read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", lean_text, flags=re.S)
    code_only = re.sub(r"--.*", "", code_only)
    assert "sorry" not in code_only, "Found sorry in Lean file"
    assert "decide" not in code_only, "Found decide in Lean file"
    assert "import Mathlib" not in code_only, "Found import Mathlib in pure-Init Lean file"

    return {
        "status": "OK",
        "witnesses_verified": len(data["exact_fraction_witnesses"]),
        "g_leaf_and_g_k4_plateaus_verified_L": [6, 7, 8],
        "lean_hygiene": "PASS",
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
