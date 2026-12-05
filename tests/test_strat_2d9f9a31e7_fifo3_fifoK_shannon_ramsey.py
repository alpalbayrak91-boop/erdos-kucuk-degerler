"""Unit tests for STRAT-2D9F9A31E7 (n=3..8 FIFO_3 census, G_tri(L) FIFO_4/FIFO_k, Shannon C7^5, Ramsey R(3,10))."""

from collections import deque
import csv
from fractions import Fraction
import json
from pathlib import Path
import unittest


REPO_ROOT = Path(__file__).resolve().parents[1]


def parse_g6(g6: str):
    n = ord(g6[0]) - 63
    edges = []
    bit_idx = 0
    cur = 0
    pos = 1
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                cur = ord(g6[pos]) - 63
                pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur >> bit_idx) & 1:
                edges.append((i, j))
    return n, edges


def exact_linear_solve(matrix, rhs):
    n = len(rhs)
    aug = [[Fraction(matrix[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular system")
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
    adj = {i: [] for i in range(n_nodes)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in adj:
        adj[i].sort()
    states = [(start, ())]
    idx = {(start, ()): 0}
    q = deque([(start, ())])
    while q:
        x, tabu = q.popleft()
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        nt = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            nst = (y, nt)
            if nst not in idx:
                idx[nst] = len(states)
                states.append(nst)
                q.append(nst)
    m = len(states)
    mat = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    rhs = [Fraction(1) for _ in range(m)]
    for si, (x, tabu) in enumerate(states):
        allowed = [y for y in adj[x] if y not in tabu] or adj[x]
        prob = Fraction(1, len(allowed))
        nt = (tabu + (x,))[-k_memory:]
        for y in allowed:
            if y == target:
                continue
            mat[si][idx[(y, nt)]] -= prob
    return exact_linear_solve(mat, rhs)[0]


def g_tri_family(L: int):
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4)]
    for i in range(L):
        edges.append((3 + i, 3 + (i + 1) % L))
    return L + 3, edges


class TestStrat2D9F9A31E7(unittest.TestCase):
    def test_n8_fifo3_manifest_and_exact_witnesses(self):
        manifest = json.loads((REPO_ROOT / "data/strat_2d9f9a31e7_n8_fifo3_and_fifo4_manifest.json").read_text())
        self.assertEqual(manifest["package"], "STRAT-2D9F9A31E7")
        n8 = manifest["n3_to_n8_exhaustive_fifo3_census"][-1]
        self.assertEqual(n8["connected"], 11117)
        self.assertEqual(n8["trapped"], 0)
        self.assertEqual(n8["H3_gt_H2_all"], 1295)
        self.assertEqual(n8["H3_gt_H1_bi"], 13)
        # Re-verify top H3>H2 all witness (G?`@F_, 7->3) with exact Fraction
        nv, ev = parse_g6("G?`@F_")
        self.assertEqual(exact_hitting_time(nv, ev, 2, 7, 3), Fraction(10))
        self.assertEqual(exact_hitting_time(nv, ev, 3, 7, 3), Fraction(49, 4))

    def test_g_tri_fifo4_wrapping_and_plateau(self):
        nv5, ev5 = g_tri_family(5)
        self.assertEqual(exact_hitting_time(nv5, ev5, 4, 0, 1), Fraction(787, 122))
        for L in (6, 7, 8):
            nv, ev = g_tri_family(L)
            self.assertEqual(exact_hitting_time(nv, ev, 4, 0, 1), Fraction(24 * L + 73, 28))

    def test_csv_and_lean_draft_exist(self):
        csv_path = REPO_ROOT / "data/n8_connected_11117_g_tri_fifo3_top_witnesses.csv"
        rows = list(csv.DictReader(csv_path.open()))
        self.assertEqual(len(rows), 39)
        self.assertEqual(rows[0]["g6"], "GCQ`eo")
        lean_text = (REPO_ROOT / "formal/G_tri_L_fifoK_universal_plateau_draft.lean").read_text()
        self.assertIn("fifok_g_tri_universal_plateau_unique", lean_text)
        self.assertNotIn("sorry", lean_text.split("namespace")[1])

    def test_shannon_and_ramsey_jsons(self):
        sh = json.loads((REPO_ROOT / "data/strat_2d9f9a31e7_shannon_c7_5_search.json").read_text())
        self.assertEqual(sh["optimal_local_maximality_slices"], 15)
        self.assertEqual(sh["best_size_found"], 367)
        rm = json.loads((REPO_ROOT / "data/strat_2d9f9a31e7_ramsey_r3_10_search.json").read_text())
        self.assertEqual(rm["d20_anticirculant_exhaustive_certificate"]["canonical_graphs_tested"], 53577)
        self.assertEqual(rm["d20_anticirculant_exhaustive_certificate"]["witnesses_found"], 0)
        self.assertEqual(rm["tabu_sa_n40_probe"]["triangles"], 0)


if __name__ == "__main__":
    unittest.main()
