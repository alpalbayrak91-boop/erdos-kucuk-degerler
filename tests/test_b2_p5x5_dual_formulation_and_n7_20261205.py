import ast
import json
import unittest
from pathlib import Path


def _grid_adj(rows: int, cols: int):
    n = rows * cols
    adj = [[] for _ in range(n)]
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols:
                    adj[u].append(nr * cols + nc)
    return n, adj


def sim_bitmask(rows: int, cols: int, round_seeds):
    n, adj = _grid_adj(rows, cols)
    burned = 0
    full = (1 << n) - 1
    used = 0
    t = 0
    while burned != full:
        t += 1
        nxt = burned
        if t > 1:
            for v in range(n):
                if not ((burned >> v) & 1):
                    if sum(1 for u in adj[v] if (burned >> u) & 1) >= 2:
                        nxt |= 1 << v
        if t - 1 < len(round_seeds) and round_seeds[t - 1] is not None:
            r, c = round_seeds[t - 1]
            nxt |= 1 << (r * cols + c)
            used += 1
        if nxt == burned and t > len(round_seeds):
            return -1, used
        burned = nxt
        if t > n + 5:
            return -1, used
    return t, used


def sim_2d(rows: int, cols: int, round_seeds):
    grid = [[False] * cols for _ in range(rows)]
    total = rows * cols
    used = 0
    t = 0
    while sum(grid[r][c] for r in range(rows) for c in range(cols)) < total:
        t += 1
        nxt = [row[:] for row in grid]
        if t > 1:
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
        if t - 1 < len(round_seeds) and round_seeds[t - 1] is not None:
            sr, sc = round_seeds[t - 1]
            nxt[sr][sc] = True
            used += 1
        if nxt == grid and t > len(round_seeds):
            return -1, used
        grid = nxt
        if t > total + 5:
            return -1, used
    return t, used


class TestB2P5x5DualFormulationAndN7(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(__file__).resolve().parent.parent
        cls.data = json.loads(
            (cls.root / "results" / "b2_p5x5_dual_formulation_and_n7_20261205.json").read_text(encoding="utf-8")
        )
        cls.nb = json.loads(
            (cls.root / "notebooks" / "p5xp5-b2-sat.ipynb").read_text(encoding="utf-8")
        )

    def test_p5x5_dual_formulation_agreement(self):
        self.assertEqual(self.data["exact_b2_p5x5"], 8)
        self.assertTrue(self.data["dual_formulation_agreement"])
        runs = self.data["p5x5_dual_formulation_comparison"]["cpsat_runs"]

        f1_t7 = [r for r in runs if r["formulation"] == "F1_adjacency_matrix" and r["T"] == 7]
        f2_t7 = [r for r in runs if r["formulation"] == "F2_directed_2edge_cover" and r["T"] == 7]
        self.assertEqual(len(f1_t7), 2)
        self.assertEqual(len(f2_t7), 2)
        for r in f1_t7 + f2_t7:
            self.assertEqual(r["status"], "INFEASIBLE")

        t8_runs = [r for r in runs if r["T"] == 8]
        self.assertEqual(len(t8_runs), 4)
        for r in t8_runs:
            self.assertIn(r["status"], ("OPTIMAL", "FEASIBLE"))
            bm = list(sim_bitmask(5, 5, r["round_seeds"]))
            arr = list(sim_2d(5, 5, r["round_seeds"]))
            self.assertEqual(bm, [8, r["seeds_count"]])
            self.assertEqual(arr, [8, r["seeds_count"]])
            if r["formulation"] == "F2_directed_2edge_cover":
                self.assertEqual(r["active_propagation_edges_count"], 2 * (25 - r["seeds_count"]))

    def test_new_n7_column_exact_witnesses(self):
        col = self.data["new_exact_column_n7"]
        self.assertEqual(col["sequence_b2_Pm_x_P7_m1_to_6"], [5, 6, 7, 8, 9, 10])
        for m, expected in enumerate([5, 6, 7, 8, 9, 10], start=1):
            entry = col["entries"][f"{m}x7"]
            self.assertEqual(entry["exact_b2"], expected)
            self.assertEqual(entry["lower_bound_unsat"]["status"], "UNSAT")
            self.assertEqual(entry["lower_bound_unsat"]["T"], expected - 1)
            sat = entry["upper_bound_sat"]
            self.assertEqual(sat["status"], "SAT")
            self.assertEqual(sat["T"], expected)
            self.assertEqual(list(sim_bitmask(m, 7, sat["round_seeds"])), [expected, sat["seeds_count"]])
            self.assertEqual(list(sim_2d(m, 7, sat["round_seeds"])), [expected, sat["seeds_count"]])

    def test_p7x7_upper_bound_witness(self):
        ub = self.data["p7x7_upper_bound"]
        self.assertEqual(ub["upper_bound_T"], 11)
        self.assertEqual(list(sim_bitmask(7, 7, ub["round_seeds"])), [11, ub["seeds_count"]])
        self.assertEqual(list(sim_2d(7, 7, ub["round_seeds"])), [11, ub["seeds_count"]])

    def test_colab_notebook_valid_python_syntax(self):
        self.assertEqual(self.nb["nbformat"], 4)
        self.assertEqual(self.nb["metadata"]["colab"]["name"], "p5xp5-b2-sat.ipynb")
        code_cells = [c for c in self.nb["cells"] if c["cell_type"] == "code"]
        self.assertGreaterEqual(len(code_cells), 4)
        for cell in code_cells:
            lines = [ln for ln in cell["source"] if not ln.lstrip().startswith("!")]
            ast.parse("".join(lines))


if __name__ == "__main__":
    unittest.main()
