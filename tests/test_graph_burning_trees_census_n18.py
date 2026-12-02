import unittest
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from graph_burning_trees_census_n18 import (
    A000055_EXACT,
    burning_number_bfs_reference,
    burning_number_fast,
    gen_rooted_trees,
    gen_unlabeled_trees_adj,
    make_path_adj,
    make_symmetric_spider_adj,
    run_census,
    tree_burning_broadcast_operator,
)


class TestGraphBurningTreesCensus(unittest.TestCase):
    def test_dual_solver_agreement_n1_to_n11(self):
        dp = gen_rooted_trees(6)
        checked = 0
        for n in range(1, 12):
            cnt = 0
            for adj in gen_unlabeled_trees_adj(n, dp):
                self.assertEqual(burning_number_fast(adj), burning_number_bfs_reference(adj))
                cnt += 1
                checked += 1
            self.assertEqual(cnt, A000055_EXACT[n])
        self.assertEqual(checked, 436)

    def test_b2_invariant_and_known_prefix(self):
        rows = run_census(13)
        for row in rows:
            if row["n"] >= 4:
                self.assertEqual(row["b2"], 2)
        self.assertEqual([r["b3"] for r in rows[4:]], [1, 4, 9, 21, 45, 102, 220, 459, 884])
        self.assertEqual([r["b4"] for r in rows[9:]], [2, 13, 90, 415])
        self.assertEqual([r["sum_b"] for r in rows], [1, 2, 2, 4, 7, 16, 31, 67, 139, 318, 716, 1741, 4316])

    def test_extremal_spiders_and_paths(self):
        for k in (2, 3, 4):
            n = k * k + 1
            p_res = tree_burning_broadcast_operator(make_path_adj(n))
            s_res = tree_burning_broadcast_operator(make_symmetric_spider_adj(k))
            self.assertEqual(p_res["burning_number"], k + 1)
            self.assertEqual(s_res["burning_number"], k + 1)
            self.assertTrue(p_res["is_extremal"])
            self.assertTrue(s_res["is_extremal"])
            self.assertTrue(p_res["conjecture_holds"])
            self.assertTrue(s_res["conjecture_holds"])


if __name__ == "__main__":
    unittest.main()
