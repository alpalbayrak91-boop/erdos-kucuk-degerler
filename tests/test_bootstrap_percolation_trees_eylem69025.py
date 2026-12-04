import json
import unittest
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from bootstrap_percolation_trees_eylem69025 import (  # noqa: E402
    A000055,
    all_unlabeled_trees,
    max_bootstrap_time_dp,
    max_bootstrap_time_exact,
    scan_range,
)


class TestBootstrapPercolationTreesEylem69025(unittest.TestCase):
    def test_dp_eq_bruteforce_n10_to_13(self):
        """Verify exact equivalence between O(n) DP and 2^{|V_int|} brute-force for n=10..13 (2,193 trees)."""
        res = scan_range(10, 13)
        self.assertEqual(res["total_trees_n_10_13"], 2193)
        self.assertEqual(res["total_mismatches"], 0)
        expected_max = {10: 4, 11: 5, 12: 5, 13: 6}
        expected_e = {10: 5, 11: 1, 12: 6, 13: 1}
        for row in res["rows"]:
            n = row["n"]
            self.assertEqual(row["num_trees_A000055"], A000055[n])
            self.assertEqual(row["dp_vs_bruteforce_mismatches"], 0)
            self.assertEqual(row["bruteforce_max_M"], expected_max[n])
            self.assertEqual(row["extremal_tree_count_E"], expected_e[n])

    def test_saved_json_n3_to_15_integrity(self):
        """Verify saved JSON covers n=3..15 (13,186 trees, 12,201 for n>=13) with 0 mismatches."""
        data_path = ROOT / "data" / "bootstrap_percolation_trees_eylem69025.json"
        self.assertTrue(data_path.exists(), f"Missing {data_path}")
        data = json.loads(data_path.read_text(encoding="utf-8"))
        self.assertEqual(data["eylem_id"], 69025)
        self.assertEqual(data["n_range"], [3, 15])
        self.assertEqual(data["total_trees_verified"], 13186)
        self.assertEqual(data["total_trees_n_ge_13"], 12201)
        self.assertEqual(data["total_trees_n_10_13"], 2193)
        self.assertEqual(data["total_mismatches"], 0)
        by_n = {row["n"]: row for row in data["rows"]}
        for n in (13, 14, 15):
            self.assertIn(n, by_n)
            self.assertEqual(by_n[n]["num_trees_A000055"], A000055[n])
            self.assertEqual(by_n[n]["bruteforce_max_M"], (n - 1) // 2)
            self.assertEqual(by_n[n]["dp_vs_bruteforce_mismatches"], 0)

    def test_lean_file_present_and_sorry_free(self):
        """Verify Lean 4 formal proof file exists, contains dp_eq_bruteforce_upper, and has no sorry/axiom."""
        lean_path = ROOT / "formal" / "BootstrapPercolationTreesDpEquiv.lean"
        self.assertTrue(lean_path.exists(), f"Missing {lean_path}")
        src = lean_path.read_text(encoding="utf-8")
        self.assertIn("theorem dp_eq_bruteforce_upper", src)
        self.assertIn("theorem dp_eq_bruteforce_all_trees", src)
        self.assertIn("theorem bruteforce_extremal_upper_bound", src)
        self.assertNotIn("sorry", src)
        self.assertNotIn("axiom ", src)


if __name__ == "__main__":
    unittest.main()
