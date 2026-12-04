import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from bootstrap_percolation_trees_n18_exact import (  # noqa: E402
    build_extremal_centipede_adj,
    max_bootstrap_time_dp,
    max_bootstrap_time_exact,
    verify_saved_n3_18_dataset,
)


class TestBootstrapPercolationTreesEylem69025N18(unittest.TestCase):
    def test_n3_18_dataset_integrity_and_parity_with_n3_15(self):
        d18 = verify_saved_n3_18_dataset(ROOT / "data")
        p15 = ROOT / "data" / "bootstrap_percolation_trees_eylem69025.json"
        if p15.exists():
            d15 = json.loads(p15.read_text(encoding="utf-8"))
            by18 = {r["n"]: r for r in d18["rows"]}
            for r15 in d15["rows"]:
                n = r15["n"]
                r18 = by18[n]
                self.assertEqual(r18["num_trees_A000055"], r15["num_trees_A000055"])
                self.assertEqual(r18["bruteforce_max_M"], r15["bruteforce_max_M"])
                self.assertEqual(r18["extremal_tree_count_E"], r15["extremal_tree_count_E"])
                self.assertEqual(r18["total_internal_subsets_scanned"], r15["total_internal_subsets_scanned"])
                self.assertEqual(r18["percolating_subsets_count"], r15["percolating_subsets_count"])
                self.assertEqual(r18["distribution"], r15["distribution"])
        self.assertEqual(d18["total_trees_n_16_18_new"], 191816)
        self.assertEqual(d18["total_subsets_scanned"], 198493648)
        self.assertEqual(d18["total_mismatches"], 0)

    def test_extremal_centipede_sharpness_n3_to_16(self):
        for n in range(3, 17):
            adj = build_extremal_centipede_adj(n)
            self.assertEqual(len(adj), n)
            expected = (n - 1) // 2
            self.assertEqual(max_bootstrap_time_dp(adj), expected)
            if n <= 14:
                t_ex, _, _ = max_bootstrap_time_exact(adj)
                self.assertEqual(t_ex, expected)

    def test_lean_internal_and_extremal_proof_present(self):
        lean_path = ROOT / "formal" / "BootstrapPercolationTreesInternalAndExtremal.lean"
        self.assertTrue(lean_path.exists(), f"Missing {lean_path}")
        src = lean_path.read_text(encoding="utf-8")
        self.assertIn("theorem bruteForceInternal_eq_bruteForceUpper", src)
        self.assertIn("theorem dp_eq_bruteforce_internal", src)
        self.assertIn("theorem exact_extremal_M_trees", src)
        self.assertNotIn("sorry", src)
        self.assertNotIn("axiom ", src)

    def test_colab_notebook_valid(self):
        nb_path = ROOT / "notebooks" / "colab_bootstrap_percolation_trees_eylem69025.ipynb"
        self.assertTrue(nb_path.exists(), f"Missing {nb_path}")
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        joined = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
        self.assertIn("fopenmp", joined)
        self.assertIn("max_bootstrap_time_exact", joined)


if __name__ == "__main__":
    unittest.main()
