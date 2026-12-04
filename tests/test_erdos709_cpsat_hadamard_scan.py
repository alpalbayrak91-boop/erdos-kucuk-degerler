import json
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import erdos709_cpsat_hadamard_scan as mod


class TestErdos709CpsatHadamardScan(unittest.TestCase):
    def test_hadamard_bounds_values(self):
        self.assertEqual(mod.hadamard_bound(11), 3174)
        self.assertEqual(mod.hadamard_bound(12), 7776)
        self.assertEqual(mod.hadamard_bound(13), 19047)
        self.assertEqual(mod.hadamard_bound(14), 46656)
        self.assertEqual(mod.hadamard_bound(15), 114283)
        self.assertEqual(mod.hadamard_bound(16), 279936)

    def test_split_enumeration_counts(self):
        counts = {n: len(mod.enumerate_nontrivial_splits(n - 1, n)[0]) for n in range(12, 17)}
        self.assertEqual(counts, {12: 2, 13: 1, 14: 4, 15: 7, 16: 8})
        self.assertEqual(sum(counts.values()), 22)

    @unittest.skipUnless(mod.cp_model is not None, "ortools not installed in this environment")
    def test_n12_n13_infeasible_cpsat(self):
        for n in (12, 13):
            m = n - 1
            H = mod.hadamard_bound(m)
            splits, _ = mod.enumerate_nontrivial_splits(m, n)
            for (a, b, c) in splits:
                rec_h = mod.solve_pure_3ap_split_cpsat(a, b, c, n, H, combinatorial_boxless=False, time_limit=10.0)
                rec_b = mod.solve_pure_3ap_split_cpsat(a, b, c, n, H, combinatorial_boxless=True, time_limit=10.0)
                self.assertEqual(rec_h.status, "INFEASIBLE")
                self.assertEqual(rec_b.status, "INFEASIBLE")

    def test_n17_crt_hall_collapse_witnesses(self):
        w337 = mod.verify_crt_hall_collapse(
            [257 + 5 * t for t in range(17)],
            717579670743292075107236244933646158,
            k=3,
        )
        self.assertTrue(w337["hall_violated"])
        self.assertEqual(w337["num_multiples"], 16)
        self.assertEqual(w337["block_sizes"], [6, 4, 6])

        w394 = mod.verify_crt_hall_collapse(
            [334, 337, 346, 349, 352, 355, 358, 361, 364, 367, 370, 373, 376, 379, 382, 391, 394],
            1012351596301072487250154735415074366033,
            k=3,
        )
        self.assertTrue(w394["hall_violated"])
        self.assertEqual(w394["num_multiples"], 16)
        self.assertEqual(w394["block_sizes"], [6, 4, 6])

    def test_results_json_artifact_if_present(self):
        res_path = REPO_ROOT / "results" / "erdos709_cpsat" / "cpsat_results_n12_17.json"
        self.assertTrue(res_path.exists())
        data = json.loads(res_path.read_text(encoding="utf-8"))
        self.assertEqual(data["pure_3ap_threshold_n_star"], 17)
        for row in data["summary_n12_to_n16"]:
            self.assertTrue(row["all_hadamard_infeasible"])
            self.assertTrue(row["all_boxless_infeasible"])


if __name__ == "__main__":
    unittest.main()
