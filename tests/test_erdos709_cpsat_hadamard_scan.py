import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import erdos709_cpsat_hadamard_scan as mod


class TestErdos709CpSatHadamardScan(unittest.TestCase):
    def test_hadamard_bounds_and_candidate_splits(self) -> None:
        expected_H = {11: 3174, 12: 7776, 13: 19047, 14: 46656, 15: 114283, 16: 279936}
        expected_counts = {11: 2, 12: 1, 13: 4, 14: 7, 15: 8, 16: 10}
        for m, h_val in expected_H.items():
            self.assertEqual(mod.hadamard_bound(m), h_val)
            self.assertEqual(len(mod.candidate_splits(m)), expected_counts[m])

    def test_n17_witness_and_m337_hall_collapse(self) -> None:
        X = [0, 2, 6, 8, 14, 16]
        Y = [4, 7, 8, 11]
        Z = [0, 2, 6, 8, 14, 16]
        slopes = mod.distinct_3ap_slopes(X, Y, Z)
        self.assertEqual(slopes, list(range(-8, 9)))
        self.assertEqual(len(slopes), 17)

        w337 = mod.verify_n17_m337_erdos709_witness()
        self.assertEqual(w337["n"], 17)
        self.assertEqual(w337["M"], 337)
        self.assertEqual(w337["target_multiples_count"], 16)
        self.assertTrue(w337["hall_violated"])

    def test_saved_results_artifacts_integrity(self) -> None:
        rdir = ROOT / "results" / "erdos709_cpsat"
        summary_path = rdir / "summary.json"
        log_path = rdir / "solver_log.txt"
        md_path = rdir / "RESULTS.md"
        for p in (summary_path, log_path, md_path):
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            self.assertEqual(p.read_bytes().count(36), 0, f"Forbidden byte-36 in {p}")

        data = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(data["threshold_3block_min_n_f_ge_4"], 17)
        self.assertTrue(data["all_n12_to_n16_infeasible"])
        self.assertTrue(data["n17_witness_verified"])
        n12_16_splits = [r for r in data["all_split_results"] if 12 <= r["n"] <= 16]
        self.assertEqual(len(n12_16_splits), 22)
        self.assertTrue(all(r["status"] == "INFEASIBLE" for r in n12_16_splits))

    def test_live_cpsat_spot_check_if_available(self) -> None:
        if not mod.HAS_ORTOOLS:
            self.skipTest("ortools not installed in this runtime")
        res12, _ = mod.solve_split_cpsat(4, 3, 4, 12, mod.hadamard_bound(11), time_limit=10.0)
        self.assertEqual(res12.status, "INFEASIBLE")
        res13, _ = mod.solve_split_cpsat(4, 4, 4, 13, mod.hadamard_bound(12), time_limit=10.0)
        self.assertEqual(res13.status, "INFEASIBLE")


if __name__ == "__main__":
    unittest.main()
