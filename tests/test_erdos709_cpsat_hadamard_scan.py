import json
import unittest
from pathlib import Path

from tools.erdos709_cpsat_hadamard_scan import (
    candidate_splits,
    cp_model,
    distinct_3ap_slopes,
    hadamard_bound_3ap,
    solve_3block_cpsat,
    verify_n17_m337_hall_certificate,
)


class TestErdos709CpsatHadamardScan(unittest.TestCase):
    def test_hadamard_bounds_and_split_counts(self) -> None:
        expected_K = {11: 3174, 12: 7776, 13: 19047, 14: 46656, 15: 114283, 16: 279936}
        expected_splits = {11: 2, 12: 1, 13: 4, 14: 7, 15: 8, 16: 10}
        for m, k_val in expected_K.items():
            self.assertEqual(hadamard_bound_3ap(m), k_val)
            self.assertEqual(len(candidate_splits(m)), expected_splits[m])

    @unittest.skipIf(cp_model is None, "ortools not installed")
    def test_n12_to_n16_all_splits_infeasible_under_hadamard_bound(self) -> None:
        for n in range(12, 17):
            m = n - 1
            K = hadamard_bound_3ap(m)
            for (a, b, c) in candidate_splits(m):
                rec = solve_3block_cpsat(a, b, c, target=n, K=K, mode="hadamard_coord_cpsat")
                self.assertEqual(rec.status, "INFEASIBLE", f"Unexpected feasible at n={n}, split={(a,b,c)}")

    @unittest.skipIf(cp_model is None, "ortools not installed")
    def test_no_overpruning_m15_target15_and_n17_646_witness(self) -> None:
        rec15 = solve_3block_cpsat(5, 4, 6, target=15, K=24, mode="sanity_m15_target15")
        self.assertIn(rec15.status, ("OPTIMAL", "FEASIBLE"))
        self.assertEqual(rec15.verified_slopes, 15)

        rec17 = solve_3block_cpsat(6, 4, 6, target=17, K=16, mode="coord_witness_K16")
        self.assertIn(rec17.status, ("OPTIMAL", "FEASIBLE"))
        self.assertEqual(rec17.verified_slopes, 17)
        self.assertIsNotNone(rec17.witness_X)
        self.assertIsNotNone(rec17.witness_Y)
        self.assertIsNotNone(rec17.witness_Z)
        slopes = distinct_3ap_slopes(rec17.witness_X, rec17.witness_Y, rec17.witness_Z)
        self.assertEqual(len(slopes), 17)

    def test_n17_m337_hall_certificate(self) -> None:
        cert = verify_n17_m337_hall_certificate()
        self.assertEqual(cert["n"], 17)
        self.assertEqual(cert["M"], 337)
        self.assertEqual(cert["target_multiples_count"], 16)
        self.assertTrue(cert["hall_violated"])
        self.assertTrue(cert["implies_f17_ge_4"])

    def test_saved_results_artifacts_consistent(self) -> None:
        res_dir = Path(__file__).resolve().parent.parent / "results" / "erdos709_cpsat"
        json_path = res_dir / "cpsat_scan_results.json"
        log_path = res_dir / "cpsat_scan_log.txt"
        md_path = res_dir / "RESULTS_TABLE.md"
        self.assertTrue(json_path.exists())
        self.assertTrue(log_path.exists())
        self.assertTrue(md_path.exists())
        data = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(data["threshold_3block_3ap"], 17)
        self.assertEqual(data["unique_n17_split"], [6, 4, 6])
        self.assertEqual(len(data["hadamard_scan_records"]), 22)
        self.assertTrue(all(r["status"] == "INFEASIBLE" for r in data["hadamard_scan_records"]))
        for p in (json_path, log_path, md_path):
            self.assertNotIn(b"$", p.read_bytes())


if __name__ == "__main__":
    unittest.main()
