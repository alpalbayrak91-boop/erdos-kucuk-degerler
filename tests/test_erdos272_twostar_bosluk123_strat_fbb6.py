import hashlib
import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
MANIFEST_PATH = REPO_ROOT / "data" / "erdos272_twostar_bosluk123_strat_fbb6_evidence.json"


class TestErdos272TwoStarBosluk123StratFbb6(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))

    def test_lean_files_exist_and_sha256_match(self):
        self.assertEqual(len(self.manifest["lean_files"]), 3)
        for entry in self.manifest["lean_files"]:
            path = REPO_ROOT / entry["path"]
            self.assertTrue(path.exists(), f"Missing Lean file: {path}")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            self.assertEqual(digest, entry["sha256"], f"SHA-256 mismatch for {entry['path']}")
            self.assertEqual(entry["exit_code"], 0)
            content = path.read_text(encoding="utf-8")
            self.assertNotIn("native_decide", content)
            self.assertNotIn("\nsorry\n", content)

    def test_bosluk1_exact_sequence_and_zero_violations(self):
        b1 = self.manifest["bosluk1_exact_max_n4_to_n16"]
        self.assertEqual(len(b1["N"]), 13)
        self.assertEqual(b1["max_C_star_ab"], [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6])
        self.assertEqual(b1["divisor_pair_bound_violations_n4_to_n16"], 0)

    def test_global_twostar_n12_and_cpsat_infeasible(self):
        bb = self.manifest["global_twostar_exact_bb_n7_to_n12"]
        self.assertEqual(bb["12"]["symmetry_pairs"], 36)
        self.assertEqual(bb["12"]["target_ge"], 68)
        self.assertEqual(bb["12"]["status"], "INFEASIBLE")
        cp = self.manifest["cpsat_cross_check_ortools_9_14_6206"]
        self.assertTrue(cp["7"]["all_infeasible"])
        self.assertTrue(cp["8"]["all_infeasible"])


if __name__ == "__main__":
    unittest.main()
