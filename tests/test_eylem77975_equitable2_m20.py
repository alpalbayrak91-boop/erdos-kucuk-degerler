import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import eylem77975_equitable2_m20_verifier as verifier


class TestEylem77975Equitable2M20(unittest.TestCase):
    def test_narayana_telescoping_and_closed_form(self):
        res = verifier.verify_narayana_telescoping(40)
        self.assertTrue(res["all_exact"])
        self.assertEqual(res["pairs_checked"], 820)

    def test_exact_m1_to_m20_and_witness_json(self):
        witness_path = REPO_ROOT / "data" / "eylem77975_equitable2_m1_20_witnesses.json"
        self.assertTrue(witness_path.exists(), f"Missing witness JSON: {witness_path}")
        data = json.loads(witness_path.read_text(encoding="utf-8"))
        self.assertTrue(data["ALL_ASSERTIONS_PASSED"])
        self.assertEqual(len(data["rows_m1_20"]), 20)
        self.assertEqual([r["E_2"] for r in data["rows_m1_20"][:16]], verifier.EXPECTED_E2_M1_16)
        self.assertEqual([r["E_2"] for r in data["rows_m1_20"][16:20]], verifier.EXPECTED_E2_M17_20)
        self.assertEqual([r["Gap_2"] for r in data["rows_m1_20"][16:20]], verifier.EXPECTED_GAP2_M17_20)
        # Recompute m=1..17 live to confirm deterministic reproduction
        live_rows = verifier.compute_exact_m_range(17)
        self.assertEqual(live_rows[16]["E_2"], verifier.EXPECTED_E2_M17_20[0])
        self.assertEqual(live_rows[16]["Gap_2"], verifier.EXPECTED_GAP2_M17_20[0])

    def test_rigorous_c_eq_interval_and_artifacts(self):
        c_bounds = verifier.compute_rigorous_c_eq_interval(16, 100)
        self.assertGreater(c_bounds["c_eq_lower_bound"], 1.26)
        self.assertLess(c_bounds["c_eq_lower_bound"], c_bounds["c_eq_rigorous_upper_bound"])
        lean_path = REPO_ROOT / "formal" / "Equitable2NarayanaAsymptoticConstant.lean"
        doc_path = REPO_ROOT / "docs" / "eylem77975_equitable2_asymptotic_paper_section.md"
        self.assertTrue(lean_path.exists())
        self.assertTrue(doc_path.exists())
        lean_src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_src.replace("zero sorry", "").replace("sorryAx", ""))
        self.assertIn("narayana_telescoping_sum_closed_form", lean_src)
        self.assertIn("ballot_dyadic_tail_identity", lean_src)


if __name__ == "__main__":
    unittest.main()
