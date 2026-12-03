import json
import unittest
from pathlib import Path

from tools.erdos272_eylem64949_h4_milp_and_witness_verifier import (
    audit_single_comp_delta2_c5,
    verify_certificate,
    verify_family_from_z,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_PATH = REPO_ROOT / "data" / "erdos272_eylem64949_h4_verified_witnesses.json"
DOC_PATH = REPO_ROOT / "docs" / "erdos272_eylem64949_bosluk_h4_1_h4_2_closure.md"


class TestErdos272Eylem64949H4Closure(unittest.TestCase):
    def test_certificate_and_doc_exist(self) -> None:
        self.assertTrue(CERT_PATH.is_file())
        self.assertTrue(DOC_PATH.is_file())
        doc_text = DOC_PATH.read_text(encoding="utf-8")
        self.assertNotIn("$", doc_text)
        self.assertIn("BOSLUK-H4-1", doc_text)
        self.assertIn("BOSLUK-H4-2", doc_text)
        self.assertIn("Lemma 1", doc_text)
        self.assertIn("Lemma 6", doc_text)

    def test_n25_c5_counterexample_exact(self) -> None:
        data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
        n25 = data["bosluk_h4_1_n25_c5_counterexample"]
        res = verify_family_from_z(12, 12, set(n25["C_shifted"]), n25["Z_shifted"])
        self.assertEqual(res["G_size"], 298)
        self.assertEqual(res["choose_N_2"], 300)
        self.assertEqual(res["deficit"], 2)
        self.assertEqual(res["Z_minus_R"], 13)
        self.assertEqual(res["verified_pairs"], 44253)

    def test_n33_global_milp_witness_and_metadata(self) -> None:
        out = verify_certificate(CERT_PATH)
        self.assertEqual(out["n33_witness"]["G_size"], 524)
        self.assertEqual(out["n33_witness"]["deficit"], 4)
        self.assertEqual(out["n33_witness"]["Z_minus_R"], 11)
        self.assertEqual(out["n33_witness"]["verified_pairs"], 137026)
        self.assertEqual(out["delta2_audit"]["total_delta2_configs_tested"], 46)
        self.assertEqual(out["delta2_audit"]["unblocked_under_lemma2_closure"], 0)

    def test_single_comp_delta2_audit(self) -> None:
        audit = audit_single_comp_delta2_c5()
        self.assertEqual(audit["total_delta2_configs_tested"], 46)
        self.assertEqual(audit["unblocked_under_lemma2_closure"], 0)


if __name__ == "__main__":
    unittest.main()
