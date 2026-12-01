import unittest
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import erdos97_danzer_certificates as mod


class TestErdos97DanzerCertificates(unittest.TestCase):
    def test_exact_certificates(self):
        res = mod.verify_exact_certificates()
        self.assertEqual(res["vertex_count"], 9)
        self.assertTrue(res["all_distinct"])
        self.assertTrue(res["all_separating_strictly_positive"])
        self.assertTrue(res["all_equidistant_triples_exact"])

    def test_decimal50_independent(self):
        res = mod.verify_decimal_independent()
        self.assertEqual(res["ccw_strictly_positive_count"], 9)
        self.assertTrue(res["dist_err_lt_1e45"])

    def test_lean_file_present_and_clean(self):
        lean_path = REPO_ROOT / "formal" / "Erdos97VariantsThreeEquidistant.lean"
        self.assertTrue(lean_path.exists())
        text = lean_path.read_text(encoding="utf-8")
        self.assertIn("theorem erdos_97.variants.three_equidistant", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("admit", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("axiom ", text)


if __name__ == "__main__":
    unittest.main()
