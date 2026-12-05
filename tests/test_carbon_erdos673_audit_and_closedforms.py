import re
import unittest
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.carbon_erdos673_audit_and_closedforms_verifier import (
    EXPECTED_S1_NUMERATORS_60,
    EXPECTED_S2_DENOMINATORS_60,
    EXPECTED_S3_SOLUTIONS_10M,
    exact_G,
    verify_closed_forms_and_audit_refutations,
    verify_hcn_record_coincidence,
    verify_s1_s2_60,
    verify_s3_candidates_and_scan_100k,
    verify_tao_bounds,
)


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--.*", "", no_block)


class TestCarbonErdos673AuditAndClosedForms(unittest.TestCase):
    def test_tao_bounds_up_to_600(self) -> None:
        res = verify_tao_bounds(600)
        self.assertGreater(res["checked_pairs"], 1500)
        self.assertGreater(res["sharp_equalities"], 100)

    def test_s1_s2_exact_60(self) -> None:
        s1, s2 = verify_s1_s2_60()
        self.assertEqual(len(s1), 60)
        self.assertEqual(len(s2), 60)
        self.assertEqual(s1, EXPECTED_S1_NUMERATORS_60)
        self.assertEqual(s2, EXPECTED_S2_DENOMINATORS_60)

    def test_s3_100k_and_34_terms_10m(self) -> None:
        res = verify_s3_candidates_and_scan_100k()
        self.assertEqual(res["verified_100k_count"], 21)
        self.assertEqual(res["verified_10m_count"], 34)
        self.assertEqual(res["four_prime_witness"], {"n": 6770688, "G": 89})
        self.assertEqual(len(EXPECTED_S3_SOLUTIONS_10M), 34)

    def test_closed_forms_and_two_neon_refutations(self) -> None:
        res = verify_closed_forms_and_audit_refutations()
        self.assertEqual(exact_G(27), Fraction(1, 1))
        self.assertNotEqual(exact_G(27), Fraction(2, 1))
        self.assertEqual(res["even_exp_witness"]["n"], 39_062_500)
        self.assertEqual(res["even_exp_witness"]["G"], 19)
        self.assertEqual(res["even_exp_witness"]["b_plus_1_mod_q"], 1)
        self.assertEqual(
            res["family3_integer_hits_b_le_40"],
            [(9, 13), (21, 30), (33, 47)],
        )

    def test_hcn_coincidence_up_to_25000(self) -> None:
        res = verify_hcn_record_coincidence(25_000)
        self.assertEqual(res["record_count"], 23)
        self.assertEqual(res["records"][:10], [1, 2, 4, 6, 12, 24, 36, 48, 60, 120])

    def test_lean_and_patch_artifacts_invariants(self) -> None:
        lean_path = ROOT / "formal" / "Erdos673InlineAndClosedForms.lean"
        patch_inline = ROOT / "formal_conjectures_patches" / "erdos_673_tao_inline_under50.patch"
        patch_link = ROOT / "formal_conjectures_patches" / "erdos_673_tao_formal_proof_link.patch"
        self.assertTrue(lean_path.is_file())
        self.assertTrue(patch_inline.is_file())
        self.assertTrue(patch_link.is_file())

        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_txt)
        self.assertNotIn(chr(36), patch_inline.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), patch_link.read_text(encoding="utf-8"))

        code_only = _strip_lean_comments(lean_txt)
        self.assertNotIn("sorry", code_only)
        self.assertNotIn("native_decide", code_only)
        self.assertNotRegex(code_only, r"\bdecide\b")

        lines = lean_txt.splitlines()
        start = next(i for i, l in enumerate(lines) if l.startswith("theorem erdos_673.variants.tao"))
        end = next(i for i in range(start, len(lines)) if lines[i] == "")
        self.assertLessEqual(end - start, 49)


if __name__ == "__main__":
    unittest.main()
