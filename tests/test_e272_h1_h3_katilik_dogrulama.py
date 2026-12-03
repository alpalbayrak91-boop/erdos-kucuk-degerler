"""Erdos 272 Hedef H1 ve H3 (IS-E272-B) katilik dogrulama birim testleri."""

from pathlib import Path
import unittest

from e272.kod.h1_h3_katilik_dogrulama import (
    check_bad_pairs_lemma,
    verify_h1_steps_on_dataset,
)


class TestE272H1H3KatilikDogrulama(unittest.TestCase):
    def test_step1_bad_pairs_lemma(self) -> None:
        res = check_bad_pairs_lemma(8)
        self.assertEqual(res["min_bad_pairs_size5"], 2)
        self.assertEqual(res["positive_non_ap_4sets_with_1_bad_pair"], [(0, 1, 2, 4)])

    def test_steps2_to_5_on_enumerated_dataset(self) -> None:
        report = verify_h1_steps_on_dataset()
        self.assertEqual(report["prop_r_cases"], 2793)
        self.assertEqual(report["step2_u_inter_hmax_violations"], 0)
        self.assertEqual(report["step3_slack_identity_violations"], 0)
        self.assertEqual(report["step4_sd_k_occ_violations"], 0)
        self.assertEqual(report["step5_k_occ_exceeds_core_vacant"], 0)
        self.assertEqual(report["star_star_violations"], 0)
        self.assertEqual(report["budget_str"], "0.0000 USD")

    def test_zero_dollar_char_hygiene(self) -> None:
        root = Path(__file__).resolve().parent.parent
        for rel in (
            "e272/kod/h1_h3_katilik_dogrulama.py",
            "e272/teslim/H1_keremp309_20261203-1552.md",
            "tests/test_e272_h1_h3_katilik_dogrulama.py",
        ):
            text = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)


if __name__ == "__main__":
    unittest.main()
