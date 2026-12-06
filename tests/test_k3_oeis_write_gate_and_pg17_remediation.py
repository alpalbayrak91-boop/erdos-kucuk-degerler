#!/usr/bin/env python3
"""Unit tests for KONU-3 OEIS write-gate & PG17 remediation verifier."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import k3_oeis_write_gate_and_pg17_remediation as wg  # noqa: E402


class TestK3OeisWriteGateAndPg17Remediation(unittest.TestCase):
    def test_zero_ast_assert_and_zero_dollar_char(self) -> None:
        src_path = ROOT / "tools" / "k3_oeis_write_gate_and_pg17_remediation.py"
        src = src_path.read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)
        self.assertNotIn(chr(36), src)

    def test_canonical_actor_extraction(self) -> None:
        self.assertEqual(wg.extract_canonical_actor("v.eira.8897+coi@googlemail.com"), "veira8897")
        self.assertEqual(wg.extract_canonical_actor("KOTA-K3-alpess758-202612051950", "Gemini"), "alpess758")
        self.assertEqual(wg.extract_canonical_actor("SAAT-alpeinstein2-202612050650"), "alpeinstein2018")
        self.assertEqual(
            wg.extract_canonical_actor(
                "FLEX-202612051720-DBC767",
                "Gemini (veira8897, COI=0 vs uretici hortazork@gmail.com)",
            ),
            "veira8897",
        )

    def test_rejects_self_review_and_gmail_alias(self) -> None:
        _, sha = wg.canonical_terms_sha256((1, 2, 4, 8))
        cand = wg.CandidateState("OEIS-TEST-1", "veira8897@gmail.com", 1, sha)
        sub_tag = wg.RefereeSubmission(
            "neon",
            "Gemini (veira8897, COI=0 vs uretici hortazork@gmail.com)",
            "FLEX-202612051720-DBC767",
            0,
            0,
            "ONAY",
            (1, 2, 4, 8),
        )
        with self.assertRaisesRegex(wg.WriteGateViolation, "COI_IHLALI_OZ_DENETIM"):
            wg.validate_write_gate(cand, sub_tag)

        sub_alias = wg.RefereeSubmission(
            "carbon",
            "Karbon",
            "v.eira.8897+tag@googlemail.com",
            0,
            0,
            "ONAY",
            (1, 2, 4, 8),
        )
        with self.assertRaisesRegex(wg.WriteGateViolation, "COI_IHLALI_OZ_DENETIM"):
            wg.validate_write_gate(cand, sub_alias)

    def test_rejects_same_actor_dual_family(self) -> None:
        _, sha = wg.canonical_terms_sha256((1, 2, 4, 8))
        cand = wg.CandidateState("OEIS-81757-B326F6-1", "mahokardas1@gmail.com", 3, sha)
        r_c = wg.RefereeSubmission("carbon", "Karbon (alpess758)", "alpess758@gmail.com", 0, 0, "ONAY", (1, 2, 4, 8))
        r_n = wg.RefereeSubmission("neon", "Gemini", "KOTA-K3-alpess758-202612051950", 0, 0, "ONAY", (1, 2, 4, 8))
        with self.assertRaisesRegex(wg.WriteGateViolation, "COI_IHLALI_CIFT_AILE"):
            wg.validate_write_gate(cand, r_n, other_family_approved=r_c)

    def test_rejects_placeholder_model_bool_and_sha_mismatch(self) -> None:
        _, sha = wg.canonical_terms_sha256((1, 2, 8, 63, 958, 24814, 986787, 55179262))
        cand = wg.CandidateState("OEIS-S5-09-E73-REEDK1", "alpeinstein2018@gmail.com", 1, sha)

        for bad in ("", "bilinmiyor", "unknown", "N/A", "null", "TBD"):
            sub = wg.RefereeSubmission("carbon", bad, "fsporkulubu9@gmail.com", 0, 0, "ONAY", (1, 2, 8, 63, 958, 24814, 986787, 55179262))
            with self.assertRaisesRegex(wg.WriteGateViolation, "GECERSIZ_MODEL_ADI"):
                wg.validate_write_gate(cand, sub)

        sub_bool = wg.RefereeSubmission("carbon", "Karbon (fsporkulubu9)", "fsporkulubu9@gmail.com", False, 0, "ONAY", (1, 2, 8, 63, 958, 24814, 986787, 55179262))  # type: ignore[arg-type]
        with self.assertRaisesRegex(wg.WriteGateViolation, "GECERSIZ_TAMSAYI"):
            wg.validate_write_gate(cand, sub_bool)

        sub_sha = wg.RefereeSubmission("carbon", "Karbon (fsporkulubu9)", "fsporkulubu9@gmail.com", 0, 0, "ONAY", (1, 2, 8, 63, 958, 24814, 986787, 55179262, 4169370352, 418914327146))
        with self.assertRaisesRegex(wg.WriteGateViolation, "SHA256_UYUSMAZLIGI"):
            wg.validate_write_gate(cand, sub_sha)

    def test_remediated_pg17_snapshots_all_accept(self) -> None:
        results = wg.verify_remediated_pg17_snapshots()
        self.assertEqual(len(results), 3)
        for item in results:
            self.assertEqual(item["verdict"], "ACCEPT")
            self.assertEqual(item["gate_bps"], 10000)
        self.assertEqual(results[0]["uretici_aktor"], "hortazork")
        self.assertEqual(results[0]["hakem_aktor"], "veira8897")
        self.assertEqual(results[2]["dogrulanan_terimler_sha256"], "3660014aae1efcd880c6a1fcba33b9a0c08e39febb0a32e2ba2603ceef0ffd72")


if __name__ == "__main__":
    unittest.main()
