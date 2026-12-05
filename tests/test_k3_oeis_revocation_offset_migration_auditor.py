"""Unit tests for k3_oeis_revocation_offset_migration_auditor."""
from __future__ import annotations

import ast
from pathlib import Path
import unittest

from tools.k3_oeis_revocation_offset_migration_auditor import (
    CandidateRecord,
    RefereeRecord,
    build_dry_run_sql_plan,
    compute_mostar_braess_python,
    parse_tanim_offset,
    revoke_and_migrate,
)


class TestOeisRevocationAndOffsetMigration(unittest.TestCase):
    def test_live_oeis_81757_downgrades_and_fixes_offset(self) -> None:
        for idx, (cid, nid) in enumerate([(329, 339), (330, 340), (331, 341), (332, 342)], start=1):
            cand = CandidateRecord(
                aday_id=f"OEIS-81757-B326F6-{idx}",
                producer_account="mahokardas1@gmail.com",
                durum="IKILI_ONAYLI",
                db_ofset=1,
                tanim="Mostar-Braess tek kirisli uzanti sayisi, n=3..15 (offset 3)",
                carbon_ref=RefereeRecord(
                    hakem_id=cid,
                    hakem_ailesi="carbon",
                    account_id="alpess758@gmail.com",
                    model_adi="bilinmiyor",
                    gerekce="",
                    karar="ONAY",
                ),
                neon_ref=RefereeRecord(
                    hakem_id=nid,
                    hakem_ailesi="neon",
                    account_id="alpess758@gmail.com",
                    model_adi="Gemini",
                    gerekce="COI=0 Neon cleanroom verification",
                    karar="ONAY",
                ),
            )
            res = revoke_and_migrate(cand)
            self.assertEqual(res.new_durum, "NEON_ONAY")
            self.assertEqual(res.new_ofset, 3)
            self.assertEqual(res.revoked_hakem_ids, (cid,))
            self.assertIsNone(res.kept_carbon_hakem_id)
            self.assertEqual(res.kept_neon_hakem_id, nid)
            self.assertIn("CARBON_UNKNOWN_MODEL", res.violations)
            self.assertIn("CARBON_EMPTY_REASON", res.violations)
            self.assertIn("OFFSET_MISMATCH:1->3", res.violations)

    def test_valid_true_claude_and_neon_preserved_zero_fp(self) -> None:
        cand = CandidateRecord(
            aday_id="OEIS-VALID-1",
            producer_account="mahokardas1@gmail.com",
            durum="IKILI_ONAYLI",
            db_ofset=3,
            tanim="Valid sequence (offset 3)",
            carbon_ref=RefereeRecord(
                hakem_id=501,
                hakem_ailesi="carbon",
                account_id="claude-subscription",
                model_adi="claude-opus",
                gerekce="Independent cleanroom proof",
                karar="ONAY",
            ),
            neon_ref=RefereeRecord(
                hakem_id=502,
                hakem_ailesi="neon",
                account_id="alpess758@gmail.com",
                model_adi="Gemini",
                gerekce="Independent cleanroom proof",
                karar="ONAY",
            ),
        )
        res = revoke_and_migrate(cand)
        self.assertFalse(res.changed)
        self.assertEqual(res.new_durum, "IKILI_ONAYLI")
        self.assertEqual(res.new_ofset, 3)
        self.assertEqual(res.revoked_hakem_ids, ())

    def test_same_account_dual_family_blocked_even_with_claude_label(self) -> None:
        cand = CandidateRecord(
            aday_id="OEIS-SAME-ACC-1",
            producer_account="mahokardas1@gmail.com",
            durum="IKILI_ONAYLI",
            db_ofset=1,
            tanim="Sequence (offset 1)",
            carbon_ref=RefereeRecord(
                hakem_id=601,
                hakem_ailesi="carbon",
                account_id="alpess758@gmail.com",
                model_adi="claude-opus",
                gerekce="Valid reason",
                karar="ONAY",
            ),
            neon_ref=RefereeRecord(
                hakem_id=602,
                hakem_ailesi="neon",
                account_id="alpess758@gmail.com",
                model_adi="Gemini",
                gerekce="Valid reason",
                karar="ONAY",
            ),
        )
        res = revoke_and_migrate(cand)
        self.assertEqual(res.new_durum, "NEON_ONAY")
        self.assertIn("SAME_ACCOUNT_DUAL_FAMILY", res.violations)
        self.assertEqual(res.revoked_hakem_ids, (601,))

    def test_gemini_posing_as_carbon_is_rejected(self) -> None:
        cand = CandidateRecord(
            aday_id="OEIS-FAKE-CARBON-GEMINI",
            producer_account="mahokardas1@gmail.com",
            durum="CARBON_ONAY",
            db_ofset=1,
            tanim="Sequence (offset 1)",
            carbon_ref=RefereeRecord(
                hakem_id=701,
                hakem_ailesi="carbon",
                account_id="gugilokan7@gmail.com",
                model_adi="Gemini",
                gerekce="Independent check",
                karar="ONAY",
            ),
            neon_ref=None,
        )
        res = revoke_and_migrate(cand)
        self.assertEqual(res.new_durum, "BEKLIYOR")
        self.assertIn("CARBON_NOT_TRUE_CLAUDE", res.violations)

    def test_dry_run_sql_plan_parameterized(self) -> None:
        cand = CandidateRecord(
            aday_id="OEIS-81757-B326F6-1",
            producer_account="mahokardas1@gmail.com",
            durum="IKILI_ONAYLI",
            db_ofset=1,
            tanim="MB_C(n), n=3..15 (offset 3)",
            carbon_ref=RefereeRecord(329, "carbon", "alpess758@gmail.com", "bilinmiyor", "", "ONAY"),
            neon_ref=RefereeRecord(339, "neon", "alpess758@gmail.com", "Gemini", "ok", "ONAY"),
        )
        res = revoke_and_migrate(cand)
        stmts = build_dry_run_sql_plan([res])
        self.assertEqual(len(stmts), 2)
        self.assertEqual(stmts[0][1], (329,))
        self.assertEqual(stmts[1][1], ("NEON_ONAY", 3, None, 339, "OEIS-81757-B326F6-1"))
        self.assertEqual(parse_tanim_offset("Padovan ofset=0, n=0..30"), 0)

    def test_cleanroom_python_mostar_braess_n3_to_8(self) -> None:
        expected = {
            3: (1, 0, 0, 1, 0),
            4: (2, 0, 0, 2, 0),
            5: (3, 0, 0, 3, 0),
            6: (6, 6, 2, 4, 3),
            7: (11, 16, 5, 6, 8),
            8: (23, 48, 14, 9, 24),
        }
        for n, (tr, mbc, mbt, mbi, msd) in expected.items():
            got = compute_mostar_braess_python(n)
            self.assertEqual((got["trees"], got["MB_C"], got["MB_T"], got["MB_Immune"], got["MS_Div"]), (tr, mbc, mbt, mbi, msd))

    def test_ast_zero_assert_and_zero_chr36(self) -> None:
        src_path = Path(__file__).resolve().parents[1] / "tools" / "k3_oeis_revocation_offset_migration_auditor.py"
        text = src_path.read_text(encoding="utf-8")
        self.assertEqual(text.count(chr(36)), 0)
        tree = ast.parse(text)
        asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(asserts), 0)


if __name__ == "__main__":
    unittest.main()
