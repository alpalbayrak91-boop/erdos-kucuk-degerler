#!/usr/bin/env python3
"""Unit tests for tools/k3_oeis_referee_coi_integrity_auditor.py."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k3_oeis_referee_coi_integrity_auditor import (  # noqa: E402
    CandidateRecord,
    IntegrityGateError,
    RefereeRecord,
    audit_dual_approval,
    live_pg17_snapshot_oeis_81757_b326f6,
)


class TestK3OeisRefereeCoiIntegrityAuditor(unittest.TestCase):
    def test_live_pg17_snapshot_rejects_all_four_candidates(self) -> None:
        results = live_pg17_snapshot_oeis_81757_b326f6()
        self.assertEqual(len(results), 4)
        for row in results:
            self.assertEqual(row["verdict"], "REJECT")
            self.assertEqual(row["gate_bps"], 0)
            self.assertIn("OFFSET_MISMATCH:stored=1:declared=3", row["violations"])
            self.assertIn("SAME_ACCOUNT_DUAL_FAMILY:alpess758@gmail.com", row["violations"])
            self.assertIn("CARBON_UNKNOWN_MODEL:bilinmiyor", row["violations"])
            self.assertIn("CARBON_EMPTY_REASON", row["violations"])

    def test_self_review_coi1_rejected(self) -> None:
        cand = CandidateRecord("OEIS-81757-B326F6-1", "mahokardas1@gmail.com", 3, 3)
        c_ref = RefereeRecord(401, "carbon", "Claude", "carbon_coi0@alplab", 0, 0, "ONAY", "ok")
        n_ref = RefereeRecord(402, "neon", "Gemini", "mahokardas1@gmail.com", 0, 0, "ONAY", "self")
        res = audit_dual_approval(cand, c_ref, n_ref)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("SELF_REVIEW_COI1_NEON:mahokardas1@gmail.com", res["violations"])

    def test_repaired_dual_approval_accepted(self) -> None:
        cand = CandidateRecord("OEIS-81757-B326F6-1", "mahokardas1@gmail.com", 3, 3)
        c_ref = RefereeRecord(
            401, "carbon", "Claude", "carbon_coi0@alplab", 0, 0, "ONAY", "Clean-room verified"
        )
        n_ref = RefereeRecord(
            339, "neon", "Gemini", "alpess758@gmail.com", 0, 0, "ONAY", "Clean-room verified"
        )
        res = audit_dual_approval(cand, c_ref, n_ref)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["violation_count"], 0)
        self.assertEqual(res["gate_bps"], 10000)

    def test_fail_closed_type_guard(self) -> None:
        with self.assertRaises(IntegrityGateError):
            audit_dual_approval("bad", None, None)  # type: ignore[arg-type]

    def test_zero_ast_assert_and_zero_chr36(self) -> None:
        auditor_path = ROOT / "tools" / "k3_oeis_referee_coi_integrity_auditor.py"
        src = auditor_path.read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
