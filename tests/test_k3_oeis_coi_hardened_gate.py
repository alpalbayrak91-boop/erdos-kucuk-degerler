#!/usr/bin/env python3
"""Adversarial & parity tests for tools/k3_oeis_coi_hardened_gate.py."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k3_oeis_coi_hardened_gate import (  # noqa: E402
    HardenedCandidateRecord,
    HardenedGateError,
    HardenedRefereeRecord,
    audit_hardened_dual_approval,
    canonicalize_email_handle,
    extract_canonical_actor,
    live_pg17_escape_audit_20261205,
)

try:
    from tools.k3_oeis_referee_coi_integrity_auditor import (  # noqa: E402
        CandidateRecord as OldCandidateRecord,
        RefereeRecord as OldRefereeRecord,
        audit_dual_approval as old_audit_dual_approval,
    )
except ImportError:
    OldCandidateRecord = None  # type: ignore[assignment,misc]
    OldRefereeRecord = None  # type: ignore[assignment,misc]
    old_audit_dual_approval = None  # type: ignore[assignment]

SHA_OK = "0123456789abcdef" * 4
SHA_BAD = "fedcba9876543210" * 4


class TestK3OeisCoiHardenedGate(unittest.TestCase):
    def test_e1_live_pkg_code_same_actor_bypass_closed(self) -> None:
        if old_audit_dual_approval is not None:
            old = old_audit_dual_approval(
                OldCandidateRecord("OEIS-81757-B326F6-1", "mahokardas1@gmail.com", 3, 3),
                OldRefereeRecord(329, "carbon", "Claude", "alpess758@gmail.com", 0, 0, "ONAY", "ok"),
                OldRefereeRecord(339, "neon", "Gemini", "KOTA-K3-alpess758-202612051950", 0, 0, "ONAY", "ok"),
            )
            self.assertEqual(old["verdict"], "ACCEPT")
        new = audit_hardened_dual_approval(
            HardenedCandidateRecord("OEIS-81757-B326F6-1", "mahokardas1@gmail.com", 3, 3, SHA_OK),
            HardenedRefereeRecord(329, "carbon", "Claude", "alpess758@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
            HardenedRefereeRecord(339, "neon", "Gemini", "KOTA-K3-alpess758-202612051950", 0, 0, "ONAY", "ok", SHA_OK),
        )
        self.assertEqual(new["verdict"], "REJECT")
        self.assertIn("SAME_CANONICAL_ACTOR_DUAL_FAMILY:alpess758", new["violations"])

    def test_e2_live_veira8897_coi1_self_review_closed(self) -> None:
        results = live_pg17_escape_audit_20261205()
        self.assertEqual(len(results), 3)
        self.assertEqual(results[1]["candidate_id"], "OEIS-91710-AC9EEB-1")
        self.assertEqual(results[1]["verdict"], "REJECT")
        self.assertIn("SELF_REVIEW_COI1_NEON:veira8897", results[1]["violations"])
        self.assertEqual(results[2]["candidate_id"], "OEIS-S5-09-E73-REEDK1")
        self.assertEqual(results[2]["verdict"], "REJECT")
        self.assertIn("CARBON_SHA256_MISMATCH", results[2]["violations"])

    def test_e3_gmail_dot_and_plus_alias_spoofing_closed(self) -> None:
        self.assertEqual(canonicalize_email_handle("m.ahokardas1+carbon@gmail.com"), "mahokardas1")
        self.assertEqual(canonicalize_email_handle("MAHOKARDAS1@googlemail.com"), "mahokardas1")
        res = audit_hardened_dual_approval(
            HardenedCandidateRecord("OEIS-ALIAS", "mahokardas1@gmail.com", 3, 3, SHA_OK),
            HardenedRefereeRecord(1, "carbon", "Claude", "m.ahokardas1+c@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
            HardenedRefereeRecord(2, "neon", "Gemini", "mahokardas1@googlemail.com", 0, 0, "ONAY", "ok", SHA_OK),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("SELF_REVIEW_COI1_CARBON:mahokardas1", res["violations"])
        self.assertIn("SELF_REVIEW_COI1_NEON:mahokardas1", res["violations"])

    def test_e4_bool_as_int_and_non_str_fail_closed(self) -> None:
        with self.assertRaises(HardenedGateError):
            audit_hardened_dual_approval(
                HardenedCandidateRecord("OEIS-BOOL", "prod@gmail.com", True, 1, SHA_OK),  # type: ignore[arg-type]
                HardenedRefereeRecord(1, "carbon", "Claude", "c@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
                HardenedRefereeRecord(2, "neon", "Gemini", "n@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
            )
        with self.assertRaises(HardenedGateError):
            audit_hardened_dual_approval(
                HardenedCandidateRecord("OEIS-NONE", None, 1, 1, SHA_OK),  # type: ignore[arg-type]
                HardenedRefereeRecord(1, "carbon", "Claude", "c@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
                HardenedRefereeRecord(2, "neon", "Gemini", "n@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
            )

    def test_e5_placeholder_models_and_sha_mismatch_closed(self) -> None:
        res = audit_hardened_dual_approval(
            HardenedCandidateRecord("OEIS-PH", "mahokardas1@gmail.com", 3, 3, SHA_OK),
            HardenedRefereeRecord(1, "carbon", "unknown", "fsporkulubu9@gmail.com", 0, 0, "ONAY", "ok", SHA_BAD),
            HardenedRefereeRecord(2, "neon", "N/A", "gugilokan7@gmail.com", 0, 0, "ONAY", "ok", SHA_OK),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertIn("CARBON_PLACEHOLDER_MODEL:unknown", res["violations"])
        self.assertIn("NEON_PLACEHOLDER_MODEL:N/A", res["violations"])
        self.assertIn("CARBON_SHA256_MISMATCH", res["violations"])

    def test_valid_coi0_dual_approval_accepted(self) -> None:
        res = audit_hardened_dual_approval(
            HardenedCandidateRecord("OEIS-VALID", "mahokardas1@gmail.com", 3, 3, SHA_OK),
            HardenedRefereeRecord(401, "carbon", "Claude (fsporkulubu9)", "HAKEM-CARBON-fsporkulubu9", 0, 0, "ONAY", "Verified", SHA_OK),
            HardenedRefereeRecord(402, "neon", "Gemini (gugilokan7)", "SAAT-gugilokan7-202612052035", 0, 0, "ONAY", "Verified", SHA_OK),
        )
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["violation_count"], 0)
        self.assertEqual(res["gate_bps"], 10000)
        self.assertEqual(extract_canonical_actor("SAAT-gugilokan7-202612052035"), "gugilokan7")

    def test_zero_ast_assert_and_zero_chr36(self) -> None:
        p = ROOT / "tools" / "k3_oeis_coi_hardened_gate.py"
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src)
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
