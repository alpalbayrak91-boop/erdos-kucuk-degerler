#!/usr/bin/env python3
"""Unit tests for ProofGate Status-Sync Meta-Auditor (Issue #9288 / Erdos 1042)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.proofgate_fc_status_sync_auditor import (
    aggregate_statuses,
    audit_lean_file,
    audit_status_sync,
    effective_theorem_status,
    parse_lean_theorems,
)


class TestProofGateStatusSyncPolicy(unittest.TestCase):
    """Tests mirroring the 14 theorems in formal/ProofGateFCStatusSyncSoundness.lean."""

    def test_inline_proof_with_sorry_always_rejected(self) -> None:
        for repo in ("open", "solved", "formally_solved"):
            for palomar in (False, True):
                for site in ("open", "solved", "formally_solved"):
                    verdict = audit_status_sync(repo, True, palomar, True, site)
                    self.assertEqual(verdict, "rejectInlineProofWithSorry")

    def test_formally_solved_without_evidence_rejected(self) -> None:
        for has_sorry in (False, True):
            for site in ("open", "solved", "formally_solved"):
                verdict = audit_status_sync("formally_solved", False, False, has_sorry, site)
                self.assertEqual(verdict, "rejectFormallySolvedWithoutEvidence")

    def test_formally_solved_with_palomar_and_sorry_synced(self) -> None:
        verdict = audit_status_sync("formally_solved", False, True, True, "formally_solved")
        self.assertEqual(verdict, "ok")

    def test_formally_solved_with_palomar_vs_site_solved_mismatch(self) -> None:
        verdict = audit_status_sync("formally_solved", False, True, True, "solved")
        self.assertEqual(verdict, "mismatchRepoAheadOfSite")

    def test_site_ahead_of_repo_mismatch(self) -> None:
        verdict = audit_status_sync("solved", False, False, True, "formally_solved")
        self.assertEqual(verdict, "mismatchSiteAheadOfRepo")

    def test_open_vs_solved_mismatch(self) -> None:
        self.assertEqual(
            audit_status_sync("open", False, False, True, "solved"),
            "mismatchOpenVsResolved",
        )
        self.assertEqual(
            audit_status_sync("solved", False, False, True, "open"),
            "mismatchOpenVsResolved",
        )

    def test_effective_theorem_status_and_aggregation(self) -> None:
        self.assertEqual(effective_theorem_status("solved", False, True, True), "formally_solved")
        self.assertEqual(effective_theorem_status("solved", False, False, True), "solved")
        self.assertEqual(effective_theorem_status("solved", True, False, False), "formally_solved")
        self.assertEqual(effective_theorem_status("open", False, True, True), "open")
        self.assertEqual(aggregate_statuses(["formally_solved", "formally_solved"]), "formally_solved")
        self.assertEqual(aggregate_statuses(["formally_solved", "solved"]), "solved")
        self.assertEqual(aggregate_statuses(["formally_solved", "open"]), "open")


class TestLiveErdos1042Audit(unittest.TestCase):
    """Regression tests on the live fetched FormalConjectures/ErdosProblems/1042.lean."""

    def test_live_1042_file_root_cause_issue_9288(self) -> None:
        live_path = ROOT / "data" / "fc_erdos_1042_live.lean"
        self.assertTrue(live_path.exists(), f"Expected live snapshot at {live_path}")
        content = live_path.read_text(encoding="utf-8")

        theorems = parse_lean_theorems(content, "1042")
        self.assertEqual(len(theorems), 5)

        by_name = {t.name: t for t in theorems}
        self.assertEqual(
            set(by_name.keys()),
            {
                "erdos_1042.parts.i",
                "erdos_1042.variants.chebyshev_segment",
                "erdos_1042.variants.universal",
                "erdos_1042.parts.ii",
                "erdos_1042.variants.connected_le_quarter",
            },
        )

        palomar_url = "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000073&version=1"
        for name in (
            "erdos_1042.parts.i",
            "erdos_1042.variants.chebyshev_segment",
            "erdos_1042.variants.connected_le_quarter",
        ):
            self.assertTrue(by_name[name].has_palomar_link)
            self.assertEqual(by_name[name].formal_proof_url, palomar_url)
            self.assertEqual(by_name[name].effective_status, "formally_solved")
            self.assertTrue(by_name[name].has_sorry)
            self.assertFalse(by_name[name].has_inline_proof)

        # Main part ii has NO formal_proof link and still uses `by sorry`.
        part_ii = by_name["erdos_1042.parts.ii"]
        self.assertFalse(part_ii.is_variant)
        self.assertFalse(part_ii.has_palomar_link)
        self.assertFalse(part_ii.has_formal_proof_attr)
        self.assertTrue(part_ii.has_sorry)
        self.assertEqual(part_ii.effective_status, "solved")

        # Universal variant is open.
        univ = by_name["erdos_1042.variants.universal"]
        self.assertTrue(univ.is_variant)
        self.assertEqual(univ.base_status, "open")
        self.assertEqual(univ.effective_status, "open")

        report = audit_lean_file(content, "1042", site_status="solved")
        self.assertEqual(report.main_theorem_count, 2)
        self.assertEqual(report.variant_theorem_count, 3)
        self.assertEqual(report.per_theorem_repo_status, "solved")
        self.assertEqual(report.per_theorem_verdict, "ok")
        # Legacy upstream script reproduces Issue #9288 false positive:
        self.assertEqual(report.legacy_upstream_repo_status, "formally_solved")
        self.assertEqual(report.legacy_matched_main_theorems, ["erdos_1042.parts.ii"])
        self.assertEqual(report.legacy_upstream_verdict, "rejectFormallySolvedWithoutEvidence")
        self.assertTrue(report.false_positive_issue_9288_pattern)

    def test_synthetic_all_parts_backed_triggers_true_repo_ahead_mismatch(self) -> None:
        sample = (
            '@[category research solved, AMS 30,\n'
            '  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=P1"]\n'
            'theorem erdos_9999.parts.i : True := by\n'
            '  sorry\n\n'
            '@[category research solved, AMS 30,\n'
            '  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=P2"]\n'
            'theorem erdos_9999.parts.ii : True := by\n'
            '  sorry\n'
        )
        report = audit_lean_file(sample, "9999", site_status="solved")
        self.assertEqual(report.per_theorem_repo_status, "formally_solved")
        self.assertEqual(report.per_theorem_verdict, "mismatchRepoAheadOfSite")
        self.assertFalse(report.false_positive_issue_9288_pattern)


if __name__ == "__main__":
    unittest.main()
