# SPDX-License-Identifier: MIT
r"""Unit tests for tools.anchor_schur_vendi_queue_gate and formal.AnchorPrefixDedupSoundness."""
from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.anchor_schur_vendi_queue_gate import (  # noqa: E402
    PROVENANCE_SUSPECT_CODE,
    QueueCandidate,
    admit_queue_items,
    ast_structural_shingles,
    audit_ci_and_branches,
    build_similarity_kernel,
    extract_canonical_anchor,
    select_vendi_diverse_batch,
    strip_dispatch_wrappers,
    validate_snapshot_provenance,
    vendi_score_matrix,
)


class TestAnchorSchurVendiQueueGate(unittest.TestCase):
    def test_wrapper_stripping_idempotent_and_prefix_invariant(self) -> None:
        base = "IS-K5-GOVERNANCE-PR-20261206 run check-repo-ci"
        wrapped_once = f"[FLEX-202612041513-A94229] {base}"
        wrapped_twice = f"[SAAT-20261204] [STRAT-991A] (retry 2) {wrapped_once}"
        s1 = strip_dispatch_wrappers(wrapped_once)
        s2 = strip_dispatch_wrappers(wrapped_twice)
        self.assertEqual(s1, base)
        self.assertEqual(s2, base)
        self.assertEqual(strip_dispatch_wrappers(s1), s1)
        self.assertEqual(extract_canonical_anchor(wrapped_once), extract_canonical_anchor(wrapped_twice))
        self.assertEqual(extract_canonical_anchor(wrapped_once), "issue:is-k5-governance-pr-20261206")

    def test_anchor_extraction_pr_action_and_record(self) -> None:
        self.assertEqual(
            extract_canonical_anchor("[TAKIP-20261205] Verify PR #52 merge CI status"),
            "pr:52",
        )
        self.assertEqual(
            extract_canonical_anchor("[STRAT-D49] EYLEM-21404 source link audit"),
            "action:eylem-21404",
        )
        self.assertEqual(
            extract_canonical_anchor("[HIBRIT-1] Zenodo 22143108 HypercubeStar build"),
            "record:22143108",
        )

    def test_ast_shingles_invariant_to_identifier_renaming(self) -> None:
        code_a = "def alpha(items):\n    return [x * 2 for x in items if x > 0]\n"
        code_b = "def beta(records):\n    return [y * 2 for y in records if y > 0]\n"
        self.assertEqual(ast_structural_shingles(code_a), ast_structural_shingles(code_b))
        self.assertGreater(len(ast_structural_shingles(code_a)), 4)

    def test_admission_gate_excludes_closed_offline_and_duplicates(self) -> None:
        candidates = [
            QueueCandidate("cmd_merged_52", "[TAKIP-1] Check PR #52 CI", "worker_1"),
            QueueCandidate("cmd_merged_49", "Close duplicate PR 49 watcher", "worker_1"),
            QueueCandidate("cmd_offline_1", "[STRAT-1] EYLEM-21404 verify urls", "worker_offline_a"),
            QueueCandidate("cmd_gov_1", "IS-K5-GOV-PR-01 validate schema", "worker_1"),
            QueueCandidate("cmd_gov_dup", "[FLEX-20261204] IS-K5-GOV-PR-01 validate schema", "worker_2"),
            QueueCandidate("cmd_zenodo_1", "[HIBRIT-1] Zenodo 22143108 lake build", "worker_2"),
            QueueCandidate("cmd_zenodo_dup", "[FLEX-1C7DEC] Zenodo 22143108 lake build", "worker_1"),
        ]
        res = admit_queue_items(
            candidates,
            closed_anchors=["pr:52", "pr:49"],
            offline_workers=["worker_offline_a"],
            idle_online_workers=["worker_idle_9", "worker_idle_10"],
        )
        admitted_ids = [c.item_id for c in res.admitted]
        self.assertEqual(admitted_ids, ["cmd_gov_1", "cmd_zenodo_1"])
        self.assertEqual(len(res.dropped_closed), 2)
        self.assertEqual(res.rerouted_offline, (("cmd_offline_1", "worker_offline_a", "worker_idle_9"),))
        self.assertEqual(len(res.dropped_duplicate), 2)

    def test_vendi_score_extremes_and_schur_batch_diversity(self) -> None:
        clones = [
            QueueCandidate(f"c{i}", "identical spectral graph eigenvalue bound", "w1")
            for i in range(3)
        ]
        k_clones = build_similarity_kernel(clones)
        self.assertAlmostEqual(vendi_score_matrix(k_clones), 1.0, places=6)

        disjoint = [
            QueueCandidate("d1", "chromatic polynomial bipartite turan bound", "w1"),
            QueueCandidate("d2", "merkle signature json canonicalization schema", "w1"),
            QueueCandidate("d3", "padic carry valuation binomial prime divisor", "w1"),
        ]
        k_disjoint = build_similarity_kernel(disjoint)
        self.assertAlmostEqual(vendi_score_matrix(k_disjoint), 3.0, places=6)

        mixed = [
            QueueCandidate("m0", "erdos cycle chord bitmask enumeration witness alpha", "w1"),
            QueueCandidate("m1", "erdos cycle chord bitmask enumeration witness alpha", "w1"),
            QueueCandidate("m2", "erdos cycle chord bitmask enumeration witness alpha", "w1"),
            QueueCandidate("m3", "erdos cycle chord bitmask enumeration witness alpha", "w1"),
            QueueCandidate("m4", "jacobi symmetric eigenvalue shannon entropy diversity", "w2"),
            QueueCandidate("m5", "formal lean inductive theorem list pairwise soundness", "w3"),
        ]
        fifo_k = build_similarity_kernel(mixed[:3])
        fifo_vs = vendi_score_matrix(fifo_k)
        sel_idxs, schur_vs = select_vendi_diverse_batch(mixed, batch_size=3, priority_weight=0.0)
        self.assertAlmostEqual(fifo_vs, 1.0, places=5)
        self.assertGreater(schur_vs, 2.85)
        self.assertIn(4, sel_idxs)
        self.assertIn(5, sel_idxs)

    def test_ci_audit_detects_prefix_race_and_draft_pr_compliance(self) -> None:
        runs = [
            {"id": 351, "branch": "main", "conclusion": "success", "created_at": "2026-12-04T14:15:08Z"},
            {"id": 342, "branch": "main", "conclusion": "success", "created_at": "2026-12-04T12:30:55Z"},
            {"id": 341, "branch": "feat/pre-fix", "conclusion": "failure", "created_at": "2026-12-04T12:29:13Z"},
        ]
        open_prs = [
            {"number": 32, "draft": True},
            {"number": 12, "draft": True},
            {"number": 3, "draft": True},
        ]
        summary = audit_ci_and_branches(
            runs,
            open_prs,
            total_branch_count=77,
            main_fix_timestamp_iso="2026-12-04T12:30:51Z",
        )
        self.assertTrue(summary["main_green"])
        self.assertTrue(summary["single_active_pr_compliant"])
        self.assertEqual(summary["open_non_draft_pr_count"], 0)
        self.assertEqual(summary["open_draft_pr_count"], 3)
        self.assertEqual(summary["pre_fix_race_run_ids"], [341])
        self.assertEqual(summary["post_fix_failure_run_ids"], [])
        self.assertEqual(summary["unpruned_feature_branches"], 76)

    def test_provenance_validation_rejects_malformed_input(self) -> None:
        ok, code = validate_snapshot_provenance([{"item_id": "x1", "prompt": ""}, {"item_id": "x1", "prompt": "p"}])
        self.assertFalse(ok)
        self.assertEqual(code, PROVENANCE_SUSPECT_CODE)

    def test_lean4_soundness_file_compiles_if_lean_present(self) -> None:
        lean_file = ROOT / "formal" / "AnchorPrefixDedupSoundness.lean"
        if not lean_file.exists():
            return
        src = lean_file.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/","", src, flags=re.DOTALL)
        no_comments = re.sub(r"--[^\n]*", "", no_block)
        self.assertIsNone(re.search(r"\bsorry\b", no_comments))
        self.assertIsNone(re.search(r"\baxiom\b", no_comments))
        lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        if Path(lean_bin).exists():
            proc = subprocess.run(
                [lean_bin, "--trust=0", str(lean_file)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertNotIn("sorryAx", proc.stdout)
            self.assertNotIn("Classical.choice", proc.stdout)


if __name__ == "__main__":
    unittest.main()
