"""Unit tests for `tools/erdos21_fc_pr_preflight_guard.py`."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos21_fc_pr_preflight_guard import (
    audit_lrat_bridge_lean,
    normalize_lake_module_target,
    validate_fc_branch_diff,
    validate_palomar_formal_proof_links,
)


class TestErdos21FcPrPreflightGuard(unittest.TestCase):
    def test_normalize_lake_numeric_module_target(self) -> None:
        self.assertEqual(
            normalize_lake_module_target("FormalConjectures.ErdosProblems.21"),
            "+FormalConjectures.ErdosProblems.«21»",
        )
        self.assertEqual(
            normalize_lake_module_target("+FormalConjectures.ErdosProblems.«21»"),
            "+FormalConjectures.ErdosProblems.«21»",
        )
        self.assertEqual(
            normalize_lake_module_target("FormalConjectures.ErdosProblems.7a"),
            "+FormalConjectures.ErdosProblems.«7a»",
        )
        self.assertEqual(
            normalize_lake_module_target("FormalConjecturesUtil"),
            "+FormalConjecturesUtil",
        )

    def test_palomar_placeholder_caught_despite_nonempty_id(self) -> None:
        draft_src = (
            'set_option linter.style.formal_proof_palomar false in\n'
            '@[category research solved, question, AMS 5, formal_proof using lean4 at\n'
            '  "https://github.com/plby/lean-proofs/blob/main/Erdos21.lean#L1"]\n'
            'theorem erdos_21 : True := by sorry\n\n'
            '@[category research solved, AMS 5, formal_proof using lean4 at\n'
            '  "https://palomar-registry.org/entry.html?id=PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER"]\n'
            'theorem erdos_21.variants.lower : True := by sorry\n'
        )
        res_draft = validate_palomar_formal_proof_links(draft_src)
        self.assertFalse(res_draft["pr_ready"])
        self.assertEqual(len(res_draft["entries"]), 2)
        self.assertEqual(res_draft["entries"][0]["status"], "EXEMPT_OPT_OUT")
        self.assertEqual(res_draft["entries"][1]["status"], "DRAFT_PLACEHOLDER")

        ready_src = draft_src.replace(
            "PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER",
            "PALOMAR-2026-12-06-000142",
        )
        res_ready = validate_palomar_formal_proof_links(ready_src)
        self.assertTrue(res_ready["pr_ready"])
        self.assertEqual(res_ready["entries"][1]["status"], "PALOMAR_VERIFIED_FORMAT")

    def test_validate_fc_branch_diff_blocks_stale_76_file_branch(self) -> None:
        stale = [f"FormalConjectures/ErdosProblems/{i}.lean" for i in range(1, 77)]
        res_stale = validate_fc_branch_diff(stale)
        self.assertFalse(res_stale["single_file_clean"])

        res_clean = validate_fc_branch_diff(["FormalConjectures/ErdosProblems/21.lean"])
        self.assertTrue(res_clean["single_file_clean"])

    def test_audit_lrat_bridge_lean_enforces_options_and_tight_residual(self) -> None:
        minimal_valid = (
            "import Mathlib.Data.Finset.Card\n"
            "set_option autoImplicit false\n"
            "set_option relaxedAutoImplicit false\n"
            "namespace Erdos21\n"
            "def IsV18OrV19Residual (F : Finset (Finset ℕ)) : Prop :=\n"
            "  ((vertexSet F).card = 18 ∧ 6 ≤ n4Count F ∧ n4Count F ≤ 10) ∨\n"
            "    ((vertexSet F).card = 19 ∧ 6 ≤ n4Count F ∧ n4Count F ≤ 8)\n"
            "theorem card_twelve_five_n4_ge_five : True := trivial\n"
            "theorem card_twelve_five_mantel_slope_four_bound : True := trivial\n"
            "theorem card_twelve_five_v18_n4_bounds : True := trivial\n"
            "theorem card_twelve_five_v19_n4_ne_five : True := trivial\n"
            "theorem card_twelve_five_v19_n4_ne_nine : True := trivial\n"
            "theorem card_twelve_five_v19_n4_bounds : True := trivial\n"
            "theorem card_twelve_five_master_profile_trichotomy : True := trivial\n"
            "theorem rupCheckSoundness : True := trivial\n"
            "theorem erdos21_f5_eq_13_conditional_on_1113_lrat : True := trivial\n"
            "end Erdos21\n"
        )
        ok_report = audit_lrat_bridge_lean(minimal_valid)
        self.assertTrue(ok_report["ok"], msg=str(ok_report["issues"]))

        spec_drift = minimal_valid.replace("n4Count F ≤ 10", "n4Count F ≤ 12")
        bad_report = audit_lrat_bridge_lean(spec_drift)
        self.assertFalse(bad_report["ok"])
        self.assertTrue(
            any("6 <= n4 <= 10" in issue for issue in bad_report["issues"])
        )
        v19_drift = minimal_valid.replace("6 ≤ n4Count F ∧ n4Count F ≤ 8", "5 ≤ n4Count F ∧ n4Count F ≤ 9")
        bad_v19 = audit_lrat_bridge_lean(v19_drift)
        self.assertFalse(bad_v19["ok"])
        self.assertTrue(any("6 <= n4 <= 8" in issue for issue in bad_v19["issues"]))


if __name__ == "__main__":
    unittest.main()
