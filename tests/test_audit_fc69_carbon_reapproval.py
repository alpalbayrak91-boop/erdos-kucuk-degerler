import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import audit_fc69_carbon_reapproval as mod  # noqa: E402

SAMPLE_7CD32CEF_69 = (
    "/-\n"
    "Copyright 2025 The Formal Conjectures Authors.\n\n"
    'Licensed under the Apache License, Version 2.0 (the "License");\n'
    "you may not use this file except in compliance with the License.\n"
    "You may obtain a copy of the License at\n\n"
    "    https://www.apache.org/licenses/LICENSE-2.0\n\n"
    "Unless required by applicable law or agreed to in writing, software\n"
    'distributed under the License is distributed on an "AS IS" BASIS,\n'
    "WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.\n"
    "See the License for the specific language governing permissions and\n"
    "limitations under the License.\n"
    "-/\n"
    "module\n\n"
    "public import FormalConjecturesUtil\n\n"
    "/-!\n"
    "# Erdős Problem 69\n\n"
    "*References:*\n"
    "- [erdosproblems.com/69](https://www.erdosproblems.com/69)\n"
    "- [TaTe25] T. Tao and J. Teräväinen, Quantitative correlations and some problems "
    "on prime factors of consecutive integers. arXiv:2512.01739 (2025).\n"
    "-/\n\n"
    "@[expose] public section\n\n"
    "open scoped ArithmeticFunction.omega\n\n"
    "namespace Erdos69\n\n"
    "/--\n"
    "Is\n"
    + (chr(36) * 2)
    + "\n\\sum_{n\\geq 2}\\frac{\\omega(n)}{2^n}\n"
    + (chr(36) * 2)
    + "\nirrational? (Here "
    + chr(36)
    + "\\omega(n)"
    + chr(36)
    + " counts the number of distinct prime divisors of "
    + chr(36)
    + "n"
    + chr(36)
    + ".)\n-/\n"
    "@[category research solved, question, AMS 11]\n"
    "theorem erdos_69 : Irrational <| ∑' n, ω (n + 2) / 2 ^ (n + 2) := by\n"
    "  sorry\n\n"
    "/--\n"
    "Tao observed that `erdos_69` is a special case of `erdos_257`, since\n"
    + (chr(36) * 2)
    + "\n\\sum_{n\\geq 2}\\frac{\\omega(n)}{2^n} = \\sum_p \\frac{1}{2^p - 1}.\n"
    + (chr(36) * 2)
    + "\n-/\n"
    "@[category research solved, AMS 11]\n"
    "theorem erdos_69.variants.specialisation_of_erdos_257 :\n"
    "    let A := { n : ℕ | n.Prime }\n"
    "    ∑' n, ω (n + 2) / (2 ^ (n + 2) : ℝ) = ∑' p : A, 1 / (2 ^ p.1 - 1) := by\n"
    "  dsimp only\n"
    "  rw [← ArithmeticFunction.tsum_cardDistinctFactors_div_two_pow]\n"
    "  rw [← ArithmeticFunction.summable_cardDistinctFactors_div_two_pow.sum_add_tsum_nat_add 2]\n"
    "  simp [Finset.sum_range_succ]\n\n"
    "end Erdos69\n"
)


class TestAuditFc69CarbonReapproval(unittest.TestCase):
    def test_zero_ascii36_in_new_artifacts(self) -> None:
        for rel in (
            "formal/CarbonRefereeReapproval_FC_69_7cd32cef.lean",
            "tools/audit_fc69_carbon_reapproval.py",
            "tests/test_audit_fc69_carbon_reapproval.py",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(b"\x24"), 0, f"unexpected ASCII 36 in {rel}")

    def test_exact_7cd32cef_69_content_and_sha256(self) -> None:
        res = mod.audit_69_lean_text(SAMPLE_7CD32CEF_69)
        self.assertEqual(res["sha256"], mod.EXPECTED_69_SHA256)
        self.assertTrue(res["all_content_checks_ok"])

    def test_series_index_shift_and_lambert_identities(self) -> None:
        rep = mod.verify_erdos69_series_identities(48)
        self.assertEqual(rep["omega_1"], 0)
        self.assertTrue(rep["tate_equals_fc"])
        self.assertTrue(rep["fc_equals_truncated_lambert"])

    def test_coi_and_upstream_pr_backlog_gate(self) -> None:
        hold = mod.evaluate_carbon_decision(
            mod.RefereeDecisionInput(
                producer="producer_slot_a",
                neon_referee="neon_referee_slot_b",
                carbon_referee="carbon_referee_slot_c",
                changed_files=("FormalConjectures/ErdosProblems/69.lean",),
                content_checks_ok=True,
                lake_wfail_rc=0,
                scripts_tests_ok=True,
                open_upstream_prs=15,
            )
        )
        self.assertTrue(hold["coi_zero"])
        self.assertEqual(hold["verdict"], "APPROVED_HOLD_QUEUE")
        self.assertFalse(hold["can_open_upstream_pr"])

        ready = mod.evaluate_carbon_decision(
            mod.RefereeDecisionInput(
                producer="producer_slot_a",
                neon_referee="neon_referee_slot_b",
                carbon_referee="carbon_referee_slot_c",
                changed_files=("FormalConjectures/ErdosProblems/69.lean",),
                content_checks_ok=True,
                lake_wfail_rc=0,
                scripts_tests_ok=True,
                open_upstream_prs=1,
            )
        )
        self.assertEqual(ready["verdict"], "APPROVED_READY_FOR_PR")
        self.assertTrue(ready["can_open_upstream_pr"])

        coi_fail = mod.evaluate_carbon_decision(
            mod.RefereeDecisionInput(
                producer="carbon_referee_slot_c",
                neon_referee="neon_referee_slot_b",
                carbon_referee="carbon_referee_slot_c",
                changed_files=("FormalConjectures/ErdosProblems/69.lean",),
                content_checks_ok=True,
                lake_wfail_rc=0,
                scripts_tests_ok=True,
                open_upstream_prs=0,
            )
        )
        self.assertFalse(coi_fail["coi_zero"])
        self.assertEqual(coi_fail["verdict"], "REQUEST_CHANGES")

    def test_lean_kernel_verification(self) -> None:
        rep = mod.verify_lean_artifact()
        self.assertEqual(rep["ascii36_count"], 0)
        if rep.get("lean_available"):
            self.assertEqual(rep["returncode"], 0)
            self.assertEqual(rep["probe_returncode"], 0)
            self.assertFalse(rep["has_sorry_ax"])
            self.assertFalse(rep["has_classical_choice"])


if __name__ == "__main__":
    unittest.main()
