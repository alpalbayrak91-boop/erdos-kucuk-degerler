import pathlib
import unittest

from tools import eqth_issue499_axiom_audit as audit


class TestEqthIssue499AxiomAudit(unittest.TestCase):
    def setUp(self) -> None:
        self.repo_root = pathlib.Path(__file__).resolve().parents[1]
        self.file_a = self.repo_root / "formal" / "EquationalTheoriesIssue499ChoiceFreeCompleteness.lean"
        self.file_b = self.repo_root / "formal" / "EquationalTheoriesIssue499ExactAxiomBoundary.lean"

    def test_forbidden_token_detector_catches_choice_and_sorry(self) -> None:
        self.assertEqual(audit.scan_lean_hygiene("-- Classical.choice sorry\ndef x := 1"), [])
        hits = audit.scan_lean_hygiene("theorem bad : True := by sorry\n#check Classical.choice")
        self.assertIn("sorry", hits)
        self.assertIn("Classical.choice", hits)

    def test_parse_print_axioms(self) -> None:
        sample = (
            "'A.zero' does not depend on any axioms\n"
            "'A.quot' depends on axioms: [propext, Quot.sound]\n"
        )
        parsed = audit.parse_print_axioms(sample)
        self.assertEqual(parsed, {"A.zero": [], "A.quot": ["propext", "Quot.sound"]})

    def test_to_nat_roundtrip_and_lift_on_list(self) -> None:
        vars_list = ["x", "y", "x", "z", "y"]
        self.assertTrue(audit.verify_to_nat_roundtrip(vars_list))
        phi_rep = {"x": "t1", "y": "t2", "z": "t3"}
        sigma = audit.lift_on_list(vars_list, phi_rep, "t0")
        for v in vars_list:
            self.assertEqual(sigma[v], phi_rep[v])

    def test_choice_free_completeness_lean_file_clean(self) -> None:
        if not self.file_a.exists():
            self.skipTest("BLG-E5AE9AFF Lean file not present")
        rep = audit.audit_lean_file(self.file_a)
        self.assertEqual(rep["hygiene_hits"], [])
        if rep["lean_checked"]:
            self.assertEqual(rep["returncode"], 0)
            self.assertTrue(rep["choice_free"])
            self.assertTrue(rep["sorry_free"])
            self.assertEqual(len(rep["axioms"]), 9)

    def test_exact_axiom_boundary_lean_file_clean(self) -> None:
        self.assertTrue(self.file_b.exists())
        rep = audit.audit_lean_file(self.file_b)
        self.assertEqual(rep["hygiene_hits"], [])
        if rep["lean_checked"]:
            self.assertEqual(rep["returncode"], 0)
            self.assertTrue(rep["choice_free"])
            self.assertTrue(rep["sorry_free"])
            self.assertEqual(len(rep["axioms"]), 11)
            self.assertEqual(rep["axioms"]["ETP499Boundary.derive'_ctxOfProp_eq_or"], [])
            self.assertEqual(rep["axioms"]["ETP499Boundary.phiAsSubst_implies_quotientSection"], [])


if __name__ == "__main__":
    unittest.main()
