"""Unit tests for ProofGate Verifier Gate and Erdos 709 Constructive/Minimality Engine.

Compliant with ProofGate v2.7.2 CI rules and Trap-22 standalone import closure:
- Pure unittest.TestCase structure (zero bare top-level test_* functions, zero pytest imports).
- Canonical package import from tools.erdos709_proofgate_verifier_and_m19_minimality.
- Zero trivial assertions or swallowed exceptions.
"""

from __future__ import annotations

import pathlib
import subprocess
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools import erdos709_proofgate_verifier_and_m19_minimality as mod


class TestErdos709ProofGateAndMinimality(unittest.TestCase):
    """Comprehensive CI and mathematical verification tests."""

    def test_01_self_verifier_has_zero_optimize_erasable_asserts(self) -> None:
        src = pathlib.Path(mod.__file__).read_text(encoding="utf-8")
        report = mod.audit_python_verifier_source(
            src,
            rel_path="tools/erdos709_proofgate_verifier_and_m19_minimality.py",
        )
        self.assertEqual(report["passed"], True)
        self.assertEqual(report["assert_count"], 0)
        self.assertEqual(report["findings"], [])

    def test_02_pg_ver_01_and_02_catch_bare_assert_and_hardcoded_table(self) -> None:
        bad_verifier = (
            "def verify_erdos709_stub():\n"
            "    total = 45\n"
            "    assert total == 45\n"
            "    return {'status': 'PASS', 'k_min_1_to_12': [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]}\n"
        )
        report = mod.audit_python_verifier_source(bad_verifier, rel_path="tools/bad_verifier.py")
        self.assertEqual(report["passed"], False)
        self.assertEqual(report["assert_count"], 1)
        rule_ids = {item["rule_id"] for item in report["findings"]}
        self.assertIn("PG-VER-01", rule_ids)
        self.assertIn("PG-VER-02", rule_ids)

    def test_03_pg_ver_03_catches_missing_print_axioms_and_classical_choice(self) -> None:
        bad_lean = (
            "-- theorem commented_out : True := trivial\n"
            "theorem alpha_thm : 1 + 1 = 2 := rfl\n"
            "theorem beta_choice : 2 + 2 = 4 := rfl\n"
            "#print axioms beta_choice\n"
        )
        stdout = "'Alp.beta_choice' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        report = mod.audit_lean_axiom_hygiene(
            bad_lean,
            rel_path="formal/BadModule.lean",
            compiler_stdout=stdout,
            forbid_classical_choice=True,
        )
        self.assertEqual(report["passed"], False)
        self.assertEqual(report["missing_print_axioms"], ["alpha_thm"])
        rules = [item["rule_id"] for item in report["findings"]]
        self.assertIn("PG-VER-03A", rules)
        self.assertIn("PG-VER-03B", rules)

    def test_04_pg_ver_03_accepts_25_theorem_zero_choice_lean_module(self) -> None:
        lean_file = _REPO_ROOT / "formal" / "Erdos709ConstructiveOptimalLe5AndZeroChoiceLe12.lean"
        self.assertTrue(lean_file.exists(), "Zero-choice Lean 4 file must exist under formal/")
        lean_text = lean_file.read_text(encoding="utf-8")
        report = mod.audit_lean_axiom_hygiene(lean_text, rel_path=lean_file.name)
        self.assertEqual(report["passed"], True)
        self.assertEqual(report["public_theorem_count"], 25)
        self.assertEqual(report["missing_print_axioms"], [])

    def test_05_python_optimize_flag_preserves_runtime_failure_enforcement(self) -> None:
        probe = (
            "import sys; "
            f"sys.path.insert(0, {repr(str(_REPO_ROOT))}); "
            "from tools import erdos709_proofgate_verifier_and_m19_minimality as m; "
            "m.orient_bipartite_peel_k22([(0, 5), (0, 5)], 4)"
        )
        proc = subprocess.run(
            [sys.executable, "-O", "-c", probe],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("ValueError", proc.stderr)

    def test_06_all_68406_bipartite_graphs_le5_orient_constructively(self) -> None:
        res = mod.verify_all_68406_bipartite_le5()
        self.assertEqual(res["graphs_tested"], 68406)
        self.assertEqual(res["k22_cores_verified"], 100)

    def test_07_constructive_erdos709_le5_and_k1_impossibility(self) -> None:
        res = mod.verify_constructive_erdos709_le5_windows()
        self.assertGreaterEqual(res["windows_checked"], 2600)
        self.assertEqual(res["k1_impossibility_witnesses"], 13)

    def test_08_bezout_crt_90k19_degree6_polynomial_identity_and_collapse(self) -> None:
        res = mod.verify_bezout_crt_90k19_family(max_k=50)
        self.assertEqual(res["count"], 51)
        self.assertEqual(res["m_at_k0"], 19)
        self.assertEqual(res["x0_at_k0"], 4430608)
        self.assertEqual(res["start_at_k0_mod_lcm"], 1407302)

    def test_09_global_minimality_m_star_6_2_equals_19(self) -> None:
        res = mod.verify_global_minimality_m_star_6_2()
        self.assertEqual(res["m_star_6_2"], 19)
        self.assertEqual(res["subsets_verified_m7_to_m18"], 12376)
        self.assertEqual(res["subsets_verified_m19"], 6188)
        self.assertEqual(res["counterexamples_m7_to_m18"], 0)
        self.assertEqual(res["m19_crt_class_count"], 4)
        self.assertEqual(
            res["m19_distinct_cores"],
            [(13, 14, 15, 16, 17, 19), (13, 15, 16, 17, 18, 19)],
        )
        self.assertEqual(res["global_min_start_m19"], 1407302)
        self.assertEqual(res["global_min_offsets_0based"], (8, 9, 12, 25, 27))

    def test_10_oeis_a001971_capacity_law_and_n12_forced_353_contradiction(self) -> None:
        res = mod.verify_a001971_and_le12_rank_shift()
        self.assertEqual(
            res["a001971_v3_to_v24"][:10],
            [1, 1, 2, 3, 5, 6, 8, 10, 13, 15],
        )
        self.assertEqual(res["u_se_10"], 10)
        self.assertEqual(res["u_se_11"], 13)
        self.assertEqual(res["compositions_v11_total"], 45)
        self.assertEqual(res["corner_straddle_survivors"], [(3, 5, 3)])
        self.assertEqual(res["forced_3ap_indices"], (2, 3, 1, 2))
        self.assertEqual(res["contradiction_escapes"], 0)

    def test_11_cli_json_entrypoint_runs_cleanly_under_optimize_mode(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-O", str(pathlib.Path(mod.__file__).resolve()), "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn('"status": "VERIFIED"', proc.stdout)
        self.assertIn('"m_star_6_2": 19', proc.stdout)


if __name__ == "__main__":
    unittest.main()
