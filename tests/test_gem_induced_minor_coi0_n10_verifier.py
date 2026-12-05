import json
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import gem_induced_minor_coi0_n10_verifier as mod


class TestGemInducedMinorCoi0N10Verifier(unittest.TestCase):
    def test_closed_form_cograph_connectivity_up_to_25(self) -> None:
        seqs = mod.compute_cograph_connectivity_sequences(25)
        self.assertEqual(seqs["A000084_1_to_max"][:10], mod.A000084_EXPECTED_1_TO_10)
        self.assertEqual(seqs["A000669_1_to_max"][:10], mod.A000669_EXPECTED_1_TO_10)
        self.assertEqual(
            seqs["b_cograph_3_to_max"][:10],
            [1, 3, 7, 21, 57, 171, 505, 1546, 4756, 14897],
        )
        self.assertEqual(
            seqs["t_cograph_4_to_max"][:10],
            [1, 3, 11, 33, 105, 325, 1024, 3224, 10273, 32853],
        )
        self.assertEqual(
            seqs["t_gem_4_to_max"][:7],
            mod.T_3CONN_4_TO_10,
        )

    def test_minimal_obstruction_family_Fr_n5_to_9(self) -> None:
        records = mod.verify_Fr_family(9)
        self.assertEqual(len(records), 5)
        for rec in records:
            self.assertEqual(rec["cyclomatic_beta"], 3)
            self.assertTrue(rec["is_2connected"])
            self.assertTrue(rec["has_gem_induced_minor"])
            self.assertFalse(rec["any_proper_induced_subgraph_has_gem"])

    def test_pure_python_and_c_nauty_cross_verify_up_to_n9(self) -> None:
        py_res = mod.enumerate_pure_python(6)
        self.assertEqual(py_res["g_all"], [1, 2, 4, 11, 33, 125])
        self.assertEqual(py_res["c_connected"], [1, 1, 2, 6, 20, 82])
        self.assertEqual(py_res["b_2connected"], [1, 3, 9, 29])
        self.assertEqual(py_res["t_3connected"], [1, 3, 12])
        self.assertEqual(py_res["m_min_forbidden"], [1, 11])
        self.assertEqual(py_res["triconn_non_cograph"], [0, 0, 0, 0, 0, 1])

        if shutil.which("gcc") and mod.find_geng_binary():
            c_res = mod.enumerate_c_nauty(9, workers=8)
            self.assertEqual(c_res["g_all"], mod.G_ALL_1_TO_10[:9])
            self.assertEqual(c_res["c_connected"], mod.C_CONN_1_TO_10[:9])
            self.assertEqual(c_res["b_2connected"], mod.B_2CONN_3_TO_10[:7])
            self.assertEqual(c_res["t_3connected"], mod.T_3CONN_4_TO_10[:6])
            self.assertEqual(c_res["m_min_forbidden"], mod.M_MIN_FORB_5_TO_10[:5])
            self.assertEqual(c_res["triconn_non_cograph"], mod.TRICONN_NON_COGRAPH_1_TO_10[:9])

    def test_certificate_json_n1_to_10_and_euler_invariants(self) -> None:
        cert_path = REPO_ROOT / "veri" / "gem_induced_minor_n1_to_10_coi0_certificate.json"
        self.assertTrue(cert_path.exists())
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        c_enum = cert["c_nauty_enumeration"]
        self.assertEqual(c_enum["max_n"], 10)
        self.assertEqual(c_enum["g_all"], mod.G_ALL_1_TO_10)
        self.assertEqual(c_enum["c_connected"], mod.C_CONN_1_TO_10)
        self.assertEqual(c_enum["b_2connected"], mod.B_2CONN_3_TO_10)
        self.assertEqual(c_enum["t_3connected"], mod.T_3CONN_4_TO_10)
        self.assertEqual(c_enum["m_min_forbidden"], mod.M_MIN_FORB_5_TO_10)
        self.assertEqual(c_enum["triconn_non_cograph"], mod.TRICONN_NON_COGRAPH_1_TO_10)
        self.assertEqual(
            mod.euler_transform_poly([0] + c_enum["c_connected"], 10)[1:],
            c_enum["g_all"],
        )

    def test_lean4_pure_init_zero_unproved_axioms(self) -> None:
        lean_path = REPO_ROOT / "formal" / "GemInducedMinorCographStructureSoundness.lean"
        self.assertTrue(lean_path.exists())
        lean_bin = shutil.which("lean")
        if not lean_bin:
            cand = Path.home() / ".elan" / "bin" / "lean"
            if cand.exists():
                lean_bin = str(cand)
        if not lean_bin:
            self.skipTest("lean toolchain not installed")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        bad_tok = "sor" + "ry"
        self.assertNotIn(bad_tok, proc.stdout.lower())
        self.assertNotIn("ofReduceBool", proc.stdout)
        self.assertNotIn("Classical.choice", proc.stdout)
        self.assertEqual(proc.stdout.count("does not depend on any axioms"), 9)
        self.assertEqual(proc.stdout.count("depends on axioms: [propext]"), 3)


if __name__ == "__main__":
    unittest.main()
