import ast
import importlib.util
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v10 as v10

HAS_ORTOOLS = importlib.util.find_spec("ortools") is not None


class TestShannonC75RamseyR310ColabV10(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cert_path = (
            ROOT
            / "data"
            / "verified_witnesses"
            / "strat_579767b764_v10_verified_witnesses_and_bicirculant_cert.json"
        )
        cls.nb_path = ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v10.ipynb"
        cls.cert = json.loads(cls.cert_path.read_text(encoding="utf-8"))

    def test_c7_5_367_independent_set_exact(self):
        sec = self.cert["shannon_c7_5_v10"]
        ver = v10.verify_c7_5_independent_set(sec["codewords"])
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["size"], 367)
        self.assertEqual(ver["conflicts"], 0)
        self.assertEqual(ver["sha256"], sec["sha256"])
        self.assertFalse(ver["target_368_reached"])
        self.assertFalse(sec["target_368_reached"])
        for cw in sec["codewords"][:15]:
            self.assertEqual(list(v10.decode_c7_5(v10.encode_c7_5(cw))), cw)

    @unittest.skipUnless(HAS_ORTOOLS, "ortools not installed in minimal CI environment")
    def test_c7_5_conflict_ball_cpsat_lns_smoke(self):
        sec = self.cert["shannon_c7_5_v10"]
        res = v10.run_c7_5_conflict_ball_cpsat_lns(
            seed_codewords=sec["codewords"],
            max_seconds=1.5,
            ball_min=16,
            ball_max=22,
            seed=42,
            workers=1,
        )
        self.assertTrue(res["valid"])
        self.assertEqual(res["conflicts"], 0)
        self.assertGreaterEqual(res["size"], 367)
        self.assertGreaterEqual(res["rounds"], 1)

    def test_ramsey_z20x2_bicirculant_global_min_and_cert(self):
        bc = self.cert["ramsey_r3_10_n40_bicirculant_z20x2_nonexistence"]
        self.assertEqual(bc["canonical_bicirculants_checked"], 292968)
        self.assertEqual(bc["r3_10_witnesses_found"], 0)
        gm = bc["global_min_bicirculant"]
        rebuilt = v10.build_z20_bicirculant_masks(
            int(gm["A_hex"], 16), int(gm["B_hex"], 16), int(gm["C_hex"], 16)
        )
        self.assertEqual(rebuilt, gm["adj_masks"])
        ver = v10.verify_ramsey_r3_k_masks(rebuilt, k=10)
        self.assertTrue(ver["symmetric_loopless"])
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["edges"], 180)
        self.assertEqual(ver["deg_min"], 9)
        self.assertEqual(ver["deg_max"], 9)
        self.assertEqual(ver["exact_Ik"], 80)
        self.assertFalse(ver["valid_r3_k_witness"])

    def test_ramsey_near_witnesses_exact_verification(self):
        nw = self.cert["ramsey_r3_10_n40_near_witnesses_v10"]
        self.assertFalse(nw["valid_r3_10_witness"])
        v_tf = v10.verify_ramsey_r3_k_masks(nw["best_tf_general"]["adj_masks"], k=10)
        self.assertTrue(v_tf["symmetric_loopless"])
        self.assertEqual(v_tf["triangles"], 0)
        self.assertEqual(v_tf["edges"], 179)
        self.assertEqual(v_tf["exact_Ik"], 19)
        self.assertFalse(v_tf["valid_r3_k_witness"])

        v_d9 = v10.verify_ramsey_r3_k_masks(nw["best_deg9_valid"]["adj_masks"], k=10)
        self.assertTrue(v_d9["symmetric_loopless"])
        self.assertEqual(v_d9["triangles"], 0)
        self.assertEqual(v_d9["edges"], 178)
        self.assertEqual(v_d9["deg_max"], 9)
        self.assertEqual(v_d9["exact_Ik"], 21)
        self.assertFalse(v_d9["valid_r3_k_witness"])

    def test_colab_notebook_schema_and_ast(self):
        nb = json.loads(self.nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 5)
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        self.assertGreaterEqual(len(code_cells), 4)
        for cell in code_cells:
            ast.parse("".join(cell["source"]))


if __name__ == "__main__":
    unittest.main()
