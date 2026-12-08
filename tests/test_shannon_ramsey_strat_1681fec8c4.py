import json
import pathlib
import sys
import unittest

REPO = pathlib.Path(__file__).resolve().parents[1]
if str(REPO / "tools") not in sys.path:
    sys.path.insert(0, str(REPO / "tools"))

import verify_shannon_ramsey_strat_1681fec8c4 as verifier


class TestShannonRamseyStrat1681FEC8C4(unittest.TestCase):
    def test_independent_zero_trust_verification(self) -> None:
        res = verifier.verify_all()
        self.assertTrue(res["ok"])
        sh_best = res["shannon_best_overall"]
        self.assertEqual(sh_best["size"], 367)
        self.assertEqual(sh_best["conflicts"], 0)
        self.assertEqual(sh_best["clique_violations"], 0)
        self.assertTrue(sh_best["non_isomorphic_to_ps367"])
        self.assertEqual(sh_best["lee_spectrum_sha256_16"], "20346e566e616c8d")
        self.assertEqual(sh_best["z2_unpaired"], 365)

        sh_nonps = res["shannon_cpp_best_nonps"]
        self.assertEqual(sh_nonps["size"], 365)
        self.assertEqual(sh_nonps["conflicts"], 0)
        self.assertEqual(sh_nonps["clique_violations"], 0)

        rm_best = res["ramsey_verified"]["cpsat_cegar_best"]
        self.assertEqual(rm_best["n"], 40)
        self.assertEqual(rm_best["edges"], 178)
        self.assertEqual(rm_best["triangles"], 0)
        self.assertEqual(rm_best["exact_I10"], 21)
        self.assertFalse(rm_best["is_ramsey_witness"])

        rm_alt = res["ramsey_verified"]["cpp_stage1_alt"]
        self.assertEqual(rm_alt["n"], 40)
        self.assertEqual(rm_alt["edges"], 179)
        self.assertEqual(rm_alt["triangles"], 0)
        self.assertEqual(rm_alt["exact_I10"], 150)

    def test_colab_notebooks_valid_json(self) -> None:
        for name in (
            "colab_shannon_c7_5_368_live_strat_1681fec8c4.ipynb",
            "colab_ramsey_r3_10_40_live_strat_1681fec8c4.ipynb",
        ):
            p = REPO / "notebooks" / name
            self.assertTrue(p.exists(), f"Missing notebook {p}")
            nb = json.loads(p.read_text(encoding="utf-8"))
            self.assertEqual(nb["nbformat"], 4)
            self.assertGreaterEqual(len(nb["cells"]), 3)
            code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
            self.assertTrue(any(c.get("outputs") for c in code_cells))


if __name__ == "__main__":
    unittest.main()
