import unittest
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import konu12_fj_bivariate_nodal_and_n18_suite as mod


class TestKonu12FjBivariateNodalAndN18Suite(unittest.TestCase):
    def test_01_asymmetric_double_star_exact_matrix_parity(self) -> None:
        self.assertEqual(mod.verify_asymmetric_double_star_matrix_parity(5), 15)

    def test_02_cubic_asymptote_and_desert_a5_to_12(self) -> None:
        phase = mod.compute_bivariate_phase_diagram()
        self.assertEqual(phase["cubic_asymptote_at_12"], -104)
        self.assertEqual(phase["cubic_asymptote_at_13"], 144)
        self.assertEqual(phase["small_island_count"], 8)
        self.assertEqual(phase["desert_n11_to_40_paradox_free_double_stars"], 0)
        for a in range(5, 13):
            for b in [a, a + 1, a + 25, a + 500]:
                self.assertGreater(mod.p_v_lu16(a, b), 0)

    def test_03_true_min_reentry_n41_and_sharp_a13(self) -> None:
        self.assertEqual(mod.p_v_lu16(13, 230), 12318446336)
        self.assertEqual(mod.p_v_lu16(13, 231), -17958081040)
        self.assertLess(mod.p_v_lu16(19, 20), 0)
        self.assertLess(mod.p_v_lu16(20, 19), 0)
        self.assertLess(mod.p_lu_lv16(19, 20), 0)

    def test_04_heavier_hub_chord_strict_dominance(self) -> None:
        for a in range(1, 35):
            for b in range(a + 1, 36):
                self.assertGreater(mod.p_v_lu16(a, b), mod.p_v_lu16(b, a))
                self.assertLess(mod.p_lu_lv16(a, b), 0)

    def test_05_symmetric_caterpillar_nodal_decoupling(self) -> None:
        self.assertEqual(mod.verify_symmetric_caterpillar_nodal_parity(), 12)
        self.assertEqual(Fraction(2 * (1 + 6 - 8), 5 * 81), Fraction(-2, 405))

    def test_06_exact_python_tree_census_n3_to_9(self) -> None:
        rows = mod.exact_python_census(9)
        self.assertEqual(rows, mod.EXPECTED_N3_TO_18[:7])
        self.assertEqual([r["P"] for r in rows], [0, 0, 1, 3, 9, 21, 45])
        self.assertEqual([r["P_edges"] for r in rows], [0, 0, 3, 13, 59, 204, 637])
        self.assertEqual([r["P_max"] for r in rows], [0, 0, 3, 6, 9, 15, 22])

    def test_07_c99_fast_verifier_parity_if_gcc_available(self) -> None:
        res = mod.run_c_verifier_if_available(16)
        if res["compiled"]:
            self.assertEqual(res["trees_verified"], 32506)

    def test_08_opsec_no_dollar_sign(self) -> None:
        for rel in [
            "tools/konu12_fj_bivariate_nodal_and_n18_suite.py",
            "tools/konu12_fj_n18_fast_verifier.c",
            "formal/Konu12FriedkinJohnsenAsymmetricBivariateAndNodalSoundness.lean",
        ]:
            p = ROOT / rel
            if p.exists():
                self.assertNotIn(b"\x24", p.read_bytes())


if __name__ == "__main__":
    unittest.main()
