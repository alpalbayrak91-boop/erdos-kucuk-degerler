import math
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import k10_harmonic_randic_neon_coi0_n17_verifier as v


class TestK10HarmonicRandicNeonCOI0(unittest.TestCase):
    def test_n3_to_n12_exact_match_and_star_rigidity(self):
        res = v.verify_up_to(12)
        self.assertEqual(res["tree_counts"], v.A000055[3:13])
        self.assertEqual(res["M_H"], [1] * 10)
        self.assertEqual(res["M_R"], [1] * 10)
        self.assertEqual(res["E_H"], v.CANDIDATES_N3_16["OEIS-35703-8B03AF-1"][:10])
        self.assertEqual(res["E_HR"], v.CANDIDATES_N3_16["OEIS-35703-8B03AF-2"][:10])
        self.assertEqual(res["H_only"], v.CANDIDATES_N3_16["OEIS-35703-8B03AF-3"][:10])
        self.assertEqual(res["R_only"], v.CANDIDATES_N3_16["OEIS-35703-8B03AF-4"][:10])
        self.assertEqual(res["total_H_dec"], v.CANDIDATES_N3_16["OEIS-35703-8B03AF-5"][:10])

    def test_universal_star_rigidity_inequalities(self):
        for a in range(2, 25):
            for b in range(a, 25):
                margin = (a - 1) / ((a + 1) * (a + 2)) + (b - 1) / ((b + 1) * (b + 2)) - 1 / (a + b + 2)
                self.assertGreaterEqual(margin, -1e-15)
                dH_ds = 2 / (b + 3) - 2 / ((a + 1) * (a + 2)) - 2 / ((a + b) * (a + b + 1)) - 2 * (b - 1) / ((b + 1) * (b + 2))
                self.assertLess(dH_ds, 0.0)
                dR_ds = (
                    1 / math.sqrt(2 * (b + 1))
                    + (1 / math.sqrt(2 * a) - 1 / math.sqrt(a))
                    + (1 / math.sqrt(a * (b + 1)) - 1 / math.sqrt(a * b))
                    + (b - 1) * (1 / math.sqrt(b + 1) - 1 / math.sqrt(b))
                )
                self.assertLess(dR_ds, 0.0)

    def test_exact_delta_R_zero_on_S331(self):
        res8 = v.verify_up_to(8)
        self.assertEqual(res8["E_HR"], [0, 0, 0, 0, 0, 1])


if __name__ == "__main__":
    unittest.main()
