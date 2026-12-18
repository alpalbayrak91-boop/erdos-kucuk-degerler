"""Unit tests for COI=0 Independent Carbon 5-Engine Verifier (OEIS-94545-B97CC5-2)."""

from math import comb
import unittest
from verify_carbon_coi0_oeis94545 import (
    canonical_terms_sha256,
    engine1_raw_setcover_lsb,
    engine2_asym_2_5_8_lsb,
    engine3_staircase_5step_lsb,
    engine4_staircase_closed_form,
    engine5_order19_ogf_series,
)


class TestCarbonCOI0OEIS94545(unittest.TestCase):
    def test_canonical_r1_12_all_5_python_engines_and_sha256(self) -> None:
        expected_r1_12 = [
            256, 496, 628, 1092, 1094, 1822,
            2062, 3214, 3214, 4846, 5226, 7546,
        ]
        self.assertEqual(
            canonical_terms_sha256(expected_r1_12),
            "148840eae6e15acdedf6d9935b4693d2ffc3c35b859c1925e82ab7d8a2c10dd7",
        )
        ogf = engine5_order19_ogf_series(12)
        self.assertEqual(ogf, expected_r1_12)
        for R in range(1, 5):
            self.assertEqual(engine1_raw_setcover_lsb(R + 8, R), expected_r1_12[R - 1])
        for R in range(1, 7):
            self.assertEqual(engine2_asym_2_5_8_lsb(R + 8), expected_r1_12[R - 1])
        for R in range(1, 13):
            s = engine3_staircase_5step_lsb(R + 8)
            cf = engine4_staircase_closed_form(R)
            self.assertEqual(s, cf)
            self.assertEqual(s["rank"], expected_r1_12[R - 1])
            h = R + 8
            self.assertEqual(s["r1"] + s["k1"], h)
            self.assertEqual(s["r2"] + s["k2"], s["k1"] + comb(h, 2))
            self.assertEqual(s["r3"] + s["k3"], s["k2"] + comb(h, 3))

    def test_target_r16_25_exact_profiles_and_conservation(self) -> None:
        expected_profiles = {
            16: (15276, (1, 24, 276, 2024, 10626), (0, 0, 0)),
            17: (15276, (1, 24, 276, 2024, 10626), (1, 25, 301)),
            18: (20476, (1, 26, 324, 2574, 14626), (0, 1, 27)),
            19: (21232, (1, 26, 325, 2601, 15326), (1, 27, 351)),
            20: (27840, (1, 28, 378, 3276, 20474), (0, 0, 0)),
            21: (27842, (1, 28, 378, 3276, 20476), (1, 29, 407)),
            22: (35962, (1, 30, 434, 4030, 26972), (0, 1, 31)),
            23: (36954, (1, 30, 435, 4061, 27900), (1, 31, 465)),
            24: (46938, (1, 32, 496, 4960, 35960), (0, 0, 0)),
            25: (46938, (1, 32, 496, 4960, 35960), (1, 33, 529)),
        }
        ogf = engine5_order19_ogf_series(25)
        for R, (exp_rank, exp_r, exp_k) in expected_profiles.items():
            cf = engine4_staircase_closed_form(R)
            self.assertEqual(cf["rank"], exp_rank)
            self.assertEqual((cf["r0"], cf["r1"], cf["r2"], cf["r3"], cf["r4"]), exp_r)
            self.assertEqual((cf["k1"], cf["k2"], cf["k3"]), exp_k)
            self.assertEqual(ogf[R - 1], exp_rank)
            h = R + 8
            self.assertEqual(cf["r1"] + cf["k1"], h)
            self.assertEqual(cf["r2"] + cf["k2"], cf["k1"] + comb(h, 2))
            self.assertEqual(cf["r3"] + cf["k3"], cf["k2"] + comb(h, 3))
            self.assertEqual(2 * (cf["r0"] + cf["r1"] + cf["r2"] + cf["r3"]) + cf["r4"], exp_rank)

    def test_order19_ogf_and_5layer_plateaus_r1_150(self) -> None:
        ogf = engine5_order19_ogf_series(150)
        for R in range(1, 151):
            cf = engine4_staircase_closed_form(R)
            self.assertEqual(cf["rank"], ogf[R - 1])
        for m in range(1, 18):
            p0 = engine4_staircase_closed_form(8 * m)
            p1 = engine4_staircase_closed_form(8 * m + 1)
            for key in ("r0", "r1", "r2", "r3", "r4", "rank"):
                self.assertEqual(p1[key], p0[key])
            n0 = engine4_staircase_closed_form(8 * m + 4)
            n1 = engine4_staircase_closed_form(8 * m + 5)
            self.assertEqual(n1["rank"], n0["rank"] + 2)


if __name__ == "__main__":
    unittest.main()
