import unittest
from verify_r16_18_exact import (
    method1_direct_gf2,
    method2_schur_3x3_exact,
    quasipoly,
    expected_nK,
)


class TestOEIS94545SetCoverGF2(unittest.TestCase):
    def test_direct_vs_schur_vs_quasipoly_r1_4(self):
        expected = [256, 496, 628, 1092]
        for R, exp in enumerate(expected, start=1):
            h = R + 8
            m1 = method1_direct_gf2(h, R)
            m2, nS, rL, nK, nM, rred = method2_schur_3x3_exact(h, brute_c7=True)
            m3 = quasipoly(R)
            self.assertEqual(m1, exp)
            self.assertEqual(m2, exp)
            self.assertEqual(m3, exp)
            self.assertEqual(nK, expected_nK(R))
            self.assertEqual(rL + nK, nS)
            self.assertEqual(2 * rL + rred, exp)

    def test_r16_20_exact_schur(self):
        expected = {16: 15276, 17: 15276, 18: 20476, 19: 21232, 20: 27840}
        for R, exp in expected.items():
            h = R + 8
            rank, nS, rL, nK, nM, rred = method2_schur_3x3_exact(h, brute_c7=False)
            self.assertEqual(rank, exp)
            self.assertEqual(quasipoly(R), exp)
            self.assertEqual(nK, expected_nK(R))
            self.assertEqual(2 * rL + rred, exp)

    def test_plateau_and_near_plateau_identities(self):
        for m in range(1, 25):
            self.assertEqual(quasipoly(8 * m + 1), quasipoly(8 * m))
            self.assertEqual(quasipoly(8 * m + 5), quasipoly(8 * m + 4) + 2)


if __name__ == "__main__":
    unittest.main()
