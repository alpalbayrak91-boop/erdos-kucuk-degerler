#!/usr/bin/env python3
"""Fast unit tests for tools/neon_erdos673_s3_referee.py (runs in <1s)."""

from fractions import Fraction
import importlib.util
from pathlib import Path
import unittest


def _load_module():
    candidates = [
        Path(__file__).resolve().parent.parent / "tools" / "neon_erdos673_s3_referee.py",
        Path(__file__).resolve().parent / "neon_erdos673_s3_referee.py",
    ]
    for p in candidates:
        if p.exists():
            spec = importlib.util.spec_from_file_location("neon_erdos673_s3_referee", p)
            mod = importlib.util.module_from_spec(spec)
            assert spec.loader is not None
            spec.loader.exec_module(mod)
            return mod
    raise FileNotFoundError("neon_erdos673_s3_referee.py not found")


MOD = _load_module()


class TestNeonErdos673S3Referee(unittest.TestCase):
    def test_s3_22_to_34_exact_and_hashes(self):
        rep = MOD.verify_all(exhaustive_limit=5000, prime_limit=23)
        self.assertEqual(rep["status"], "PASS")
        self.assertEqual(
            rep["s3_22_34_terms"],
            [
                262144, 472392, 531441, 823543, 1048576, 1179648, 1647086,
                2125764, 3294172, 4194304, 6291456, 6770688, 9765625,
            ],
        )
        self.assertEqual(rep["a227993_bfile_verified"], 55)
        self.assertEqual(rep["s3_44_sha256"], MOD.EXPECTED_SHA_S3_44)
        self.assertEqual(rep["s3_51_sha256"], MOD.EXPECTED_SHA_S3_51)
        self.assertEqual(rep["w_60_sha256"], MOD.EXPECTED_SHA_W_60)

    def test_four_and_five_prime_witnesses(self):
        self.assertEqual(MOD.factorize(6770688), {2: 12, 3: 1, 19: 1, 29: 1})
        self.assertEqual(MOD.G_fraction(6770688), Fraction(89, 1))
        self.assertEqual(MOD.W_self_convolution(6770688), 6770688 * 89)
        self.assertEqual(MOD.factorize(498091128), {2: 3, 3: 1, 23: 1, 71: 2, 179: 1})
        self.assertEqual(MOD.G_fraction(498091128), Fraction(78, 1))

    def test_height_closed_forms_r0_to_r3(self):
        # r=0: 2*3^3 = 54, G=4
        r0, g0 = MOD.G_height_closed_form(3, 2, 3)
        self.assertEqual((r0, g0), (0, Fraction(4, 1)))
        # r=1 (Family III): 3*2^9 = 1536 (G=13), 3*2^21 = 6291456 (G=30)
        self.assertEqual(MOD.G_height_closed_form(2, 3, 9), (1, Fraction(13, 1)))
        self.assertEqual(MOD.G_height_closed_form(2, 3, 21), (1, Fraction(30, 1)))
        # r=2: 5*2^26 = 335544320 = A227993(47), G=37
        self.assertEqual(MOD.G_height_closed_form(2, 5, 26), (2, Fraction(37, 1)))
        # r=3: 11*2^35 = 377957122048, G=49
        self.assertEqual(MOD.G_height_closed_form(2, 11, 35), (3, Fraction(49, 1)))

    def test_a227993_comment1_erratum(self):
        for m in range(1, 11):
            self.assertEqual(MOD.G_fraction(4 ** m), Fraction(m, 1))
            self.assertNotEqual(MOD.G_fraction(4 ** m), Fraction(2 * m, 1))

    def test_semiprime_never_integer(self):
        ps = [2, 3, 5, 7, 11, 13, 17, 19, 23]
        for i, p in enumerate(ps):
            for q in ps[i + 1:]:
                self.assertNotEqual(MOD.G_fraction(p * q).denominator, 1)

    def test_zero_chr36_policy(self):
        src = Path(MOD.__file__).read_text(encoding="utf-8")
        self.assertEqual(src.count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
