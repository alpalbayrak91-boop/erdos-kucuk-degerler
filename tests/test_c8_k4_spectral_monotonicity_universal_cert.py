import math
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
import c8_k4_spectral_monotonicity_universal_cert as mod


class TestC8K4SpectralMonotonicityUniversal(unittest.TestCase):
    def test_d8_partition_covers_all_70_subsets(self):
        sizes = mod.verify_d8_partition()
        self.assertEqual(len(sizes), 8)
        self.assertEqual(sum(sizes.values()), 70)
        self.assertEqual(sizes[(0, 2, 4, 6)], 2)

    def test_all_7_non_me_orbits_positive_cone(self):
        certs = mod.compute_exact_certificates()
        self.assertEqual(len(certs), 7)
        expected_min = {
            "orb0123": 437.019,
            "orb0124": 282.509,
            "orb0125": 192.0,
            "orb0134": 192.0,
            "orb0135": 74.980,
            "orb0136": 74.980,
            "orb0145": 256.0,
        }
        for name, (S, terms, min_val) in certs.items():
            self.assertGreater(len(terms), 40)
            self.assertAlmostEqual(min_val, expected_min[name], places=2)
            for _, u, v in terms:
                self.assertGreaterEqual(u, 0)
                if v < 0:
                    self.assertLessEqual(2 * v * v, u * u)
                self.assertGreater(u + v * math.sqrt(2.0), 0.0)

    def test_no_ascii_36_in_artifacts(self):
        base = os.path.join(os.path.dirname(__file__), "..")
        for rel in (
            "tools/c8_k4_spectral_monotonicity_universal_cert.py",
            "formal/C8K4QSqrt2UniversalPureInit.lean",
        ):
            p = os.path.join(base, rel)
            if os.path.exists(p):
                with open(p, "r", encoding="utf-8") as f:
                    data = f.read()
                self.assertEqual(data.count(chr(36)), 0, f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
