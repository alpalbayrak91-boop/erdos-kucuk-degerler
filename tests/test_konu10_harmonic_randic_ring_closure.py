import unittest
from fractions import Fraction
from decimal import Decimal
import sys
import os

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))
import konu10_harmonic_randic_ring_closure_20261205 as mod


class TestHarmonicRandicRingClosure(unittest.TestCase):
    def test_pure_ast_zero_globals_and_no_chr36(self):
        self.assertEqual(mod.harmonic_ring_closure_gate.__code__.co_names, ())
        src_path = mod.__file__
        with open(src_path, "r", encoding="utf-8") as f:
            txt = f.read()
        self.assertEqual(txt.count(chr(36)), 0)

    def test_n6_unique_exact_zero_witness_s221(self):
        # S(2,2,1): deg [3, 2, 1, 2, 1, 1], chord (1, 4): u=1 (deg 2, nbrs [3,1]), v=4 (deg 1, nbrs [2])
        sign, num, den = mod.harmonic_ring_closure_gate(2, 1, [3, 1], [2])
        self.assertEqual(sign, 0)
        self.assertEqual(num, 0)

    def test_n10_unique_h_only_witness_broom_b10_5(self):
        # Broom B(10,5): chord (0, 2): u=0 (deg 2, nbrs [2,5]), v=2 (deg 2, nbrs [2,2])
        sign, num, den = mod.harmonic_ring_closure_gate(2, 2, [2, 5], [2, 2])
        self.assertEqual(sign, -1)
        self.assertEqual(Fraction(num, den), Fraction(-1, 420))
        # Independent 60-digit Decimal check for Randic > 0
        adj = [[1, 5], [0, 2], [1, 3], [2, 4], [3], [0, 6, 7, 8, 9], [5], [5], [5], [5]]
        deg = [len(a) for a in adj]
        dR = mod.exact_dR_decimal(adj, deg, 0, 2)
        self.assertGreater(dR, Decimal("0.000049"))
        self.assertLess(dR, Decimal("0.000050"))

    def test_leaf_leaf_universal_barrier(self):
        for a in range(2, 15):
            for b in range(2, 15):
                sign, num, den = mod.harmonic_ring_closure_gate(1, 1, [a], [b])
                self.assertEqual(sign, 1)
                self.assertGreaterEqual(Fraction(num, den), Fraction(1, 6))

    def test_exact_census_n3_to_n11(self):
        out = mod.run_census(max_n=11, verify_gate_upto=11)
        self.assertEqual(out["gate_mismatches"], 0)
        rows = {r["n"]: r for r in out["rows"]}
        for n in range(3, 12):
            self.assertEqual(rows[n]["M_H"], 1)
            self.assertEqual(rows[n]["M_R"], 1)
        self.assertEqual([rows[n]["E_H"] for n in range(3, 12)], [0, 0, 0, 1, 2, 7, 16, 42, 98])
        self.assertEqual([rows[n]["H_only"] for n in range(3, 12)], [0, 0, 0, 0, 0, 0, 0, 1, 3])
        self.assertEqual([rows[n]["R_only"] for n in range(3, 12)], [0, 0, 0, 1, 2, 6, 14, 37, 100])
        self.assertEqual([rows[n]["C_H"] for n in range(3, 12)], [0, 2, 4, 15, 41, 130, 365, 1105, 3117])


if __name__ == "__main__":
    unittest.main()
