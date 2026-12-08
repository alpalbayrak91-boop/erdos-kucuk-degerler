import json
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import b2_circulant_c13_exact_lrat_verifier_20261208 as mod


class TestB2CirculantC13(unittest.TestCase):
    def test_wave_construction_t4_to_t30(self):
        recs = mod.verify_wave_family(30)
        self.assertEqual(len(recs), 27)
        self.assertEqual(recs[0]["N"], 11)
        self.assertEqual(recs[1]["N"], 18)
        self.assertEqual(recs[2]["N"], 24)
        self.assertEqual(recs[3]["N"], 33)
        self.assertEqual(recs[4]["N"], 41)
        self.assertEqual(recs[-1]["N"], 492)

    def test_all_28_exact_records_and_lrat_files(self):
        path = os.path.join(ROOT, "data", "b2_circulant_c13_exact_20261208.json")
        self.assertTrue(os.path.exists(path))
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        recs = data["records"]
        self.assertEqual(len(recs), 28)
        seq = []
        for n in range(7, 35):
            r = recs[str(n)]
            self.assertEqual(r["n"], n)
            self.assertEqual(r["b2_exact"], mod.conjectured_b2(n))
            adj = mod.build_circulant_c13(n)
            ok, hist = mod.simulate_b2(adj, r["witness_seeds"])
            self.assertTrue(ok)
            self.assertEqual(hist, r["witness_history"])
            self.assertIn("VERIFIED_CPP", r["lrat_check"])
            self.assertIn("rat_steps=0", r["lrat_check"])
            seq.append(r["b2_exact"])
        expected = [4] * 5 + [5] * 7 + [6] * 6 + [7] * 9 + [8]
        self.assertEqual(seq, expected)

    def test_strictly_beats_c12_square(self):
        for T in range(4, 50):
            self.assertGreater(mod.n_max_formula(T), T * (T + 1) // 2)


if __name__ == "__main__":
    unittest.main()
