import json
import math
import unittest
from pathlib import Path


class TestStrat3C472BFFAESvdJson(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        candidates = [
            Path("data/strat_3c472bffae_svd_n64_n128.json"),
            Path("strat_3c472bffae_svd_n64_n128.json"),
        ]
        for p in candidates:
            if p.exists():
                cls.data = json.loads(p.read_text(encoding="utf-8"))
                return
        raise FileNotFoundError("strat_3c472bffae_svd_n64_n128.json not found")

    def test_metadata_and_counts(self):
        self.assertEqual(self.data["paket_kodu"], "STRAT-3C472BFFAE")
        self.assertEqual(self.data["oeis_ref"], "A144926")
        self.assertEqual(len(self.data["main_svd_benchmarks"]), 8)
        self.assertEqual(len(self.data["arithmetic_phase_probe"]), 8)

    def test_cdf_monotonicity_and_toeplitz_beats_iid(self):
        by_key = {(r["n"], r["ensemble"]): r for r in self.data["main_svd_benchmarks"]}
        for r in self.data["main_svd_benchmarks"] + self.data["arithmetic_phase_probe"]:
            cdf = r["spielman_teng_tail_cdf"]
            xs = sorted(cdf.keys(), key=float)
            vals = [cdf[x] for x in xs]
            self.assertEqual(vals, sorted(vals))
            for v in vals:
                self.assertGreaterEqual(v, 0.0)
                self.assertLessEqual(v, 1.0)
        for n in (64, 128):
            self.assertGreater(
                by_key[(n, "toeplitz")]["sqrt_n_smin"]["median"],
                3.0 * by_key[(n, "iid")]["sqrt_n_smin"]["median"],
            )
            self.assertGreater(by_key[(n, "circulant")]["singular_rate"], 0.10)

    def test_exact_oeis_a144926_and_dichotomy(self):
        expected = [0, 4, 2, 8, 2, 40, 2, 128, 62, 504, 2, 1768]
        rows = self.data["exact_s_circ_n1_to_12"]
        self.assertEqual([r["S_circ"] for r in rows], expected)
        for r in rows:
            n = r["n"]
            self.assertEqual(r["S_circ"] == 2, r["is_odd_prime"])
            if r["max_proper_divisor_2pow_lb"] > 0:
                self.assertGreaterEqual(r["S_circ"], r["max_proper_divisor_2pow_lb"])
            if r["even_central_binom_lb"] is not None:
                self.assertEqual(r["even_central_binom_lb"], math.comb(n, n // 2))
                self.assertGreaterEqual(r["S_circ"], r["even_central_binom_lb"])


if __name__ == "__main__":
    unittest.main()
