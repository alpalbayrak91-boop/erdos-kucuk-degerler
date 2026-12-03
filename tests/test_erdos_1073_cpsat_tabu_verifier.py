import unittest

from tools.erdos_1073_cpsat_tabu_verifier import (
    EXISTING_8_WITNESSES,
    OEIS_A256519_LT_5200,
    cpsat_optimize_witnesses,
    exact_scan_prime_hits,
    extended_prime_pool_for_n_range,
    generate_composite_divisors,
    run_full_audit,
    tabu_search_high_yield_n,
    verify_witness,
)


class TestErdos1073CpSatTabuVerifier(unittest.TestCase):
    def test_existing_8_witnesses_and_inequalities(self):
        hits, _ = exact_scan_prime_hits(5200)
        u_to_ns = generate_composite_divisors(hits, 5200)
        self.assertEqual(sorted(u_to_ns.keys()), OEIS_A256519_LT_5200)
        for u in EXISTING_8_WITNESSES:
            self.assertIn(u, u_to_ns)
            rec = verify_witness(u, u_to_ns[u][0], method="unittest", seed=0)
            self.assertEqual(rec.status, "DOGRULANMIS")
            self.assertTrue(rec.is_composite)
            self.assertTrue(rec.divides_n_fact_plus_1)
            self.assertTrue(rec.sq_bound_ok)
            self.assertTrue(rec.min25_bound_ok)

    def test_negative_rejection_labels(self):
        for u, n in [(7, 3), (24, 4), (15, 4), (100, 9)]:
            rec = verify_witness(u, n, method="unittest_neg", seed=0)
            self.assertEqual(rec.status, "REDDEDILMIS")

    def test_exact_ax_checkpoints_up_to_100k(self):
        hits, _ = exact_scan_prime_hits(100_000)
        u_to_ns = generate_composite_divisors(hits, 100_000)
        us = sorted(u_to_ns.keys())
        expected = {25: 0, 26: 1, 100: 1, 500: 4, 1000: 7, 5000: 22, 5200: 24, 10000: 28, 50000: 47, 100000: 60}
        for x, cnt in expected.items():
            self.assertEqual(sum(1 for u in us if u < x), cnt, f"Mismatch at A({x})")

    def test_cpsat_and_tabu_deterministic_reproducibility(self):
        ext_hits = extended_prime_pool_for_n_range(600, 10_000)
        cp1 = cpsat_optimize_witnesses(ext_hits, u_cap=10**8, seed=1073)
        self.assertEqual(cp1["negative_u_lt_25_status"], "INFEASIBLE")
        self.assertEqual(cp1["negative_u_lt_25_label"], "REDDEDILMIS")
        tight_us = [r["u"] for r in cp1["top_tightest_ratio"][:3]]
        self.assertEqual(tight_us, [25, 169, 316969])
        for r in cp1["top_max_omega"]:
            self.assertEqual(r["status"], "DOGRULANMIS")

        tb1 = tabu_search_high_yield_n(ext_hits, n_min=4, n_max=600, seed=107302, iterations=120)
        tb2 = tabu_search_high_yield_n(ext_hits, n_min=4, n_max=600, seed=107302, iterations=120)
        self.assertEqual(tb1, tb2)
        self.assertGreater(len(tb1["top_high_yield_n"]), 0)

    def test_full_audit_smoke(self):
        res = run_full_audit(x_limit=50_000, ext_n_max=600, ext_p_max=10_000)
        self.assertTrue(res["a256519_lt_5200_exact_match"])
        self.assertEqual(len(res["existing_8_witnesses"]), 8)
        self.assertTrue(all(r["status"] == "DOGRULANMIS" for r in res["existing_8_witnesses"]))
        self.assertTrue(all(r["status"] == "REDDEDILMIS" for r in res["negative_rejected_cases"]))


if __name__ == "__main__":
    unittest.main()
