#!/usr/bin/env python3
"""Unit test suite for Erdos Problem 1052 OM-EMIR-43 audit and structural bounds.

Zero bare assert (python3 -O -W error safe) and zero ASCII-36 characters.
"""
from __future__ import annotations

import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
for candidate in (HERE, HERE.parent):
    if (candidate / "erdos_1052_om_emir_43_audit_20261221.py").is_file():
        if str(candidate) not in sys.path:
            sys.path.insert(0, str(candidate))
        break

import erdos_1052_om_emir_43_audit_20261221 as mod


class TestErdos1052OmEmir43Audit(unittest.TestCase):
    def test_01_known_5_upns_dual_verification(self) -> None:
        recs = mod.verify_known_5_upns()
        self.assertEqual([r["n"] for r in recs], [6, 60, 90, 87360, 146361946186458562560000])
        self.assertEqual([r["omega"] for r in recs], [2, 3, 3, 5, 12])
        self.assertEqual([r["unitary_divisor_count"] for r in recs], [4, 8, 8, 32, 4096])
        self.assertEqual([r["v2_n"] for r in recs], [1, 2, 1, 6, 18])
        self.assertEqual([r["sum_v2_odd_plus_1"] for r in recs], [2, 3, 2, 7, 19])

    def test_02_exact_3free_2adic_pareto_bound_ge_242(self) -> None:
        res = mod.verify_3free_pareto_bound(242)
        self.assertTrue(res["frei_r142_lt_2"])
        self.assertTrue(res["frei_r143_gt_2"])
        self.assertTrue(res["a240_strictly_infeasible"])
        self.assertEqual(res["first_feasible_even_a"], 242)
        self.assertTrue(res["min_n_gt_10_pow_466"])
        self.assertEqual(res["min_n_decimal_digits"], 467)

    def test_03_exact_v2_exclusion_1_to_15_and_17_19(self) -> None:
        exps = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21]
        cert = mod.exclude_upn_by_v2(exps, opp_limit=2_500_000)
        for a in exps:
            self.assertEqual(cert[a]["open_branches"], 0, f"Open branch remained at a={a}")
        self.assertEqual([n for n, _ in cert[1]["solutions"]], [6, 90])
        self.assertEqual([n for n, _ in cert[2]["solutions"]], [60])
        self.assertEqual([n for n, _ in cert[6]["solutions"]], [87360])
        for a in exps:
            if a not in (1, 2, 6):
                self.assertEqual(cert[a]["solutions"], [], f"Unexpected UPN at a={a}")

    def test_04_primitive_unitary_nondeficient_sieve_equivalence(self) -> None:
        s1, s2 = mod.primitive_unitary_nondeficient_sieve(3500)
        self.assertEqual(s1, s2)
        self.assertEqual(
            s1[:25],
            [
                6, 60, 70, 90, 840, 924, 1092, 1386, 1428, 1430,
                1596, 1638, 1870, 2002, 2090, 2142, 2210, 2394, 2470, 2530,
                2970, 2990, 3190, 3230, 3410,
            ],
        )

    def test_05_exact_omega_1_to_5_census(self) -> None:
        counts = mod.count_primitive_unitary_by_omega(max_k=5, pp_limit=100000)
        self.assertEqual(
            [counts[k]["primitive_unitary_nondeficient"] for k in range(1, 6)],
            [0, 1, 3, 30, 916],
        )
        self.assertEqual(
            [counts[k]["unitary_perfect"] for k in range(1, 6)],
            [0, 1, 2, 0, 1],
        )
        self.assertEqual(
            [counts[k]["primitive_unitary_abundant_A302573"] for k in range(1, 6)],
            [0, 0, 1, 30, 915],
        )


if __name__ == "__main__":
    unittest.main()
