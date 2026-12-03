"""STRAT-549A7564FE independent unit tests:
1) N=33 global MILP witness (20,991 total / 17,053 confs>=5, |G|=524, 137,026 pairwise AP checks).
2) c=6 (3+3) universal blocked-pair verification (d1 odd -> {d1, 4*s2*d2}, d1 even -> {4*d1, s2*d2}, sporadic (2,3,+1) -> {-4, 3}).
3) CROSS-ORBIT Lemma 5b-ii verification (c1>=4, m1!=m2, p1={d1,-8*d1} and rescue pair {-8*d1,-d1}).
4) USD currency hygiene (zero ASCII-36 byte in docs/data/formal).
"""
from __future__ import annotations

import json
import math
import pathlib
import unittest
from itertools import combinations

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "data" / "erdos272_strat549_n33_global_milp_cert.json"
LEAN_PATH = REPO_ROOT / "formal" / "Erdos272CrossOrbitLemma5biiAndC6.lean"
DOC_PATH = REPO_ROOT / "docs" / "erdos272_strat549_c6_33_and_cross_orbit_closure.md"


def odd_part(n: int) -> int:
    n = abs(n)
    while n > 0 and n % 2 == 0:
        n //= 2
    return n


def is_ap(elems) -> bool:
    arr = sorted(set(elems))
    if len(arr) == 0:
        return False
    if len(arr) <= 2:
        return True
    d = arr[1] - arr[0]
    return all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def is_good(u: int, v: int) -> bool:
    return v == -u or v == 2 * u or u == 2 * v


def a_min(u: int, v: int) -> set[int]:
    d = math.gcd(abs(u), abs(v))
    lo, hi = min(0, u, v), max(0, u, v)
    return set(range(lo, hi + 1, d))


def can_in_pd(u: int, v: int, c_set: set[int]) -> bool:
    pts = [x for x in a_min(u, v) if x != 0 and x not in c_set]
    return is_ap(pts)


class TestErdos272Strat549Closure(unittest.TestCase):
    def test_files_exist_and_no_currency_symbol(self) -> None:
        for p in (CERT_PATH, LEAN_PATH, DOC_PATH):
            self.assertTrue(p.is_file(), f"Missing {p}")
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden currency symbol in {p}")
        lean_text = LEAN_PATH.read_text(encoding="utf-8")
        import re
        code_only = re.sub(r"/-.*?-\/", "", lean_text, flags=re.S)
        code_only = re.sub(r"--.*", "", code_only)
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"\bdecide\b")
        self.assertNotRegex(code_only, r"\bnative_decide\b")
        self.assertIn("theorem cross_orbit_step6_not_in_Pd", lean_text)
        self.assertIn("theorem cross_orbit_rescue_pair_not_in_Pd", lean_text)
        self.assertIn("theorem c6_33_odd_d1_not_in_Pd", lean_text)
        self.assertIn("theorem c6_33_even_d1_not_in_Pd", lean_text)
        self.assertIn("theorem c6_33_sporadic_2_3_blocked_pair", lean_text)

    def test_n33_global_milp_certificate_and_524_family(self) -> None:
        data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["N"], 33)
        self.assertEqual(data["total_big_candidates"], 20991)
        self.assertEqual(data["confs_ge_5_candidates"], 17053)
        self.assertEqual(data["certified_optimal_Z_minus_R"], 11)
        self.assertEqual(data["certified_global_max_G"], 524)
        self.assertEqual(data["certified_min_deficit"], 4)
        self.assertEqual(data["optimality_gap"], 0.0)
        self.assertEqual(data["verified_pairwise_ap_checks"], 137026)

        c_set = set(data["C_shifted"])
        interval = set(range(-16, 17)) - {0}
        q_set = interval - c_set
        z_sets = [frozenset(s) for s in data["optimal_Z_shifted"]]
        r_pairs = {tuple(sorted(p)) for p in data["removed_KQ_pairs_shifted"]}
        self.assertEqual(len(z_sets), 15)
        self.assertEqual(len(r_pairs), 4)

        family = [frozenset({0, q}) for q in sorted(q_set)]
        for u, v in combinations(sorted(interval), 2):
            if not (u in c_set and v in c_set) and (u, v) not in r_pairs:
                family.append(frozenset({0, u, v}))
        family.extend(z_sets)
        self.assertEqual(len(family), 524)
        self.assertEqual(len(set(family)), 524)
        for a in family:
            self.assertTrue(is_ap(a & q_set))
        for i in range(len(family)):
            for j in range(i + 1, len(family)):
                self.assertTrue(is_ap(family[i] & family[j]))

    def test_c6_33_universal_not_in_pd_and_sporadic(self) -> None:
        tested = 0
        for d1 in range(1, 20):
            for d2 in range(d1 + 1, 30):
                if math.gcd(d1, d2) != 1 or odd_part(d1) == odd_part(d2):
                    continue
                for s2 in (1, -1):
                    c_set = {d1, -2 * d1, 4 * d1, s2 * d2, -2 * s2 * d2, 4 * s2 * d2}
                    if d1 % 2 == 1:
                        self.assertFalse(can_in_pd(d1, 4 * s2 * d2, c_set))
                    else:
                        self.assertFalse(can_in_pd(4 * d1, s2 * d2, c_set))
                    tested += 1
        self.assertGreater(tested, 300)
        # Sporadic (2, 3, +1): {-4, 3} is not in P_1
        self.assertFalse(can_in_pd(-4, 3, {-6, -4, 2, 3, 8, 12}))

    def test_lemma5bii_cross_orbit_not_in_pd(self) -> None:
        c1 = {1, -2, 4, -8}
        for m2 in (3, 5, 7, 9, 11):
            for k in range(4):
                d2 = (2 ** k) * m2
                for s2 in (1, -1):
                    c2 = {s2 * d2, -2 * s2 * d2, 4 * s2 * d2}
                    c_set = c1 | c2
                    self.assertFalse(can_in_pd(1, -8, c_set))
                    self.assertFalse(can_in_pd(-8, -1, c_set))


if __name__ == "__main__":
    unittest.main()
