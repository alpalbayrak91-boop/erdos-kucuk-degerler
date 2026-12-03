"""Independent unit test verifying EYLEM-64949 (STRAT-511D1F951A)
BOSLUK-H4-1 analytical lemmas and BOSLUK-H4-2 N=33 global MILP witness.
"""

from __future__ import annotations

import json
import math
import pathlib
import unittest
from itertools import combinations

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
WITNESS_PATH = REPO_ROOT / "data" / "erdos272_n33_h4_case3_global_milp_witness.json"
NOTE_PATH = REPO_ROOT / "docs" / "erdos272_bosluk_h4_1_h4_2_closure_note.md"


def is_ap(elems) -> bool:
    arr = sorted(elems)
    if len(arr) <= 2:
        return len(arr) >= 1
    d = arr[1] - arr[0]
    return d > 0 and all(arr[i + 1] - arr[i] == d for i in range(len(arr) - 1))


def is_good_pair(u: int, v: int) -> bool:
    return v == -u or v == 2 * u or u == 2 * v


def amin_q_is_ap(u: int, x: int, c_set: set[int]) -> bool:
    d = math.gcd(abs(u), abs(x))
    lo, hi = min(0, u, x), max(0, u, x)
    pts = [t for t in range(lo, hi + 1, d) if t != 0 and t not in c_set]
    return len(pts) > 0 and is_ap(pts)


class TestErdos272BoslukH4Closure(unittest.TestCase):
    def test_witness_file_and_no_currency_symbol(self) -> None:
        self.assertTrue(WITNESS_PATH.exists())
        self.assertTrue(NOTE_PATH.exists())
        raw_json = WITNESS_PATH.read_text(encoding="utf-8")
        raw_note = NOTE_PATH.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw_json)
        self.assertNotIn(chr(36), raw_note)
        data = json.loads(raw_json)
        m = data["bosluk_h4_2_global_milp"]
        self.assertEqual(m["N"], 33)
        self.assertEqual(m["total_big_candidates"], 20991)
        self.assertEqual(m["confs_ge_5_candidates"], 17053)
        self.assertEqual(m["certified_global_max_G"], 524)
        self.assertEqual(m["certified_min_deficit"], 4)
        self.assertEqual(m["certified_optimality_gap"], 0.0)
        self.assertEqual(m["full_family_pairwise_ap_checks"], 137026)

    def test_n33_extremal_witness_ap_intersecting_and_size_524(self) -> None:
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        m = data["bosluk_h4_2_global_milp"]
        c_set = set(m["C_translated"])
        interval = set(range(-16, 17)) - {0}
        q_set = interval - c_set
        self.assertEqual(len(c_set), 5)
        self.assertEqual(len(q_set), 27)

        z_sets = [frozenset(s) for s in m["witness_Z_translated"]]
        r_pairs = {tuple(sorted(p)) for p in m["witness_R_translated_pairs"]}
        self.assertEqual(len(z_sets), 18)
        self.assertEqual(len(set(z_sets)), 18)
        self.assertEqual(len(r_pairs), 7)

        # Build full family G = X U (Y_0 \ R) U Z
        family = []
        for q in sorted(q_set):
            family.append(frozenset({0, q}))
        for u, v in combinations(sorted(interval), 2):
            if u in c_set and v in c_set:
                continue
            if (u, v) in r_pairs:
                continue
            family.append(frozenset({0, u, v}))
        family.extend(z_sets)

        self.assertEqual(len(family), 524)
        self.assertEqual(len(set(family)), 524)

        # Verify every member of Z contains 0, has |A|>=4, and meets Q in a nonempty AP
        for a in z_sets:
            self.assertIn(0, a)
            self.assertGreaterEqual(len(a), 4)
            aq = a & q_set
            self.assertTrue(len(aq) >= 1 and is_ap(aq))

        # Verify all pairwise intersections in Z and between Z and Y_0\R are nonempty APs
        for i in range(len(z_sets)):
            for j in range(i + 1, len(z_sets)):
                inter = z_sets[i] & z_sets[j]
                self.assertTrue(len(inter) >= 1 and is_ap(inter))
            nz = sorted(x for x in z_sets[i] if x != 0)
            for u, v in combinations(nz, 2):
                if not is_good_pair(u, v) and not (u in c_set and v in c_set):
                    self.assertIn((u, v), r_pairs)

    def test_lemma4_disjoint_far_pairs_p1_p2_step6_7(self) -> None:
        # Verify disjointness and 0 Step 6/7 violations for p1={d0,-8d0} and p2={-2d0,16d0}
        for d0 in (1, 2):
            c_set = {((-2) ** k) * d0 for k in range(5)}
            p1 = (d0, -8 * d0)
            p2 = (-2 * d0, 16 * d0)
            self.assertTrue(set(p1).isdisjoint(set(p2)))
            for u, v in (p1, p2):
                self.assertFalse(amin_q_is_ap(u, v, c_set))
                for x in range(-20 * d0, 20 * d0 + 1):
                    if x == 0 or x in c_set:
                        continue
                    ok_u = is_good_pair(u, x) or amin_q_is_ap(u, x, c_set)
                    ok_v = is_good_pair(v, x) or amin_q_is_ap(v, x, c_set)
                    self.assertFalse(ok_u and ok_v)


if __name__ == "__main__":
    unittest.main()
