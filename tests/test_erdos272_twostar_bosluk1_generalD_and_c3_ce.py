import json
import math
import re
import unittest
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = REPO_ROOT / "data" / "erdos272_twostar_bosluk1_generalD_n18_and_c3_ce.json"
LEAN_PATH = REPO_ROOT / "formal" / "Erdos272TwoStarBosluk1GeneralDAndSecondLossCE.lean"
REPORT_PATH = (
    REPO_ROOT
    / "docs"
    / "erdos272_twostar_bosluk1_generalD_and_second_loss_ce_report.md"
)


def strip_lean_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def is_ap(seq):
    s = sorted(seq)
    if len(s) <= 2:
        return True
    d = s[1] - s[0]
    if d <= 0:
        return False
    return all(s[i + 1] - s[i] == d for i in range(len(s) - 1))


def num_divisors(n):
    cnt = 0
    r = math.isqrt(n)
    for d in range(1, r + 1):
        if n % d == 0:
            cnt += 1 if d * d == n else 2
    return cnt


class TestErdos272Bosluk1GeneralDAndSecondLossCE(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(DATA_PATH.read_text(encoding="utf-8"))

    def test_files_exist_and_lean_has_no_sorry(self):
        self.assertTrue(DATA_PATH.is_file(), f"Missing {DATA_PATH}")
        self.assertTrue(LEAN_PATH.is_file(), f"Missing {LEAN_PATH}")
        self.assertTrue(REPORT_PATH.is_file(), f"Missing {REPORT_PATH}")

        lean_code = strip_lean_comments(LEAN_PATH.read_text(encoding="utf-8"))
        self.assertIsNone(re.search(r"\bsorry\b", lean_code))
        self.assertIsNone(re.search(r"\bnative_decide\b", lean_code))
        expected_theorems = [
            "not_isAP_of_step_and_left_hole",
            "not_isAP_of_step_and_right_hole",
            "two_left_outer_general_not_ap_inter",
            "two_right_outer_general_not_ap_inter",
            "typeI_shared_pair_forces_gcd_bridge",
            "bosluk1_general_D_divisor_pair_bound",
            "bosluk3_kstar_repaired_assembly",
            "second_loss_counterexample_size_all_N_ge_9",
            "second_loss_Z_core_verified_by_decide",
        ]
        for thm in expected_theorems:
            self.assertIn(f"theorem {thm}", lean_code)

    def test_divisor_constant_max_at_2520(self):
        best_val = 0.0
        best_d = 1
        for d in range(1, 20001):
            val = num_divisors(d) / (d ** (1.0 / 3.0))
            if val > best_val:
                best_val = val
                best_d = d
        self.assertEqual(best_d, 2520)
        self.assertAlmostEqual(
            best_val,
            self.data["bosluk1_general_D_theorem"]["max_tau_over_D_cbrt_D_le_20000"][
                "value"
            ],
            places=5,
        )
        self.assertLess(best_val, 4.0)

    def test_n15_to_n18_crooked_witnesses(self):
        witnesses = self.data["bosluk1_general_D_theorem"][
            "exact_max_C_star_ab_N4_to_N18"
        ]["new_exact_witnesses"]
        for key, n_val in [("N15", 15), ("N16", 16), ("N17", 17), ("N18", 18)]:
            w = witnesses[key]
            a, b = w["pair"]
            self.assertEqual(b - a, w["D"])
            sets = [sorted(s) for s in w["sets"]]
            self.assertEqual(len(sets), w["size"])
            for s in sets:
                self.assertGreaterEqual(len(s), 4)
                self.assertIn(a, s)
                self.assertIn(b, s)
                self.assertGreaterEqual(s[0], 1)
                self.assertLessEqual(s[-1], n_val)
                self.assertFalse(is_ap(s), f"{key} set {s} must be crooked (non-AP)")
            for i in range(len(sets)):
                for j in range(i + 1, len(sets)):
                    inter = sorted(set(sets[i]) & set(sets[j]))
                    self.assertTrue(inter, f"{key} empty intersection")
                    self.assertTrue(
                        is_ap(inter), f"{key} non-AP intersection {inter}"
                    )

    def test_bosluk3_second_loss_counterexample_family(self):
        ce = self.data["bosluk3_second_loss_refutation"][
            "universal_counterexample_all_N_ge_9"
        ]
        z = ce["z"]
        missing = set(ce["missing_M"])
        forbid = {tuple(sorted(p)) for p in ce["forbidden_triple_pairs"]}
        z_sets = [frozenset(s) for s in ce["Z_size_ge_4"]]
        self.assertEqual(z, 5)
        self.assertEqual(missing, {3, 6, 9})
        self.assertEqual(len(z_sets), 7)
        self.assertEqual(len(forbid), 5)

        for n_val in ce["verified_N_values"]:
            q_set = set(range(1, n_val + 1)) - (missing | {z})
            family = []
            for x in sorted(q_set):
                family.append(frozenset({z, x}))
            rest = [x for x in range(1, n_val + 1) if x != z]
            for i in range(len(rest)):
                for j in range(i + 1, len(rest)):
                    u, v = rest[i], rest[j]
                    if (u, v) not in forbid:
                        family.append(frozenset({z, u, v}))
            family.extend(z_sets)

            expected_size = math.comb(n_val, 2) - 1
            self.assertEqual(len(family), expected_size)
            self.assertEqual(len(set(family)), expected_size)

            for a_set in z_sets:
                iq = sorted(a_set & q_set)
                self.assertTrue(iq and is_ap(iq))
            for i in range(len(z_sets)):
                for j in range(i + 1, len(z_sets)):
                    inter = sorted(z_sets[i] & z_sets[j])
                    self.assertTrue(inter and is_ap(inter))
            triples = [f for f in family if len(f) == 3]
            for tri in triples:
                for a_set in z_sets:
                    inter = sorted(tri & a_set)
                    self.assertTrue(inter and is_ap(inter))


if __name__ == "__main__":
    unittest.main()
