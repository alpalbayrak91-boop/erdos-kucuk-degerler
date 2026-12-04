# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #272 BOSLUK 1 General-D & BOSLUK 3 Second-Loss CE artifacts (STRAT-E2C4DFE4F4)."""
from __future__ import annotations

import json
import math
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_PATH = ROOT / "formal" / "Erdos272TwoStarBosluk1GeneralDAndSecondLossCE.lean"
JSON_PATH = ROOT / "data" / "erdos272_twostar_bosluk1_generalD_n18_and_c3_ce.json"
DOC_PATH = ROOT / "docs" / "erdos272_twostar_bosluk1_generalD_and_second_loss_ce.md"
LOG_PATH = ROOT / "docs" / "logs" / "strat_e2c4dfe4f4_build_and_unittest.log"

REQUIRED_THEOREMS = (
    "not_isAP_of_step_and_left_hole",
    "not_isAP_of_step_and_right_hole",
    "two_left_outer_general_not_ap_inter",
    "two_right_outer_general_not_ap_inter",
    "typeI_shared_pair_forces_gcd_bridge",
    "bosluk1_general_D_divisor_pair_bound",
    "bosluk3_kstar_repaired_assembly",
    "second_loss_counterexample_size_all_N_ge_9",
    "second_loss_Z_core_verified_by_decide",
)


def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def is_ap(seq: list[int]) -> bool:
    s = sorted(set(seq))
    if not s:
        return False
    if len(s) <= 2:
        return True
    d = s[1] - s[0]
    return all(s[i + 1] - s[i] == d for i in range(1, len(s) - 1))


def is_spanned_in_set(a: int, b: int, w: int, s: set[int]) -> bool:
    g = math.gcd(abs(b - a), abs(w - a))
    mn = min(a, b, w)
    mx = max(a, b, w)
    for d in range(1, g + 1):
        if g % d != 0:
            continue
        if all(x in s for x in range(mn, mx + 1, d)):
            return True
    return False


class TestErdos272Bosluk1GeneralDAndSecondLossCE(unittest.TestCase):
    def test_files_exist_and_kural3_clean(self) -> None:
        for p in (LEAN_PATH, JSON_PATH, DOC_PATH, LOG_PATH):
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden currency symbol in {p}")

    def test_lean_theorems_and_no_sorry(self) -> None:
        lean_txt = LEAN_PATH.read_text(encoding="utf-8")
        code_only = strip_lean_comments(lean_txt)
        self.assertIsNone(re.search(r"\bsorry\b", code_only))
        self.assertIsNone(re.search(r"\bnative_decide\b", code_only))
        for thm in REQUIRED_THEOREMS:
            self.assertIn(f"theorem {thm}", code_only)

    def test_json_bosluk1_witnesses_n15_to_n18(self) -> None:
        data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        b1 = data["bosluk1_general_D_theorem"]
        self.assertEqual(
            b1["exact_max_C_star_ab_N4_to_N18"]["values"],
            [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 6],
        )
        self.assertEqual(b1["max_tau_over_D_cbrt_D_le_20000"]["attained_at_D"], 2520)
        self.assertAlmostEqual(
            b1["max_tau_over_D_cbrt_D_le_20000"]["value"],
            48 / (2520 ** (1 / 3)),
            places=5,
        )

        witnesses = b1["exact_max_C_star_ab_N4_to_N18"]["new_exact_witnesses"]
        for key, n_val in (("N15", 15), ("N16", 16), ("N17", 17), ("N18", 18)):
            entry = witnesses[key]
            a, b = entry["pair"]
            self.assertEqual(b - a, entry["D"])
            sets = entry["sets"]
            self.assertEqual(len(sets), entry["size"])
            g_ab = {2 * a - b, 2 * b - a}
            if (a + b) % 2 == 0:
                g_ab.add((a + b) // 2)
            for s_list in sets:
                s_set = set(s_list)
                self.assertGreaterEqual(len(s_set), 4)
                self.assertIn(a, s_set)
                self.assertIn(b, s_set)
                self.assertTrue(all(1 <= x <= n_val for x in s_set))
                self.assertFalse(is_ap(s_list), f"Expected crooked set in {key}: {s_list}")
                for w in s_set:
                    if w not in (a, b) and w not in g_ab:
                        self.assertTrue(is_spanned_in_set(a, b, w, s_set))
            for i in range(len(sets)):
                for j in range(i + 1, len(sets)):
                    inter = sorted(set(sets[i]) & set(sets[j]))
                    self.assertTrue(is_ap(inter), f"Non-AP intersection in {key}: {inter}")

    def test_json_bosluk3_second_loss_refutation(self) -> None:
        data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        ce = data["bosluk3_second_loss_refutation"]["universal_counterexample_all_N_ge_9"]
        z = ce["z"]
        missing = set(ce["missing_M"])
        forbid = {tuple(sorted(p)) for p in ce["forbidden_triple_pairs"]}
        z_sets = ce["Z_size_ge_4"]
        self.assertEqual(z, 5)
        self.assertEqual(missing, {3, 6, 9})
        self.assertEqual(len(z_sets), 7)

        for i in range(len(z_sets)):
            for j in range(i + 1, len(z_sets)):
                inter = sorted(set(z_sets[i]) & set(z_sets[j]))
                self.assertTrue(is_ap(inter))

        for n_val in ce["verified_N_values"]:
            q_n = set(range(1, n_val + 1)) - missing - {z}
            pairs = [
                (u, v)
                for u in range(1, n_val + 1)
                for v in range(u + 1, n_val + 1)
                if u != z and v != z and (u, v) not in forbid
            ]
            total = len(q_n) + len(pairs) + len(z_sets)
            self.assertEqual(total, math.comb(n_val, 2) - 1)
            for s_list in z_sets:
                inter_q = sorted(set(s_list) & q_n)
                self.assertTrue(is_ap(inter_q))


if __name__ == "__main__":
    unittest.main()
