"""Unit test suite for Erdos Problem 278 Producer Remediation & {3,5,7} Frontier (2026-12-18).

Runs cleanly under both standard Python and `python3 -O` (zero raw `assert` statements;
zero ASCII-36 characters per KURAL-3).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import unittest

from konu4_arge import erdos278_treewidth357_v2_20261218 as mod


class TestErdos278ProducerRemediationAndFrontier(unittest.TestCase):
    def test_01_producer_remediation_offset_and_u_all_n2_to_30(self) -> None:
        u_map = mod.compute_u_all(30)
        u_2_12 = [u_map[n] for n in range(2, 13)]
        self.assertEqual(tuple(u_2_12), (1, 2, 2, 8, 4, 24, 24, 48, 36, 360, 0))
        for n in range(12, 31):
            self.assertEqual(u_map[n], 0)
        sha = hashlib.sha256(json.dumps(u_2_12, separators=(",", ":")).encode("utf-8")).hexdigest()
        self.assertEqual(sha, "abe58aa8390493ad65148266a8fa4116774157eaca4641277e894abcab211925")

    def test_02_explicit_max_covered_density_a11_eq_76_div_77(self) -> None:
        m11 = mod.compute_max_density_all_11()
        self.assertEqual(m11, Fraction(76, 77))
        self.assertEqual(27720 - 360, 27360)
        self.assertEqual(Fraction(27360, 27720), Fraction(76, 77))

    def test_03_star35_20d_dp_matches_canonical_k1_to_37(self) -> None:
        u37 = mod.compute_u_odd_star35_k1_to_37(37)
        self.assertEqual(len(u37), 37)
        self.assertEqual(tuple(u37), mod.U_ODD_K1_TO_48_CANONICAL[:37])
        sha7 = hashlib.sha256(json.dumps(u37[:7], separators=(",", ":")).encode("utf-8")).hexdigest()
        self.assertEqual(sha7, "fc344f76fb0328c60dc79359ae87b43ff3fbde4d594d3244354d467ec0c40a87")
        sha30 = hashlib.sha256(json.dumps(u37[:30], separators=(",", ":")).encode("utf-8")).hexdigest()
        self.assertEqual(sha30, "d118ea2600651e1a531cd862a000e212518e157b0f076914b573d0d8ad8d1b25")

    def test_04_z315_three_prime_105_composite_drop(self) -> None:
        seq, wit = mod.compute_z315_core_progression()
        self.assertEqual(tuple(seq), (144, 120, 102, 93, 88, 82, 78, 75))
        self.assertLess(seq[-1], seq[-2])
        unc_check = sum(
            1 for x in range(315) if not any(x % m == r for m, r in wit.items())
        )
        self.assertEqual(unc_check, 75)

    def test_05_z1155_nonstar_77_k4_clique_drop(self) -> None:
        seq, wit = mod.compute_z1155_nonstar_progression()
        self.assertEqual(tuple(seq), (480, 420, 380, 360, 341, 330, 323))
        self.assertLess(seq[-1], seq[-2])
        unc_check = sum(
            1 for x in range(1155) if not any(x % m == r for m, r in wit.items())
        )
        self.assertEqual(unc_check, 323)

    def test_06_nonstar_k38_77_k40_81_k45_91_exact_laws_and_prime_steps(self) -> None:
        u48 = mod.U_ODD_K1_TO_48_CANONICAL
        self.assertEqual(len(u48), 48)
        # Verify every prime step 2k+1 >= 11 multiplies by exactly (2k)
        for k in range(5, 49):
            m = 2 * k + 1
            if mod.is_prime(m):
                self.assertEqual(u48[k - 1], (m - 1) * u48[k - 2], f"Prime step failed at k={k}, m={m}")
        # Verify strict composite drops at k=38 (77=7*11) and k=45 (91=7*13), and <3x step at k=40 (81=3^4)
        self.assertEqual(Fraction(u48[37], u48[36]), Fraction(617619546, 632372815))
        self.assertEqual(Fraction(u48[39], 3 * u48[38]), Fraction(1178967809, 1235239092))
        self.assertEqual(Fraction(u48[44], u48[43]), Fraction(431900414, 440563789))

    def test_07_ast_zero_assert_and_zero_ascii36_hygiene(self) -> None:
        here = Path(__file__).resolve().parent
        targets = [
            here / "erdos278_treewidth357_v2_20261218.py",
            here / "test_erdos278_treewidth357_v2_20261218.py",
            here / "erdos278_uodd_k1_48_solver_20261218.cpp",
            here / "Erdos278Treewidth357AndMaxDensity.lean",
            here / "oeis_erdos278_u_n2_30_bfile.txt",
            here / "oeis_erdos278_u_odd_k1_48_bfile.txt",
        ]
        for p in targets:
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"ASCII-36 forbidden in {p.name}")
            if p.suffix == ".py":
                tree = ast.parse(text, filename=str(p))
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"Raw assert found in {p.name}")


if __name__ == "__main__":
    unittest.main()
