import math
import pathlib
import re
import unittest
from fractions import Fraction

LAM = Fraction(3, 2)
G = 8
LAM8 = LAM ** G  # 6561 / 256
C = Fraction(1, 10)


def cantor_anchors(branch, depth):
    anchors = [1]
    for j in range(depth):
        nxt = math.ceil(anchors[-1] * LAM8) + (1 if branch(j) else 0)
        anchors.append(nxt)
    return anchors


def interval_endpoints(k_j, j):
    denom = LAM8 ** j
    return Fraction(k_j, 1) / denom, (Fraction(k_j, 1) + C) / denom


class TestEquidistributionTranscendentalThreeHalves(unittest.TestCase):
    def test_gap_inequality(self):
        self.assertEqual(LAM8, Fraction(6561, 256))
        self.assertEqual(C * LAM8, Fraction(6561, 2560))
        self.assertGreaterEqual(C * LAM8, Fraction(2, 1) + C)

    def test_nested_intervals_and_fract_membership(self):
        branches = {
            "all_false": lambda j: False,
            "all_true": lambda j: True,
            "alt_01": lambda j: (j % 2 == 1),
            "alt_10": lambda j: (j % 2 == 0),
        }
        depth = 20
        for name, branch in branches.items():
            anchors = cantor_anchors(branch, depth)
            intervals = [interval_endpoints(anchors[j], j) for j in range(depth + 1)]
            for j in range(depth):
                l_j, r_j = intervals[j]
                l_next, r_next = intervals[j + 1]
                self.assertLessEqual(l_j, l_next, msg=f"{name} left monotone fail at j={j}")
                self.assertLessEqual(r_next, r_j, msg=f"{name} right antitone fail at j={j}")
                self.assertLess(l_next, r_next)
                self.assertEqual(r_j - l_j, C / (LAM8 ** j))
            x_sample = intervals[-1][0]
            for j in range(depth + 1):
                val = x_sample * (LAM ** (G * j))
                frac = val - math.floor(val)
                self.assertGreaterEqual(frac, 0)
                self.assertLessEqual(frac, C)

    def test_branch_disjointness(self):
        depth = 12
        b0 = lambda j: False
        b1 = lambda j: (j == 4)
        a0 = cantor_anchors(b0, depth)
        a1 = cantor_anchors(b1, depth)
        for i in range(5):
            self.assertEqual(a0[i], a1[i])
        self.assertEqual(a1[5], a0[5] + 1)
        _, r0 = interval_endpoints(a0[5], 5)
        l1, _ = interval_endpoints(a1[5], 5)
        self.assertLess(r0, l1)

    def test_empirical_density_lower_bound(self):
        depth = 20
        anchors = cantor_anchors(lambda j: (j % 3 == 0), depth)
        x_sample = interval_endpoints(anchors[-1], depth)[0]
        for m in range(1, depth + 1):
            n = G * m
            hits = 0
            for k in range(n):
                val = x_sample * (LAM ** k)
                frac = val - math.floor(val)
                if 0 <= frac <= C:
                    hits += 1
            self.assertGreaterEqual(hits, m)
            self.assertGreaterEqual(Fraction(hits, n), Fraction(1, 8))
            self.assertGreater(Fraction(hits, n), C)

    def test_lean_source_hygiene_and_verbatim_signature(self):
        here = pathlib.Path(__file__).resolve().parent
        candidates = [
            here / "EquidistributionTranscendentalThreeHalves.lean",
            here.parent / "formal" / "EquidistributionTranscendentalThreeHalves.lean",
        ]
        lean_path = next((p for p in candidates if p.exists()), None)
        self.assertIsNotNone(lean_path, "Lean proof file not found")
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        self.assertNotIn("#print axioms", src)
        code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        for forbidden in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bdecide\b", r"\baxiom\b"]:
            self.assertIsNone(re.search(forbidden, code_only), f"Forbidden token {forbidden} found")
        self.assertIn(
            "theorem isEquidistributedModuloOne_transcendental_three_halves_pow :",
            src,
        )
        self.assertIn(
            "IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n)",
            src,
        )


if __name__ == "__main__":
    unittest.main()
