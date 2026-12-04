#!/usr/bin/env python3
"""Unit tests and static proof-hygiene checks for Erdos103Hex (EYLEM-1372-12010950)."""

from pathlib import Path
import re
import unittest

LEAN_FILE = Path(__file__).resolve().parent / "Erdos103Hex.lean"

D6_OPS = [
    lambda u, v: (u, v),
    lambda u, v: (u - v, u),
    lambda u, v: (-v, u - v),
    lambda u, v: (-u, -v),
    lambda u, v: (v - u, -u),
    lambda u, v: (v, v - u),
    lambda u, v: (v, u),
    lambda u, v: (u - v, -v),
    lambda u, v: (-u, v - u),
    lambda u, v: (-v, -u),
    lambda u, v: (v - u, v),
    lambda u, v: (u, u - v),
]


def loeschian_norm(u: int, v: int) -> int:
    return u * u - u * v + v * v


def sq_dist(p: tuple[int, int], q: tuple[int, int]) -> int:
    return loeschian_norm(p[0] - q[0], p[1] - q[1])


def canon_d6(pts: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    best = None
    for op in D6_OPS:
        tr = [op(u, v) for u, v in pts]
        mu = min(p[0] for p in tr)
        mv = min(p[1] for p in tr)
        sh = tuple(sorted((p[0] - mu, p[1] - mv) for p in tr))
        if best is None or sh < best:
            best = sh
    assert best is not None
    return best


def solve_hex_n(n: int) -> tuple[int, int]:
    if n <= 1:
        return (0, 1)
    d2 = 1
    while True:
        r = int((4 * d2 / 3) ** 0.5)
        disk = [
            (u, v)
            for u in range(-r, r + 1)
            for v in range(-r, r + 1)
            if loeschian_norm(u, v) <= d2
        ]
        shell = [p for p in disk if loeschian_norm(p[0], p[1]) == d2]
        reps = []
        seen = set()
        for p in shell:
            c = min(op(p[0], p[1]) for op in D6_OPS)
            if c not in seen:
                seen.add(c)
                reps.append(p)
        orbits = set()
        for rep in reps:
            interior = [
                p for p in disk if p != (0, 0) and p != rep and sq_dist(p, rep) <= d2
            ]

            def dfs(k: int, rem: list[tuple[int, int]], acc: list[tuple[int, int]]) -> None:
                if k == 0:
                    orbits.add(canon_d6(((0, 0), rep) + tuple(acc)))
                    return
                if len(rem) < k:
                    return
                p0 = rem[0]
                rest = rem[1:]
                nbrs = [q for q in rest if sq_dist(p0, q) <= d2]
                dfs(k - 1, nbrs, acc + [p0])
                dfs(k, rest, acc)

            dfs(n - 2, interior, [])
        if orbits:
            return (d2, len(orbits))
        d2 += 1


class TestErdos103Hex(unittest.TestCase):
    def test_prefix_1_to_13_exact(self) -> None:
        expected_d2 = [0, 1, 1, 3, 4, 4, 4, 7, 7, 9, 9, 9, 12]
        expected_h = [1, 1, 1, 2, 5, 3, 1, 8, 2, 15, 3, 1, 1]
        got = [solve_hex_n(n) for n in range(1, 14)]
        self.assertEqual([g[0] for g in got], expected_d2)
        self.assertEqual([g[1] for g in got], expected_h)

    def test_target_values_7_10_12_13(self) -> None:
        self.assertEqual(solve_hex_n(7), (4, 1))
        self.assertEqual(solve_hex_n(10), (9, 15))
        self.assertEqual(solve_hex_n(12), (9, 1))
        self.assertEqual(solve_hex_n(13), (12, 1))

    def test_lean_file_hygiene(self) -> None:
        src = LEAN_FILE.read_text(encoding="utf-8")
        code_only = re.sub(r"/-[\s\S]*?-/", "", src)
        self.assertNotIn("sorry", code_only)
        self.assertNotIn("native_decide", code_only)
        self.assertNotIn("axiom ", code_only)
        self.assertEqual(src.count(chr(36)), 0)
        for thm in [
            "theorem h_hex_seven : h_hex 7 = 1",
            "theorem h_hex_ten : h_hex 10 = 15",
            "theorem h_hex_twelve : h_hex 12 = 1",
            "theorem h_hex_thirteen : h_hex 13 = 1",
            "theorem minSqDiamHex_seven : minSqDiamHex 7 = 4",
            "theorem minSqDiamHex_ten : minSqDiamHex 10 = 9",
            "theorem minSqDiamHex_twelve : minSqDiamHex 12 = 9",
            "theorem minSqDiamHex_thirteen : minSqDiamHex 13 = 12",
        ]:
            self.assertIn(thm, src)


if __name__ == "__main__":
    unittest.main()
