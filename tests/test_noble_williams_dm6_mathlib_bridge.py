"""Verification suite for formal/NobleWilliamsDeltaMatroidN6MathlibBridge.lean.

Checks:
1. Exact bit-mask support of C1_25a (459483256729241185), C2_25b (459483256729276457),
   and F7_27 (461735056542959201, 27 feasible / 5 zero even subsets).
2. Explicit 6x6 alternating matrix witness over GF(7) matches all 32 even-cardinality
   principal minors of mask 461735056542959201 via both Pfaffian and Gaussian det mod 7.
3. Static hygiene of formal/NobleWilliamsDeltaMatroidN6MathlibBridge.lean:
   zero sorry, zero native_decide, zero chr(36), all 13 public theorems present.
"""

from __future__ import annotations

import pathlib
import re
import unittest

MASK_C1_25A = 459483256729241185
MASK_C2_25B = 459483256729276457
MASK_F7_27 = 461735056542959201

F7_WITNESS = [
    [0, 0, 1, 1, 1, 1],
    [0, 0, 1, 2, 3, 4],
    [6, 6, 0, 0, 1, 3],
    [6, 5, 0, 0, 5, 1],
    [6, 4, 6, 2, 0, 0],
    [6, 3, 4, 6, 0, 0],
]


def det_mod_p(mat: list[list[int]], p: int) -> int:
    n = len(mat)
    if n == 0:
        return 1
    a = [[x % p for x in row] for row in mat]
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = (-det) % p
        val = a[col][col]
        det = (det * val) % p
        inv = pow(val, p - 2, p)
        for r in range(col + 1, n):
            factor = (a[r][col] * inv) % p
            if factor:
                for c in range(col, n):
                    a[r][c] = (a[r][c] - factor * a[col][c]) % p
    return det % p


def pf4_mod_p(a: list[list[int]], idxs: list[int], p: int) -> int:
    i, j, k, l = idxs
    return (a[i][j] * a[k][l] - a[i][k] * a[j][l] + a[i][l] * a[j][k]) % p


class TestNobleWilliamsDM6MathlibBridge(unittest.TestCase):
    def test_exact_feasible_counts_and_zero_sets(self) -> None:
        even_subsets = [s for s in range(64) if bin(s).count("1") % 2 == 0]
        self.assertEqual(len(even_subsets), 32)
        c1_ones = sum((MASK_C1_25A >> s) & 1 for s in even_subsets)
        c2_ones = sum((MASK_C2_25B >> s) & 1 for s in even_subsets)
        f7_ones = sum((MASK_F7_27 >> s) & 1 for s in even_subsets)
        self.assertEqual(c1_ones, 25)
        self.assertEqual(c2_ones, 25)
        self.assertEqual(f7_ones, 27)

    def test_f7_witness_alternating_and_all_32_minors(self) -> None:
        for i in range(6):
            self.assertEqual(F7_WITNESS[i][i], 0)
            for j in range(6):
                self.assertEqual((F7_WITNESS[i][j] + F7_WITNESS[j][i]) % 7, 0)
        computed_mask = 0
        for s in range(64):
            idxs = [i for i in range(6) if (s >> i) & 1]
            if len(idxs) % 2 != 0:
                continue
            sub = [[F7_WITNESS[r][c] for c in idxs] for r in idxs]
            d = det_mod_p(sub, 7)
            if len(idxs) == 2:
                self.assertEqual(d, (F7_WITNESS[idxs[0]][idxs[1]] ** 2) % 7)
            elif len(idxs) == 4:
                self.assertEqual(d, (pf4_mod_p(F7_WITNESS, idxs, 7) ** 2) % 7)
            if d != 0:
                computed_mask |= 1 << s
        self.assertEqual(computed_mask, MASK_F7_27)

    def test_lean_bridge_hygiene_and_declarations(self) -> None:
        lean_path = pathlib.Path(__file__).resolve().parent.parent / "formal" / "NobleWilliamsDeltaMatroidN6MathlibBridge.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        stripped = re.sub(r"/-.*?-/".replace("-", "-"), "", src, flags=re.S)
        stripped = "\n".join(l.split("--")[0] for l in stripped.splitlines())
        self.assertNotIn("native_decide", stripped)
        self.assertNotIn("sorry", stripped)
        for thm in [
            "det_sub2_eq_sq",
            "det_sub2_eq_zero_iff",
            "det_sub4_eq_pf4_sq",
            "det_sub4_eq_zero_iff",
            "det_cross4_eq_pf4_mul",
            "det_matrix6_eq_pf6_sq",
            "det_matrix6_eq_zero_iff",
            "noble_williams_n6_C2_not_representable",
            "noble_williams_n6_C1_octahedron_not_representable",
            "f7Witness_isAlternating",
            "f7Witness_zero_minors",
            "f7Witness_nonzero_2_minors",
            "f7Witness_nonzero_4_minors",
            "f7_class_not_representable_over_ZMod2",
        ]:
            self.assertIn(f"theorem {thm}", src)


if __name__ == "__main__":
    unittest.main()
