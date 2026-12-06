import fractions
import hashlib
import math
import pathlib
import re
import unittest

LEAN_PATH = pathlib.Path(__file__).resolve().parent.parent / "formal" / "WallSunSunQuadraticNumberField.lean"


def is_squarefree_int(n: int) -> bool:
    if n == 0:
        return False
    a = abs(n)
    d = 2
    while d * d <= a:
        if a % (d * d) == 0:
            return False
        d += 1
    return True


def squarefree_part(m: int) -> tuple[int, int]:
    if m == 0:
        raise ValueError("m must be nonzero")
    sign = -1 if m < 0 else 1
    a = abs(m)
    c = 1
    d = 2
    while d * d <= a:
        while a % (d * d) == 0:
            a //= d * d
            c *= d
        d += 1
    return sign * a, c


class TestWallSunSunQuadraticNumberField(unittest.TestCase):
    def test_lean_file_hygiene_and_signature(self) -> None:
        self.assertTrue(LEAN_PATH.exists(), f"Missing {LEAN_PATH}")
        text = LEAN_PATH.read_text(encoding="utf-8")
        # Zero forbidden tokens
        self.assertNotIn("sorry", text)
        self.assertNotIn("admit", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("set_option", text)
        self.assertNotIn(chr(36), text)
        self.assertIsNone(re.search(r"(?m)^\s*axiom\b", text))
        # Upstream statement parity
        self.assertIn("namespace NumberField", text)
        self.assertIn(
            "lemma exists_quadraticAlgebra_of_isQuadraticExtension [IsQuadraticExtension ℚ K] :",
            text,
        )
        self.assertIn(
            "∃ d ≠ (1 : ℤ), Squarefree d ∧ Nonempty (K ≃+* QuadraticAlgebra ℚ d 0)",
            text,
        )
        self.assertIn(
            "#print axioms NumberField.exists_quadraticAlgebra_of_isQuadraticExtension",
            text,
        )

    def test_squarefree_factorization_exhaustive(self) -> None:
        for m in range(-500, 501):
            if m == 0:
                continue
            d, c = squarefree_part(m)
            self.assertNotEqual(c, 0)
            self.assertTrue(is_squarefree_int(d))
            self.assertEqual(m, d * c * c)

    def test_completing_square_reduction_for_irreducible_quadratics(self) -> None:
        checked = 0
        for p_num in range(-10, 11):
            for q_num in range(-5, 6):
                p = fractions.Fraction(p_num, 3)
                q = fractions.Fraction(q_num, 2)
                r = p + (q * q) / 4
                m = r.numerator * r.denominator
                if m == 0:
                    continue
                d, c = squarefree_part(m)
                # Irreducible over Q iff r is not a rational square iff d != 1
                is_rat_sq = (r > 0) and (math.isqrt(r.numerator) ** 2 == r.numerator) and (
                    math.isqrt(r.denominator) ** 2 == r.denominator
                )
                if not is_rat_sq:
                    self.assertNotEqual(d, 1)
                    self.assertTrue(is_squarefree_int(d))
                    self.assertEqual(r * (r.denominator ** 2), fractions.Fraction(d * c * c, 1))
                    checked += 1
        self.assertGreaterEqual(checked, 200)

    def test_sha256_deterministic(self) -> None:
        digest = hashlib.sha256(LEAN_PATH.read_bytes()).hexdigest()
        self.assertEqual(len(digest), 64)


if __name__ == "__main__":
    unittest.main()
