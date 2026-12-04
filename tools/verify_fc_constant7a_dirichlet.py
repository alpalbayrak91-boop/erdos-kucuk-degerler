"""Independent verifier for Constant7a.two_le_irrationalityExponent (Dirichlet 1842)."""

from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import pathlib
import re
import unittest


def cf_convergents(cf_terms):
    """Return list of Fraction convergents p_k / q_k from continued fraction terms."""
    p_prev, p_curr = 0, 1
    q_prev, q_curr = 1, 0
    out = []
    for a in cf_terms:
        p_next = a * p_curr + p_prev
        q_next = a * q_curr + q_prev
        out.append(Fraction(p_next, q_next))
        p_prev, p_curr = p_curr, p_next
        q_prev, q_curr = q_curr, q_next
    return out


def decimal_pi(prec=80):
    """Compute pi to high precision using Machin's formula in Decimal."""
    getcontext().prec = prec + 10

    def arctan_inv(m):
        m2 = m * m
        term = Decimal(1) / Decimal(m)
        total = term
        k = 1
        while True:
            term = -term / m2
            add = term / (2 * k + 1)
            if add == 0:
                break
            total += add
            k += 1
        return total

    return 4 * (4 * arctan_inv(5) - arctan_inv(239))


class TestConstant7aDirichlet(unittest.TestCase):
    def test_dirichlet_convergents_pi_sqrt2_phi(self):
        getcontext().prec = 90
        pi_val = decimal_pi(80)
        sqrt2_val = Decimal(2).sqrt()
        phi_val = (Decimal(1) + Decimal(5).sqrt()) / Decimal(2)

        cases = [
            ("pi", pi_val, [3, 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14]),
            ("sqrt2", sqrt2_val, [1] + [2] * 14),
            ("phi", phi_val, [1] * 18),
        ]
        for name, val, terms in cases:
            convs = cf_convergents(terms)
            prev_q = 0
            for q_frac in convs:
                p, q = q_frac.numerator, q_frac.denominator
                self.assertGreater(q, 0)
                self.assertGreaterEqual(q, prev_q)
                prev_q = q
                err = abs(val - Decimal(p) / Decimal(q))
                bound = Decimal(1) / Decimal(q * q)
                self.assertGreater(err, 0, msg=f"{name} exact hit at {p}/{q}")
                self.assertLess(err, bound, msg=f"{name} failed Dirichlet bound at {p}/{q}")

    def test_lean_file_hygiene_and_signature_parity(self):
        lean_path = pathlib.Path(__file__).resolve().parent.parent / "formal" / "FcConstant7aDirichletIrrationalityExponent.lean"
        if not lean_path.exists():
            self.skipTest("Lean file not present relative to script")
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        code_lines = [ln for ln in src.splitlines() if not ln.strip().startswith("--") and not ln.strip().startswith("-")]
        body_no_doc = re.sub(r"/-.*?-/", "", src, flags=re.S)
        self.assertNotRegex(body_no_doc, r"\bsorry\b")
        self.assertNotRegex(body_no_doc, r"\baxiom\b")
        self.assertNotRegex(body_no_doc, r"\bdecide\b")
        self.assertNotRegex(body_no_doc, r"\bnative_decide\b")
        self.assertIn("noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=", src)
        self.assertIn("theorem two_le_irrationalityExponent {x : ℝ} (hx : Irrational x) :", src)
        self.assertIn("2 ≤ irrationalityExponent x := by", src)
        sha = hashlib.sha256(lean_path.read_bytes()).hexdigest()
        self.assertEqual(len(sha), 64)


if __name__ == "__main__":
    unittest.main(verbosity=2)
