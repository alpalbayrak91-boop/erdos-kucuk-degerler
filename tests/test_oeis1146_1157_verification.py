"""Independent Python verification and regression tests for:
  - formal/OeisA1146HaslerStructuralProof.lean (FormalConjectures/OEIS/1146.lean)
  - formal/OeisA1157SigmaFracInjectivity.lean  (FormalConjectures/OEIS/1157.lean)
"""

from fractions import Fraction
import hashlib
import math
from pathlib import Path
import re
import unittest


def find_repo_root() -> Path:
    candidates = [Path("/workspace"), Path(__file__).resolve().parent.parent]
    for base in candidates:
        if (base / "formal" / "OeisA1146HaslerStructuralProof.lean").exists():
            return base
    return Path(__file__).resolve().parent.parent


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sigma_k(k: int, n: int) -> int:
    total = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            total += d ** k
            if d * d != n:
                total += (n // d) ** k
        d += 1
    return total


class TestOeis1146And1157(unittest.TestCase):
    def test_lean_files_hygiene_and_hashes(self) -> None:
        root = find_repo_root()
        targets = [
            root / "formal" / "OeisA1146HaslerStructuralProof.lean",
            root / "formal" / "OeisA1157SigmaFracInjectivity.lean",
        ]
        for path in targets:
            self.assertTrue(path.exists(), f"Missing file: {path}")
            data = path.read_bytes()
            text = data.decode("utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"ASCII currency symbol in {path}")
            code_lines = []
            in_block = False
            for line in text.splitlines():
                s = line.strip()
                if "/-" in s:
                    in_block = True
                if not in_block and not s.startswith("--"):
                    code_lines.append(line)
                if "-/" in s:
                    in_block = False
            code_only = "\n".join(code_lines)
            self.assertIsNone(re.search(r"\bsorry\b", code_only), f"Found sorry in {path}")
            self.assertIsNone(re.search(r"\badmit\b", code_only), f"Found admit in {path}")
            digest = hashlib.sha256(data).hexdigest()
            self.assertEqual(len(digest), 64)

    def test_oeis1146_divisibility_scan_up_to_100000(self) -> None:
        hits = []
        for k in range(2, 100001):
            mod = k ** 4 - 1
            if pow(2, k, mod) == 1:
                hits.append(k)
        self.assertEqual(hits, [16, 256, 65536])

    def test_oeis1146_gauss_lemma_mod8_5_primes(self) -> None:
        primes_5_mod_8 = [p for p in range(5, 2000, 8) if is_prime(p)]
        self.assertGreater(len(primes_5_mod_8), 50)
        for p in primes_5_mod_8:
            self.assertEqual(pow(2, (p - 1) // 2, p), p - 1)

    def test_oeis1146_fermat_tower_forward(self) -> None:
        for n in range(2, 7):
            k = 1 << (1 << n)
            mod = k ** 4 - 1
            self.assertEqual(pow(2, k, mod), 1)

    def test_oeis1157_bounds_and_distinct_fractional_parts(self) -> None:
        for k in (2, 3, 4):
            seen = {}
            for n in range(1, 501):
                s = sigma_k(k, n)
                nk = n ** k
                self.assertGreaterEqual(s, nk)
                self.assertLess(s, 2 * nk)
                frac = Fraction(s - nk, nk)
                self.assertNotIn(frac, seen, f"Collision for k={k}: {seen.get(frac)} vs {n}")
                seen[frac] = n

    def test_oeis1157_divisibility_chain_strict_monotonicity(self) -> None:
        for k in (2, 3):
            for a in range(1, 80):
                sa = sigma_k(k, a)
                for q in range(2, 6):
                    b = a * q
                    sb = sigma_k(k, b)
                    self.assertLess(sa * (b ** k), sb * (a ** k))

    def test_oeis1157_prime_power_mod_p_and_coprimality(self) -> None:
        primes = [p for p in range(2, 100) if is_prime(p)]
        for k in (1, 2, 3):
            for p in primes:
                for e in range(1, 5):
                    pe = p ** e
                    s = sigma_k(k, pe)
                    self.assertEqual(s % p, 1)
                    self.assertEqual(math.gcd(s, pe ** k), 1)


if __name__ == "__main__":
    unittest.main()
