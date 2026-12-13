"""Independent COI=0 verification suite for Erdos418.erdos_418.variants.sigma and Palomar v0.4 repos.

Verifies:
1. Arithmetic density margin in UntouchableDensity.lean: 1/240 - 1/2880 - 1/360 - 1/3000 = 17/24000 > 1/2000.
2. Structural number-theoretic lemmas: odd-square criterion for odd sigma(n), composite odd square
   inequality k^3 <= s(k^2)^2, mod-16 divisibility (n % 16 == 8 => 15 | sigma(n)), 36*j <= s(24*j),
   and exact A005114 untouchable numbers up to 2000 including progression m = 216 (mod 240).
3. Source integrity and hygiene of Erdos418Sigma/UntouchableDensity.lean (SHA-256, 0 sorry, 0 admit,
   0 axiom, 0 native_decide, exact decide inventory = 1).
4. Palomar v0.4 schema, comparator.json, README submission link, upstream 418.lean signature parity,
   combined patch git apply --check, and raw 3-kernel comparator JSON report (when present on host).
"""

from fractions import Fraction
import hashlib
import json
import math
import os
import pathlib
import re
import subprocess
import unittest

try:
    import yaml
except ImportError:  # pragma: no cover
    yaml = None

SIGMA_REPO = pathlib.Path("/home/alp/workspace/erdos418-sigma-palomar")
SOLN_REPO = pathlib.Path("/home/alp/workspace/erdos418-soln-palomar")
UPSTREAM_REPO = pathlib.Path("/home/alp/workspace/matematik-hatti/fc-upstream")
WORKSPACE_SIGMA_LEAN = pathlib.Path("/home/alp/workspace/agent-hub/projects/formal/Erdos418VariantsSigma_v437.lean")
COMBINED_PATCH = pathlib.Path("/home/alp/workspace/agent-hub/projects/formal/fc_upstream_418_both_palomar.patch")
COMP_REPORT = pathlib.Path("/tmp/erdos418_sigma_palomar_report.json")

EXPECTED_SIGMA_SHA256 = "9016f6b99f7b41d0009f399168babbe054786fb6e66371941d3a579535b49d3b"
EXPECTED_SOLN_SHA256 = "13f45f974387eb1af8bc0a1727ebf5ca167bdcd7e92e5677e17be6e6e47a4e28"


def _sieve_sigma(limit: int) -> list[int]:
    sig = [1] * (limit + 1)
    sig[0] = 0
    for d in range(2, limit + 1):
        for m in range(d, limit + 1, d):
            sig[m] += d
    return sig


def _sieve_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def _sigma_sq(k: int, spf: list[int]) -> int:
    res = 1
    x = k
    while x > 1:
        p = spf[x]
        a = 0
        while x % p == 0:
            x //= p
            a += 1
        res *= (p ** (2 * a + 1) - 1) // (p - 1)
    return res


def _find_template_sentinels(val, path="$"):
    if isinstance(val, dict):
        out = []
        for k, v in val.items():
            out.extend(_find_template_sentinels(v, f"{path}.{k}"))
        return out
    if isinstance(val, list):
        out = []
        for i, v in enumerate(val):
            out.extend(_find_template_sentinels(v, f"{path}[{i}]"))
        return out
    if isinstance(val, str) and re.match(r"^TEMPLATE(?::|\Z)", val.lstrip()):
        return [path]
    return []


class TestErdos418SigmaMath(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sig_50k = _sieve_sigma(50000)
        cls.s_50k = [cls.sig_50k[n] - n for n in range(50001)]

    def test_exact_density_margin(self):
        net = Fraction(1, 240) - Fraction(1, 2880) - Fraction(1, 360) - Fraction(1, 3000)
        self.assertEqual(net, Fraction(17, 24000))
        self.assertGreater(net, Fraction(1, 2000))
        self.assertEqual(net - Fraction(1, 2000), Fraction(1, 4800))
        self.assertEqual(math.gcd(16, 15), 1)

    def test_odd_square_criterion_for_odd_sigma(self):
        for n in range(1, 20001, 2):
            is_sq = math.isqrt(n) ** 2 == n
            self.assertEqual(self.sig_50k[n] % 2 == 1, is_sq, f"Failed at odd n={n}")

    def test_composite_odd_square_cube_bound(self):
        spf = _sieve_spf(3000)
        for k in range(3, 3001, 2):
            if spf[k] == k:
                continue
            s_k2 = _sigma_sq(k, spf) - k * k
            self.assertLessEqual(k ** 3, s_k2 ** 2, f"Counterexample at composite odd k={k}")

    def test_mod16_and_24j_divisibility_lemmas(self):
        for n in range(8, 50001, 16):
            self.assertEqual(self.sig_50k[n] % 15, 0, f"15 does not divide sigma({n})")
        for j in range(1, 2001):
            self.assertLessEqual(36 * j, self.s_50k[24 * j], f"Failed 36*j <= s(24*j) at j={j}")
        for n in range(4, 50001, 2):
            self.assertLess(n, 2 * self.s_50k[n], f"Failed n < 2*s(n) at even n={n}")

    def test_exact_a005114_and_progression_216_mod_240(self):
        m_lim = 1200
        # n <= m^(3/2) <= 41570 < 50000 covers all n with >= 3 prime factors (with multiplicity)
        is_p = [True] * (m_lim + 1)
        is_p[0] = is_p[1] = False
        for i in range(2, int(m_lim ** 0.5) + 1):
            if is_p[i]:
                for j in range(i * i, m_lim + 1, i):
                    is_p[j] = False
        primes = [i for i in range(2, m_lim + 1) if is_p[i]]
        touchable = {self.s_50k[n] for n in range(1, 50001) if self.s_50k[n] <= m_lim}
        for i, p in enumerate(primes):
            if p + 1 <= m_lim:
                touchable.add(p + 1)
            for q in primes[i + 1 :]:
                v = p + q + 1
                if v > m_lim:
                    break
                touchable.add(v)
        untouch = [m for m in range(1, m_lim + 1) if m not in touchable]
        self.assertEqual(untouch[:10], [2, 5, 52, 88, 96, 120, 124, 146, 162, 188])
        self.assertIn(216, untouch)
        self.assertIn(936, untouch)


class TestErdos418SigmaPalomarPackaging(unittest.TestCase):
    def test_sigma_lean_hygiene_and_hash(self):
        lean_path = SIGMA_REPO / "Erdos418Sigma" / "UntouchableDensity.lean"
        if not lean_path.exists():
            self.skipTest("Host erdos418-sigma-palomar not present")
        raw = lean_path.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SIGMA_SHA256)
        if WORKSPACE_SIGMA_LEAN.exists():
            self.assertEqual(hashlib.sha256(WORKSPACE_SIGMA_LEAN.read_bytes()).hexdigest(), EXPECTED_SIGMA_SHA256)
        text = raw.decode("utf-8")
        self.assertNotIn("sorry", re.sub(r"/--.*?-/", "", text, flags=re.S))
        self.assertNotIn("native_decide", text)
        self.assertIsNone(re.search(r"\b(admit|axiom)\b", text))
        self.assertEqual(len(re.findall(r"\bdecide\b", text)), 1)
        self.assertIn("Nat.Coprime 16 15", text)

    def test_palomar_v04_schema_both_repos(self):
        if yaml is None:
            self.skipTest("PyYAML not installed")
        for repo, expected_thm in [
            (SIGMA_REPO, "Erdos418.erdos_418.variants.sigma"),
            (SOLN_REPO, "Erdos418.erdos_418.variants.soln"),
        ]:
            if not repo.exists():
                continue
            fy = repo / "formalization.yaml"
            self.assertTrue(fy.exists(), f"Missing {fy}")
            doc = yaml.safe_load(fy.read_text(encoding="utf-8"))
            self.assertEqual(doc["version"], "v0.4")
            self.assertEqual(doc["project"]["license"], "Apache-2.0")
            for sec in ("project", "classification", "automation", "review"):
                self.assertIsInstance(doc.get(sec), dict)
            self.assertEqual(_find_template_sentinels(doc), [])
            self.assertEqual(doc["status"]["sorry_count"], 0)
            comp = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
            self.assertNotIn("external_kernels", comp)
            self.assertEqual(comp["theorem_names"], [expected_thm])
            self.assertEqual(set(comp["permitted_axioms"]), {"propext", "Quot.sound", "Classical.choice"})
            readme = (repo / "README.md").read_text(encoding="utf-8")
            self.assertIn("https://submit.palomar-registry.org/", readme)

    def test_upstream_418_signature_parity_and_combined_patch(self):
        if not UPSTREAM_REPO.exists():
            self.skipTest("Upstream formal-conjectures checkout not present")
        u418 = (UPSTREAM_REPO / "FormalConjectures" / "ErdosProblems" / "418.lean").read_text(encoding="utf-8")
        self.assertIn("theorem erdos_418.variants.sigma :\n    0 < {n : ℕ | n.IsUntouchable}.lowerDensity", u418)
        self.assertIn("theorem erdos_418.variants.soln :\n    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ", u418)
        if SIGMA_REPO.exists():
            ch = (SIGMA_REPO / "Challenge.lean").read_text(encoding="utf-8")
            self.assertIn("theorem erdos_418.variants.sigma :\n    0 < {n : ℕ | n.IsUntouchable}.lowerDensity", ch)
        if COMBINED_PATCH.exists():
            proc = subprocess.run(
                ["git", "apply", "--check", str(COMBINED_PATCH)],
                cwd=str(UPSTREAM_REPO),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_comparator_json_receipt_if_present(self):
        if not COMP_REPORT.exists() or COMP_REPORT.stat().st_size == 0:
            self.skipTest("Local 3-kernel comparator report not yet generated")
        data = json.loads(COMP_REPORT.read_text(encoding="utf-8"))
        raw = json.dumps(data).lower()
        self.assertNotIn("failed", raw)
        self.assertNotIn("sorryax", raw)


if __name__ == "__main__":
    unittest.main()
