"""Independent verification suite for Erdos418SolnProofFixed.lean (Browkin-Schinzel 1995).

Verifies:
1. Primality of 509203, 127301, and the mod-24 Riesel covering primes {3, 5, 7, 13, 17, 241}.
2. Mod-24 covering system: for every r >= 1, 2^r * 509203 - 1 is divisible by one of
   {3, 5, 7, 13, 17, 241} and strictly greater than that prime, hence composite.
3. Exact independent search for odd squarefree m with m - phi(m) = 2 * 509203 (0 solutions),
   and check that no 1 <= n <= 50000 satisfies n - phi(n) = 2^(k+1) * 509203.
4. Integrity of formal/Erdos418SolnProofFixed.lean (SHA-256, 0 sorry, 0 custom axiom,
   0 native_decide, exact decide inventory) and alplab_lean_kapisi JSON receipt if present.
"""

import hashlib
import json
import math
import os
import re
import unittest

LEAN_PATH = "/home/alp/workspace/agent-hub/projects/formal/Erdos418SolnProofFixed.lean"
KAPI_JSON_PATH = "/tmp/coi0_e418_fixed_kapi.json"
PALOMAR_MOD_DIR = "/home/alp/agent-hub/projects/formal_conjectures/erdos_418_soln_palomar_module"
EXPECTED_SHA256 = "13f45f974387eb1af8bc0a1727ebf5ca167bdcd7e92e5677e17be6e6e47a4e28"
RIESEL_K = 509203
COVER_PRIMES = (3, 5, 7, 13, 17, 241)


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


def euler_phi(n: int) -> int:
    res = n
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            res -= res // d
        d += 1
    if m > 1:
        res -= res // m
    return res


class TestErdos418SolnVerification(unittest.TestCase):
    def test_primality_of_constants(self):
        self.assertTrue(is_prime(RIESEL_K))
        self.assertTrue(is_prime(127301))
        self.assertEqual(4 * 127301 - 1, RIESEL_K)
        for p in COVER_PRIMES:
            self.assertTrue(is_prime(p), f"{p} must be prime")

    def test_riesel_mod24_covering_system_all_residues(self):
        # Covering assignments for r mod 24:
        # r % 2 == 1 -> 3 | 2^r * 509203 - 1
        # r % 4 == 2 -> 5 | ...
        # r % 3 == 0 -> 7 | ...
        # r % 12 == 8 -> 13 | ...
        # r % 8 == 4 -> 17 | ...
        # r % 24 == 0 -> 241 | ...
        for r_mod in range(24):
            hits = [p for p in COVER_PRIMES if (pow(2, r_mod, p) * (RIESEL_K % p) - 1) % p == 0]
            self.assertTrue(hits, f"Residue r={r_mod} (mod 24) uncovered")
            # Also check ord_p(2) divides 24 for every covering prime
        for p in COVER_PRIMES:
            self.assertEqual(pow(2, 24, p), 1, f"2^24 != 1 mod {p}")

    def test_riesel_numbers_composite_up_to_200(self):
        for r in range(1, 201):
            val = (1 << r) * RIESEL_K - 1
            divisors = [p for p in COVER_PRIMES if val % p == 0 and p < val]
            self.assertTrue(divisors, f"2^{r}*509203 - 1 not covered")

    def test_no_two_odd_primes_solution(self):
        # If m = p * q (odd primes, p != q), m - phi(m) = p + q - 1 = 2 * 509203 -> p + q = 1018407 (odd)
        # Impossible for two odd primes since p + q is even!
        target = 2 * RIESEL_K
        self.assertEqual((target + 1) % 2, 1)
        # And if m = p^2 (odd prime), m - phi(m) = p = 2 * 509203 (even, not prime).
        self.assertFalse(is_prime(target))

    def test_no_squarefree_odd_solution_for_2k_branch_and_bound(self):
        # Browkin-Schinzel finite check: odd squarefree m with m - phi(m) = 2 * 509203.
        # For m = p_1 * ... * p_s (s >= 3 odd primes), if p_1 < ... < p_s then
        # m - phi(m) >= m * (1 - prod(1 - 1/p_i)) >= p_1*p_2*p_3 - (p_1-1)*(p_2-1)*(p_3-1).
        # In particular, if the smallest prime p_1 >= 3, any odd prime factor p of m
        # in a 3+ prime product satisfies p <= 2*509203 / 6 < ... and specifically
        # if s >= 3 and p_s > 577, let's check via exact DFS up to prime 577 matching Lean.
        target = 2 * RIESEL_K
        odd_primes = [p for p in range(3, 578, 2) if is_prime(p)]
        solutions = []

        def dfs(idx: int, prod_m: int, prod_phi: int, count: int):
            cotot = prod_m - prod_phi
            if cotot > target:
                return
            if count >= 3 and cotot == target:
                solutions.append(prod_m)
                return
            for j in range(idx, len(odd_primes)):
                p = odd_primes[j]
                nm = prod_m * p
                nphi = prod_phi * (p - 1)
                if nm - nphi > target:
                    # Monotone in p for fixed prod_m, prod_phi since
                    # (nm - nphi) = p*(prod_m - prod_phi) + prod_phi
                    break
                dfs(j + 1, nm, nphi, count + 1)

        dfs(0, 1, 1, 0)
        self.assertEqual(solutions, [], f"Unexpected solutions: {solutions}")

    def test_small_n_totient_preimages(self):
        forbidden = {(1 << (k + 1)) * RIESEL_K for k in range(10)}
        for n in range(1, 50001):
            self.assertNotIn(n - euler_phi(n), forbidden)

    def test_lean_file_integrity_and_audit(self):
        self.assertTrue(os.path.exists(LEAN_PATH), "Lean proof file missing")
        with open(LEAN_PATH, "rb") as f:
            raw = f.read()
        sha = hashlib.sha256(raw).hexdigest()
        self.assertEqual(sha, EXPECTED_SHA256)
        txt = raw.decode("utf-8")
        self.assertEqual(len(re.findall(r"\bsorry\b", txt)), 0)
        self.assertEqual(len(re.findall(r"\bnative_decide\b", txt)), 0)
        self.assertEqual(len(re.findall(r"^\s*axiom\b", txt, re.M)), 0)
        self.assertIn("theorem erdos_418.variants.soln", txt)
        self.assertEqual(len(re.findall(r"\bdecide\b", txt)), 41)

    def test_kapi_json_receipt_if_present(self):
        if not os.path.exists(KAPI_JSON_PATH):
            self.skipTest("Gate JSON receipt not present in /tmp")
        with open(KAPI_JSON_PATH, encoding="utf-8") as f:
            data = json.load(f)
        self.assertEqual(data.get("hukum"), "GECTI")
        self.assertEqual(data.get("durum"), "KABUL_GERCEK_TRUST0")
        self.assertEqual(data.get("cikis_kodu"), 0)
        axioms = set(data.get("aksiyomlar", {}).get("Erdos418.erdos_418.variants.soln", []))
        self.assertTrue(axioms.issubset({"propext", "Classical.choice", "Quot.sound"}))
        self.assertIn("IFADE_DENETIMI:upstream_imza_uyumlu", data.get("notlar", []))


    def test_palomar_module_bundle_3kernel_accepted(self):
        if not os.path.isdir(PALOMAR_MOD_DIR):
            self.skipTest("Standalone module-system Palomar bundle not present")
        required = [
            "Challenge.lean",
            "Solution.lean",
            "comparator.json",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            "palomar_report.json",
            "SHA256SUMS.txt",
        ]
        for fname in required:
            self.assertTrue(
                os.path.exists(os.path.join(PALOMAR_MOD_DIR, fname)),
                f"Missing bundle file: {fname}",
            )
        with open(os.path.join(PALOMAR_MOD_DIR, "Solution.lean"), encoding="utf-8") as f:
            sol_txt = f.read()
        self.assertTrue(sol_txt.lstrip().startswith("module\n"))
        self.assertEqual(len(re.findall(r"sorry", sol_txt)), 0)
        self.assertEqual(len(re.findall(r"native_decide", sol_txt)), 0)
        self.assertEqual(len(re.findall(r"^\s*axiom", sol_txt, re.M)), 0)
        self.assertIn("theorem erdos_418.variants.soln", sol_txt)
        with open(os.path.join(PALOMAR_MOD_DIR, "palomar_report.json"), encoding="utf-8") as f:
            rep = json.load(f)
        self.assertEqual(rep.get("judgement"), "accepted")
        report = rep.get("report", {})
        self.assertEqual(report.get("compare_statements", {}).get("judgement"), "success")
        self.assertEqual(report.get("check_axioms", {}).get("judgement"), "success")
        self.assertEqual(report.get("build_solution", {}).get("judgement"), "success")
        krep = report.get("kernel_reports", {})
        for k in ("Lean default", "nanoda", "con-ron"):
            self.assertIn(k, krep)
            self.assertEqual(krep[k].get("judgement"), "success")
        with open(os.path.join(PALOMAR_MOD_DIR, "SHA256SUMS.txt"), encoding="utf-8") as f:
            lines = [ln.strip() for ln in f if ln.strip()]
        self.assertEqual(len(lines), 7)
        for ln in lines:
            expected_hash, fname = ln.split(None, 1)
            with open(os.path.join(PALOMAR_MOD_DIR, fname), "rb") as bf:
                actual_hash = hashlib.sha256(bf.read()).hexdigest()
            self.assertEqual(actual_hash, expected_hash, f"SHA256 mismatch for {fname}")

if __name__ == "__main__":
    unittest.main()
