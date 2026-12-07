#!/usr/bin/env python3
"""
Unit tests for k10_xor_prime_hamiltonian_carbon_coi0.py and Konu10XorPrimeCycleParityBalance.lean.

Zero dollar characters and zero bare assert statements.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

import tools.k10_xor_prime_hamiltonian_carbon_coi0 as xp


class TestXorPrimeHamiltonianCarbonCoi0(unittest.TestCase):
    def test_primality_and_n9_bottleneck(self) -> None:
        expected_primes = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
        for val in range(35):
            self.assertEqual(xp.is_prime(val), val in expected_primes)

        decomp = xp.n9_bottleneck_decomposition()
        self.assertEqual(decomp["starts_at_9"], 55)
        self.assertEqual(decomp["ends_at_9"], 55)
        self.assertEqual(decomp["internal_9"], 106)
        self.assertEqual(decomp["total_a9"], 216)

    def test_three_engine_exact_agreement_n1_to_9(self) -> None:
        for n in range(1, 10):
            bf_all = xp.brute_force_counts(n, odd_primes_only=False)
            hk_all = xp.held_karp_counts(n, odd_primes_only=False)
            mm_all = xp.mitm_dp_counts(n, odd_primes_only=False)
            self.assertEqual(bf_all, hk_all)
            self.assertEqual(bf_all, mm_all)

            bf_odd = xp.brute_force_counts(n, odd_primes_only=True)
            hk_odd = xp.held_karp_counts(n, odd_primes_only=True)
            mm_odd = xp.mitm_dp_counts(n, odd_primes_only=True)
            self.assertEqual(bf_odd, hk_odd)
            self.assertEqual(bf_odd, mm_odd)

    def test_held_karp_vs_mitm_n1_to_15_and_full_n20_tables(self) -> None:
        comp_a: list[int] = []
        comp_c: list[int] = []
        comp_ao: list[int] = []
        comp_co: list[int] = []

        for n in range(1, 21):
            mm_a, mm_c = xp.mitm_dp_counts(n, odd_primes_only=False)
            mm_ao, mm_co = xp.mitm_dp_counts(n, odd_primes_only=True)
            if n <= 15:
                hk_a, hk_c = xp.held_karp_counts(n, odd_primes_only=False)
                hk_ao, hk_co = xp.held_karp_counts(n, odd_primes_only=True)
                self.assertEqual((hk_a, hk_c), (mm_a, mm_c))
                self.assertEqual((hk_ao, hk_co), (mm_ao, mm_co))
            if n % 2 == 1:
                self.assertEqual(mm_co, 0)
            comp_a.append(mm_a)
            comp_ao.append(mm_ao)
            if n >= 3:
                comp_c.append(mm_c)
                comp_co.append(mm_co)

        self.assertEqual(comp_a[:14], xp.CLAIMED_A_1_TO_14)
        self.assertEqual(comp_c[:12], xp.CLAIMED_C_3_TO_14)
        self.assertEqual(comp_a, xp.EXPECTED_A_1_TO_20)
        self.assertEqual(comp_c, xp.EXPECTED_C_3_TO_20)
        self.assertEqual(comp_ao, xp.EXPECTED_A_ODD_1_TO_20)
        self.assertEqual(comp_co, xp.EXPECTED_C_ODD_3_TO_20)

    def test_exhaustive_cycle_parity_balance_n3_to_15(self) -> None:
        for n in range(3, 16):
            _, exp_c = xp.mitm_dp_counts(n, odd_primes_only=False)
            _, exp_co = xp.mitm_dp_counts(n, odd_primes_only=True)
            summary = xp.verify_all_cycles_parity_balance(n)
            self.assertEqual(summary["undirected_cycles"], exp_c)
            self.assertEqual(summary["zero_xor2_cycles"], exp_co)
            hist = summary["pair_histogram"]
            if not isinstance(hist, dict):
                raise ValueError("Expected dict pair_histogram")
            for (e_odd, e_even), freq in hist.items():
                self.assertGreater(freq, 0)
                self.assertEqual(e_odd - e_even, n % 2)
                if n % 2 == 1:
                    self.assertGreaterEqual(e_odd, 1)
                    self.assertEqual((e_odd + e_even) % 2, 1)

    def test_source_hygiene_and_lean_file(self) -> None:
        engine_py = ROOT_DIR / "tools" / "k10_xor_prime_hamiltonian_carbon_coi0.py"
        test_py = Path(__file__).resolve()
        lean_file = ROOT_DIR / "formal" / "Konu10XorPrimeCycleParityBalance.lean"
        xp.verify_source_hygiene([engine_py, test_py, lean_file])

        lean_text = lean_file.read_text(encoding="utf-8")
        for line in lean_text.splitlines():
            self.assertFalse(line.strip().startswith("import "))

        for cand in (Path("/home/alp/.elan/bin/lean"), Path("/home/spark/.elan/bin/lean")):
            if cand.exists():
                proc = subprocess.run(
                    [str(cand), "--trust=0", "-DwarningAsError=true", str(lean_file)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stdout + "\n" + proc.stderr)
                self.assertNotIn("sorryAx", proc.stdout)
                self.assertNotIn("ofReduceBool", proc.stdout)
                break


if __name__ == "__main__":
    unittest.main(verbosity=2)
