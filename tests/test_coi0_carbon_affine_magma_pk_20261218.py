#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Unit Test Suite for COI=0 Carbon Referee Verifier, Universal O(1) Prime-Power Closed Form,
n=1..30 Dynamic Extension, and Formal Refutation of OEIS-13554-802359-1 (3442 -> 3446).
Compliance: KURAL-3 compliant, python3 -O safe, 0 ast.Assert, 0 ASCII-36, Trap-22 standalone_closed.
"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import sys
import unittest
from pathlib import Path


def _load_verifier_module():
    here = Path(__file__).resolve().parent
    for cand_dir in (here.parent / "tools", here, here.parent / "konu4_arge"):
        target = cand_dir / "coi0_carbon_affine_magma_pk_verify_20261218.py"
        if target.exists():
            spec = importlib.util.spec_from_file_location("coi0_carbon_affine_magma_pk_verify_20261218", target)
            if spec is None or spec.loader is None:
                raise RuntimeError("Failed to create module spec for verifier")
            module = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = module
            spec.loader.exec_module(module)
            return module
    raise FileNotFoundError("coi0_carbon_affine_magma_pk_verify_20261218.py not found")


mod = _load_verifier_module()


class TestCoi0AffineMagmaPrimePower(unittest.TestCase):
    def test_01_full_sn_matches_twin_quotient_n1_to_10(self) -> None:
        for n in range(1, 11):
            v_full = mod.solve_full_sn(n)
            v_twin, _ = mod.solve_twin_quotient(n, use_quasigroup_rigidity_above=14)
            self.assertEqual(v_full, v_twin)
            self.assertEqual(v_twin, mod.EXPECTED_MAFF_1_TO_30[n - 1])

    def test_02_oeis_81036_n1_to_20_zero_shortcut_and_pg17_sha256(self) -> None:
        seq20 = [mod.solve_twin_quotient(n, use_quasigroup_rigidity_above=14)[0] for n in range(1, 21)]
        self.assertEqual(seq20, mod.EXPECTED_MAFF_1_TO_20)
        sha = hashlib.sha256(json.dumps(seq20, separators=(",", ":")).encode("utf-8")).hexdigest()
        self.assertEqual(sha, mod.PG17_OEIS_81036_SHA256)

    def test_03_dynamic_extension_n21_to_30_and_non_monotonicity(self) -> None:
        ext = [mod.solve_twin_quotient(n, use_quasigroup_rigidity_above=14)[0] for n in range(21, 31)]
        self.assertEqual(ext, [620, 716, 516, 890, 563, 1016, 634, 1336, 826, 1938])
        self.assertLess(mod.EXPECTED_MAFF_1_TO_30[15], mod.EXPECTED_MAFF_1_TO_30[11])
        self.assertLess(ext[8], ext[7])

    def test_04_non_multiplicativity_crt_witnesses(self) -> None:
        m2 = mod.solve_twin_quotient(2)[0]
        m3 = mod.solve_twin_quotient(3)[0]
        m5 = mod.solve_twin_quotient(5)[0]
        m6 = mod.solve_twin_quotient(6)[0]
        m10 = mod.solve_twin_quotient(10)[0]
        m15 = mod.solve_twin_quotient(15)[0]
        m30 = mod.solve_twin_quotient(30)[0]
        self.assertEqual((m2 * m3, m6), (72, 70))
        self.assertEqual((m2 * m5, m10), (168, 166))
        self.assertEqual((m3 * m5, m15), (336, 336))
        self.assertEqual((m6 * m5, m30), (1960, 1938))

    def test_05_odd_prime_power_closed_forms_and_m02_p4_polynomial(self) -> None:
        known = [
            (3, 1, 12), (3, 2, 83), (3, 3, 634), (3, 4, 5479), (3, 5, 48892), (3, 6, 439511),
            (5, 1, 28), (5, 2, 563), (5, 3, 13578), (5, 4, 338183), (5, 5, 8452896),
            (7, 1, 52), (7, 2, 2171),
            (11, 1, 120), (11, 2, 13563),
            (13, 1, 170), (13, 2, 26719),
            (17, 1, 284), (19, 1, 356), (23, 1, 516), (29, 1, 826),
        ]
        for p, k, exp in known:
            tp = mod.tau_int(p - 1)
            val = mod.maff_prime_power_closed_form_o1(p, k, tp)
            self.assertEqual(val, exp)
            self.assertEqual(val, mod.odd_prime_polynomial_p_k(p, k, tp))
        for p in (3, 5, 7, 11, 13, 17, 19):
            self.assertEqual(mod.maff_unit_nilp_closed_form(p, 4, 2), p**4 - p**3 + 2 * p**2 - p + 1)

    def test_06_pow2_closed_form_k1_to_k10_and_refute_3442(self) -> None:
        got = [mod.maff_prime_power_closed_form_o1(2, k) for k in range(1, 11)]
        self.assertEqual(got, [6, 26, 76, 258, 908, 3446, 13438, 53308, 212514, 849220])
        audit64 = mod.audit_mod64_refutation_of_3442()
        self.assertEqual(audit64["true_maff_64"], 3446)
        self.assertNotEqual(audit64["true_maff_64"], 3442)
        self.assertEqual(audit64["stratum_4_8_exact_classes"], 4)

    def test_07_mod9_two_variable_non_affine_involution_witness(self) -> None:
        perm9 = [0, 1, 8, 6, 7, 5, 3, 4, 2]
        for x in range(9):
            self.assertEqual(perm9[perm9[x]], x)
            for y in range(9):
                lhs = perm9[(2 * x + 3 * y + 1) % 9]
                rhs = (5 * perm9[x] + 6 * perm9[y] + 1) % 9
                self.assertEqual(lhs, rhs)

    def test_08_kural3_hygiene_zero_chr36_zero_assert(self) -> None:
        this_file = Path(__file__).resolve()
        mod_file = Path(mod.__file__).resolve()
        for fpath in (this_file, mod_file):
            raw = fpath.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0)
            tree = ast.parse(raw.decode("utf-8"), filename=str(fpath))
            assert_cnt = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.Assert))
            self.assertEqual(assert_cnt, 0)
        with self.assertRaises(RuntimeError):
            mod.check(False, "expected negative test")


if __name__ == "__main__":
    unittest.main(verbosity=2)
