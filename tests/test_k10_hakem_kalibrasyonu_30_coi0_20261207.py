#!/usr/bin/env python3
"""
Unit tests for k10_hakem_kalibrasyonu_30_coi0_20261207.py.

Zero dollar characters and zero bare assert statements.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

import tools.k10_hakem_kalibrasyonu_30_coi0_20261207 as hk


class TestRefereeCalibration30Coi0(unittest.TestCase):
    def test_source_hygiene_no_byte36_no_bare_assert(self) -> None:
        engine_py = ROOT_DIR / "tools" / "k10_hakem_kalibrasyonu_30_coi0_20261207.py"
        test_py = Path(__file__).resolve()
        for path in (engine_py, test_py):
            raw = path.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden byte 36 in {path.name}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {path.name}")

    def test_coi0_record_count_and_anchor_corrections(self) -> None:
        hk.validate_records(hk.RECORDS)
        self.assertEqual(len(hk.RECORDS), 30)
        by_id = {r.record_id: r for r in hk.RECORDS}

        self.assertEqual(by_id["BLG-20E26BC1"].t1, 9)
        self.assertEqual(by_id["BLG-20E26BC1"].h2, (2, 2, 2))
        self.assertEqual(by_id["BLG-82C7287B"].h2, (2, 2, 1))
        self.assertEqual(by_id["BLG-08381F11"].h2, (2, 2, 2))
        self.assertEqual(by_id["BLG-63B8849A"].h2, (0, 0, 0))
        self.assertFalse(by_id["BLG-A7D1A3B2"].kesik_degil)
        self.assertEqual(by_id["BLG-A7D1A3B2"].gate_h1(), 0)
        self.assertEqual(by_id["BLG-A7D1A3B2"].gate_h2(), 0)

    def test_exact_rational_kappas_on_30_records(self) -> None:
        results = hk.evaluate_all(hk.RECORDS)
        axes = results["axis_results"]
        if not isinstance(axes, dict):
            raise ValueError("Expected dict axis_results")

        self.assertEqual(axes["Kanit"]["exact"]["po"], Fraction(17, 30))
        self.assertEqual(axes["Kanit"]["exact"]["kappa"], Fraction(191, 581))
        self.assertEqual(axes["Kanit"]["exact"]["kappa_linear"], Fraction(173, 368))
        self.assertEqual(axes["Kanit"]["exact"]["kappa_quadratic"], Fraction(24, 37))

        self.assertEqual(axes["Yenilik"]["exact"]["po"], Fraction(7, 10))
        self.assertEqual(axes["Yenilik"]["exact"]["kappa"], Fraction(37, 67))
        self.assertEqual(axes["Yenilik"]["exact"]["kappa_linear"], Fraction(17, 26))
        self.assertEqual(axes["Yenilik"]["exact"]["kappa_quadratic"], Fraction(10, 13))

        self.assertEqual(axes["Kullanilabilirlik"]["exact"]["po"], Fraction(7, 15))
        self.assertEqual(axes["Kullanilabilirlik"]["exact"]["kappa"], Fraction(19, 99))
        self.assertEqual(axes["Kullanilabilirlik"]["exact"]["kappa_linear"], Fraction(157, 397))
        self.assertEqual(axes["Kullanilabilirlik"]["exact"]["kappa_quadratic"], Fraction(13, 21))

        gate_key = "KAPI(T>=7 & K>=2 & Y>=2 & kesik_degil)"
        bin_res = results["binary_h1_vs_h2"][gate_key]["exact"]
        self.assertEqual(bin_res["kappa"], Fraction(64, 109))
        self.assertEqual(bin_res["youden_j"], Fraction(8, 11))

    def test_ordinal_kappa_identities_and_synthetic_cases(self) -> None:
        vec = [0, 1, 2, 3, 2, 1, 0, 3]
        ex_perfect = hk.ordinal_kappas_exact(vec, vec, categories=4)
        self.assertEqual(ex_perfect["kappa"], Fraction(1, 1))
        self.assertEqual(ex_perfect["kappa_linear"], Fraction(1, 1))
        self.assertEqual(ex_perfect["kappa_quadratic"], Fraction(1, 1))

        a_bin = [0, 0, 1, 1, 1, 0, 1, 0]
        b_bin = [0, 1, 1, 0, 1, 0, 1, 1]
        ex_two = hk.ordinal_kappas_exact(a_bin, b_bin, categories=2)
        b_metrics = hk.binary_metrics_exact(b_bin, a_bin)
        self.assertEqual(ex_two["kappa"], ex_two["kappa_linear"])
        self.assertEqual(ex_two["kappa"], ex_two["kappa_quadratic"])
        self.assertEqual(ex_two["kappa"], b_metrics["kappa"])

    def test_zero_false_positives_on_zayif_under_calibrated_gate(self) -> None:
        results = hk.evaluate_all(hk.RECORDS)
        h2_gate = results["cohort_eval"]["H2"]["KAPI"]
        self.assertEqual(h2_gate["fp"], Fraction(0, 1))
        self.assertEqual(h2_gate["precision"], Fraction(1, 1))


if __name__ == "__main__":
    unittest.main(verbosity=2)
