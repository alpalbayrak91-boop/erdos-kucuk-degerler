#!/usr/bin/env python3
"""Unit tests for Erdos #609 (n=4, K_17) SAT/CNF & DRAT certificates (EYLEM-2163)."""

from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import erdos609_k17_noncirculant_sat_verifier as v  # noqa: E402


class TestErdos609K17NonCirculantSatEylem2163(unittest.TestCase):
    def setUp(self) -> None:
        self.cert_json_path = REPO_ROOT / "docs" / "erdos609_k17_sat_cnf_eylem2163_certificate.json"
        self.cert_md_path = REPO_ROOT / "docs" / "erdos609_k17_sat_cnf_eylem2163_certificate.md"
        self.tool_path = REPO_ROOT / "tools" / "erdos609_k17_noncirculant_sat_verifier.py"
        self.cert = json.loads(self.cert_json_path.read_text(encoding="utf-8"))

    def test_01_zero_chr36_hygiene(self) -> None:
        for p in (self.cert_json_path, self.cert_md_path, self.tool_path, pathlib.Path(__file__)):
            text = p.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"Forbidden ASCII-36 byte in {p}")

    def test_02_z17_cyclotomic_and_noncirculant_k17_witnesses(self) -> None:
        cyc = v.verify_k17_coloring_witness(v.z17_cyclotomic_witness())
        self.assertEqual(cyc["edge_counts"], [34, 34, 34, 34])
        self.assertEqual(cyc["odd_girths"], [7, 7, 7, 7])
        self.assertTrue(cyc["is_circulant_regular"])

        nc_edges = self.cert["k17_noncirculant_noC3C5_witness"]["color_edges"]
        nc = v.verify_k17_coloring_witness(nc_edges)
        self.assertEqual(nc["edge_counts"], [31, 28, 31, 46])
        self.assertEqual(nc["odd_girths"], [7, 7, 7, 7])
        self.assertFalse(nc["is_circulant_regular"])
        self.assertEqual(nc["sha256"], self.cert["k17_noncirculant_noC3C5_witness"]["sha256"])

    def test_03_c9_495_bijection_and_max41_orbits(self) -> None:
        info = v.enumerate_c9_alpha_le_8_orbits()
        self.assertEqual(info["total_vectors"], 495)
        self.assertEqual(info["total_orbits"], 35)
        expected_max41 = sorted(v.C9_MAX41_ORBITS.values())
        self.assertEqual(info["max41_orbits"], expected_max41)

    def test_04_unconditional_2x41_drat_certificate_integrity(self) -> None:
        rows = self.cert["unconditional_2x41_c9_unsat_drat"]
        self.assertEqual(len(rows), 6)
        pairs = [r["pair"] for r in rows]
        self.assertEqual(pairs, ["(A,A)", "(A,B)", "(A,C)", "(B,B)", "(B,C)", "(C,C)"])
        total_steps = 0
        for r in rows:
            self.assertIs(r["sat"], False)
            self.assertGreater(r["drat_steps"], 100000)
            self.assertEqual(len(r["drat_sha256"]), 64)
            total_steps += r["drat_steps"]
        self.assertEqual(total_steps, self.cert["total_2x41_drat_steps"])
        self.assertEqual(self.cert["verdict"]["f_4_lower_bound"], 7)
        self.assertEqual(self.cert["verdict"]["omega_c9_pow3"], 8)

    def test_05_live_k5_and_k9_drat_controls_when_pysat_available(self) -> None:
        if not v.HAS_PYSAT:
            self.skipTest("python-sat not installed in this environment")
        r5 = v.certify_general_kn_no_c3c5(5, 2)
        self.assertIs(r5["sat"], False)
        self.assertEqual(r5["drat_steps"], self.cert["controls"]["K5_k2_noC3C5"]["drat_steps"])
        r9 = v.certify_general_kn_no_c3c5(9, 3)
        self.assertIs(r9["sat"], False)
        self.assertGreater(r9["drat_steps"], 10000)


if __name__ == "__main__":
    unittest.main()
