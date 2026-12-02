"""Stdlib-only unit test suite for STRAT-DA0C1EDEA8 (v2.0.0) unified mod-4 cubic polyhedra (full N=4..20), SMS CaDiCaL195 calibration, and n=7..11 manifest."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.mod4_cubic_sms_n7_11_verifier import (
    DEFAULT_MANIFEST_PATH,
    decode_graph6,
    encode_graph6,
    graph_invariants,
    verify_k4_prog12_h7_prime_uniqueness,
    verify_manifest_file,
)


class TestMod4CubicSmsN711Unified(unittest.TestCase):
    def test_manifest_sha256_counts_and_full_n4_to_n20(self) -> None:
        res = verify_manifest_file(DEFAULT_MANIFEST_PATH)
        self.assertTrue(res["verified"])
        self.assertTrue(res["manifest_payload_sha256_ok"])
        self.assertTrue(res["n1_to_n11_counts_ok"])
        self.assertEqual(res["n7_to_n11_counts"], [57, 175, 642, 2430, 9882])
        self.assertTrue(res["cubic_polyhedra_counts_ok"])
        self.assertTrue(res["prog12_full_n4_to_n20_ok"])
        self.assertTrue(res["sms_cadical195_calibration_12_ok"])
        self.assertTrue(res["all_witnesses_ok"])
        self.assertEqual(res["witnesses_checked"], 6)
        self.assertTrue(res["random_3_mod4_ok"])
        self.assertEqual(res["random_3_mod4_checked"], 15)
        self.assertTrue(res["random_3_poly_ok"])
        self.assertEqual(res["random_3_poly_checked"], 22)

    def test_k4_prog12_h7_prime_uniqueness(self) -> None:
        res = verify_k4_prog12_h7_prime_uniqueness()
        self.assertTrue(res["verified"])
        self.assertEqual(res["bound_N_plus_13_hits"], 0)
        self.assertEqual(res["bound_N_plus_14_hits"], 4)
        self.assertTrue(res["all_hits_phi_zero_and_three_len2"])

    def test_key_graph6_witnesses(self) -> None:
        for g6, exp_n, exp_e, exp_c21 in (
            ("FCptO", 7, 9, 0),
            ("FCZTO", 7, 9, 0),
            ("GCQbeW", 8, 11, 0),
            ("GCQeJo", 8, 11, 0),
        ):
            inv = graph_invariants(g6)
            self.assertTrue(inv["roundtrip_ok"])
            self.assertTrue(inv["connected"])
            self.assertTrue(inv["mod4_cycle_free"])
            self.assertEqual(inv["n"], exp_n)
            self.assertEqual(inv["e"], exp_e)
            self.assertEqual(inv["conj21_margin"], exp_c21)
            n, adj = decode_graph6(g6)
            self.assertEqual(encode_graph6(n, adj), g6)

    def test_notebook_executed_outputs_and_zero_forbidden_currency_chars(self) -> None:
        rel_files = (
            "tools/mod4_cubic_sms_n7_11_verifier.py",
            "data/mod4_cubic_sms_n7_11_verified_witnesses.json",
            "notebooks/colab_mod4_cubic_polyhedra_sms_and_n7_11_unified.ipynb",
            "tests/test_mod4_cubic_sms_n7_11_unified.py",
        )
        for rel in rel_files:
            p = REPO_ROOT / rel
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden currency char in {rel}")
            if rel.endswith(".ipynb"):
                parsed = json.loads(txt)
                self.assertEqual(parsed["nbformat"], 4)
                code_cells = [c for c in parsed["cells"] if c["cell_type"] == "code"]
                self.assertGreaterEqual(len(code_cells), 6)
                for cc in code_cells:
                    self.assertIsNotNone(cc.get("execution_count"))
                    self.assertTrue(len(cc.get("outputs", [])) >= 1)


if __name__ == "__main__":
    unittest.main()
