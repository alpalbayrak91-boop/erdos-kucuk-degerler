#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-B8ED553457: b_2(P_m x P_n) (1<=m<=n<=6) witnesses and LRAT certificates."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
RESULTS_DIR = REPO_ROOT / "results"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from b2_lrat_independent_verifier import (  # noqa: E402
    build_b2_cnf,
    cnf_to_dimacs_bytes,
    sim_2d_array,
    sim_bitmask,
    verify_lrat_file,
)


class TestB2GridLratCertificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.manifest_path = RESULTS_DIR / "b2_grid_1to6_lrat_certificates_20261205.json"
        cls.manifest = json.loads(cls.manifest_path.read_text(encoding="utf-8"))

    def test_diagonal_sequence_n1_to_6(self) -> None:
        self.assertEqual(
            self.manifest["diagonal_sequence_b2_Pn_x_Pn_n1_to_6"],
            [1, 3, 5, 6, 8, 9],
        )

    def test_all_21_grid_witnesses_dual_sim(self) -> None:
        matrix = self.manifest["grid_matrix_1_to_6"]
        self.assertEqual(len(matrix), 21)
        for key, rec in matrix.items():
            m, n = rec["rows"], rec["cols"]
            b2 = rec["exact_b2"]
            seeds = rec["witness_seeds"]
            bm = sim_bitmask(m, n, seeds)
            ar = sim_2d_array(m, n, seeds)
            self.assertEqual(bm, (b2, len(seeds)), f"sim_bitmask mismatch for {key}")
            self.assertEqual(ar, (b2, len(seeds)), f"sim_2d_array mismatch for {key}")

    def test_deterministic_cnf_hashes(self) -> None:
        certs = self.manifest["lrat_certificates"]
        cases = [
            ("P_4xP_4_T5_D4", 4, 4, 5, True),
            ("P_5xP_5_T7_D4", 5, 5, 7, True),
            ("P_5xP_5_T7_NOSYM", 5, 5, 7, False),
            ("P_5xP_6_T7_Z2Z2", 5, 6, 7, True),
        ]
        for key, r, c, T, sb in cases:
            nv, clauses = build_b2_cnf(r, c, T, sym_break=sb)
            raw = cnf_to_dimacs_bytes(nv, clauses)
            sha = hashlib.sha256(raw).hexdigest()
            self.assertEqual(nv, certs[key]["vars"], f"vars mismatch for {key}")
            self.assertEqual(len(clauses), certs[key]["clauses"], f"clauses mismatch for {key}")
            self.assertEqual(sha, certs[key]["cnf_sha256"], f"cnf_sha256 mismatch for {key}")

    def test_p6x6_t8_cnf_hash(self) -> None:
        p6 = self.manifest["new_exact_terms"]["P_6xP_6"]["lower_bound_T8_unsat"]
        nv, clauses = build_b2_cnf(6, 6, 8, sym_break=True)
        sha = hashlib.sha256(cnf_to_dimacs_bytes(nv, clauses)).hexdigest()
        self.assertEqual(nv, p6["vars"])
        self.assertEqual(len(clauses), p6["clauses"])
        self.assertEqual(sha, p6["cnf_sha256"])

    def test_p4x4_t5_lrat_live_verification(self) -> None:
        cnf_p = RESULTS_DIR / "b2_p4x4_t5_d4.cnf"
        lrat_p = RESULTS_DIR / "b2_p4x4_t5_d4.lrat"
        if cnf_p.exists() and lrat_p.exists():
            res = verify_lrat_file(cnf_p, lrat_p)
            cert = self.manifest["lrat_certificates"]["P_4xP_4_T5_D4"]
            self.assertTrue(res["verified"])
            self.assertEqual(res["derived_steps"], cert["lrat_core_derived"])
            self.assertEqual(res["cnf_sha256"], cert["cnf_sha256"])
            self.assertEqual(res["lrat_sha256"], cert["lrat_sha256"])


if __name__ == "__main__":
    unittest.main()
