#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Unit Test Suite for Clean-Room COI=0 Carbon Verification of q_min(3..50) and q_both(3..50)
Task: HAKEM-OEIS-QMIN-QBOTH-20261215 (Package: FLEX-202612131531-A9252D)
Compliance: python3 -O safe (0 ast.Assert, 0 ASCII-36).
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import coi0_carbon_qmin_qboth_verify_20261218 as verifier  # noqa: E402


class TestCoi0CarbonQMinQBoth(unittest.TestCase):
    def test_01_ast_and_ascii36_hygiene(self) -> None:
        for fname in (
            "coi0_carbon_qmin_qboth_verify_20261218.py",
            "test_coi0_carbon_qmin_qboth_20261218.py",
        ):
            fpath = HERE / fname
            raw = fpath.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, f"ASCII-36 found in {fname}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(fpath))
            assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            self.assertEqual(assert_nodes, 0, f"Bare assert found in {fname}")

    def test_02_moore_minimal_dfa_and_n3_100(self) -> None:
        res_b = verifier.run_engine_b_moore_dfa(max_n=100)
        sizes = res_b["moore_minimal_dfa_sizes"]
        self.assertEqual(
            sizes,
            {
                "joint_4class_classifier_with_start": 15,
                "L_OnlyPrism_with_start": 8,
                "L_OnlyMobius_with_start": 8,
                "L_Both_with_start": 12,
                "L_Prism_with_start": 15,
                "L_Mobius_with_start": 15,
            },
        )
        self.assertEqual(len(res_b["qmin_3_50"]), 48)
        self.assertEqual(len(res_b["qboth_3_50"]), 48)
        self.assertEqual(res_b["qmin_3_50"][47], 419430400)
        self.assertEqual(res_b["qboth_3_50"][47], 31876710400)

    def test_03_spectral_3x3_transfer_and_bivariate_ogf(self) -> None:
        res_b = verifier.run_engine_b_moore_dfa(max_n=60)
        res_d = verifier.run_engine_d_spectral_transfer_matrix(
            max_n=60,
            q_polys=res_b["q_polys"],  # type: ignore[arg-type]
            r_polys=res_b["r_polys"],  # type: ignore[arg-type]
        )
        self.assertEqual(res_d["verified_range"], "3..60")

    def test_04_raw_graph_and_local_characterization(self) -> None:
        res_a = verifier.run_engine_a_raw_and_minlayer(max_full_n=7, max_minlayer_n=10)
        self.assertTrue(res_a["local_criterion_exact_349504"])
        self.assertEqual(res_a["raw_subsets_checked"], sum(1 << (2 * n) for n in range(3, 8)))

    def test_05_prefix_flip_involution_bijection(self) -> None:
        res_c = verifier.run_engine_c_bijection_and_blocks(max_all_layers_n=10, max_minlayer_n=14)
        self.assertGreater(res_c["bijection_pairs_verified"], 1000)

    def test_06_pg17_hashes_and_a276289_bisection_law(self) -> None:
        res_b = verifier.run_engine_b_moore_dfa(max_n=100)
        res_e = verifier.run_engine_e_ogf_and_hashes(
            res_b["qmin_3_100"],  # type: ignore[arg-type]
            res_b["qboth_3_100"],  # type: ignore[arg-type]
            res_b["c2_3_100"],  # type: ignore[arg-type]
        )
        db_hashes = res_e["pg17_db_hashes_verified"]
        self.assertEqual(
            db_hashes["OEIS-53116-393298-1_20terms"],
            "fa8cdbe54b2c94572cf99836ef0f3076587ab91d35339d3c7e721d4c33fe66cd",
        )
        self.assertEqual(
            db_hashes["OEIS-53116-393298-2_20terms"],
            "eb9013c0a436f9d1b9bfc8ddb7025d21dfac40075a33ccf70faa2a3a3212eba8",
        )
        self.assertEqual(
            db_hashes["OEIS-84505-DBFFDD-1_16terms"],
            "e58b353384341d81f642b63f98435163d29a5dc01bc5a01f86b6f36d2be4333e",
        )
        for m in range(2, 51):
            self.assertEqual(verifier.spec_qboth(2 * m), 4 * verifier.spec_a276289(m))
        qmin_48_json = json.dumps(res_b["qmin_3_50"], separators=(",", ":")).encode()
        qboth_48_json = json.dumps(res_b["qboth_3_50"], separators=(",", ":")).encode()
        self.assertEqual(
            hashlib.sha256(qmin_48_json).hexdigest(),
            "e414ce222eb3e8593a99d67534bd3c36fceb94682eac79359f713f53f91cf95e",
        )
        self.assertEqual(
            hashlib.sha256(qboth_48_json).hexdigest(),
            "e92d3889fd07c73c80ba98ebd7baa7b86a55103fbc1c5a1398676da8ce54a128",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
