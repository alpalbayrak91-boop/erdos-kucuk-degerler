#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Unit Test Suite for Clean-Room COI=0 Carbon Verification of Erdos Problem 278
Sequences u(2..12) (OEIS-63828-C4EE61-1) and u_odd(1..30) (OEIS-63828-C4EE61-2).

Package: FLEX-202612131638-90994D (KONU-4-ONCU-ARGE-VITRIN)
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

import coi0_carbon_erdos278_verify_20261218 as verifier  # noqa: E402


class TestCoi0CarbonErdos278(unittest.TestCase):
    def test_01_ast_and_ascii36_hygiene(self) -> None:
        for fname in (
            "coi0_carbon_erdos278_verify_20261218.py",
            "test_coi0_carbon_erdos278_20261218.py",
        ):
            fpath = HERE / fname
            raw = fpath.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, f"ASCII-36 found in {fname}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(fpath))
            assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            self.assertEqual(assert_nodes, 0, f"Bare assert found in {fname}")

    def test_02_u_2_12_and_mod12_complete_cover(self) -> None:
        res_a = verifier.run_engine_a_all_moduli(max_n=14)
        self.assertEqual(
            res_a["u_2_12"],
            [1, 2, 2, 8, 4, 24, 24, 48, 36, 360, 0],
        )
        self.assertEqual(res_a["n11_density_exact"], "76/77")
        self.assertTrue(res_a["eventually_zero_from_n12"])

    def test_03_affine_bitmask_vs_bucket_dp_cross_check(self) -> None:
        res_b = verifier.run_engine_b_affine_bitmask(max_k=11)
        res_c = verifier.run_engine_c_bucket_dp(max_k=30)
        self.assertEqual(res_b["mod45_full_2025_min"], 17)
        self.assertEqual(res_b["mod45_optimal_tuple_count"], 360)
        self.assertEqual(res_b["u_odd_prefix"], res_c["u_odd_1_30"][:11])  # type: ignore[index]
        self.assertEqual(len(res_c["u_odd_1_30"]), 30)  # type: ignore[arg-type]
        self.assertEqual(res_c["L_30"], 18472920064106597929865025)

    def test_04_structural_drops_phase_transition_and_pg17_hashes(self) -> None:
        res_a = verifier.run_engine_a_all_moduli(max_n=12)
        res_c = verifier.run_engine_c_bucket_dp(max_k=30)
        res_d = verifier.run_engine_d_structural_and_hashes(
            res_a["u_2_12"],  # type: ignore[arg-type]
            res_c["u_odd_1_30"],  # type: ignore[arg-type]
            res_c["L_odd_1_30"],  # type: ignore[arg-type]
        )
        hashes = res_d["pg17_and_canonical_sha256"]  # type: ignore[assignment]
        self.assertEqual(
            hashes["OEIS_63828_C4EE61_1_u_2_12"],  # type: ignore[index]
            "abe58aa8390493ad65148266a8fa4116774157eaca4641277e894abcab211925",
        )
        self.assertEqual(
            hashes["OEIS_63828_C4EE61_2_u_odd_1_7"],  # type: ignore[index]
            "fc344f76fb0328c60dc79359ae87b43ff3fbde4d594d3244354d467ec0c40a87",
        )
        self.assertEqual(
            hashes["u_odd_1_30_canonical_sha256"],  # type: ignore[index]
            "d118ea2600651e1a531cd862a000e212518e157b0f076914b573d0d8ad8d1b25",
        )

    def test_05_bfile_consistency_if_present(self) -> None:
        bfile = HERE / "oeis_erdos278_u_odd_k1_30_bfile.txt"
        if bfile.exists():
            raw = bfile.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0)
            parsed: list[int] = []
            for idx, line in enumerate(raw.decode("utf-8").splitlines()):
                s = line.strip()
                if (not s) or s.startswith("#"):
                    continue
                parts = s.split()
                self.assertEqual(len(parts), 2, f"Malformed b-file line {idx}")
                self.assertEqual(int(parts[0]), len(parsed) + 1)
                parsed.append(int(parts[1]))
            self.assertEqual(parsed, verifier.CANONICAL_U_ODD_1_30)
            sha30 = hashlib.sha256(json.dumps(parsed, separators=(",", ":")).encode()).hexdigest()
            self.assertEqual(
                sha30,
                "d118ea2600651e1a531cd862a000e212518e157b0f076914b573d0d8ad8d1b25",
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
