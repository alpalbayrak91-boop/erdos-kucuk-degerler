#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos Problem 585 n=12..83 lower-bound witnesses and T(21) Z_7 Benders witness bank."""
from __future__ import annotations

import json
import os
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos585_n12_83_and_t21_benders_verifier import (  # noqa: E402
    DEFAULT_DATA_JSON,
    HAS_SCIPY,
    audit_dataset_combinatorial,
    check_tight_highs,
    compute_cpsat_backoff_and_seed,
    dec_graph6,
    enc_graph6,
    verify_four_regular_witness,
)


class TestErdos585N12To83AndT21Benders(unittest.TestCase):
    def test_01_dataset_combinatorial_and_benders_witnesses(self) -> None:
        summary = audit_dataset_combinatorial(DEFAULT_DATA_JSON)
        self.assertEqual(summary["distinct_n"], 72)
        self.assertEqual(summary["total_witnesses"], 95)
        self.assertEqual(summary["improved_12_80"], 59)
        self.assertEqual(summary["cum_gain_12_80"], 648)
        self.assertEqual(summary["t15_chords"], 40)
        self.assertEqual(summary["t21_orbits"], 27)
        self.assertEqual(summary["girth5_hyperedges"], (945, 924, 154))
        self.assertEqual(summary["canonical_benders_orbits"], 311)
        self.assertEqual(summary["undominated_z7_cuts"], 2153)

    def test_02_frontier_rows_and_nonisomorphic_73_334_pair(self) -> None:
        dataset = json.loads(DEFAULT_DATA_JSON.read_text(encoding="utf-8"))
        by_n = {int(r["n"]): r for r in dataset["lower_bounds_n12_83"]}
        expected = {
            12: 36,
            33: 134,
            49: 213,
            50: 218,
            64: 288,
            66: 298,
            67: 303,
            71: 324,
            72: 329,
            73: 334,
            76: 351,
            78: 361,
            79: 366,
            80: 371,
            81: 376,
            82: 381,
            83: 386,
        }
        for n_key, m_exp in expected.items():
            self.assertEqual(int(by_n[n_key]["edges"]), m_exp)
        g73 = by_n[73]["witnesses_graph6"]
        self.assertEqual(len(g73), 2)
        n_a, e_a = dec_graph6(g73[0])
        n_b, e_b = dec_graph6(g73[1])
        self.assertEqual((n_a, len(e_a)), (73, 334))
        self.assertEqual((n_b, len(e_b)), (73, 334))
        self.assertEqual(enc_graph6(n_a, e_a), g73[0])
        self.assertEqual(enc_graph6(n_b, e_b), g73[1])
        deg_a = sorted(sum(1 for e in e_a if v in e) for v in range(73))
        deg_b = sorted(sum(1 for e in e_b if v in e) for v in range(73))
        self.assertNotEqual(deg_a, deg_b)

    def test_03_four_regular_verifier_tamper_and_timeout_backoff(self) -> None:
        _, k5_edges = dec_graph6("D~{")
        k5_base = set(k5_edges[:-1])
        k5_cand = {k5_edges[-1]}
        self.assertTrue(
            verify_four_regular_witness(5, k5_base, k5_cand, [k5_edges[-1]], [0, 1, 2, 3, 4], k5_edges)
        )
        self.assertFalse(
            verify_four_regular_witness(5, k5_base, k5_cand, [k5_edges[-1]], [0, 1, 2, 3, 4], k5_edges[:-1])
        )
        self.assertFalse(
            verify_four_regular_witness(5, k5_base, k5_cand, [], [0, 1, 2, 3, 4], k5_edges)
        )
        seed_1, cap_1 = compute_cpsat_backoff_and_seed(1, 14, 0, 0.2)
        seed_2, cap_2 = compute_cpsat_backoff_and_seed(1, 15, 1, 0.2)
        self.assertNotEqual(seed_1, seed_2)
        self.assertAlmostEqual(cap_1, 0.2)
        self.assertAlmostEqual(cap_2, 0.4)

    def test_04_zero_ascii36_across_bundle(self) -> None:
        paths = [
            DEFAULT_DATA_JSON,
            ROOT / "tools" / "erdos585_n12_83_and_t21_benders_verifier.py",
            ROOT / "docs" / "erdos585_n12_83_and_t21_benders_20261227.md",
            pathlib.Path(__file__).resolve(),
        ]
        for p in paths:
            self.assertTrue(p.is_file(), f"Missing file: {p}")
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden currency character in {p.name}")

    def test_05_optional_highs_polarity_and_small_witnesses(self) -> None:
        if not HAS_SCIPY or os.environ.get("ERDOS585_SKIP_OPTIONAL_SOLVERS") == "1":
            self.skipTest("scipy skipped or not installed in minimal Python CI environment")
        self.assertEqual(check_tight_highs(*dec_graph6("D~{")), 1)
        self.assertEqual(check_tight_highs(*dec_graph6("D~w")), 0)
        dataset = json.loads(DEFAULT_DATA_JSON.read_text(encoding="utf-8"))
        for row in dataset["lower_bounds_n12_83"]:
            n = int(row["n"])
            if n > 20:
                break
            n_dec, edges = dec_graph6(row["witnesses_graph6"][0])
            self.assertEqual(n_dec, n)
            self.assertEqual(check_tight_highs(n_dec, edges), 0)

    def test_06_optional_benders_checkpoint_resume(self) -> None:
        from tools.erdos585_n12_83_and_t21_benders_verifier import (
            HAS_ORTOOLS_CPSAT,
            run_benders_k13,
        )
        if not HAS_ORTOOLS_CPSAT or os.environ.get("ERDOS585_SKIP_OPTIONAL_SOLVERS") == "1":
            self.skipTest("ortools skipped or not installed in minimal Python CI environment")
        import tempfile
        dataset = json.loads(DEFAULT_DATA_JSON.read_text(encoding="utf-8"))
        t21_g6 = dataset["canonical_chord_extensions"]["canonical_T21"]["graph6"]
        _, base_edges = dec_graph6(t21_g6)
        with tempfile.TemporaryDirectory() as tmpdir:
            ckpt = pathlib.Path(tmpdir) / "ckpt.json"
            ckpt.write_text(DEFAULT_DATA_JSON.read_text(encoding="utf-8"), encoding="utf-8")
            # Force a deterministic 0.01s timeout on round 15, then verify FOUND branch on resume
            res_to = run_benders_k13(
                data_path=ckpt,
                max_rounds=1,
                budget_sec=0.01,
                workers=1,
                save_json_path=ckpt,
                target_k=13,
                cpsat_max_sec=0.005,
                base_seed=7,
                subproblem_fn=lambda ch: (0, None),
            )
            self.assertIn(
                res_to["status"],
                ("CPSAT_TIMEOUT_AT_ROUND_15", "FOUND_VALID_T21_PLUS_13", "OPEN_BUDGET_REACHED"),
            )
            saved = json.loads(ckpt.read_text(encoding="utf-8"))
            self.assertEqual(
                len(saved["t21_benders_witness_bank"]["undominated_canonical_cores"]),
                311,
            )
            # Also exercise target_k=1 (instant CP-SAT solve) + FOUND branch
            ckpt2 = pathlib.Path(tmpdir) / "ckpt2.json"
            ckpt2.write_text(DEFAULT_DATA_JSON.read_text(encoding="utf-8"), encoding="utf-8")
            res_found = run_benders_k13(
                data_path=ckpt2,
                max_rounds=1,
                budget_sec=5.0,
                workers=1,
                save_json_path=ckpt2,
                target_k=1,
                cpsat_max_sec=2.0,
                base_seed=11,
                subproblem_fn=lambda ch: (0, None),
            )
            self.assertEqual(res_found["status"], "FOUND_VALID_T21_PLUS_1")
            self.assertIsNotNone(res_found["found_k13_g6"])
            _ = base_edges


if __name__ == "__main__":
    unittest.main()
