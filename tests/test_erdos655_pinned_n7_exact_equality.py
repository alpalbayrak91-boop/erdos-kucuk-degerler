#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #655 n=7 exact equality M_{N4 cap A2}(7) = M_{G cap A2}(7) = 4."""

from __future__ import annotations

import os
import re
import sys
import unittest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS_DIR = os.path.join(REPO_ROOT, "tools")
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import erdos655_pinned_n7_exact_equality_verifier as eq_mod  # noqa: E402


class TestErdos655PinnedN7ExactEquality(unittest.TestCase):
    def test_upper_bound_witness_x7(self) -> None:
        up = eq_mod.verify_upper_bound_x7()
        self.assertEqual(up["distinct_pairs_verified"], 21)
        self.assertEqual(up["non_collinear_triples_verified"], 35)
        self.assertEqual(up["non_concyclic_quadruples_verified"], 35)
        self.assertEqual(up["a2_triples_verified"], 140)
        self.assertEqual(up["M_X7"], 4)
        self.assertEqual(up["vertex_profiles"], [[2, 2, 1, 1]] * 7)

    def test_combined_exact_equality_and_receipt(self) -> None:
        res = eq_mod.run_combined_verification()
        self.assertEqual(res["exact_sequence_M_1_to_7"], [0, 1, 1, 2, 3, 3, 4])
        self.assertEqual(res["lower_bound_reverification"]["total_noniso_decompositions_K7"], 69)
        self.assertEqual(res["lower_bound_reverification"]["remaining_valid_N4_cap_A2_M3"], 0)
        self.assertEqual(
            res["lower_bound_reverification"]["lower_bound_receipt_sha256"],
            "3486fbadf0e58aa7a38fb305ab8b37469bc652f820c855c3e67d434350cc34e2",
        )
        self.assertEqual(
            res["receipt_sha256"],
            "402c624d145826dbf55942ca7268f0dd7910803745babe02c0a6cdd6e5311a3a",
        )

    def test_lean_file_hygiene(self) -> None:
        lean_path = os.path.join(REPO_ROOT, "formal", "Erdos655N7ExactUpperAndEqualitySoundness.lean")
        with open(lean_path, "r", encoding="utf-8") as f:
            src = f.read()
        self.assertNotIn(chr(36), src)
        stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        self.assertIsNone(re.search(r"\bsorry\b", stripped))
        self.assertIsNone(re.search(r"\bnative_decide\b", stripped))
        self.assertIsNone(re.search(r"\baxiom\b", stripped))


if __name__ == "__main__":
    unittest.main()
