#!/usr/bin/env python3
"""Unit tests for clean-room CARBON COI=0 blind referee audit of OEIS-02345-3FA08A-1.

Compatible with `python3 -O -m unittest` (zero ast.Assert, zero ASCII-36).
"""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import carbon_coi0_oeis_02345_mersenne_cayley_verifier as verifier  # noqa: E402


class TestCarbonCoi0Oeis02345MersenneCayley(unittest.TestCase):
    def test_ast_hygiene_and_kural3_zero_dollar(self) -> None:
        checked_rel_paths = (
            "tools/carbon_coi0_oeis_02345_mersenne_cayley_verifier.py",
            "tests/test_carbon_coi0_oeis_02345_mersenne_cayley.py",
            "formal/MersenneCayleyDiffFreeSoundness20261217.lean",
            "data/oeis_02345_3fa08a_1_bfile_1_144.txt",
            "docs/oeis/OEIS_02345_3FA08A_1_DUAL_APPROVED_PACKET.md",
        )
        for rel in checked_rel_paths:
            full_path = ROOT / rel
            self.assertTrue(full_path.exists(), f"Missing artifact: {rel}")
            text = full_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"ASCII-36 violation in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(text, filename=rel)
                assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {rel}")

    def test_three_solver_parity_and_64_term_sha256(self) -> None:
        report = verifier.run_full_cleanroom_audit(max_exact_bnb=72, max_one_char_scan=1500)
        self.assertEqual(report["verified_64_sha256"], verifier.TARGET_SHA256_64)
        self.assertEqual(report["verified_128_sha256"], verifier.TARGET_SHA256_128)
        self.assertEqual(report["verified_144_sha256"], verifier.TARGET_SHA256_144)
        self.assertEqual(len(verifier.EXACT_TERMS_1_144), 144)

    def test_bfile_144_exact_match(self) -> None:
        bfile = ROOT / "data" / "oeis_02345_3fa08a_1_bfile_1_144.txt"
        rows = []
        for raw in bfile.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            self.assertEqual(len(parts), 2)
            rows.append((int(parts[0]), int(parts[1])))
        self.assertEqual(len(rows), 144)
        for idx, (n_val, a_val) in enumerate(rows, start=1):
            self.assertEqual(n_val, idx)
            self.assertEqual(a_val, verifier.EXACT_TERMS_1_144[idx - 1])

    def test_even_halving_crt_and_mersenne_moduli_laws(self) -> None:
        for m in range(1, 73):
            self.assertEqual(verifier.EXACT_TERMS_1_144[2 * m - 1], m)
        for r in range(2, 8):
            n_m = (1 << r) - 1
            self.assertEqual(verifier.EXACT_TERMS_1_144[n_m - 1], 1 << (r - 2))
        # Test explicit CRT witness on first 8 odd composites with >= 2 distinct prime factors
        odd_composites = (15, 21, 33, 35, 39, 45, 51, 55, 63, 65, 91, 105, 143)
        for n_c in odd_composites:
            wit = verifier.construct_crt_composite_witness(n_c)
            self.assertIsNotNone(wit)
            assert_wit = wit if wit is not None else (0, 0)
            self.assertTrue(verifier.verify_independent_witness(n_c, assert_wit))
            self.assertGreaterEqual(verifier.EXACT_TERMS_1_144[n_c - 1], 2)


if __name__ == "__main__":
    unittest.main()
