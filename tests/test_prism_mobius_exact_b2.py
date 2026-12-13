"""Unit test suite for PrismMobiusExactB2 and COI=0 referee verifier (BLG-OM-C494B113)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
BOOT_DIR = ROOT / "bootstrap_burning"
if str(BOOT_DIR) not in sys.path:
    sys.path.insert(0, str(BOOT_DIR))

import coi0_prism_mobius_exact_and_tube_verify_20261213 as verifier


class TestPrismMobiusExactB2(unittest.TestCase):
    def test_zero_assert_and_zero_chr36_in_deliverables(self) -> None:
        for rel in (
            "bootstrap_burning/coi0_prism_mobius_exact_and_tube_verify_20261213.py",
            "bootstrap_burning/PrismMobiusExactB2.lean",
            "tests/test_prism_mobius_exact_b2.py",
        ):
            target = ROOT / rel
            if target.exists():
                txt = target.read_text(encoding="utf-8")
                self.assertEqual(txt.count(chr(36)), 0, f"chr(36) violation in {rel}")
                if rel.endswith(".py"):
                    tree = ast.parse(txt)
                    assert_cnt = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
                    self.assertEqual(assert_cnt, 0, f"ast.Assert violation in {rel}")

    def test_forensic_raw_loop_fails_on_every_odd_n_ge_7(self) -> None:
        for n in (7, 9, 11, 13, 15, 51, 101):
            p_burned = verifier.simulate_burn_final(
                verifier.make_prism(n), verifier.raw_unpatched_prism_seeds(n)
            )
            m_burned = verifier.simulate_burn_final(
                verifier.make_mobius(n), verifier.raw_unpatched_mobius_seeds(n)
            )
            self.assertEqual(len(p_burned), 2 * n - 1)
            self.assertEqual(len(m_burned), 2 * n - 1)

    def test_closed_form_zipper_burns_prisms_and_mobius(self) -> None:
        for n in range(3, 121):
            p_seq = verifier.closed_form_zipper_prism(n)
            self.assertEqual(len(p_seq), (n + 1) // 2 + 2)
            self.assertEqual(
                len(verifier.simulate_burn_final(verifier.make_prism(n), p_seq)),
                2 * n,
            )
            m_seq = verifier.closed_form_zipper_mobius(n)
            expected_m = 3 if n == 3 else (n + 1) // 2 + 2
            self.assertEqual(len(m_seq), expected_m)
            self.assertEqual(
                len(verifier.simulate_burn_final(verifier.make_mobius(n), m_seq)),
                2 * n,
            )

    def test_zero_slack_tube_family_and_uniqueness_census(self) -> None:
        summary = verifier.run_all_checks()
        self.assertEqual(summary["ast_assert_count"], 0)
        self.assertEqual(summary["chr36_count"], 0)
        n10_info = summary["n10_nonisomorphic_cubic"]
        self.assertEqual(n10_info["total"], 21)
        self.assertEqual(n10_info["connected"], 19)
        self.assertEqual(n10_info["b2_4_unique"], "I?BeeOwM?")
        self.assertEqual(len(n10_info["connected_diamond_k23free_exact"]), 3)
        self.assertEqual(len(n10_info["disconnected_diamond_k23free_exact"]), 1)


if __name__ == "__main__":
    unittest.main()
