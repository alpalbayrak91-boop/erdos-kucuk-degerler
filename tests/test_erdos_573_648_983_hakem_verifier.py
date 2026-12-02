#!/usr/bin/env python3
"""Unit tests for erdos-kucuk-degerler/tools/erdos_573_648_983_hakem_verifier.py (IS-BLG-2591A78D)."""
from __future__ import annotations

import hashlib
import unittest
from pathlib import Path

from tools.erdos_573_648_983_hakem_verifier import (
    compute_erdos648_dp_and_jumps,
    compute_erdos983_reduced,
    erdos_573_648_983_hakem_gate_bps,
    has_c4_or_c5,
    run_self_test,
)


class TestErdos573_648_983HakemVerifier(unittest.TestCase):
    def test_pure_ast_gate_invariants(self) -> None:
        self.assertEqual(erdos_573_648_983_hakem_gate_bps.__code__.co_names, ())
        self.assertEqual(erdos_573_648_983_hakem_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(erdos_573_648_983_hakem_gate_bps(80, False, 80, 80, 80), -35000)
        self.assertEqual(erdos_573_648_983_hakem_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos_573_648_983_hakem_gate_bps(-1, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos_573_648_983_hakem_gate_bps(59, 80, 80, 80, 80), -29000)
        self.assertEqual(erdos_573_648_983_hakem_gate_bps(80, 80, 80, 80, 80), 18800)

    def test_erdos573_c4_c5_witnesses_and_naive_counterexample(self) -> None:
        naive_e11 = [(0,1),(0,2),(0,4),(0,7),(1,4),(2,7),(3,5),(3,6),(3,7),(4,5),(5,6)]
        self.assertTrue(has_c4_or_c5(naive_e11, 8))
        wit_n8 = [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(3,4),(5,6)]
        self.assertFalse(has_c4_or_c5(wit_n8, 8))
        self.assertEqual(len(wit_n8), 10)

    def test_erdos648_jumps_and_divergence_at_49(self) -> None:
        res = compute_erdos648_dp_and_jumps(260)
        self.assertEqual(res["g_2_to_55"][48 - 2], 5)
        self.assertEqual(res["g_2_to_55"][49 - 2], 6)
        self.assertEqual(res["jumps_1_to_15"], [3, 5, 9, 17, 33, 49, 55, 65, 109, 121, 129, 193, 226, 244, 257])

    def test_erdos983_exact_2_to_24(self) -> None:
        seq = compute_erdos983_reduced(24)
        self.assertEqual(seq, [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5])

    def test_zero_chr36_and_self_test(self) -> None:
        res = run_self_test()
        self.assertEqual(res["status"], "PASS")
        root = Path(__file__).resolve().parent.parent
        for rel in [
            "formal/Erdos573_648_983_HakemSoundness.lean",
            "tools/erdos_573_648_983_hakem_verifier.py",
            "tests/test_erdos_573_648_983_hakem_verifier.py",
        ]:
            text = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)


if __name__ == "__main__":
    unittest.main()
