# SPDX-License-Identifier: MIT
"""Unit tests for tools/fox_schildkraut_gap_and_ts_verifier.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.fox_schildkraut_gap_and_ts_verifier import (
    EXACT_DNF_N1_TO_13,
    EXACT_ETS_N1_TO_13,
    EXACT_KN_NUC_1_TO_8,
    EXACT_KN_NUO_1_TO_8,
    EXACT_L2_K2_TO_6,
    EXACT_L3_K2_TO_4,
    EXACT_MDIAM_N1_TO_13,
    EXACT_PIN_NUC_1_TO_7,
    EXACT_PIN_NUO_1_TO_7,
    EXACT_S2_K2_TO_6,
    EXACT_S3_K2_TO_4,
    WITNESS_R2_K7_LEN179_DIFFS,
    WITNESS_R2_K7_SPAN297_DIFFS,
    WITNESS_R3_K5_LEN117_DIFFS,
    build_audit_summary,
    compute_associahedron_gf2,
    compute_permutohedron_gf2,
    compute_tree_ts_census,
    diffs_to_sequence,
    exact_r_gap_length_and_span,
    verify_r_gap_kap_free,
)


class TestFoxSchildkrautGapAndTreeSlidingVerifier(unittest.TestCase):
    def test_exact_r2_length_and_span_k2_to_6(self) -> None:
        lengths = []
        spans = []
        for k in range(2, 7):
            lk, sk = exact_r_gap_length_and_span(2, k)
            lengths.append(lk)
            spans.append(sk)
        self.assertEqual(lengths, EXACT_L2_K2_TO_6)
        self.assertEqual(spans, EXACT_S2_K2_TO_6)

    def test_exact_r3_length_and_span_k2_to_4(self) -> None:
        lengths = []
        spans = []
        for k in range(2, 5):
            lk, sk = exact_r_gap_length_and_span(3, k)
            lengths.append(lk)
            spans.append(sk)
        self.assertEqual(lengths, EXACT_L3_K2_TO_4)
        self.assertEqual(spans, EXACT_S3_K2_TO_4)

    def test_k7_super_doubling_and_power_of_two_breakout_witnesses(self) -> None:
        seq179 = diffs_to_sequence(WITNESS_R2_K7_LEN179_DIFFS)
        ok179, msg179 = verify_r_gap_kap_free(seq179, r=2, k=7)
        self.assertTrue(ok179, msg179)
        self.assertEqual(len(seq179), 179)
        self.assertEqual(seq179[-1], 294)
        # Breaks doubling (2 * 36 = 72) and breaks 2^7 = 128:
        self.assertGreater(len(seq179), 128)

        seq297 = diffs_to_sequence(WITNESS_R2_K7_SPAN297_DIFFS)
        ok297, msg297 = verify_r_gap_kap_free(seq297, r=2, k=7)
        self.assertTrue(ok297, msg297)
        self.assertEqual(len(seq297), 174)
        self.assertEqual(seq297[-1], 297)
        self.assertGreater(seq297[-1], 2 * 56)

        seq_r3 = diffs_to_sequence(WITNESS_R3_K5_LEN117_DIFFS)
        ok_r3, msg_r3 = verify_r_gap_kap_free(seq_r3, r=3, k=5)
        self.assertTrue(ok_r3, msg_r3)
        self.assertEqual(len(seq_r3), 117)
        self.assertGreater(len(seq_r3), 81)

    def test_verifier_rejects_gap_and_ap_violations(self) -> None:
        ok_gap, _ = verify_r_gap_kap_free([0, 1, 4], r=2, k=3)
        self.assertFalse(ok_gap)
        ok_ap, _ = verify_r_gap_kap_free([0, 2, 4], r=2, k=3)
        self.assertFalse(ok_ap)

    def test_tree_token_sliding_parity_dichotomy_and_diameters(self) -> None:
        res = compute_tree_ts_census(max_n=10)
        self.assertEqual(res["E_TS"], EXACT_ETS_N1_TO_13[:10])
        self.assertEqual(res["M_diam"], EXACT_MDIAM_N1_TO_13[:10])
        self.assertEqual(res["D_nf"], EXACT_DNF_N1_TO_13[:10])

    def test_associahedron_and_permutohedron_gf2_nullity(self) -> None:
        k_nuc, k_nuo = compute_associahedron_gf2(max_n=8)
        self.assertEqual(k_nuc, EXACT_KN_NUC_1_TO_8)
        self.assertEqual(k_nuo, EXACT_KN_NUO_1_TO_8)
        pi_nuc, pi_nuo = compute_permutohedron_gf2(max_n=7)
        self.assertEqual(pi_nuc, EXACT_PIN_NUC_1_TO_7)
        self.assertEqual(pi_nuo, EXACT_PIN_NUO_1_TO_7)

    def test_audit_summary_receipt_deterministic(self) -> None:
        s1 = build_audit_summary(tree_max_n=8)
        s2 = build_audit_summary(tree_max_n=8)
        self.assertEqual(s1["receipt_sha256"], s2["receipt_sha256"])


if __name__ == "__main__":
    unittest.main()
