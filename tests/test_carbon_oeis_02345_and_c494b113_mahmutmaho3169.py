"""Unit tests for clean-room Carbon COI=0 OEIS-02345-3FA08A-1 and OEIS-C494B113-1/2 verifier."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from oeis_hakem.carbon_coi0_verify_oeis_02345_and_c494b113_mahmutmaho3169 import (
    CLAIMED_C494B113_K23FREE_N1_9,
    CLAIMED_C494B113_K23FREE_SHA256,
    CLAIMED_C494B113_TWINFREE_N1_9,
    CLAIMED_C494B113_TWINFREE_SHA256,
    CLAIMED_OEIS_02345_N1_64,
    CLAIMED_OEIS_02345_SHA256,
    CONNECTED_CUBIC_TOTAL_A002851_N1_9,
    DUAL_ENGINE_VERIFIED_02345_N1_160,
    INDUCED_K23_FREE_CUBIC_N1_9,
    OPTIMAL_WITNESSES_02345_N1_160,
    classify_cubic_twin_predicates,
    compact_json_sha256,
    decode_graph6_bitmasks,
    enumerate_cubic_zero_nauty,
    hoffman_circulant_upper_bound,
    mersenne_forbidden_differences,
    solve_mersenne_exhaustive_bitmask,
    solve_mersenne_ostergard_cliquer,
    solve_mersenne_tomita_mcr,
    verify_mersenne_diff_free_witness,
)


class TestCarbonOeis02345AndC494B113(unittest.TestCase):
    def test_01_oeis_02345_triple_engine_n1_to_64_and_sha256(self) -> None:
        tom64 = tuple(solve_mersenne_tomita_mcr(n)[0] for n in range(1, 65))
        ost64 = tuple(solve_mersenne_ostergard_cliquer(n) for n in range(1, 65))
        exh20 = tuple(solve_mersenne_exhaustive_bitmask(n) for n in range(1, 21))
        self.assertEqual(tom64, CLAIMED_OEIS_02345_N1_64)
        self.assertEqual(ost64, CLAIMED_OEIS_02345_N1_64)
        self.assertEqual(exh20, CLAIMED_OEIS_02345_N1_64[:20])
        self.assertEqual(compact_json_sha256(tom64), CLAIMED_OEIS_02345_SHA256)

    def test_02_oeis_02345_n1_to_160_witnesses_and_tomita_n96(self) -> None:
        self.assertEqual(len(DUAL_ENGINE_VERIFIED_02345_N1_160), 160)
        self.assertEqual(len(OPTIMAL_WITNESSES_02345_N1_160), 160)
        tom96 = tuple(solve_mersenne_tomita_mcr(n)[0] for n in range(1, 97))
        self.assertEqual(tom96, DUAL_ENGINE_VERIFIED_02345_N1_160[:96])
        for n in range(1, 161):
            expected = DUAL_ENGINE_VERIFIED_02345_N1_160[n - 1]
            wit = OPTIMAL_WITNESSES_02345_N1_160[n - 1]
            self.assertEqual(len(wit), expected)
            self.assertTrue(verify_mersenne_diff_free_witness(n, wit))
            self.assertLessEqual(expected, hoffman_circulant_upper_bound(n))

    def test_03_oeis_02345_universal_laws_even_mersenne_and_clique(self) -> None:
        for m in range(1, 81):
            self.assertEqual(DUAL_ENGINE_VERIFIED_02345_N1_160[2 * m - 1], m)
        for r in range(2, 8):
            n = (1 << r) - 1
            self.assertEqual(DUAL_ENGINE_VERIFIED_02345_N1_160[n - 1], 1 << (r - 2))
        for n in range(2, 161):
            is_clique = len(mersenne_forbidden_differences(n)) == n - 1
            self.assertEqual(DUAL_ENGINE_VERIFIED_02345_N1_160[n - 1] == 1, is_clique)

    def test_04_c494b113_zero_nauty_n1_to_5_and_bifurcation_at_2n10(self) -> None:
        rows = [enumerate_cubic_zero_nauty(n) for n in range(1, 6)]
        self.assertEqual(tuple(r["total"] for r in rows), CONNECTED_CUBIC_TOTAL_A002851_N1_9[:5])
        self.assertEqual(tuple(r["false_twin_free"] for r in rows), CLAIMED_C494B113_K23FREE_N1_9[:5])
        self.assertEqual(tuple(r["twin_free"] for r in rows), CLAIMED_C494B113_TWINFREE_N1_9[:5])
        self.assertEqual(tuple(r["induced_k23_free"] for r in rows), INDUCED_K23_FREE_CUBIC_N1_9[:5])
        self.assertEqual(rows[4]["false_twin_free"], 15)
        self.assertEqual(rows[4]["induced_k23_free"], 16)
        self.assertEqual(rows[4]["twin_free"], 12)
        self.assertEqual(rows[4]["induced_k23_diamond_free"], 12)
        self.assertEqual(compact_json_sha256(CLAIMED_C494B113_K23FREE_N1_9), CLAIMED_C494B113_K23FREE_SHA256)
        self.assertEqual(compact_json_sha256(CLAIMED_C494B113_TWINFREE_N1_9), CLAIMED_C494B113_TWINFREE_SHA256)

    def test_05_graph6_decoder_on_k4(self) -> None:
        k4_flags = classify_cubic_twin_predicates(decode_graph6_bitmasks("C~"))
        self.assertTrue(k4_flags["false_twin_free"])
        self.assertFalse(k4_flags["twin_free"])
        self.assertTrue(k4_flags["induced_k23_diamond_free"])

    def test_06_on_disk_bfiles_lean_and_kural3_ast_hygiene(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        paths = [
            repo_root / "oeis_hakem" / "MersenneDiffFreeAndCubicTwinCarbon20261217.lean",
            repo_root / "oeis_hakem" / "carbon_coi0_extend_n160_oeis_02345_3fa08a_1_mahmutmaho3169.cpp",
            repo_root / "oeis_hakem" / "carbon_coi0_verify_oeis_02345_and_c494b113_mahmutmaho3169.py",
            repo_root / "oeis_hakem" / "b_OEIS_02345_3FA08A_1_n1_160_carbon_mahmutmaho3169.txt",
            repo_root / "oeis_hakem" / "b_OEIS_C494B113_K23FREE_1_n1_9_carbon_mahmutmaho3169.txt",
            repo_root / "oeis_hakem" / "b_OEIS_C494B113_TWINFREE_2_n1_9_carbon_mahmutmaho3169.txt",
            repo_root / "oeis_hakem" / "oeis_02345_3fa08a_1_ve_c494b113_ikili_onayli_yayin_paketi_mahmutmaho3169.md",
            Path(__file__).resolve(),
        ]
        for p in paths:
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"KURAL-3 violation in {p}")
            if p.suffix == ".py":
                tree = ast.parse(txt)
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {p}")

        b160 = (repo_root / "oeis_hakem" / "b_OEIS_02345_3FA08A_1_n1_160_carbon_mahmutmaho3169.txt").read_text(encoding="utf-8")
        rows160 = [ln.split() for ln in b160.splitlines() if ln.strip() and not ln.startswith("#")]
        self.assertEqual(len(rows160), 160)
        self.assertEqual(tuple(int(r[1]) for r in rows160), DUAL_ENGINE_VERIFIED_02345_N1_160)

        lean_txt = (repo_root / "oeis_hakem" / "MersenneDiffFreeAndCubicTwinCarbon20261217.lean").read_text(encoding="utf-8")
        code_only = "\n".join(
            ln.split("--")[0]
            for ln in lean_txt.splitlines()
            if not ln.strip().startswith(("/*", "/-", "-/", "1.", "2.", "3.", "4.", "("))
        )
        for bad in ("sorry", "admit", "native_decide", "axiom "):
            self.assertNotIn(bad, code_only)
        self.assertIn("theorem mersenne_modulus_cycle_gap_upper_bound", lean_txt)
        self.assertIn("theorem cubic_noninduced_k23_forces_true_twin", lean_txt)


if __name__ == "__main__":
    unittest.main()
