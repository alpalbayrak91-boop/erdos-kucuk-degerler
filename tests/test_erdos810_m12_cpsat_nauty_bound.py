"""Pytest suite for Erdos #810 exact M(12) = 40 proof via Modal CP-SAT & nauty-geng hereditary cascade."""

from __future__ import annotations

import importlib.util
import pathlib
import unittest

# agy 2026-12-03: CI imajinda ortools yok; modul ImportError yerine acikca atlanir (yerelde 6/6 kosar).
if importlib.util.find_spec("ortools") is None:
    raise unittest.SkipTest("ortools kurulu degil; Erdos #810 M(12) CP-SAT testleri atlandi")

from tools.erdos810_m12_cpsat_nauty_bound import (
    CERT_12_M40,
    M41_CANON_37_DEG6_HEREDITARY_G6,
    UNIQUE_HSTAR_11_36_G6,
    check_modal_token_preflight,
    evaluate_modal_budget,
    prove_f12_6_to_10_nauty,
    run_cpsat_structural_comparison,
    verify_hstar_extensions,
    verify_m41_dmin6_closure,
    verify_rainbow_c4_certificate,
)


class TestErdos810M12Bound(unittest.TestCase):
    def test_01_kural3_zero_chr36(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "tools/erdos810_m12_cpsat_nauty_bound.py",
            "tests/test_erdos810_m12_cpsat_nauty_bound.py",
        ):
            text = (root / rel).read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"chr(36) found in {rel}")

    def test_02_cert40_independent_verification_and_k6_free(self) -> None:
        res = verify_rainbow_c4_certificate(12, CERT_12_M40)
        self.assertTrue(res["valid"])
        self.assertEqual(res["edges"], 40)
        self.assertEqual(res["rainbow_c4_count"], 164)
        self.assertLessEqual(res["max_codegree"], 6)
        self.assertTrue(res["k6_free"])
        self.assertLessEqual(res["max_6subset_edges"], 13)
        self.assertEqual(res["degree_sequence"], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 4])

    def test_03_exact_f12_6_to_10_via_nauty_geng(self) -> None:
        res = prove_f12_6_to_10_nauty()
        self.assertEqual(res["f12_6"]["exact"], 13)
        self.assertEqual(res["f12_6"]["scan"]["15"]["colorable_12"], 0)
        self.assertEqual(res["f12_6"]["scan"]["14"]["colorable_12"], 0)
        self.assertEqual(res["f12_6"]["scan"]["13"]["colorable_12"], 1)
        self.assertEqual(res["f12_7"]["exact"], 16)
        self.assertEqual(res["f12_8"]["exact"], 20)
        self.assertEqual(res["f12_9"]["exact"], 25)
        self.assertEqual(res["f12_10"]["exact"], 30)
        self.assertEqual(res["f12_10"]["checked_31_d6"], 140)
        self.assertEqual(res["f12_10"]["colorable_at_31"], 0)

    def test_04_hstar_unique_witness_and_m42_m41_m40_extensions(self) -> None:
        res = verify_hstar_extensions()
        self.assertEqual(res["hstar_g6"], UNIQUE_HSTAR_11_36_G6)
        self.assertEqual(res["hstar_edges"], 36)
        self.assertEqual(res["m42_deg6"]["tested"], 462)
        self.assertEqual(res["m42_deg6"]["colorable_12"], 0)
        self.assertEqual(res["m41_deg5"]["tested"], 462)
        self.assertEqual(res["m41_deg5"]["colorable_12"], 0)
        self.assertEqual(res["m40_deg4"]["tested"], 330)
        self.assertEqual(res["m40_deg4"]["colorable_12"], 32)

    def test_05_cpsat_structural_vs_nauty_comparison_and_handshaking(self) -> None:
        self.assertTrue(all(m - (2 * m) // 11 > 30 for m in range(37, 56)))
        self.assertTrue(all(m - (2 * m) // 12 > 36 for m in range(44, 67)))
        res = run_cpsat_structural_comparison(time_limit_s=3.0)
        self.assertIn(res["status"], ("OPTIMAL", "FEASIBLE"))
        self.assertGreaterEqual(res["feasible_edges_structural_only"], 42)

    def test_06_m41_dmin6_exact_closure_and_modal_preflight(self) -> None:
        self.assertEqual(len(M41_CANON_37_DEG6_HEREDITARY_G6), 37)
        preflight = check_modal_token_preflight()
        self.assertIn(preflight["status"], ("READY", "ALP_GEREKLI_MISSING_MODAL_TOKEN"))
        budget = evaluate_modal_budget(num_shards=4, wall_sec_per_shard=5, spent_nano_usd=0)
        self.assertTrue(budget.admitted)
        closure = verify_m41_dmin6_closure(mode="local", num_shards=4, cpsat_sample_only=True)
        self.assertEqual(closure["total_deg6_hereditary_survivors_checked"], 37)
        self.assertEqual(closure["infeasible_by_dsatur"], 37)
        self.assertEqual(closure["infeasible_by_cpsat"], 37)
        self.assertEqual(closure["feasible_12_colorable"], 0)
        self.assertEqual(closure["bases_11_35_count"], 183)
        self.assertEqual(closure["canon_354_omega_le12_count"], 354)
        self.assertEqual(closure["canon_14_all12_hereditary_count"], 14)


if __name__ == "__main__":
    unittest.main()
