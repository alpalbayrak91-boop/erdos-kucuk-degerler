"""Unit tests for KONU-4 Erdos #141 Complete k=3..10 CPAP-10 Pratt + Fermat Auditor."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import erdos141_cpap10_pratt_fermat_auditor as m


class TestErdos141Cpap10PrattFermatAuditor(unittest.TestCase):
    def test_01_cpap10_hybrid_gaps_1881(self) -> None:
        res = m.audit_cpap10_hybrid_gaps()
        self.assertEqual(res["p10_digits"], 93)
        self.assertEqual(res["step"], 210)
        self.assertEqual(res["covered_k_values"], [3, 4, 5, 6, 7, 8, 9, 10])
        self.assertTrue(res["all_10_endpoints_fermat2_pass"])
        self.assertEqual(res["total_gaps"], 1881)
        self.assertEqual(res["small_prime_lt_1000_hits"], 1810)
        self.assertEqual(res["fermat2_witness_hits"], 71)
        self.assertEqual(res["unverified_gaps"], 0)

    def test_02_pure_ast_6ring_gate_invariants(self) -> None:
        g = m.pure_ast_erdos141_cpap10_6ring_gate
        self.assertEqual(g.__code__.co_names, ())
        self.assertEqual(g(True, 80, 80, 80, 80, 80), -38000)
        self.assertEqual(g(80.0, 80, 80, 80, 80, 80), -36000)  # type: ignore[arg-type]
        self.assertEqual(g(101, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(g(58, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(g(80, 80, 80, 80, 80, 80), 176400)
        self.assertEqual(g(59, 59, 59, 59, 59, 59), 115227)
        hessian = (
            g(81, 81, 80, 80, 80, 80)
            - g(81, 80, 80, 80, 80, 80)
            - g(80, 81, 80, 80, 80, 80)
            + g(80, 80, 80, 80, 80, 80)
        )
        self.assertEqual(hessian, 2)

    def test_03_vendi_diversity_thresholds(self) -> None:
        v = m.compute_cpap10_vendi_scores()
        self.assertGreaterEqual(v["VS_1"], 3.5)
        self.assertGreaterEqual(v["qVS_2"], 3.3)

    def test_04_kural3_zero_chr36_hygiene(self) -> None:
        for rel in (
            "formal/Erdos141FirstCasesK3To10Complete.lean",
            "tools/erdos141_cpap10_pratt_fermat_auditor.py",
            "tests/test_erdos141_cpap10_pratt_fermat_auditor.py",
        ):
            p = ROOT / rel
            if p.is_file():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
