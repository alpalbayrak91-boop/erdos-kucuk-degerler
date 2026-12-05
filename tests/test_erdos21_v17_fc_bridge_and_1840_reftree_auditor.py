"""Unit tests for KONU-4 Erdos #21 |V|=17 FormalConjectures Bridge & 36 / 1,840-Orbit RefTree Auditor."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import erdos21_v17_fc_bridge_and_1840_reftree_auditor as m


class TestErdos21V17FcBridgeAnd1840RefTreeAuditor(unittest.TestCase):
    def test_01_v17_three_profiles_exact(self) -> None:
        res = m.audit_v17_three_profiles()
        self.assertEqual(res["profile_count"], 3)
        self.assertTrue(res["excess_formula_matches"])
        self.assertEqual(
            [(p["n2"], p["n3"], p["n4"], p["pair_excess"]) for p in res["profiles_n4_le_11"]],
            [(0, 8, 9, 24), (1, 6, 10, 26), (2, 4, 11, 28)],
        )

    def test_02_orbit_closure_ledger_1892(self) -> None:
        res = m.audit_v17_orbit_closure_ledger()
        self.assertEqual(res["total_canonical_orbits"], 1892)
        self.assertEqual(res["total_unsat_orbits"], 1892)
        self.assertTrue(res["all_unsat"])
        self.assertEqual(res["total_reftree_internal_nodes"], 7590)
        self.assertEqual(res["total_cegar_rounds"], 0)

    def test_03_pure_ast_6ring_gate_invariants(self) -> None:
        g = m.pure_ast_erdos21_v17_fc_bridge_6ring_gate
        self.assertEqual(g.__code__.co_names, ())
        self.assertEqual(g(True, 80, 80, 80, 80, 80), -38000)
        self.assertEqual(g(80.0, 80, 80, 80, 80, 80), -36000)  # type: ignore[arg-type]
        self.assertEqual(g(101, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(g(58, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(g(80, 80, 80, 80, 80, 80), 174000)
        self.assertEqual(g(59, 59, 59, 59, 59, 59), 113457)
        hessian = (
            g(81, 81, 80, 80, 80, 80)
            - g(81, 80, 80, 80, 80, 80)
            - g(80, 81, 80, 80, 80, 80)
            + g(80, 80, 80, 80, 80, 80)
        )
        self.assertEqual(hessian, 2)

    def test_04_vendi_diversity_thresholds(self) -> None:
        v = m.compute_konu4_vendi_scores()
        self.assertGreaterEqual(v["VS_1"], 3.4)
        self.assertGreaterEqual(v["qVS_2"], 3.1)

    def test_05_kural3_zero_chr36_hygiene(self) -> None:
        for rel in (
            "formal/Erdos21V17DualV4AndRefTreeBridgeMathlib.lean",
            "formal/Erdos21V17DualBridge36And1840RefTreeSoundness.lean",
            "tools/erdos21_v17_fc_bridge_and_1840_reftree_auditor.py",
            "tests/test_erdos21_v17_fc_bridge_and_1840_reftree_auditor.py",
        ):
            p = ROOT / rel
            if p.is_file():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
