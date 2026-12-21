"""
Unit tests for COI=0 Carbon Node-Kayles on unlabeled trees verifier (n=1..19 witnesses & BiStar trichotomy).
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612150616-C9B1C1
"""

from __future__ import annotations

import importlib.util
import sys
import unittest
from pathlib import Path

VERIFIER_PATH = Path(__file__).resolve().parents[1] / "tools" / "coi0_carbon_node_kayles_n19_verifier_20261221.py"
_SPEC = importlib.util.spec_from_file_location("coi0_carbon_node_kayles_n19_verifier_20261221", VERIFIER_PATH)
if _SPEC is None or _SPEC.loader is None:
    raise RuntimeError(f"Cannot load verifier from {VERIFIER_PATH}")
nk = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = nk
_SPEC.loader.exec_module(nk)


class TestCoi0CarbonNodeKaylesN19(unittest.TestCase):
    def test_a000055_cumulative_sums_and_prufer(self) -> None:
        self.assertEqual(sum(nk.A000055_REF[:15]), 13188)
        self.assertEqual(sum(nk.A000055_REF[:16]), 32508)
        self.assertEqual(sum(nk.A000055_REF[:19]), 522959)
        self.assertEqual(sum(nk.A000055_REF[:20]), 1346024)
        self.assertEqual(sum(nk.A000055_REF[:22]), 9114285)
        for n in range(1, 7):
            self.assertEqual(nk.prufer_unlabeled_count(n), nk.A000055_REF[n - 1])

    def test_spectrum_n1_to_13_and_raw_bitmask_n1_to_9(self) -> None:
        res = nk.run_verification(max_n=13, raw_max_n=9, nauty_max_n=0)
        self.assertEqual(res["status"], "VERIFIED_OK")
        self.assertEqual(res["M_verified_python"], list(nk.M_N19_REF[:13]))
        self.assertEqual(res["P_verified_python"], list(nk.P_N19_REF[:13]))
        self.assertEqual(len(res["four_n19_g10_witnesses"]), 4)

    def test_bistar_trichotomy_and_asymmetric_p_family(self) -> None:
        solver = nk.CleanRoomAhuSolver()
        for k in range(1, 7):
            a, b = 1, 2 * k + 1
            edges = [(0, 1), (0, 2)] + [(1, 2 + j) for j in range(1, b + 1)]
            adj, closed = nk.edges_to_bitmasks(a + b + 2, edges)
            self.assertEqual(solver.eval_tree(a + b + 2, adj, closed), 0)
            self.assertEqual(nk.grundy_bistar_formula(a, b), 0)
        for a in range(1, 7):
            for b in range(1, 7):
                self.assertNotEqual(nk.grundy_bistar_formula(a, b), 2)


if __name__ == "__main__":
    unittest.main()
