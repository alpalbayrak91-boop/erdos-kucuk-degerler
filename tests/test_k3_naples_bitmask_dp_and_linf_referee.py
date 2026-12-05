#!/usr/bin/env python3
"""Unit tests for tools/k3_naples_bitmask_dp_and_linf_referee.py."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k3_naples_bitmask_dp_and_linf_referee import (  # noqa: E402
    NaplesRefereeError,
    compute_table_up_to,
    exact_1naples_zero_backward_dp,
    park_classic,
    park_rho_naples,
    verify_exhaustive_small_n,
)

EXPECTED_E_1_TO_14 = [
    1,
    3,
    15,
    107,
    997,
    11503,
    158531,
    2543355,
    46588833,
    959845623,
    21975642711,
    553649507883,
    15224100231357,
    453768102477567,
]

EXPECTED_B_1_TO_14 = [
    0,
    0,
    1,
    18,
    299,
    5304,
    103613,
    2239614,
    53411167,
    1398102068,
    39941721513,
    1238510886154,
    41469812143939,
    1492426965881808,
]


class TestK3NaplesBitmaskDpAndLinfReferee(unittest.TestCase):
    def test_01_ast_hygiene_and_fail_closed_inputs(self) -> None:
        src = (ROOT / "tools" / "k3_naples_bitmask_dp_and_linf_referee.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])
        self.assertNotIn(chr(36), src)
        with self.assertRaises(NaplesRefereeError):
            exact_1naples_zero_backward_dp(True)  # type: ignore[arg-type]
        with self.assertRaises(NaplesRefereeError):
            exact_1naples_zero_backward_dp(0)

    def test_02_exhaustive_n1_to_6_parity_and_invariants(self) -> None:
        res = verify_exhaustive_small_n(6)
        self.assertEqual(res["checked_parking_functions"], 1 + 3 + 16 + 125 + 1296 + 16807)
        self.assertEqual(res["dp_mismatches"], 0)
        self.assertEqual(res["l1_law_violations"], 0)
        self.assertEqual(res["prefix_dom_violations"], 0)
        self.assertEqual(res["linf_two_sided_improvements"], 0)
        self.assertEqual(res["linf_one_sided_improvements"], 0)

    def test_03_exact_dp_n1_to_14_and_n9_phase_transition(self) -> None:
        tbl = compute_table_up_to(14)
        self.assertEqual(tbl["E_terms"], EXPECTED_E_1_TO_14)
        self.assertEqual(tbl["B_terms"], EXPECTED_B_1_TO_14)
        self.assertEqual(tbl["majority_crossover_n"], 9)
        for idx in range(14):
            n = idx + 1
            self.assertEqual(EXPECTED_E_1_TO_14[idx] + EXPECTED_B_1_TO_14[idx], (n + 1) ** (n - 1))

    def test_04_tight_2n_minus_4_witness_family(self) -> None:
        for n in (3, 5, 8, 12):
            witness = [n - 1] + list(range(n - 1, 0, -1))
            pc = park_classic(witness)
            pn = park_rho_naples(witness, [1] * n)
            if pc is None or pn is None:
                self.fail("unexpected None on classical witness")
            disp_c = sum(abs(pc[i] - witness[i]) for i in range(n))
            disp_n = sum(abs(pn[i] - witness[i]) for i in range(n))
            self.assertEqual(disp_n - disp_c, 2 * (n - 2))


if __name__ == "__main__":
    unittest.main()
