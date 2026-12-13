# SPDX-License-Identifier: MIT
"""Unit tests for tools/mta_4q2_ag23_equivalence_verifier.py (STRAT-7B00CE4F78 / IS-BLG-4A30EC22)."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mta_4q2_ag23_equivalence_verifier as ver


class TestMta4q2Ag23EquivalenceVerifier(unittest.TestCase):
    def test_ag23_lifted_codes_valid_and_match_oeis_a281899(self) -> None:
        expected = [1, 2, 9, 10, 11, 18, 19, 20, 27, 28, 29, 36]
        for q, exp_size in zip(range(1, 13), expected):
            code = ver.make_ag23_lifted_code(q)
            self.assertEqual(len(code), exp_size)
            self.assertEqual(len(code), q + 6 * (q // 3))
            res = ver.verify_2ta_code_exact(code, q=q)
            self.assertTrue(res["valid"], f"Failed 2-TA at q={q}: {res}")
            self.assertNotIn(chr(36), json.dumps(res))
            eq_law = ver.check_intersection_equivalence_and_dmin3_law(code)
            self.assertTrue(eq_law["transitive"])
            self.assertTrue(eq_law["multicomponent_equidistant_d3"])
            self.assertEqual(eq_law["num_components"], (q // 3) + (q % 3))

    def test_four_axis_star_family_violates_2ta_for_q_ge_5(self) -> None:
        # At q=4, S_4(4) has 4 singletons (size 4), which is trivially 2-TA.
        s4_4 = ver.make_four_axis_star_family(4)
        self.assertEqual(len(s4_4), 4)
        self.assertTrue(ver.verify_2ta_code_exact(s4_4, q=4)["valid"])

        # For all q >= 5 (including q=11 where 4*(11-3)=32 > 29), S_4(q) has d_min=1 inside
        # components with m=4 >= 2 components, so our Multi-Component Strict d_min=3 Law
        # forces an explicit 2+2 descendant violation.
        for q in (5, 6, 11, 13):
            sq = ver.make_four_axis_star_family(q)
            self.assertEqual(len(sq), 4 * (q - 3))
            res = ver.verify_2ta_code_exact(sq, q=q)
            self.assertFalse(res["valid"])
            self.assertEqual(res["reason"], "2ta_violation")

    def test_companion_lean_file_exists_and_zero_sorry(self) -> None:
        lean_path = REPO_ROOT / "formal" / "TaCodeAg23LiftAndEquivalenceSoundness.lean"
        self.assertTrue(lean_path.is_file())
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        # Strip line comments and verify zero sorry/admit/decide
        code_lines = [ln.split("--")[0] for ln in src.splitlines()]
        clean = "\n".join(code_lines)
        for banned in ("sorry", "admit", "decide", "native_decide"):
            self.assertNotIn(banned, clean)


if __name__ == "__main__":
    unittest.main()
