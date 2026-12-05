#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittest suite for Carbon blind referee verifier of OEIS-41517-CB191B-1 and OEIS-41517-CB191B-2."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import carbon_OEIS_41517_CB191B_ps_verify as mod


class TestCarbonOeis41517Cb191bPsVerify(unittest.TestCase):
    def test_three_layers_claimed_terms_and_envelope_laws(self) -> None:
        rep = mod.run_all_verifications(max_p=15, max_s=14)
        self.assertEqual(rep["status"], "PASS")
        p_blk = rep["OEIS-41517-CB191B-1"]
        s_blk = rep["OEIS-41517-CB191B-2"]
        self.assertEqual(p_blk["verified_1_14"], mod.CLAIMED_P_1_14)
        self.assertEqual(s_blk["verified_1_12"], mod.CLAIMED_S_1_12)
        self.assertEqual(p_blk["extended_terms"]["15"], 2800427694532533037)
        self.assertEqual(s_blk["extended_terms"]["13"], 64339687416513)
        self.assertEqual(s_blk["extended_terms"]["14"], 3087773482108041)
        self.assertEqual(
            p_blk["envelope_state_counts_r_1_to_max_minus_1"],
            [1 << r for r in range(1, 15)],
        )
        self.assertEqual(
            s_blk["split_envelope_state_counts_r_1_to_max_minus_1"][2:],
            [(r + 2) * (1 << (r - 3)) for r in range(3, 14)],
        )

    def test_zero_currency_symbol_and_spdx(self) -> None:
        for rel in (
            "tools/carbon_OEIS_41517_CB191B_ps_verify.py",
            "tests/test_carbon_oeis_41517_cb191b_ps_verify.py",
            "formal/SlackEnvelopeAutomatonSoundness.lean",
        ):
            p = ROOT / rel
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertIn("SPDX-License-Identifier: MIT", txt)


if __name__ == "__main__":
    unittest.main()
