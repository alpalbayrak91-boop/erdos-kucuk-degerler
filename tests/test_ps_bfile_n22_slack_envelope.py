#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for B(0..22), P(1..22), S(1..22) Slack-Envelope C11/OpenMP solver and OEIS b-files."""
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
for p in (ROOT / "tools", ROOT, HERE):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from ps_bfile_n22_verifier_and_exporter import (  # noqa: E402
    B_1_22,
    EXPECTED_P14_SHA256,
    EXPECTED_S12_SHA256,
    P_1_22,
    S_1_22,
    format_bfile,
    run_c_solver_smoke,
    verify_mathematical_invariants,
)


class TestPsBfileN22SlackEnvelope(unittest.TestCase):
    def test_invariants_and_convolution_up_to_22(self) -> None:
        res = verify_mathematical_invariants(B_1_22, P_1_22, S_1_22)
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["max_n"], 22)
        self.assertEqual(res["P_1_14_sha256"], EXPECTED_P14_SHA256)
        self.assertEqual(res["S_1_12_sha256"], EXPECTED_S12_SHA256)
        self.assertEqual(res["digits_B22"], 32)
        self.assertEqual(res["digits_P22"], 32)
        self.assertEqual(res["digits_S22"], 30)

    def test_bfile_format_and_files(self) -> None:
        txt_p = format_bfile(P_1_22, offset=1)
        lines_p = txt_p.strip().splitlines()
        self.assertEqual(len(lines_p), 22)
        self.assertEqual(lines_p[0], "1 1")
        self.assertEqual(lines_p[15], "16 155078596872501836725")
        self.assertEqual(lines_p[21], "22 15479239680017123939138624777382")

        txt_s = format_bfile(S_1_22, offset=1)
        lines_s = txt_s.strip().splitlines()
        self.assertEqual(len(lines_s), 22)
        self.assertEqual(lines_s[0], "1 1")
        self.assertEqual(lines_s[1], "2 0")
        self.assertEqual(lines_s[14], "15 159807346479052647")
        self.assertEqual(lines_s[21], "22 896070706999801743246753358017")

    def test_c_solver_smoke_n14(self) -> None:
        candidates = [
            ROOT / "tools" / "ps_bfile_n22_slack_envelope_solver.c",
            HERE / "ps_bfile_n22_slack_envelope_solver.c",
            ROOT / "ps_bfile_n22_slack_envelope_solver.c",
        ]
        c_src = next((p for p in candidates if p.exists()), None)
        self.assertIsNotNone(c_src, "C11 solver source file missing")
        smoke = run_c_solver_smoke(c_src, max_n=14)
        if smoke.get("skipped"):
            self.skipTest(str(smoke.get("reason", "gcc_unavailable")))
        self.assertEqual(smoke["smoke_max_n"], 14)
        self.assertEqual(smoke["peak_inner_p"], 46080)
        self.assertEqual(smoke["peak_inner_s"], 50688)


if __name__ == "__main__":
    unittest.main()
