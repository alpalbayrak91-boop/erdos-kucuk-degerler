#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittest suite for OP-K4-PASSENGER-FACTORED-ENVELOPE-V2 C11/OpenMP solver and n=1..24 OEIS b-files."""
from __future__ import annotations

import json
import math
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from typing import Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.test_slack_envelope_ps_bfile_n22 import parse_oeis_bfile


class TestSlackEnvelopePsPassengerN24(unittest.TestCase):
    def test_n24_bfiles_certificate_and_second_difference_laws(self) -> None:
        cert24_path = ROOT / "data" / "oeis_41517_cb191b_ps_n24_certificate.json"
        cert22_path = ROOT / "data" / "oeis_41517_cb191b_ps_n22_certificate.json"
        cert24: Dict[str, object] = json.loads(cert24_path.read_text(encoding="utf-8"))
        cert22: Dict[str, object] = json.loads(cert22_path.read_text(encoding="utf-8"))

        self.assertEqual(cert24["status"], "PASS")
        self.assertEqual(cert24["max_n"], 24)
        self.assertTrue(cert24["dual_prime_crt_verified"])

        peaks = cert24["peak_intermediate_keys"]  # type: ignore[assignment]
        self.assertGreater(float(peaks["s_key_reduction_ratio"]), 6.0)  # type: ignore[index]

        b0_24 = [int(x) for x in cert24["B_0_to_max_n"]]  # type: ignore[index]
        p1_24 = [int(x) for x in cert24["P_1_to_max_n"]]  # type: ignore[index]
        s1_24 = [int(x) for x in cert24["S_1_to_max_n"]]  # type: ignore[index]
        c1_23 = [int(x) for x in cert24["C_1_to_max_n_minus_1"]]  # type: ignore[index]

        self.assertEqual(len(b0_24), 25)
        self.assertEqual(len(p1_24), 24)
        self.assertEqual(len(s1_24), 24)
        self.assertEqual(len(c1_23), 23)

        self.assertEqual(b0_24[1:23], [int(x) for x in cert22["B_1_22"]])  # type: ignore[index]
        self.assertEqual(p1_24[:22], [int(x) for x in cert22["P_1_22"]])  # type: ignore[index]
        self.assertEqual(s1_24[:22], [int(x) for x in cert22["S_1_22"]])  # type: ignore[index]

        bdir = ROOT / "adaylar" / "oeis_41517_cb191b_interval_matroid"
        rows_p = parse_oeis_bfile(bdir / "b_OEIS_41517_CB191B_1.txt")
        rows_s = parse_oeis_bfile(bdir / "b_OEIS_41517_CB191B_2.txt")
        rows_b = parse_oeis_bfile(bdir / "b_OEIS_20240_715895_2.txt")
        rows_c = parse_oeis_bfile(bdir / "b_OEIS_CIRCUITS_TN.txt")

        self.assertEqual([i for i, _ in rows_p], list(range(1, 25)))
        self.assertEqual([i for i, _ in rows_s], list(range(1, 25)))
        self.assertEqual([i for i, _ in rows_b], list(range(0, 25)))
        self.assertEqual([i for i, _ in rows_c], list(range(1, 24)))

        self.assertEqual([v for _, v in rows_p], p1_24)
        self.assertEqual([v for _, v in rows_s], s1_24)
        self.assertEqual([v for _, v in rows_b], b0_24)
        self.assertEqual([v for _, v in rows_c], c1_23)

        for n in range(1, 25):
            inv_sum = sum(p1_24[k - 1] * b0_24[n - k] for k in range(1, n + 1))
            self.assertEqual(b0_24[n], inv_sum)
            m_ground = n * (n + 1) // 2
            self.assertLess(s1_24[n - 1], p1_24[n - 1] + 1)
            self.assertLess(p1_24[n - 1], b0_24[n] + 1)
            self.assertLessEqual(b0_24[n], math.comb(m_ground, n))

        for n in range(1, 22):
            self.assertEqual(
                c1_23[n + 1] + c1_23[n - 1],
                2 * c1_23[n] + s1_24[n + 2],
            )

    def test_passenger_c11_build_and_crt_verify_n15(self) -> None:
        c_src = ROOT / "tools" / "slack_envelope_ps_passenger_n24.c"
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            bin_path = tmp_path / "slack_envelope_ps_passenger_n24"
            cmd_compile = [
                "gcc",
                "-std=c11",
                "-O2",
                "-fopenmp",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(c_src),
                "-o",
                str(bin_path),
            ]
            res_c = subprocess.run(cmd_compile, capture_output=True, text=True, check=False)
            self.assertEqual(res_c.returncode, 0, msg=res_c.stderr)

            cmd_run = [
                str(bin_path),
                "--max-n",
                "13",
                "--verify-crt",
                "--bfile-dir",
                str(tmp_path),
            ]
            res_r = subprocess.run(cmd_run, capture_output=True, text=True, check=False)
            self.assertEqual(res_r.returncode, 0, msg=res_r.stderr)
            out = json.loads(res_r.stdout)
            self.assertEqual(out["status"], "PASS")
            self.assertTrue(out["dual_prime_crt_verified"])
            self.assertGreater(float(out["peak_intermediate_keys"]["s_key_reduction_ratio"]), 3.5)
            self.assertEqual(len(parse_oeis_bfile(tmp_path / "b_OEIS_CIRCUITS_TN.txt")), 12)

    def test_spdx_zero_currency_and_passenger_lean_purity(self) -> None:
        paths = (
            "tools/slack_envelope_ps_passenger_n24.c",
            "tests/test_slack_envelope_ps_passenger_n24.py",
            "formal/SlackEnvelopePassengerFactoringSoundness.lean",
            "adaylar/oeis_41517_cb191b_interval_matroid/b_OEIS_CIRCUITS_TN.txt",
            "data/oeis_41517_cb191b_ps_n24_certificate.json",
        )
        for rel in paths:
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden currency character in {rel}")

        for rel in (
            "tools/slack_envelope_ps_passenger_n24.c",
            "tests/test_slack_envelope_ps_passenger_n24.py",
            "formal/SlackEnvelopePassengerFactoringSoundness.lean",
        ):
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertIn("SPDX-License-Identifier: MIT", txt)

        lean_txt = (ROOT / "formal/SlackEnvelopePassengerFactoringSoundness.lean").read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/","", lean_txt, flags=re.DOTALL)
        code_lines = [ln.split("--")[0] for ln in no_block.splitlines()]
        joined = "\n".join(code_lines)
        self.assertNotIn("sorry", joined)
        self.assertNotIn("decide", joined)


if __name__ == "__main__":
    unittest.main()
