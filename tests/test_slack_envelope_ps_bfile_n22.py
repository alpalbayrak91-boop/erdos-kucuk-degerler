#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittest suite for OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 C11/OpenMP solver and OEIS b-files."""
from __future__ import annotations

import hashlib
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

from tools import carbon_OEIS_41517_CB191B_ps_verify as py_ref


def parse_oeis_bfile(path: pathlib.Path) -> List[Tuple[int, int]]:
    raw_bytes = path.read_bytes()
    if b"\r" in raw_bytes:
        raise AssertionError(f"CRLF detected in {path}")
    text = raw_bytes.decode("utf-8")
    if not text.endswith("\n"):
        raise AssertionError(f"Missing trailing LF in {path}")
    seen_data = False
    rows: List[Tuple[int, int]] = []
    for line_no, line in enumerate(text.splitlines(), start=1):
        if line.startswith("#"):
            if seen_data:
                raise AssertionError(f"Comment after data at {path}:{line_no}")
            continue
        seen_data = True
        parts = line.split(" ")
        if len(parts) != 2 or not parts[0] or not parts[1]:
            raise AssertionError(f"Malformed OEIS b-file line at {path}:{line_no}: {line!r}")
        if len(line) >= 1000:
            raise AssertionError(f"Line exceeds OEIS 1000-char limit at {path}:{line_no}")
        idx = int(parts[0])
        val = int(parts[1])
        rows.append((idx, val))
    return rows


class TestSlackEnvelopePsBfileN22(unittest.TestCase):
    def test_bfiles_and_certificate_identities_n22(self) -> None:
        cert_path = ROOT / "data" / "oeis_41517_cb191b_ps_n22_certificate.json"
        cert: Dict[str, object] = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(cert["max_n"], 22)
        self.assertTrue(cert["crt_dual_prime_verified"])

        b_cert = [int(x) for x in cert["B_1_22"]]  # type: ignore[index]
        p_cert = [int(x) for x in cert["P_1_22"]]  # type: ignore[index]
        s_cert = [int(x) for x in cert["S_1_22"]]  # type: ignore[index]
        self.assertEqual(len(b_cert), 22)
        self.assertEqual(len(p_cert), 22)
        self.assertEqual(len(s_cert), 22)

        bdir = ROOT / "adaylar" / "oeis_41517_cb191b_interval_matroid"
        rows_p = parse_oeis_bfile(bdir / "b_OEIS_41517_CB191B_1.txt")
        rows_s = parse_oeis_bfile(bdir / "b_OEIS_41517_CB191B_2.txt")
        rows_b = parse_oeis_bfile(bdir / "b_OEIS_20240_715895_2.txt")

        self.assertGreaterEqual(len(rows_p), 22)
        self.assertGreaterEqual(len(rows_s), 22)
        self.assertGreaterEqual(len(rows_b), 23)

        self.assertEqual([i for i, _ in rows_p[:22]], list(range(1, 23)))
        self.assertEqual([i for i, _ in rows_s[:22]], list(range(1, 23)))
        self.assertEqual([i for i, _ in rows_b[:23]], list(range(0, 23)))

        self.assertEqual([v for _, v in rows_p[:22]], p_cert)
        self.assertEqual([v for _, v in rows_s[:22]], s_cert)
        self.assertEqual([v for _, v in rows_b[:23]], [1] + b_cert)

        self.assertEqual(p_cert[:14], py_ref.CLAIMED_P_1_14)
        self.assertEqual(s_cert[:12], py_ref.CLAIMED_S_1_12)
        self.assertEqual(p_cert[14], 2800427694532533037)
        self.assertEqual(p_cert[15], 155078596872501836725)
        self.assertEqual(s_cert[12], 64339687416513)
        self.assertEqual(s_cert[13], 3087773482108041)
        self.assertEqual(s_cert[14], 159807346479052647)

        b0 = [1] + b_cert
        for n in range(1, 23):
            inv_sum = sum(p_cert[k - 1] * b0[n - k] for k in range(1, n + 1))
            self.assertEqual(b0[n], inv_sum, f"INVERT convolution failed at n={n}")
            m_ground = n * (n + 1) // 2
            self.assertGreaterEqual(s_cert[n - 1], 0)
            self.assertLessEqual(s_cert[n - 1], p_cert[n - 1])
            self.assertLessEqual(p_cert[n - 1], b_cert[n - 1])
            self.assertLessEqual(b_cert[n - 1], math.comb(m_ground, n))

        expected_c_1_13 = [
            0, 1, 11, 138, 2254, 46118, 1131366, 32272287,
            1047499983, 38071770216, 1530341409187, 67362298464671,
            3220967737628196,
        ]
        c_derived = [
            sum((n - k + 1) * s_cert[k] for k in range(2, n + 1))
            for n in range(1, 22)
        ]
        self.assertEqual(c_derived[:13], expected_c_1_13)
        self.assertEqual(c_derived, [int(x) for x in cert["C_1_21_derived"]])  # type: ignore[index]

    def test_c11_openmp_build_and_crt_cross_verify(self) -> None:
        c_src = ROOT / "tools" / "slack_envelope_ps_bfile.c"
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            bin_path = tmp_path / "slack_envelope_ps_bfile"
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

            cmd_run = [str(bin_path), "14", "--verify-crt", "--bfile-dir", str(tmp_path)]
            res_r = subprocess.run(cmd_run, capture_output=True, text=True, check=False)
            self.assertEqual(res_r.returncode, 0, msg=res_r.stderr)

            out = json.loads(res_r.stdout)
            self.assertTrue(out["crt_dual_prime_verified"])
            self.assertEqual([int(x) for x in out["P"]], py_ref.CLAIMED_P_1_14)
            self.assertEqual([int(x) for x in out["S"][:12]], py_ref.CLAIMED_S_1_12)
            self.assertEqual(int(out["S"][12]), 64339687416513)
            self.assertEqual(int(out["S"][13]), 3087773482108041)
            self.assertEqual(
                out["b_state_counts_1_to_max_minus_1"],
                [1 << r for r in range(1, 14)],
            )
            self.assertEqual(
                out["s_state_counts_1_to_max_minus_1"][2:],
                [(r + 2) * (1 << (r - 3)) for r in range(3, 14)],
            )
            self.assertEqual(len(parse_oeis_bfile(tmp_path / "b_OEIS_41517_CB191B_1.txt")), 14)

    def test_spdx_zero_currency_and_lean_purity(self) -> None:
        checked_paths = (
            "tools/slack_envelope_ps_bfile.c",
            "tests/test_slack_envelope_ps_bfile_n22.py",
            "formal/SlackEnvelopeSplitOriginA045623Soundness.lean",
            "adaylar/oeis_41517_cb191b_interval_matroid/README.md",
            "adaylar/oeis_41517_cb191b_interval_matroid/oeis_draft_P_41517_CB191B_1.txt",
            "adaylar/oeis_41517_cb191b_interval_matroid/oeis_draft_S_41517_CB191B_2.txt",
            "adaylar/oeis_41517_cb191b_interval_matroid/b_OEIS_41517_CB191B_1.txt",
            "adaylar/oeis_41517_cb191b_interval_matroid/b_OEIS_41517_CB191B_2.txt",
            "adaylar/oeis_41517_cb191b_interval_matroid/b_OEIS_20240_715895_2.txt",
            "data/oeis_41517_cb191b_ps_n22_certificate.json",
        )
        for rel in checked_paths:
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden currency character in {rel}")
        for rel in (
            "tools/slack_envelope_ps_bfile.c",
            "tests/test_slack_envelope_ps_bfile_n22.py",
            "formal/SlackEnvelopeSplitOriginA045623Soundness.lean",
            "adaylar/oeis_41517_cb191b_interval_matroid/README.md",
        ):
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertIn("SPDX-License-Identifier: MIT", txt)

        lean_txt = (ROOT / "formal/SlackEnvelopeSplitOriginA045623Soundness.lean").read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/","", lean_txt, flags=re.DOTALL)
        code_lines = [ln.split("--")[0] for ln in no_block.splitlines()]
        joined = "\n".join(code_lines)
        self.assertNotIn("sorry", joined)
        self.assertNotIn("decide", joined)
        self.assertEqual(len(hashlib.sha256(lean_txt.encode("utf-8")).hexdigest()), 64)


if __name__ == "__main__":
    unittest.main()
