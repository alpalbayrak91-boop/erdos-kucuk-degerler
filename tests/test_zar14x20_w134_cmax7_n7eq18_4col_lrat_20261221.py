#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit Test Suite for Zarankiewicz 14x20 w = 134 c_max = 7 (n_7 = 18 4-Col MBF+LRAT
and n_7 = 17 Pair-Degree-24 Venn-MIR) Closure Verifier (-O safe, Python 3 stdlib).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219
"""
from __future__ import annotations

import ast
from collections import Counter
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221 as zv  # noqa: E402


class TestZarankiewicz14x20W134Cmax7N7Eq18Closure(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cert_path = REPO_ROOT / "data" / "zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json.xz.b64"
        cls.cert_path = cert_path
        cls.summary = zv.verify_bundle(cert_path)

    def test_01_full_bundle_replay_and_chain_b_accounting(self) -> None:
        self.assertEqual(self.summary["status"], "VERIFIED_OK")
        self.assertEqual(self.summary["n7eq18_remaining_pairs_closed"], 40)
        self.assertEqual(self.summary["universal_orb777_closed"], 20)
        self.assertEqual(self.summary["n7eq17_pair24_closed"], 3)
        self.assertEqual(self.summary["chain_b_before"], 1821)
        self.assertEqual(self.summary["chain_b_after_n7eq18"], 1824)
        self.assertEqual(self.summary["chain_b_after_n7eq17"], 1827)

        st = self.summary["stats"]
        self.assertEqual(st["mbf_farkas"], 1662)
        self.assertEqual(st["mbf_trivial"], 2)
        self.assertEqual(st["orbit_peel_steps"], 10)
        self.assertEqual(st["pure_rup_lrat_proofs"], 3)
        self.assertEqual(st["pure_rup_lrat_steps"], 6106)
        self.assertEqual(st["s14_witnesses_verified"], 21484)
        self.assertEqual(st["pair24_mir_farkas"], 13)
        self.assertEqual(st["pair24_mir_empty"], 3)

    def test_02_kst_global_partition_and_20_orb777_enumeration(self) -> None:
        zv.verify_kst_global_partition()
        valid_orbs = []
        for s3 in zv.enum_3col_orbits(7, 7, 7):
            cols = zv.cols_from_3col(s3)
            if all((cols[i] & cols[j]).bit_count() in (2, 3, 4) for i in range(3) for j in range(i + 1, 3)):
                valid_orbs.append((s3, cols))
        self.assertEqual(len(valid_orbs), 20)

    def test_03_tamper_rejection_lrat_farkas_and_s14_witness(self) -> None:
        # 1. Pure-RUP LRAT tamper rejection: negative RAT hint or broken unit propagation must fail
        clauses = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
        stats = Counter()
        good_cert = {"lrat_txt": "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n", "add_steps": 3}
        zv.replay_pure_rup_lrat(clauses, 2, good_cert, stats)
        self.assertEqual(stats["pure_rup_lrat_proofs"], 1)

        with self.assertRaises(RuntimeError):
            zv.replay_pure_rup_lrat(clauses, 2, {"lrat_txt": "5 2 0 1 -2 0\n", "add_steps": 1}, Counter())
        with self.assertRaises(RuntimeError):
            zv.replay_pure_rup_lrat(clauses, 2, {"lrat_txt": "5 2 0 1 0\n", "add_steps": 1}, Counter())

        # 2. MBF Farkas tamper rejection: non-negative RHS must fail
        c1 = (1 << 7) - 1
        c2 = ((1 << 3) - 1) | (((1 << 4) - 1) << 7)
        bad_mbf = {"kind": "FARKAS", "y_ub": [[0, 1]], "y_eq": {"7": 0}}
        with self.assertRaises(RuntimeError):
            zv.check_mbf_farkas_exact([c1, c2], {7: 1}, {"7_7": [2, 3, 4]}, bad_mbf, Counter())

        # 3. Explicit S_14 witness rejection across distinct G_3-orbits
        cols3 = zv.cols_from_3col((1, 2, 2, 2, 2, 2, 2, 1))
        pool = zv.filter_compat_c7(cols3, zv.ALL_MASKS[7])
        rep = pool[0]
        orb = zv.compute_verified_gk_orbit(cols3, pool, rep, Counter())
        non_member = next(m for m in pool if m not in orb)
        self.assertIsNone(zv.find_explicit_gk_witness(cols3, non_member, rep))

    def test_04_deliverable_files_hygiene(self) -> None:
        rels = [
            "data/zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json.xz.b64",
            "tools/generate_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py",
            "tools/verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py",
            "tests/test_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py",
            "formal/Zar14x20W134Cmax7N7Eq18Closure20261221.lean",
            "reports/ZAR14X20_W134_CMAX7_N7EQ18_4COL_LRAT_MONOGRAFI_20261221.md",
        ]
        for rel in rels:
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing deliverable file: {rel}")
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden currency symbol byte in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(raw.decode("utf-8"))
                self.assertFalse(
                    any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
                    f"Assert statement detected in {rel}",
                )


if __name__ == "__main__":
    unittest.main(verbosity=2)
