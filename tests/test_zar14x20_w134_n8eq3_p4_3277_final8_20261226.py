#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for P4 ORB3[3]+3277 final 8/13 closure verifier (13/13 complete)."""
from __future__ import annotations

import ast
import base64
import copy
import json
import lzma
from pathlib import Path
import tempfile
import unittest

from tools import verify_zar14x20_w134_n8eq3_p4_3277_final8_20261226 as mod


class TestP4Orb33277Final8Closure(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.vpath = Path(mod.__file__).resolve()
        cls.bpath = mod.DEFAULT_BUNDLE
        cls.xz_bytes = mod.load_xz_or_b64(cls.bpath)
        cls.doc = json.loads(lzma.decompress(cls.xz_bytes).decode("utf-8"))

    def test_01_ast_and_byte_hygiene(self) -> None:
        src_bytes = self.vpath.read_bytes()
        self.assertNotIn(36, src_bytes, "ASCII-36 byte forbidden in verifier")
        tree = ast.parse(src_bytes.decode("utf-8"))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "ast.Assert forbidden under python3 -O")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, "float constant forbidden")
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", "float builtin forbidden")

    def test_02_full_bundle_verification(self) -> None:
        res = mod.verify_bundle_bytes(self.xz_bytes)
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_3277_FINAL8_VERIFIED_OK")
        self.assertEqual(res["orb3_3277_closure"], "CLOSED_13_OF_13_COMPLETE")
        self.assertEqual(res["pool_transition"], "344 -> 0")
        self.assertEqual(res["stats"]["orbits_closed"], 8)
        self.assertEqual(res["stats"]["masks_peeled"], 344)
        self.assertEqual(res["stats"]["raw_6cliques_refuted"], 8022)
        self.assertEqual(res["stats"]["stab_6clique_orbits_refuted"], 1211)
        self.assertEqual(res["stats"]["farkas_certs_verified"], 1091)

    def test_03_refute_9clique_planted_positive_and_negative(self) -> None:
        _, _, _, _, _, cov_by_w = mod._build_combinatorial_tables()
        cov6 = cov_by_w[6]

        # Case A (Planted SAT): genuine K_{3,3}-free 9-clique of weight-6 masks with pairwise overlap <= 4
        nine_sat = [63, 207, 243, 3843, 13059, 15363, 1365, 2469, 4505]
        ok_sat, tag_sat = mod.refute_k33free_9clique(nine_sat, [cov6[m] for m in nine_sat], 0, 0, 9)
        self.assertFalse(ok_sat)
        self.assertEqual(tag_sat, "SAT")

        # Case B (Planted 3-way-only UNSAT): pairwise adj is K_9 (survives 8-core & 9-coloring),
        # rejected solely by dynamic 3-way K_{3,3} mask (cv & g2c) == 0 inside MCQ recursion.
        nine_3way = [63, 207, 243, 3843, 13059, 15363, 1365, 2469, 783]
        ok_3w, tag_3w = mod.refute_k33free_9clique(nine_3way, [cov6[m] for m in nine_3way], 0, 0, 9)
        self.assertTrue(ok_3w)
        self.assertEqual(tag_3w, "mcq")

        # Case C (lt_need): fewer than 9 candidates
        ok_lt, tag_lt = mod.refute_k33free_9clique(nine_sat[:8], [cov6[m] for m in nine_sat[:8]], 0, 0, 9)
        self.assertTrue(ok_lt)
        self.assertEqual(tag_lt, "lt_need")

    def test_04_fail_closed_tamper_vectors(self) -> None:
        # Tamper 1: corrupt a Farkas y_eq multiplier
        bad1 = copy.deepcopy(self.doc)
        first_c6 = next(iter(bad1["orbits"][0]["c6_orbit_certs"].values()))
        first_c6["y_eq"]["6"] = 0
        with self.assertRaises(mod.VerificationError):
            mod.verify_bundle_dict(bad1, check_upstream_disk=False)

        # Tamper 2: drop a pair_orbit_cert entry (changes post-pair 5-core / clique count)
        bad2 = copy.deepcopy(self.doc)
        first_pk = next(iter(bad2["orbits"][0]["pair_orbit_certs"]))
        del bad2["orbits"][0]["pair_orbit_certs"][first_pk]
        with self.assertRaises(mod.VerificationError):
            mod.verify_bundle_dict(bad2, check_upstream_disk=False)

        # Tamper 3: swap peel order
        bad3 = copy.deepcopy(self.doc)
        bad3["order"][0], bad3["order"][1] = bad3["order"][1], bad3["order"][0]
        with self.assertRaises(mod.VerificationError):
            mod.verify_bundle_dict(bad3, check_upstream_disk=False)

        # Tamper 4: corrupt upstream bundle on disk
        with tempfile.TemporaryDirectory() as td:
            troot = Path(td)
            (troot / "data").mkdir()
            for _, rel, _ in mod.UPSTREAM_BUNDLES:
                (troot / rel).write_bytes(base64.b64encode(lzma.compress(b"{}")))
            with self.assertRaises(mod.VerificationError):
                mod.verify_upstream_bundles_on_disk(troot)


if __name__ == "__main__":
    unittest.main()
