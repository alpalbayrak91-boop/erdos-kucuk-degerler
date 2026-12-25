#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for P4 ORB3[16] T5461 final 2/77 k=5 clique closure verifier."""
from __future__ import annotations

import ast
import itertools
from pathlib import Path
import random
import unittest

from tools import verify_zar14x20_w134_n8eq3_p4_t5461_k5_final2_20261225 as mod


class TestP4T5461K5Final2(unittest.TestCase):
    def test_ast_and_byte_hygiene(self) -> None:
        p = Path(mod.__file__).resolve()
        raw = p.read_bytes()
        self.assertEqual(raw.count(b"\x24"), 0, "Verifier must not contain ASCII-36 bytes")
        src = raw.decode("utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
        self.assertEqual(asserts, [], "Verifier must not rely on assert statements")
        self.assertEqual(floats, [], "Verifier must not contain float literals")

    def test_mcq_positive_and_negative_controls(self) -> None:
        cov, all_w6, _, _ = mod._build_tables()
        rng = random.Random(42)
        shuffled = list(all_w6)
        rng.shuffle(shuffled)
        chosen: list[int] = []
        g1 = 0
        g2 = 0
        for m in shuffled:
            cm = cov[m]
            if (cm & g2) == 0 and all((m & prev).bit_count() <= 4 for prev in chosen):
                chosen.append(m)
                g2 |= g1 & cm
                g1 |= cm
                if len(chosen) == 9:
                    break
        self.assertEqual(len(chosen), 9)
        pool = list(chosen)
        for m in shuffled:
            if m not in pool:
                pool.append(m)
            if len(pool) == 18:
                break
        pool_covs = [cov[m] for m in pool]
        refuted, tag = mod.refute_k33free_9clique(pool, pool_covs, 0, 0, need_k=9)
        self.assertFalse(refuted, "Planted valid K_{3,3}-free 9-clique must return (False, 'SAT')")
        self.assertEqual(tag, "SAT")

        shared_pair = next(
            cov[a] & cov[b]
            for a, b in itertools.combinations(chosen, 2)
            if (cov[a] & cov[b]) != 0
        )
        refuted_blocked, _ = mod.refute_k33free_9clique(chosen, [cov[m] for m in chosen], shared_pair, 0, need_k=9)
        self.assertTrue(refuted_blocked, "9-mask pool with a K_{3,3}-conflicting pair must be refuted")

    def test_full_k5_final2_verification_and_tamper_rejection(self) -> None:
        res = mod.verify_k5_final2()
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_T5461_K5_FINAL2_VERIFIED_OK")
        self.assertEqual(res["t5461_orb16_closure"], "CLOSED_77_OF_77_COMPLETE")
        self.assertEqual(res["closed_k5_cliques"], 2)
        self.assertEqual(res["total_raw_core32_3cliques_refuted"], 4096)
        self.assertEqual(res["total_canonical_11col_orbits_refuted"], 1400)

        with self.assertRaises(mod.VerificationError):
            mod.verify_k5_final2(expected_xz_sha256=mod.EXPECTED_PR93_XZ_SHA256[:-1])

        bad_targets = dict(mod.TARGET_K5_CLIQUES)
        bad_targets["T5461_k5_orb00"] = (5461, 5801, 6566, 6746, 9830)
        with self.assertRaises(mod.VerificationError):
            mod.verify_k5_final2(targets=bad_targets)


if __name__ == "__main__":
    unittest.main()
