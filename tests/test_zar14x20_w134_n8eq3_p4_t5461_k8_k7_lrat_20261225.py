"""Independent tests for P4 ORB3[16] T5461 k=8 and k=7 Pure-RUP LRAT verifier."""

import ast
from collections import Counter
import json
import lzma
import pathlib
import unittest

from tools import verify_zar14x20_w134_n8eq3_p4_t5461_k8_k7_lrat_20261225 as mod

BUNDLE_PATH = (
    pathlib.Path(mod.__file__).resolve().parent.parent
    / "data"
    / "zar14x20_w134_n8eq3_p4_t5461_k8_k7_lrat_20261225.json.xz.b64"
)


class TestP4T5461K8K7Lrat(unittest.TestCase):
    def test_no_assert_statements_in_verifier(self):
        src = pathlib.Path(mod.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [], "Verifier must not rely on assert statements")

    def test_pure_rup_replay_accepts_valid_and_rejects_bad_hint(self):
        clauses = [(1,), (-1, 2), (-2,)]
        good_lrat = "4 0 1 2 3 0\n"
        st = Counter()
        mod.replay_pure_rup_lrat(clauses, 2, good_lrat, 1, st)
        self.assertEqual(st["pure_rup_lrat_proofs"], 1)
        self.assertEqual(st["pure_rup_lrat_steps"], 1)

        bad_lrat = "4 0 1 3 0\n"
        with self.assertRaises(Exception):
            mod.replay_pure_rup_lrat(clauses, 2, bad_lrat, 1, Counter())

        rat_lrat = "4 0 1 -2 3 0\n"
        with self.assertRaises(Exception):
            mod.replay_pure_rup_lrat(clauses, 2, rat_lrat, 1, Counter())

    def test_full_bundle_verification_and_tamper_rejection(self):
        xz_bytes = mod.load_xz_or_b64(BUNDLE_PATH)
        res = mod.verify_bundle_bytes(xz_bytes)
        self.assertEqual(
            res["status"], "ZAR14X20_W134_N8EQ3_P4_T5461_K8_K7_LRAT_VERIFIED_OK"
        )
        self.assertEqual(res["t5461_k8_k7"], "CLOSED_PURE_RUP_LRAT")
        self.assertEqual(res["stats"]["pure_rup_lrat_proofs"], 2)
        self.assertEqual(res["stats"]["pure_rup_lrat_steps"], 50673)
        self.assertEqual(res["t5461_remaining_open"]["total"], 12)

        d = json.loads(lzma.decompress(xz_bytes).decode("utf-8"))
        d["cols3"] = [0, 0, 0]
        with self.assertRaises(Exception):
            mod.verify_bundle_dict(d)


if __name__ == "__main__":
    unittest.main()
