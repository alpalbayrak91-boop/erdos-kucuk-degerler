'''Independent tests for P4 ORB3[3] + 3277 + 13077 (12 masks, 8/8 6-cliques) closure verifier.'''

import ast
from collections import Counter
import json
import lzma
import pathlib
import unittest

from tools import verify_zar14x20_w134_n8eq3_p4_3277_13077_closure_20261225 as mod

BUNDLE_PATH = (
    pathlib.Path(mod.__file__).resolve().parent.parent
    / 'data'
    / 'zar14x20_w134_n8eq3_p4_3277_13077_closure_20261225.json.xz.b64'
)


class TestP43277Orbit13077Closure(unittest.TestCase):
    def test_no_assert_statements_in_verifier(self):
        src = pathlib.Path(mod.__file__).read_text(encoding='utf-8')
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [], 'Verifier must not rely on assert statements')

    def test_pure_rup_replay_accepts_valid_and_rejects_bad_or_rat_hint(self):
        clauses = [(1,), (-1, 2), (-2,)]
        st = Counter()
        mod.replay_pure_rup_lrat(clauses, 2, '4 0 1 2 3 0\n', 1, st)
        self.assertEqual(st['pure_rup_lrat_proofs'], 1)
        self.assertEqual(st['pure_rup_lrat_steps'], 1)
        with self.assertRaises(ValueError):
            mod.replay_pure_rup_lrat(clauses, 2, '4 0 1 3 0\n', 1, Counter())
        with self.assertRaises(ValueError):
            mod.replay_pure_rup_lrat(clauses, 2, '4 0 1 -2 3 0\n', 1, Counter())

    def test_full_bundle_verification_and_tamper_rejection(self):
        xz_bytes = mod.load_xz_or_b64(BUNDLE_PATH)
        res = mod.verify_bundle_bytes(xz_bytes)
        self.assertEqual(
            res['status'],
            'ZAR14X20_W134_N8EQ3_P4_3277_13077_CLOSURE_VERIFIED_OK',
        )
        self.assertEqual(res['orbit_13077_masks_closed'], 12)
        self.assertEqual(res['closed_6cliques'], 8)
        self.assertEqual(res['stats']['pure_rup_lrat_proofs'], 8)
        self.assertGreaterEqual(res['stats']['farkas_certs'], 356)

        d = json.loads(lzma.decompress(xz_bytes).decode('utf-8'))
        d['orbit_13077_masks'] = d['orbit_13077_masks'][:-1]
        with self.assertRaises(ValueError):
            mod.verify_bundle_dict(d)


if __name__ == '__main__':
    unittest.main()
