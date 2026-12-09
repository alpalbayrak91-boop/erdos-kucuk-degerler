# SPDX-License-Identifier: MIT
"""Standalone CI-safe verification tests for STRAT-2386188C2D witnesses and meta-auditor v2."""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
WITNESS_JSON = REPO_ROOT / "data" / "verified_witnesses" / "strat_2386188c2d_witnesses.json"
WITNESS_SHA = REPO_ROOT / "data" / "verified_witnesses" / "strat_2386188c2d_witnesses.json.sha256"
AUDITOR_V2_PY = REPO_ROOT / "tools" / "fc_patch_meta_auditor_v2.py"
LEAN_FILE = REPO_ROOT / "formal" / "ModalStrat2386188c2dSoundness.lean"


def _load_auditor_v2():
    spec = importlib.util.spec_from_file_location("fc_patch_meta_auditor_v2", AUDITOR_V2_PY)
    if spec is None or spec.loader is None:
        raise RuntimeError("Unable to load fc_patch_meta_auditor_v2.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["fc_patch_meta_auditor_v2"] = mod
    spec.loader.exec_module(mod)
    return mod


def _is_ap(seq: list[int]) -> bool:
    if not seq:
        return False
    if len(seq) <= 2:
        return True
    d = seq[1] - seq[0]
    return d > 0 and all(seq[i] - seq[i - 1] == d for i in range(2, len(seq)))


class TestStrat2386188c2dWitnesses(unittest.TestCase):
    def test_01_sha256_zero_usd_and_hygiene(self) -> None:
        raw = WITNESS_JSON.read_bytes()
        actual_sha = hashlib.sha256(raw).hexdigest()
        expected_sha = WITNESS_SHA.read_text(encoding="utf-8").strip().split()[0]
        self.assertEqual(actual_sha, expected_sha)

        data = json.loads(raw.decode("utf-8"))
        self.assertEqual(data["package_code"], "STRAT-2386188C2D")
        self.assertEqual(data["currency"], "USD")
        self.assertEqual(data["net_billed_usd"], 0.0)
        self.assertEqual(data["cost_and_run_log"]["net_billed_usd"], 0.0)

        for p in (WITNESS_JSON, AUDITOR_V2_PY, LEAN_FILE, pathlib.Path(__file__).resolve()):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            if p.suffix == ".py":
                tree = ast.parse(txt)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(asserts), 0)

    def test_02_independent_ngbar43_51v_408e_k33_free_reconstruction(self) -> None:
        exp16 = [0] * 32
        log16 = [0] * 16
        cur = 1
        for e in range(15):
            exp16[e] = exp16[e + 15] = cur
            log16[cur] = e
            cur <<= 1
            if cur & 16:
                cur ^= 0b10011
        f4_star = [exp16[0], exp16[5], exp16[10]]
        verts_48 = [(x_el, u_el) for x_el in range(16) for u_el in f4_star]
        adj = [0] * 48
        for i, (x1, u1) in enumerate(verts_48):
            for j in range(i + 1, 48):
                x2, u2 = verts_48[j]
                s_val = x1 ^ x2
                if s_val != 0 and exp16[(5 * log16[s_val]) % 15] == exp16[(log16[u1] + log16[u2]) % 15]:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        for u_idx in range(3):
            np = len(adj)
            fib = sum(1 << (3 * x_el + u_idx) for x_el in range(16))
            adj.append(fib)
            for i in range(48):
                if (fib >> i) & 1:
                    adj[i] |= 1 << np

        degs = [row.bit_count() for row in adj]
        self.assertEqual(len(adj), 51)
        self.assertEqual(sum(degs) // 2, 408)
        self.assertEqual(min(degs), 16)
        self.assertEqual(max(degs), 16)

        k33_count = 0
        for i in range(51):
            ai = adj[i]
            for j in range(i + 1, 51):
                aij = ai & adj[j]
                if not aij:
                    continue
                for k in range(j + 1, 51):
                    cn = (aij & adj[k]).bit_count()
                    if cn >= 3:
                        k33_count += (cn * (cn - 1) * (cn - 2)) // 6
        self.assertEqual(k33_count, 0)

    def test_03_erdos272_bosluk2_tight_78set_witness_verification(self) -> None:
        data = json.loads(WITNESS_JSON.read_text(encoding="utf-8"))
        tb = data["track_b_erdos272"]
        self.assertEqual(tb["total_nonvacuous_bosluk2_cases_evaluated"], 134)
        self.assertEqual(tb["total_bosluk2_violations"], 0)
        self.assertEqual(tb["n13_exhaustive_36_orbits_66_pairs_summary"]["max_G"], 77)

        shard0 = tb["shards_n13_to_n16"][0]
        fam = [tuple(sorted(s)) for s in shard0["sample_verified_tight_witness"]["family"]]
        self.assertEqual(len(fam), 78)
        self.assertEqual(len(set(fam)), 78)
        for v in range(1, 14):
            self.assertFalse(all(v in s for s in fam))
        for i in range(len(fam)):
            si = set(fam[i])
            for j in range(i + 1, len(fam)):
                inter = sorted(si.intersection(fam[j]))
                self.assertTrue(_is_ap(inter))

    def test_04_meta_auditor_v2_blocks_four_counterexamples(self) -> None:
        mod = _load_auditor_v2()
        nl = chr(10)
        up = nl.join(
            [
                "namespace Foo",
                "/-- doc -/",
                "@[category research open, AMS 5]",
                "theorem t1 : True := by sorry",
                "/-- doc -/",
                "@[category research solved, AMS 5]",
                "theorem t2 : 1 + 1 = 2 := by sorry",
                "end Foo",
            ]
        )
        hdr = "From: Bot <228809519+alpalbayrak91-boop@users.noreply.github.com>" + nl
        ce1 = nl.join(['namespace Foo', 'def s := "/-"', 'axiom bad : False', 'theorem t1 : True := by sorry', 'theorem t2 : 1 + 1 = 2 := by native_decide', 'end Foo'])
        ce2 = nl.join(['namespace Foo', '  /-- doc -/', '  @[category research open, AMS 5]', '  theorem t1 : True := by trivial', '/-- doc -/', '@[category research solved, AMS 5]', 'theorem t2 : 1 + 1 = 2 := by sorry', 'end Foo'])
        ce3 = nl.join(['namespace Foo', 'private axiom bad : 1 + 1 = 2', '/-- doc -/', '@[category research open, AMS 5]', 'theorem t1 : True := by sorry', '/-- doc -/', '@[category research solved, AMS 5]', 'theorem t2 : 1 + 1 = 2 := by exact bad', 'end Foo'])
        ce4 = nl.join(['namespace Foo', '/-- doc -/', '@[category research open, AMS 5]', 'theorem t1 : True := by sorry', '/-- doc -/', '@[category research solved, AMS 5]', 'theorem t2 : 1 + 1 = 2 := by have _ := @Lean.\u00abofReduceBool\u00bb; rfl', 'end Foo'])
        for ce in (ce1, ce2, ce3, ce4):
            self.assertFalse(mod.audit_fc_patch_v2(up, ce, hdr).passed)

        clean = nl.join(['namespace Foo', '  def note := "safe /- inside string"', '  /-- doc -/', '  @[category research open, AMS 5]', '  theorem t1 : True := by sorry', '  /-- doc -/', '  @[category research solved, AMS 5]', '  theorem t2 : 1 + 1 = 2 := by rfl', 'end Foo'])
        self.assertTrue(mod.audit_fc_patch_v2(up, clean, hdr).passed)


if __name__ == "__main__":
    unittest.main()
