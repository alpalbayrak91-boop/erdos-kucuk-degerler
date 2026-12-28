# SPDX-License-Identifier: MIT
"""Unit test suite for STRAT-A422853472 Modal Free-Tier Parallel SAT/CE,
255+ Module Unittest Discover, and External drat-trim Verification Runner.

Rules enforced:
  - Zero currency symbols (chr(36) == 0).
  - Zero assert statements (uses unittest assertions & explicit exceptions; python -O safe).
  - Pure-stdlib offline deterministically executable in < 1s.
"""
from __future__ import annotations

import ast
import itertools
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import modal_strat_a422853472_sat_unittest_drat as runner


class TestModalStratA422853472SatUnittestDrat(unittest.TestCase):
    def test_k8_bipartite_3coloring_and_k9_automorphism_bijection(self) -> None:
        k8_col = runner.construct_k8_bipartite_3coloring()
        ver = runner.verify_kn_c3c5_free_3coloring(8, k8_col)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["edges"], 28)
        self.assertEqual(ver["c3_hits"], 0)
        self.assertEqual(ver["c5_hits"], 0)

        v_perm = [8, 0, 1, 2, 3, 4, 5, 6, 7]
        c_perm = [2, 0, 1]
        pm = runner.build_k9_lit_permutation(v_perm, c_perm)
        self.assertEqual(len(pm), 217)
        mapped_pos = sorted(pm[108 + v] for v in range(1, 109))
        self.assertEqual(mapped_pos, list(range(1, 109)))
        for v in range(1, 109):
            self.assertEqual(pm[108 - v], -pm[108 + v])

    def test_closed_form_w2_lower_bound_colorings_all_residues_mod_4(self) -> None:
        for a in range(1, 25):
            expected_horizon = runner.predicted_w2_formula(a) - 1
            cols = runner.construct_w2_lower_bound_coloring(a)
            self.assertEqual(len(cols), expected_horizon)
            ver = runner.verify_weighted_3ap_coloring(a, cols, 2)
            self.assertTrue(ver["valid"], f"Failed at a={a}: {ver}")
            self.assertEqual(ver["violations"], 0)

        bad_ver = runner.verify_weighted_3ap_coloring(4, [0] * 10, 2)
        self.assertFalse(bad_ver["valid"])
        self.assertGreater(bad_ver["violations"], 0)

    def test_universal_15point_19triple_upper_bound_gadget(self) -> None:
        gadget = runner.universal_w2_15point_19triple_gadget()
        self.assertEqual(len(gadget["points"]), 15)
        self.assertEqual(len(gadget["triples"]), 19)

        for a in range(1, 31):
            pts = runner.evaluate_w2_gadget_points(a)
            self.assertEqual(len(pts), 15)
            for val in pts:
                self.assertGreaterEqual(val, 1)
                self.assertLessEqual(val, 4 * a + 5)
            for ix, iy, iz in gadget["triples"]:
                xv, yv, zv = pts[ix], pts[iy], pts[iz]
                self.assertNotEqual(xv, yv)
                self.assertEqual(xv + a * yv, (a + 1) * zv)

        triples_idx = gadget["triples"]
        found_avoiding = False
        for mask in range(1 << 14):
            full = (mask << 1)
            mono = False
            for ix, iy, iz in triples_idx:
                bx = (full >> ix) & 1
                by = (full >> iy) & 1
                bz = (full >> iz) & 1
                if bx == by == bz:
                    mono = True
                    break
            if not mono:
                found_avoiding = True
                break
        self.assertFalse(found_avoiding)

    def test_s3_canonical_14_cubes_partition_all_81_prefixes(self) -> None:
        cubes = runner.S3_CANONICAL_4PREFIX_CUBES
        self.assertEqual(len(cubes), 14)

        def canon_s3(tup: tuple[int, ...]) -> tuple[int, ...]:
            mp: dict[int, int] = {}
            out = []
            for c in tup:
                if c not in mp:
                    mp[c] = len(mp)
                out.append(mp[c])
            return tuple(out)

        all_81 = list(itertools.product((0, 1, 2), repeat=4))
        mapped = {canon_s3(t) for t in all_81}
        self.assertEqual(mapped, set(cubes))

    def test_weighted_3ap_dimacs_and_shard_partitioning(self) -> None:
        nv_unres, cls_unres = runner.build_weighted_3ap_dimacs(1, 9, 2, symmetry_break=False)
        self.assertEqual(nv_unres, 18)
        self.assertGreater(len(cls_unres), 18)

        nv_sym3, cls_sym3 = runner.build_weighted_3ap_dimacs(2, 10, 3, symmetry_break=True)
        self.assertEqual(nv_sym3, 40)
        self.assertIn([1], cls_sym3)

        shards = runner.build_weighted_3ap_modal_shards()
        self.assertEqual(len(shards), 14)
        k2_as = sorted(a for s in shards if s["k_colors"] == 2 for a in s["a_values"])
        k3_as = sorted(a for s in shards if s["k_colors"] == 3 for a in s["a_values"])
        self.assertEqual(k2_as, list(range(1, 41)))
        self.assertEqual(k3_as, [1, 2, 3, 4, 5, 6])

    def test_free_tier_budget_guard_hard_stop_and_zero_billed(self) -> None:
        guard = runner.FreeTierBudgetGuard(
            monthly_pool_usd=30.0,
            safe_cap_usd=28.5,
            daily_alarm_usd=0.50,
            spent_nano_usd=3_890_000_000,
            daily_spent_nano_usd=0,
        )
        est = guard.estimate_shard_nano_usd(2.0, 2.0, 60.0)
        dec = guard.reserve("STRAT-A422853472-UNIT", est)
        self.assertTrue(dec.admitted)
        guard.commit("STRAT-A422853472-UNIT", est, est // 2)
        rep = guard.report()
        self.assertEqual(rep["net_billed_usd"], 0.0)
        self.assertTrue(rep["hard_limit_enforced"])

        blocked = guard.reserve("TOO-LARGE-DAILY", 600_000_000)
        self.assertFalse(blocked.admitted)
        self.assertEqual(blocked.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")

    def test_kural3_zero_dollar_and_zero_assert_hygiene(self) -> None:
        targets = [
            REPO_ROOT / "tools" / "modal_strat_a422853472_sat_unittest_drat.py",
            pathlib.Path(__file__).resolve(),
            REPO_ROOT / "formal" / "Weighted3ApAndK8OddCycleRamseyLowerBounds.lean",
        ]
        for p in targets:
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"KURAL-3 violation in {p}")
            if p.suffix == ".py":
                tree = ast.parse(txt)
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"Found assert statement in {p}")
            if p.suffix == ".lean":
                code_lines = [
                    ln for ln in txt.splitlines() if not ln.strip().startswith(("--", "/-", "-/"))
                ]
                joined = "\n".join(code_lines)
                self.assertNotIn("by sorry", joined)

        teslim_path = REPO_ROOT / "results" / "strat_a422853472_modal_sat_unittest_drat_teslim.json"
        if teslim_path.is_file():
            raw = teslim_path.read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0)
            doc = json.loads(raw)
            val = runner.validate_teslim_report_schema(doc)
            self.assertTrue(val["valid"])
            self.assertEqual(doc["net_billed_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
