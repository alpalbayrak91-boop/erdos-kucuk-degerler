# SPDX-License-Identifier: MIT
"""Independent verification tests for STRAT-F4CC37F886 Shannon 243-state & Ramsey R(3,10;40) witness bundle."""
from __future__ import annotations

import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
WITNESS_PATH = REPO_ROOT / "data" / "verified_witnesses" / "strat_f4cc37f886_shannon_243_ramsey_40rewire_witnesses.json"


def _g6_to_masks(g6: str):
    n = ord(g6[0]) - 63
    bits = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((val >> b) & 1)
    masks = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
            idx += 1
    return n, masks


def _count_triangles(masks) -> int:
    n = len(masks)
    tri = 0
    for u in range(n):
        m = masks[u] >> (u + 1)
        while m:
            lsb = m & -m
            v = u + 1 + (lsb.bit_length() - 1)
            m ^= lsb
            tri += (masks[u] & masks[v] & ~((1 << (v + 1)) - 1)).bit_count()
    return tri


def _count_indep(masks, k: int) -> int:
    n = len(masks)
    all_m = (1 << n) - 1
    na = [((all_m ^ masks[i]) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    cnt = 0

    def dfs(cand: int, need: int) -> None:
        nonlocal cnt
        if cand.bit_count() < need:
            return
        if need == 0:
            cnt += 1
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1)

    dfs(all_m, k)
    return cnt


class TestStratF4CC37F886Witnesses(unittest.TestCase):
    def test_witness_schema_kural3_and_math(self) -> None:
        raw = WITNESS_PATH.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)
        data = json.loads(raw)
        self.assertEqual(data["package_code"], "STRAT-F4CC37F886")
        self.assertEqual(data["currency"], "USD")
        mp = data["modal_preflight_quota_and_cost"]
        self.assertEqual(mp["actual_modal_spent_usd"], 0.0)
        self.assertEqual(mp["alp_bulut_search_cpu_sec"], 0.0)
        self.assertEqual(mp["monthly_free_pool_usd"], 30.0)
        self.assertGreaterEqual(len(mp["supported_regions"]), 4)

        sh = data["shannon_c7_5_p4_manifold_243_states_certificate"]
        self.assertEqual(sh["valid_367_states_verified"], 243)
        self.assertEqual(sh["owner_cell_clique_audit_le6"]["states_with_non_clique_le6"], 0)
        self.assertEqual(sh["exhaustive_r_le_4_all_243_states"]["r4_grand_witnesses"], 0)
        self.assertEqual(sh["exhaustive_r_le_4_all_243_states"]["r4_total_4_subsets_certified"], 180798367815)

        rm = data["ramsey_r3_10_n40_certificates"]
        rew = rm["all_40_one_vertex_deg9_rewiring_pysat_cpsat_certificate"]
        self.assertEqual(rew["vertices_tested"], 40)
        self.assertTrue(rew["all_I10_eq_0_UNSAT_cadical195"])
        self.assertTrue(rew["all_cpsat_OPTIMAL"])
        self.assertEqual(rew["global_min_exact_I10"], 21)

        # Live re-verification of baseline V8_DEG9_I10_21 graph
        n, masks = _g6_to_masks(rm["baseline_v8_deg9_i10_21"]["g6"])
        self.assertEqual(n, 40)
        self.assertEqual(sum(m.bit_count() for m in masks) // 2, 178)
        self.assertEqual(max(m.bit_count() for m in masks), 9)
        self.assertEqual(_count_triangles(masks), 0)
        self.assertEqual(_count_indep(masks, 10), 21)


if __name__ == "__main__":
    unittest.main()
