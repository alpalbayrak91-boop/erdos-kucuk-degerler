#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Comprehensive unit test suite for STRAT-73CA0129DA (mulayimabi98@gmail.com / Gemini 4 Carbon):
  1. Exact C_7^2 size-4 Aut(C_7^2) orbit decomposition (5,188 sets -> 194 canonical orbits)
     and 4 Z_7 canonical size-34 C_7^3 profiles (28 raw -> 4 Z_7 profiles, 4 x 194 = 776 cubes);
  2. OP-K4-SHANNON-3SLAB-DOMINANCE lossless middle-layer vertex elimination and Lean 4
     identity |U_0| + |U_1'| + |U_2| == |S| + |U_0 cap U_2| on SEED_367 (both full 3x7 and punctured 3x6);
  3. Disjoint EYLEM-183436 rank-window extension ([16..31] cap EYLEM183436_CLOSED_16 == empty) on
     177-edge v41_deg9_e177_I10_20 (803 zero-remainder triples) and brand-new 177-edge
     v41_unres_e177_I10_17 (769 = 18 + 751 zero-remainder triples, unique deg-10 vertex v0 = 0);
  4. Fast monolithic + 6-branch + e(T)=0 Dual-SAT mini-solve soundness on a small synthetic triangle-free graph;
  5. LiveModalBillingHardStopGuard integer nano-USD hard stop and Modal-vs-Colab XOR partition;
  6. KURAL-3 zero ASCII 36, zero ast.Assert (python3 and python3 -O identical), and Lean 4 source hygiene
     (zero sorry, zero decide, zero axiom).
"""
from __future__ import annotations

import ast
import hashlib
import importlib
import pathlib
import re
import sys
import unittest

THIS_FILE = pathlib.Path(__file__).resolve()
REPO_ROOT = THIS_FILE.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

v17_mod = importlib.import_module("strat_73ca0129da_modal_v17_runner")

try:
    bg_mod = importlib.import_module("budget_guard")
except ImportError:
    bg_mod = None  # type: ignore

try:
    part_mod = importlib.import_module("modal_colab_partition")
except ImportError:
    part_mod = None  # type: ignore


class TestStrat73ca0129daModalV17(unittest.TestCase):
    def test_01_c7_2_size4_194_orbits_and_4_z7_profiles_776_cubes(self) -> None:
        info = v17_mod.enumerate_c7_2_size4_canonical_orbits()
        self.assertEqual(info["aut_c7_2_order"], 392)
        self.assertEqual(info["stab0_order"], 8)
        self.assertEqual(info["total_size4_with_origin"], 5188)
        self.assertEqual(info["canonical_orbit_count"], 194)
        self.assertEqual(sum(info["orbit_multiplicities"]), 5188)

        # Verify every canonical orbit is a valid size-4 independent set in C_7^2 containing 0
        for orb in info["orbits"]:
            self.assertEqual(len(orb), 4)
            self.assertEqual(orb[0], 0)
            pts = [[u // 7, u % 7] for u in orb]
            ver = v17_mod.verify_c7_nd_code(pts, dim=2)
            self.assertTrue(ver["valid"])

        self.assertEqual(len(v17_mod.C7_CUBE_Z7_CANONICAL_PROFILES_4), 4)
        self.assertEqual(4 * info["canonical_orbit_count"], 776)

    def test_02_three_slab_boundary_dominance_lossless_identity_on_seed367(self) -> None:
        ver_b0 = v17_mod.verify_c7_nd_code(v17_mod.SEED_367_RAW, dim=5)
        self.assertTrue(ver_b0["valid"])
        self.assertEqual(ver_b0["count"], 367)
        self.assertEqual(ver_b0["codewords_sha256"], v17_mod.SEED_367_CANONICAL_SHA256)

        # Full 3x7 slab (ax=0, r=0 -> layers {0, 1, 2})
        fixed_full = [tuple(cw) for cw in v17_mod.SEED_367_RAW if cw[0] not in (0, 1, 2)]
        blocked_full = bytearray(v17_mod.N_C7_5)
        for fp in fixed_full:
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                    for d2 in (-1, 0, 1):
                        a2 = (fp[2] + d2) % 7
                        for d3 in (-1, 0, 1):
                            a3 = (fp[3] + d3) % 7
                            for d4 in (-1, 0, 1):
                                a4 = (fp[4] + d4) % 7
                                blocked_full[v17_mod.encode_c7_5((a0, a1, a2, a3, a4))] = 1

        dom_full = v17_mod.reduce_three_slab_candidates_by_dominance(
            blocked_mask=blocked_full, slab_axis=0, r_start=0
        )
        self.assertEqual(dom_full["cross_section_size"], 2401)
        # Lean 4 Theorem: |U_0| + |U_1'| + |U_2| == |S| + |U_0 cap U_2| (because layer 1 has 0 external blocks!)
        self.assertEqual(dom_full["u1_raw_unblocked_count"], 2401)
        self.assertEqual(
            dom_full["u0_count"] + dom_full["u1_reduced_count"] + dom_full["u2_count"],
            dom_full["cross_section_size"] + dom_full["u0_inter_u2_count"],
        )
        self.assertEqual(
            dom_full["reduced_candidate_count"],
            2401 + dom_full["u0_inter_u2_count"],
        )
        self.assertGreater(dom_full["eliminated_dominated_middle_count"], 700)

        # Punctured 3x6 slab (ax=0, r=0, omit ax=1 == 0)
        fixed_punc = [
            tuple(cw) for cw in v17_mod.SEED_367_RAW
            if not (cw[0] in (0, 1, 2) and cw[1] != 0)
        ]
        blocked_punc = bytearray(v17_mod.N_C7_5)
        for fp in fixed_punc:
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                    for d2 in (-1, 0, 1):
                        a2 = (fp[2] + d2) % 7
                        for d3 in (-1, 0, 1):
                            a3 = (fp[3] + d3) % 7
                            for d4 in (-1, 0, 1):
                                a4 = (fp[4] + d4) % 7
                                blocked_punc[v17_mod.encode_c7_5((a0, a1, a2, a3, a4))] = 1
        dom_punc = v17_mod.reduce_three_slab_candidates_by_dominance(
            blocked_mask=blocked_punc,
            slab_axis=0,
            r_start=0,
            cross_section_predicate=lambda pt: pt[1] != 0,
        )
        self.assertEqual(dom_punc["cross_section_size"], 6 * 343)
        self.assertGreater(dom_punc["eliminated_dominated_middle_count"], 350)

    def test_03_disjoint_eylem183436_extension_and_v41_177edge_frontiers(self) -> None:
        ver_d9 = v17_mod.verify_ramsey_graph_exact(v17_mod.V41_DEG9_E177_SEED, indep_k=10)
        self.assertTrue(ver_d9["ok"])
        self.assertEqual(ver_d9["edges"], 177)
        self.assertEqual(ver_d9["triangles"], 0)
        self.assertEqual(ver_d9["max_deg"], 9)
        self.assertEqual(ver_d9["exact_I10"], 20)
        self.assertEqual(ver_d9["sha256"], v17_mod.V41_DEG9_E177_SHA256)

        ranks_16_31 = v17_mod.select_v41_deg9_disjoint_ranks_16_31()
        self.assertEqual(len(ranks_16_31), 16)
        self.assertEqual(len(set(ranks_16_31) & set(v17_mod.EYLEM183436_CLOSED_16_TRIPLES)), 0)

        all_deg9_z3 = v17_mod.rank_zero_remainder_3tuples(v17_mod.V41_DEG9_E177_SEED)
        self.assertEqual(len(all_deg9_z3), 803)

        ver_un = v17_mod.verify_ramsey_graph_exact(v17_mod.V41_UNRES_E177_SEED, indep_k=10)
        self.assertTrue(ver_un["ok"])
        self.assertEqual(ver_un["edges"], 177)
        self.assertEqual(ver_un["triangles"], 0)
        self.assertEqual(ver_un["max_deg"], 10)
        self.assertEqual(ver_un["exact_I10"], 17)
        self.assertEqual(ver_un["sha256"], v17_mod.V41_UNRES_E177_SHA256)

        hit_un = v17_mod.compute_exact_hitting_sequence_40(v17_mod.V41_UNRES_E177_SEED)
        self.assertEqual(hit_un["v0_participation"], 0)
        self.assertEqual(hit_un["tau_0_to_10"][:4], [0, 0, 18, 769])

        # Verify all 769 zero-remainder triples of v41_unres_e177 touch closed neighborhood N[0]!
        n0_closed = int(v17_mod.V41_UNRES_E177_SEED[0]) | 1
        un_z3 = v17_mod.rank_zero_remainder_3tuples(v17_mod.V41_UNRES_E177_SEED)
        self.assertEqual(len(un_z3), 769)
        touching_n0 = sum(
            1 for _sc, (u, v, w) in un_z3
            if ((1 << u) | (1 << v) | (1 << w)) & n0_closed
        )
        self.assertEqual(touching_n0, 769)

    def test_04_mini_3vertex_closure_and_partition_guard(self) -> None:
        # 1. Exact cross-engine agreement on C_10 (n=10, indep_k=4, max_deg_cap=3 -> OPTIMAL in <0.1s)
        c10_masks = [(1 << ((i - 1) % 10)) | (1 << ((i + 1) % 10)) for i in range(10)]
        res_c10 = v17_mod.solve_3vertex_60s_closure_and_6branch_core(
            {
                "shard_id": 0,
                "rank_index": 0,
                "graph_label": "c10_mini_optimal_check",
                "adj_masks": c10_masks,
                "triple": [0, 1, 2],
                "max_deg_cap": 3,
                "indep_k": 4,
                "time_limit_sec": 5.0,
                "num_workers": 2,
            }
        )
        self.assertEqual(res_c10["monolithic_60s"]["status"], "OPTIMAL")
        self.assertEqual(res_c10["decomposed_6branch"]["status"], "OPTIMAL")
        self.assertEqual(res_c10["monolithic_60s"]["ub"], res_c10["decomposed_6branch"]["ub"])
        self.assertEqual(res_c10["joint_certified"]["status"], "OPTIMAL")

        # 2. Exact 6-topology BnB + Dual-SAT e(T)=0 on rank 16 (10,22,29) of v41_deg9_e177 (n=40)
        ranks_16_31 = v17_mod.select_v41_deg9_disjoint_ranks_16_31()
        res = v17_mod.solve_3vertex_60s_closure_and_6branch_core(
            {
                "shard_id": 0,
                "rank_index": 16,
                "graph_label": "unit_test_probe",
                "adj_masks": list(v17_mod.V41_DEG9_E177_SEED),
                "triple": list(ranks_16_31[0]),
                "max_deg_cap": 9,
                "time_limit_sec": 0.5,
                "num_workers": 2,
            }
        )
        self.assertEqual(res["i10_base_37"], 0)
        self.assertEqual(res["joint_certified"]["status"], "OPTIMAL")
        self.assertEqual(res["joint_certified"]["lb"], 20)
        self.assertEqual(res["joint_certified"]["ub"], 20)
        self.assertEqual(res["e0_branch"]["dualsat_i10_eq_0"]["cadical195"], "UNSAT")
        self.assertEqual(res["e0_branch"]["dualsat_i10_eq_0"]["glucose42"], "UNSAT")

        if part_mod is not None:
            descs = v17_mod.build_v17_partition_descriptors()
            audit = part_mod.verify_batch_non_collision(descs)
            self.assertTrue(audit["disjoint_and_duplicate_free"])
            self.assertEqual(audit["modal_count"], 5)
            self.assertEqual(audit["colab_count"], 0)

        if bg_mod is not None:
            g = bg_mod.LiveModalBillingHardStopGuard(
                live_monthly_nano_usd=bg_mod.decimal_usd_to_nano_usd("12.71"),
                live_daily_nano_usd=bg_mod.decimal_usd_to_nano_usd("0.17"),
                safe_cap_usd=28.50,
                daily_alarm_usd=0.90,
                require_live_sync_for_modal=True,
                live_billing_ok=True,
            )
            self.assertTrue(g.evaluate_hard_stop(bg_mod.decimal_usd_to_nano_usd("0.15")).admitted)
            self.assertFalse(g.evaluate_hard_stop(bg_mod.decimal_usd_to_nano_usd("0.80")).admitted)

    def test_05_kural3_zero_ascii36_zero_assert_and_lean_hygiene(self) -> None:
        py_files = [pathlib.Path(v17_mod.__file__).resolve(), THIS_FILE]
        for pf in py_files:
            txt = pf.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII 36 found in {pf}")
            tree = ast.parse(txt, filename=str(pf))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert found in {pf}")

        lean_candidates = [
            REPO_ROOT / "ModalV17ThreeSlabDominanceAndC7Cube33Soundness.lean",
            REPO_ROOT / "formal" / "ModalV17ThreeSlabDominanceAndC7Cube33Soundness.lean",
        ]
        found_lean = [lp for lp in lean_candidates if lp.is_file()]
        if found_lean:
            ltxt = found_lean[0].read_text(encoding="utf-8")
            self.assertNotIn(chr(36), ltxt)
            no_blk = re.sub(r"/-.*?-/", "", ltxt, flags=re.DOTALL)
            clean = "\n".join(
                ln.split("--", 1)[0]
                for ln in no_blk.splitlines()
                if not ln.lstrip().startswith("--")
            )
            self.assertNotIn("sorry", clean)
            self.assertNotIn("decide", clean)
            self.assertNotIn("axiom ", clean)

        for rel in (
            "outputs/strat_73ca0129da_modal_v17_live_run.json",
            "outputs/modal_gunluk_kullanim_raporu_20261219_STRAT-73CA0129DA.md",
            "data/verified_witnesses/strat_73ca0129da_mulayimabi98_modal_v17.json",
        ):
            ap = REPO_ROOT / rel
            if ap.is_file():
                raw = ap.read_bytes()
                self.assertNotIn(chr(36).encode("utf-8"), raw)
                sha = hashlib.sha256(raw).hexdigest()
                sp = pathlib.Path(str(ap) + ".sha256")
                self.assertTrue(sp.is_file())
                self.assertEqual(sp.read_text(encoding="utf-8").split()[0], sha)


if __name__ == "__main__":
    unittest.main()
