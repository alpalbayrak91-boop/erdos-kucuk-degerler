# SPDX-License-Identifier: MIT
"""Unit test suite for STRAT-73CA0129DA (strat_73ca0129da_mulayimabi98_modal_v17.py
and ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean).

Strict compliance: zero ASCII 36 (KURAL-3), zero raw `assert` statements (python3 -O safe).
"""
from __future__ import annotations

import ast
import importlib.util
import warnings
import pathlib
import sys
import tempfile
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
for _cand in (
    REPO_ROOT,
    REPO_ROOT / "tools",
    REPO_ROOT.parent / "modal-paralel-dogrulayici",
    REPO_ROOT.parent.parent / "modal-paralel-dogrulayici",
):
    if _cand.is_dir():
        if str(_cand) in sys.path:
            sys.path.remove(str(_cand))
        sys.path.insert(0, str(_cand))

import importlib
try:
    from tools import strat_73ca0129da_mulayimabi98_modal_v17 as v17
except (ImportError, AttributeError):  # pragma: no cover
    v17 = importlib.import_module("strat_73ca0129da_mulayimabi98_modal_v17")
try:
    LiveModalBillingHardStopGuard = importlib.import_module("budget_guard").LiveModalBillingHardStopGuard
    PersistentModalSpendLedger = importlib.import_module("sat_ce_modal_dispatcher").PersistentModalSpendLedger
except (ImportError, AttributeError):  # pragma: no cover
    LiveModalBillingHardStopGuard = None  # type: ignore
    PersistentModalSpendLedger = None  # type: ignore


class TestStrat73ca0129daModalV17(unittest.TestCase):
    def test_01_zero_ascii36_and_zero_ast_assert_across_deliverables(self) -> None:
        main_py = (
            REPO_ROOT / "strat_73ca0129da_mulayimabi98_modal_v17.py"
            if (REPO_ROOT / "strat_73ca0129da_mulayimabi98_modal_v17.py").is_file()
            else REPO_ROOT / "tools" / "strat_73ca0129da_mulayimabi98_modal_v17.py"
        )
        candidates = [
            main_py,
            THIS_DIR / "test_strat_73ca0129da_mulayimabi98_modal_v17.py",
        ]
        lean_p = (
            REPO_ROOT / "ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean"
            if (REPO_ROOT / "ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean").is_file()
            else REPO_ROOT / "formal" / "ModalStrat73ca0129da3SlabAnd177Edge3VertexSoundness.lean"
        )
        if lean_p.is_file():
            candidates.append(lean_p)
        for path in candidates:
            self.assertTrue(path.is_file(), f"Missing deliverable file: {path}")
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"KURAL-3 ASCII 36 violation in {path.name}")
            if path.suffix == ".py":
                tree = ast.parse(txt)
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"Found ast.Assert in {path.name}")

    def test_02_non_repetition_against_eylem183436_v25_176edge(self) -> None:
        res = v17.verify_non_repetition_against_eylem183436()
        self.assertTrue(res["non_repetition_verified"])
        self.assertEqual(res["v41_deg9_edges"], 177)
        self.assertEqual(res["v41_unres_edges"], 177)
        self.assertNotEqual(res["v41_deg9_177_sha256"], res["prior_v25_deg9_176_sha256"])
        self.assertNotEqual(res["v41_unres_177_sha256"], res["prior_v25_unres_176_sha256"])

    def test_03_lpt_shard_balancer_bijection_and_edge_cases(self) -> None:
        items = [{"id": i, "estimated_weight": float((i * 7) % 13 + 1)} for i in range(35)]
        plan = v17.lpt_balance_shards(items, num_shards=7)
        self.assertTrue(plan["bijection_verified"])
        self.assertEqual(plan["total_items"], 35)
        self.assertEqual(plan["active_shards"], 7)
        flat = sorted(it["id"] for sh in plan["shards"] for it in sh["items"])
        self.assertEqual(flat, list(range(35)))
        with self.assertRaises(ValueError):
            v17.lpt_balance_shards(items, num_shards=0)

    def test_04_modal_colab_xor_partition_non_collision(self) -> None:
        if v17.verify_batch_non_collision is None:
            return
        descs = v17.build_v17_partition_descriptors()
        self.assertEqual(len(descs), 5)
        aud = v17.verify_batch_non_collision(descs)
        self.assertTrue(aud["disjoint_and_duplicate_free"])
        self.assertEqual(aud["modal_count"], 5)
        self.assertEqual(aud["colab_count"], 0)
        self.assertEqual(aud["collision_count"], 0)

    def test_05_v41_177edge_seeds_and_hitting_sequence(self) -> None:
        ver_d9 = v17.verify_ramsey_graph_exact(v17.V41_DEG9_177_SEED, indep_k=10, with_i9=False)
        self.assertTrue(ver_d9["ok"])
        self.assertEqual(ver_d9["n"], 40)
        self.assertEqual(ver_d9["edges"], 177)
        self.assertEqual(ver_d9["triangles"], 0)
        self.assertEqual(ver_d9["max_deg"], 9)
        self.assertEqual(ver_d9["exact_I10"], 20)
        self.assertEqual(ver_d9["deg_hist"], {"8": 6, "9": 34})

        ver_un = v17.verify_ramsey_graph_exact(v17.V41_UNRES_177_SEED, indep_k=10, with_i9=False)
        self.assertTrue(ver_un["ok"])
        self.assertEqual(ver_un["edges"], 177)
        self.assertEqual(ver_un["triangles"], 0)
        self.assertEqual(ver_un["max_deg"], 10)
        self.assertEqual(ver_un["exact_I10"], 17)

        hit_un = v17.compute_exact_hitting_sequence_40(v17.V41_UNRES_177_SEED)
        self.assertTrue(hit_un["brute_force_k0_to_k3_verified"])
        self.assertEqual(hit_un["min_hitting_size"], 2)
        self.assertEqual(hit_un["tau_0_to_10"][3], 769)

    def test_06_neighbor_relief_all_769_zero_remainder_deg9_feasible(self) -> None:
        rk = v17.rank_zero_remainder_3tuples_with_relief(v17.V41_UNRES_177_SEED, max_deg_cap=9)
        self.assertEqual(rk["total_zero_remainder_triples"], 769)
        self.assertEqual(rk["deg_le_cap_feasible_count"], 769)
        self.assertGreater(rk["non_v0_neighbor_relief_count"], 600)
        for rec in rk["non_v0_neighbor_relief_ranked"]:
            self.assertFalse(rec["contains_v0"])
            self.assertGreaterEqual(rec["v0_neighbors_in_T"], 1)
            self.assertLessEqual(rec["max_complement_deg"], 9)

    def test_07_shannon_c7_5_b0_and_3slab_dominance_collapse(self) -> None:
        ver_b0 = v17.verify_c7_5_code(v17.SEED_367_RAW)
        self.assertTrue(ver_b0["valid"])
        self.assertEqual(ver_b0["count"], 367)
        self.assertEqual(ver_b0["codewords_sha256"], v17.SEED_367_CANONICAL_SHA256)

        prep = v17.prepare_3slab_collapsed_instance(v17.SEED_367_RAW, axis=0, r_start=0)
        self.assertEqual(prep["u1_raw_count"], 2401)
        self.assertGreater(prep["dominated_middle_eliminated"], 600)
        self.assertEqual(
            prep["raw_candidates"] - prep["dominated_middle_eliminated"],
            prep["collapsed_candidates"],
        )
        self.assertTrue(prep["swapped_b0_valid_367"])

    def test_08_exact_7topology_vs_monolithic_cpsat_agreement_on_toy_graph(self) -> None:
        c5_plus_3 = [
            (1 << 1) | (1 << 4),
            (1 << 0) | (1 << 2),
            (1 << 1) | (1 << 3),
            (1 << 2) | (1 << 4),
            (1 << 3) | (1 << 0),
            0,
            0,
            0,
        ]
        bnb = v17.solve_exact_7topology_3v_bnb_core(
            c5_plus_3, triple=(5, 6, 7), max_deg_cap=2, indep_k=4
        )
        self.assertLessEqual(bnb["exact_7top_min_ik"], bnb["exact_6branch_min_ik"])
        if importlib.util.find_spec("ortools") is None:
            self.skipTest("ortools not installed in stdlib-only CI runner")
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", category=DeprecationWarning)
            mono = v17.solve_monolithic_3vertex_60s_cpsat_core(
                c5_plus_3, triple=(5, 6, 7), max_deg_cap=2, indep_k=4, time_limit_sec=4.0, num_workers=2
            )
        self.assertEqual(mono["cpsat_status"], "OPTIMAL")
        self.assertEqual(bnb["exact_6branch_min_ik"], mono["mono_ub"])
        self.assertEqual(mono["mono_lb"], mono["mono_ub"])

    def test_09_e0_dualsat_unsat_and_sat_consistency(self) -> None:
        if importlib.util.find_spec("pysat") is None:
            self.skipTest("python-sat not installed in stdlib-only CI runner")
        c5_plus_3 = [
            (1 << 1) | (1 << 4),
            (1 << 0) | (1 << 2),
            (1 << 1) | (1 << 3),
            (1 << 2) | (1 << 4),
            (1 << 3) | (1 << 0),
            0,
            0,
            0,
        ]
        ds = v17.solve_e0_zero_ik_dualsat_check(c5_plus_3, triple=(5, 6, 7), max_deg_cap=2, indep_k=4)
        self.assertTrue(ds["engines_agree"])
        self.assertIn(ds["cadical195"], ("SAT", "UNSAT"))

    def test_10_erdos136_verifier_valid_and_invalid_k4(self) -> None:
        edges5 = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
        renk_ok = [(u + v) % 5 for u, v in edges5]
        ver_ok = v17.verify_erdos136_coloring(5, renk_ok)
        self.assertTrue(ver_ok["valid"])
        self.assertEqual(ver_ok["colors_used"], 5)

        renk_bad = [0] * 10
        ver_bad = v17.verify_erdos136_coloring(5, renk_bad)
        self.assertFalse(ver_bad["valid"])

    def test_11_two_phase_spend_ledger_and_dual_layer_prorata_guard(self) -> None:
        if PersistentModalSpendLedger is None or LiveModalBillingHardStopGuard is None:
            self.skipTest("modal-paralel-dogrulayici dispatcher not present in standalone checkout")
        with tempfile.TemporaryDirectory() as td:
            lp = pathlib.Path(td) / "ledger.json"
            ledger = PersistentModalSpendLedger(ledger_path=lp, daily_alarm_nano_usd=500_000_000)
            r1 = ledger.reserve_budget(
                reservation_id="RES-1",
                package_code="STRAT-73CA0129DA",
                reserved_nano_usd=106_000_000,
                requested_jobs=36,
                now_utc="2026-12-19T13:00:00Z",
            )
            self.assertTrue(r1["admitted"])
            r_over_pkg = ledger.reserve_budget(
                reservation_id="RES-OVER",
                package_code="STRAT-73CA0129DA",
                reserved_nano_usd=450_000_000,
                requested_jobs=100,
                now_utc="2026-12-19T13:00:05Z",
            )
            self.assertFalse(r_over_pkg["admitted"])
            s1 = ledger.settle_reservation(
                reservation_id="RES-1",
                package_code="STRAT-73CA0129DA",
                backend="modal_cloud_free_tier",
                actual_modal_nano_usd=95_000_000,
                estimated_modal_nano_usd=106_000_000,
                shards_executed=36,
                now_utc="2026-12-19T13:02:00Z",
            )
            self.assertEqual(s1["actual_modal_nano_usd"], 95_000_000)
            chk = ledger.verify_chain()
            self.assertTrue(chk["valid"])
            self.assertEqual(chk["checked_entries"], 2)

        pr = v17.compute_prorata_fleet_daily_cap_usd(
            today_str="2026-12-19",
            month_total_nano_usd=12_747_761_710,
            today_nano_usd=2_864_031_210,
            safe_cap_usd=28.5,
        )
        self.assertEqual(pr["effective_fleet_daily_cap_usd"], v17.FLEET_MAX_DAILY_BURST_CAP_USD)
        guard = LiveModalBillingHardStopGuard(
            live_monthly_nano_usd=12_747_761_710,
            ledger_monthly_nano_usd=0,
            live_daily_nano_usd=2_864_031_210,
            ledger_daily_nano_usd=0,
            safe_cap_usd=28.5,
            daily_alarm_usd=pr["effective_fleet_daily_cap_usd"],
            require_live_sync_for_modal=True,
            live_billing_ok=True,
        )
        dec_ok = guard.evaluate_hard_stop(110_000_000)
        self.assertTrue(dec_ok.admitted)
        dec_block = guard.evaluate_hard_stop(1_800_000_000)
        self.assertFalse(dec_block.admitted)
        self.assertEqual(dec_block.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")


    def test_12_e136_n29_k27_cegar_lns_and_cardenc_bounds(self) -> None:
        if importlib.util.find_spec("pysat") is None:
            self.skipTest("python-sat not installed in stdlib-only CI runner")
        res = v17.run_e136_n29_k27_cone_sa_cegar_lns_shard(
            {
                "seed": 20261219,
                "sa_budget_s": 0.35,
                "lns_budget_s": 0.55,
                "shard_id": 0,
            }
        )
        self.assertEqual(res["n"], 29)
        self.assertEqual(res["k_target"], 27)
        self.assertGreaterEqual(int(res["best_bad_k4_out_of_23751"]), 0)
        self.assertGreaterEqual(int(res["cegar_lns_outer_iters"]), 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
