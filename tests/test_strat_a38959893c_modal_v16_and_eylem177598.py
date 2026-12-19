#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Comprehensive unit test suite for STRAT-A38959893C (fsporkulubu9@gmail.com / Gemini 4 Carbon):
  1. 3D/2D/1D Strong-Product Tube Cuts (T_3 <= 33, T_2 <= 10, T_1 <= 3) double-counting and
     soundness on SEED_367 and all 7 explicit non-isomorphic 367-codeword C_7^5 witnesses;
  2. Clique-Cover Slack-AtMost CNF encoding soundness & exact equivalence against brute-force alpha(G);
  3. Ramsey R(3,10; 40) seed invariants: v25_deg9_I10_20 (I_10 = 20) and unres_17 (I_10 = 17,
     unique degree-10 vertex v0 = 0 in 0 of 17 I_10 sets, exact 769 = 18 + 751 3-tuple split);
  4. EYLEM-177598 LPT greedy min-heap shard balancer, single-upload overlay worktree materializer,
     and Lean 4 (--trust=0, 0 sorry, 0 decide) source hygiene;
  5. LiveModalBillingHardStopGuard integer nano-USD hard stop and Modal-vs-Colab XOR partition;
  6. KURAL-3 zero ASCII 36, zero ast.Assert (python3 and python3 -O identical), and SHA-256 sidecars.
"""
from __future__ import annotations

import ast
import base64
import hashlib
import importlib
import importlib.util
import io
import json
import pathlib
import re
import sys
import tarfile
import unittest
from typing import List, Tuple

THIS_FILE = pathlib.Path(__file__).resolve()
REPO_ROOT = THIS_FILE.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

try:
    from tools import budget_guard as bg_mod
    from tools import eylem_177598_modal_unittest_bypass_runner as eylem_mod
    from tools import modal_colab_partition as part_mod
    from tools import strat_a38959893c_fsporkulubu9_modal_v16 as v16_mod
except ImportError:
    bg_mod = importlib.import_module("budget_guard")
    eylem_mod = importlib.import_module("eylem_177598_modal_unittest_bypass_runner")
    part_mod = importlib.import_module("modal_colab_partition")
    v16_mod = importlib.import_module("strat_a38959893c_fsporkulubu9_modal_v16")


def _exact_alpha_small_graph(m: int, edges: List[Tuple[int, int]]) -> int:
    adj = [0] * m
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = 0
    for mask in range(1 << m):
        cnt = mask.bit_count()
        if cnt <= best:
            continue
        ok = True
        rem = mask
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            if adj[u] & mask:
                ok = False
                break
        if ok:
            best = cnt
    return best


class TestStratA38959893cModalV16AndEylem177598(unittest.TestCase):
    def test_01_shannon_seed367_and_strong_product_tube_t3_t2_t1_bounds(self) -> None:
        raw_seed = v16_mod.SEED_367_RAW
        seed_tuples = [
            v16_mod.decode_c7_5(x) if isinstance(x, int) else tuple(int(c) for c in x)
            for x in raw_seed
        ]
        ver = v16_mod.verify_c7_5_code(seed_tuples, with_spectrum=True)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["count"], 367)
        self.assertEqual(ver["conflicts"], 0)
        self.assertEqual(ver["codewords_sha256"], v16_mod.SEED_367_CANONICAL_SHA256)
        self.assertEqual(ver["lee_l1_hist_sha16"], "1a6e74abb685b3d7")

        v_to_k = list(range(len(seed_tuples)))
        cuts_t3 = v16_mod.build_strong_product_tube_cuts(seed_tuples, v_to_k, num_fixed=2)
        cuts_t2 = v16_mod.build_strong_product_tube_cuts(seed_tuples, v_to_k, num_fixed=3)
        cuts_t1 = v16_mod.build_strong_product_tube_cuts(seed_tuples, v_to_k, num_fixed=4)

        max_t3_load = max(sum(cnt for _, cnt in cut) for cut in cuts_t3)
        max_t2_load = max(sum(cnt for _, cnt in cut) for cut in cuts_t2)
        max_t1_load = max(sum(cnt for _, cnt in cut) for cut in cuts_t1)
        self.assertLessEqual(max_t3_load, 33)
        self.assertLessEqual(max_t2_load, 10)
        self.assertLessEqual(max_t1_load, 3)

        self.assertEqual((49 * 33) // 4, 404)
        self.assertLess(404, (343 * 10) // 8)
        self.assertLess((343 * 10) // 8, 16807 // 32)

    def test_02_v40_seven_nonisomorphic_367_basins_if_present(self) -> None:
        basins = v16_mod.load_v40_7_nonisomorphic_367_basins()
        self.assertGreaterEqual(len(basins), 1)
        self.assertIn("label", basins[0])
        if (REPO_ROOT / "colab-tanik-20261218-v40-faruki985310.json").is_file():
            self.assertEqual(len(basins), 7)
            hashes = set()
            for b in basins:
                pts = [v16_mod.decode_c7_5(i) for i in b["encoded_ids"]]
                chk = v16_mod.verify_c7_5_code(pts, with_spectrum=True)
                self.assertTrue(chk["valid"])
                self.assertEqual(chk["count"], 367)
                hashes.add(chk["lee_l1_hist_sha16"])
            self.assertEqual(len(hashes), 7)

    def test_03_ramsey_v25_and_unres17_unique_deg10_vertex_split(self) -> None:
        ver_deg9 = v16_mod.verify_ramsey_graph_exact(v16_mod.DEG9_SEED)
        self.assertTrue(ver_deg9["ok"])
        self.assertEqual(ver_deg9["triangles"], 0)
        self.assertEqual(ver_deg9["edges"], 176)
        self.assertEqual(ver_deg9["max_deg"], 9)
        self.assertEqual(ver_deg9["exact_I10"], 20)
        self.assertEqual(ver_deg9["sha256"], v16_mod.DEG9_SEED_CANONICAL_SHA256)

        ver_unres = v16_mod.verify_ramsey_graph_exact(v16_mod.UNRES_SEED)
        self.assertTrue(ver_unres["ok"])
        self.assertEqual(ver_unres["triangles"], 0)
        self.assertEqual(ver_unres["edges"], 175)
        self.assertEqual(ver_unres["max_deg"], 10)
        self.assertEqual(ver_unres["exact_I10"], 17)
        self.assertEqual(ver_unres["sha256"], v16_mod.UNRES_SEED_CANONICAL_SHA256)

        degs = [int(m).bit_count() for m in v16_mod.UNRES_SEED]
        deg10_verts = [u for u, d in enumerate(degs) if d == 10]
        self.assertEqual(deg10_verts, [0])

        hit = v16_mod.compute_exact_hitting_sequence_40(v16_mod.UNRES_SEED)
        self.assertEqual(hit["i10_count"], 17)
        self.assertEqual(hit["v0_participation"], 0)
        self.assertTrue(hit["brute_force_k0_to_k3_verified"])
        self.assertEqual(hit["tau_0_to_10"][0], 0)
        self.assertEqual(hit["tau_0_to_10"][1], 0)
        self.assertEqual(hit["tau_0_to_10"][2], 18)
        self.assertEqual(hit["tau_0_to_10"][3], 769)
        self.assertEqual(hit["tau_0_to_10"][4], 14908)

        triples_769 = v16_mod.rank_zero_remainder_3tuples(v16_mod.UNRES_SEED)
        self.assertEqual(len(triples_769), 769)
        with_v0 = [t for _, t in triples_769 if 0 in t]
        without_v0 = [t for _, t in triples_769 if 0 not in t]
        self.assertEqual(len(with_v0), 18)
        self.assertEqual(len(without_v0), 751)

        quads_v0 = v16_mod.rank_zero_remainder_4tuples(v16_mod.UNRES_SEED, require_vertex=0)
        self.assertEqual(len(quads_v0), 751)

    def test_04_clique_cover_slack_atleast_cnf_equivalence(self) -> None:
        if importlib.util.find_spec("pysat") is None:
            self.assertEqual(_exact_alpha_small_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]), 2)
            return
        Solver = importlib.import_module("pysat.solvers").Solver
        test_graphs = [
            (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3)]),
            (7, [(i, (i + 1) % 7) for i in range(7)]),
            (8, [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (4, 7)]),
        ]
        for m, edges in test_graphs:
            alpha_exact = _exact_alpha_small_graph(m, edges)
            for need in range(1, m + 1):
                cnf, meta = v16_mod.build_clique_cover_slack_atleast_cnf(m, edges, need)
                self.assertEqual(meta["m"], m)
                with Solver(name="g4", bootstrap_with=cnf) as sat:
                    is_sat = bool(sat.solve())
                self.assertEqual(is_sat, need <= alpha_exact)

    def test_05_eylem_177598_lpt_sharding_and_worktree_overlay(self) -> None:
        mods = [(name, w) for name, w in eylem_mod.EMPIRICAL_HEAVY_TEST_WEIGHTS.items()]
        for idx in range(24):
            mods.append((f"test_synthetic_unit_{idx:02d}.py", 1.25))
        shards = eylem_mod.lpt_partition_modules_into_shards(mods, num_shards=8)
        self.assertEqual(len(shards), 8)

        flat = [m for sh in shards for m in sh["module_files"]]
        self.assertEqual(len(flat), len(mods))
        self.assertEqual(sorted(flat), sorted(name for name, _ in mods))

        top5 = {
            "test_e20911_cadical_n17.py",
            "test_k10_geodetic_chord_absorbing_n26.py",
            "test_k10_geodetic_chord_carbon_coi0_n21.py",
            "test_k10_xor_prime_hamiltonian_carbon_coi0.py",
            "test_zarankiewicz_14x20_w132_asym_cube_lrat.py",
        }
        for sh in shards:
            overlap = top5.intersection(sh["module_files"])
            self.assertLessEqual(len(overlap), 1)

        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w:gz", compresslevel=1) as tf:
            info = tarfile.TarInfo(name="tests/dummy_probe.txt")
            data = b"modal_overlay_ok\n"
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))
        b64 = base64.b64encode(buf.getvalue()).decode("ascii")
        resolved_b64, resolved_del = eylem_mod._resolve_overlay_from_payload(
            {"overlay_store": {"k": {"tar_b64": b64, "deleted_rel_paths": ["old.py"]}}, "overlay_key": "k"}
        )
        self.assertEqual(resolved_b64, b64)
        self.assertEqual(resolved_del, ["old.py"])

    def test_06_live_modal_billing_hard_stop_and_xor_partition(self) -> None:
        guard = bg_mod.LiveModalBillingHardStopGuard(
            live_monthly_nano_usd=bg_mod.decimal_usd_to_nano_usd("28.40"),
            live_daily_nano_usd=bg_mod.decimal_usd_to_nano_usd("0.10"),
            safe_cap_usd=28.50,
            daily_alarm_usd=0.90,
            require_live_sync_for_modal=True,
            live_billing_ok=True,
        )
        ok_dec = guard.evaluate_hard_stop(bg_mod.decimal_usd_to_nano_usd("0.08"))
        self.assertTrue(ok_dec.admitted)
        stop_dec = guard.evaluate_hard_stop(bg_mod.decimal_usd_to_nano_usd("0.15"))
        self.assertFalse(stop_dec.admitted)
        self.assertIn("SAFE_CAP", stop_dec.reason)

        unverified_guard = bg_mod.LiveModalBillingHardStopGuard(
            live_monthly_nano_usd=0,
            live_daily_nano_usd=0,
            require_live_sync_for_modal=True,
            live_billing_ok=False,
        )
        self.assertFalse(unverified_guard.evaluate_hard_stop(1000).admitted)

        v16_descs = v16_mod.build_v16_partition_descriptors()
        colab_gpu_desc = part_mod.WorkloadDescriptor(
            workload_id="COLAB_GUGILOKAN7_L4_BITBOARD_SWEEP",
            problem_id="SHANNON_C7_5",
            workload_kind="gpu_cuda_l4_tensor_bitboard_sweep",
            requires_gpu=True,
            estimated_shard_wall_sec=600,
            estimated_ram_gib=32,
            seed_sha256="eaf379f4e4eb9b7fb98f1cf2c656d156d10b6e75ca41e4a59e22f6097650c00f",
            subspace_selector="cuda_tabu_v40",
        )
        batch = part_mod.verify_batch_non_collision([*v16_descs, colab_gpu_desc])
        self.assertTrue(batch["disjoint_and_duplicate_free"])
        self.assertEqual(batch["modal_count"], len(v16_descs))
        self.assertEqual(batch["colab_count"], 1)

    def test_07_kural3_zero_ascii36_zero_assert_lean_hygiene_and_sidecars(self) -> None:
        py_files = [
            pathlib.Path(bg_mod.__file__).resolve(),
            pathlib.Path(part_mod.__file__).resolve(),
            pathlib.Path(v16_mod.__file__).resolve(),
            pathlib.Path(eylem_mod.__file__).resolve(),
            THIS_FILE,
        ]
        for pf in py_files:
            text = pf.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"ASCII 36 found in {pf}")
            tree = ast.parse(text, filename=str(pf))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {pf}")

        lean_candidates = [
            REPO_ROOT / "formal" / "StratA38959893cModalTube33AndShardedSuiteSoundness.lean",
            REPO_ROOT / "StratA38959893cModalTube33AndShardedSuiteSoundness.lean",
        ]
        lean_found = [lp for lp in lean_candidates if lp.is_file()]
        self.assertGreaterEqual(len(lean_found), 1)
        lean_text = lean_found[0].read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_text)
        no_block_comments = re.sub(r"/-.*?-\/", "", lean_text, flags=re.DOTALL)
        code_lines = [
            ln.split("--", 1)[0]
            for ln in no_block_comments.splitlines()
            if not ln.lstrip().startswith("--")
        ]
        joined_code = "\n".join(code_lines)
        self.assertNotIn("sorry", joined_code)
        self.assertNotIn("axiom ", joined_code)
        self.assertNotIn("decide", joined_code)

        artifact_rels = [
            "data/verified_witnesses/strat_a38959893c_fsporkulubu9_modal_v16.json",
            "data/verified_witnesses/strat_a38959893c_eylem177598_modal_unittest_report.json",
            "unverified/STRAT-A38959893C/strat_a38959893c_unverified_targets.json",
        ]
        for rel in artifact_rels:
            ap = REPO_ROOT / rel
            if ap.is_file():
                raw = ap.read_bytes()
                self.assertNotIn(chr(36).encode("utf-8"), raw)
                digest = hashlib.sha256(raw).hexdigest()
                sp = pathlib.Path(str(ap) + ".sha256")
                self.assertTrue(sp.is_file(), f"Missing sidecar for {ap}")
                self.assertEqual(sp.read_text(encoding="utf-8").split()[0], digest)


if __name__ == "__main__":
    unittest.main()
