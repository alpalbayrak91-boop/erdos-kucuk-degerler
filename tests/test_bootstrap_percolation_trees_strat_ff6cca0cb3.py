import json
import pathlib
import re
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import bootstrap_percolation_trees_modal_n19_20 as mod


class TestBootstrapPercolationStratFF6CCA0CB3(unittest.TestCase):
    def test_verify_all_38_extremal_witnesses_n13_20(self) -> None:
        json_path = REPO_ROOT / "data" / "bootstrap_percolation_trees_strat_ff6cca0cb3_n13_20.json"
        self.assertTrue(json_path.is_file(), f"Missing {json_path}")
        summary = mod.verify_witness_json(str(json_path))
        self.assertEqual(summary["rows"], 8)
        self.assertEqual(summary["verified_extremal_witnesses"], 38)
        data = json.loads(json_path.read_text(encoding="utf-8"))
        by_n = {r["n"]: r for r in data["rows"]}
        self.assertEqual(by_n[19]["num_trees_A000055"], 317955)
        self.assertEqual(by_n[19]["max_M"], 9)
        self.assertEqual(by_n[19]["extremal_tree_count_E"], 1)
        self.assertEqual(by_n[19]["sum_M"], 1062875)
        self.assertEqual(by_n[20]["num_trees_A000055"], 823065)
        self.assertEqual(by_n[20]["max_M"], 9)
        self.assertEqual(by_n[20]["extremal_tree_count_E"], 10)
        self.assertEqual(by_n[20]["sum_M"], 2822185)

    def test_dp_equals_bruteforce_on_odd_centipedes(self) -> None:
        # Odd extremal tree on n = 2k+1 vertices: spine 0..k-1 with 2 leaves on 0 and 1 leaf on 1..k-1
        for n in (5, 7, 9, 11, 13):
            k = (n - 1) // 2
            edges = [[i, i + 1] for i in range(k - 1)]
            nxt = k
            for i in range(k):
                cnt = 2 if i == 0 else 1
                for _ in range(cnt):
                    edges.append([i, nxt])
                    nxt += 1
            self.assertEqual(nxt, n)
            dp_t, dp_seed, _ = mod.solve_dp_with_witness(n, edges)
            bf_t, bf_seed, _ = mod.solve_bruteforce_internal(n, edges)
            self.assertEqual(dp_t, k)
            self.assertEqual(bf_t, k)
            ok1, t1, _ = mod.simulate_bootstrap(n, edges, dp_seed)
            ok2, t2, _ = mod.simulate_bootstrap(n, edges, bf_seed)
            self.assertTrue(ok1 and ok2)
            self.assertEqual(t1, k)
            self.assertEqual(t2, k)

    def test_modal_preflight_and_budget_guard(self) -> None:
        pref = mod.check_modal_preflight(home_dir="/nonexistent_dir_xyz", environ={})
        self.assertFalse(pref["ready"])
        self.assertEqual(pref["status"], "ALP_GEREKLI")
        est = mod.estimate_modal_cost_nano_usd(cpu_cores=2.0, ram_gib=2.0, wall_sec=20.0)
        self.assertGreater(est, 0)
        self.assertLess(est, mod.MODAL_SAFE_CAP_NANO_USD)

    def test_lean_file_clean_no_sorry_no_native_decide(self) -> None:
        lean_path = REPO_ROOT / "formal" / "BootstrapPercolationTreesConstructiveDP.lean"
        self.assertTrue(lean_path.is_file(), f"Missing {lean_path}")
        txt = lean_path.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        code_only = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        self.assertIsNone(re.search(r"\bsorry\b", code_only))
        self.assertIsNone(re.search(r"\bnative_decide\b", code_only))
        self.assertIn("theorem dp_eq_bruteforce_all_trees", code_only)
        self.assertIn("theorem dp_eq_bruteforce_ge13", code_only)
        self.assertIn("theorem dpWitness_achieves_bruteforce", code_only)


if __name__ == "__main__":
    unittest.main()
