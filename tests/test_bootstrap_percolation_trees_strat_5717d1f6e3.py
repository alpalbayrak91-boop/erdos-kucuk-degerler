import json
import pathlib
import re
import unittest

from tools.bootstrap_percolation_trees_n20_21_verifier import (
    simulate_bootstrap,
    solve_bruteforce_internal,
    solve_dp_with_witness,
    verify_witness_json,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "bootstrap_percolation_trees_strat_5717d1f6e3_n13_21.json"
LAKE_LOG = REPO_ROOT / "logs" / "strat_5717d1f6e3_lake_build.log"
LEAN_FILE = REPO_ROOT / "formal" / "bootstrap_percolation_lake" / "BootstrapPercolationLake.lean"


class TestBootstrapPercolationTreesStrat5717D1F6E3(unittest.TestCase):
    def test_verify_all_39_extremal_witnesses_n13_21(self) -> None:
        res = verify_witness_json(str(DATA_JSON))
        self.assertEqual(res["rows"], 9)
        self.assertEqual(res["verified_extremal_witnesses"], 39)

    def test_new_n20_full_bf_and_n21_dp_terms(self) -> None:
        data = json.loads(DATA_JSON.read_text(encoding="utf-8"))
        by_n = {row["n"]: row for row in data["rows"]}

        r20 = by_n[20]
        self.assertEqual(r20["num_trees_A000055"], 823065)
        self.assertEqual(r20["verification_mode"], "full_2_pow_internal_bruteforce_and_dp_witness")
        self.assertEqual(r20["total_internal_subsets_scanned"], 2294842550)
        self.assertEqual(r20["percolating_subsets_count"], 844704023)
        self.assertEqual(r20["max_M"], 9)
        self.assertEqual(r20["extremal_tree_count_E"], 10)
        self.assertEqual(r20["sum_M"], 2822185)
        self.assertEqual(r20["dp_vs_bruteforce_mismatches"], 0)

        r21 = by_n[21]
        self.assertEqual(r21["num_trees_A000055"], 2144505)
        self.assertEqual(r21["max_M"], 10)
        self.assertEqual(r21["extremal_tree_count_E"], 1)
        self.assertEqual(r21["sum_M"], 7529025)
        self.assertEqual(r21["distribution"]["1"], 646)
        self.assertEqual(r21["dp_vs_bruteforce_mismatches"], 0)
        self.assertEqual(r21["constructive_witness_errors"], 0)

    def test_bruteforce_replay_on_unique_n21_extremal_tree(self) -> None:
        data = json.loads(DATA_JSON.read_text(encoding="utf-8"))
        r21 = [row for row in data["rows"] if row["n"] == 21][0]
        w = r21["extremal_witnesses"][0]
        bf_t, bf_seed, subs = solve_bruteforce_internal(21, w["edges"])
        dp_t, dp_seed, _ = solve_dp_with_witness(21, w["edges"])
        self.assertEqual(subs, 1024)
        self.assertEqual(bf_t, 10)
        self.assertEqual(dp_t, 10)
        ok_bf, t_bf, _ = simulate_bootstrap(21, w["edges"], bf_seed)
        ok_dp, t_dp, _ = simulate_bootstrap(21, w["edges"], dp_seed)
        self.assertTrue(ok_bf and t_bf == 10)
        self.assertTrue(ok_dp and t_dp == 10)

    def test_lean_lake_build_log_and_zero_sorry(self) -> None:
        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        code_only = re.sub(r"/-.*?-\/", "", lean_src, flags=re.S)
        code_only = re.sub(r"--.*", "", code_only)
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"\bnative_decide\b")
        self.assertNotRegex(code_only, r"\bdecide\b")
        log_txt = LAKE_LOG.read_text(encoding="utf-8")
        self.assertIn("Build completed successfully (4 jobs).", log_txt)
        self.assertNotIn("sorryAx", log_txt)
        self.assertIn("BootstrapPercolationLake.dp_eq_bruteforce_all_trees", log_txt)
        self.assertIn("BootstrapPercolationLake.evalRoot_mono", log_txt)
        self.assertIn("BootstrapPercolationLake.bruteforce_le_internalCount", log_txt)


if __name__ == "__main__":
    unittest.main()
