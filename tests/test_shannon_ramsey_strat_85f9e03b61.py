import json
import pathlib
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
DATA = ROOT / "data" / "verified_witnesses"
COLAB = ROOT / "colab"

sys.path.insert(0, str(TOOLS))
import verify_shannon_ramsey_strat_85f9e03b61 as ver  # noqa: E402


class TestShannonRamseyStrat85F9E03B61(unittest.TestCase):
    def test_01_verifier_self_tests(self):
        self.assertTrue(ver.run_self_tests())

    def test_02_colab_notebooks_valid_nbformat_v4(self):
        for nb_name in ("shannon_c7_5.ipynb", "ramsey_r3_10.ipynb"):
            nb_path = COLAB / nb_name
            self.assertTrue(nb_path.exists(), f"Missing notebook {nb_path}")
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb.get("nbformat"), 4)
            cells = nb.get("cells", [])
            self.assertGreaterEqual(len(cells), 4)
            code_cells = [c for c in cells if c.get("cell_type") == "code"]
            self.assertGreaterEqual(len(code_cells), 2)
            full_src = "\n".join("".join(c.get("source", [])) for c in code_cells)
            self.assertIn("ortools", full_src)

    def test_03_shannon_v28_live_witness_and_receipt(self):
        sh_path = DATA / "strat_85f9e03b61_shannon_c7_5_v28_colab_live.json"
        ok_sha, msg = ver.check_sha256_receipt(sh_path)
        self.assertTrue(ok_sha, msg)
        data = json.loads(sh_path.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-85F9E03B61")
        self.assertEqual(data["version"], "v28")
        self.assertFalse(data["smoke_mode"])
        self.assertEqual(data["colab_telemetry"]["exit_code"], 0)
        self.assertEqual(data["colab_telemetry"]["active_sessions_after"], 0)
        v = ver.verify_shannon_independent(data["best_witness_codewords"])
        self.assertTrue(v["ok"])
        self.assertGreaterEqual(v["size"], 367)
        self.assertEqual(v["conflicts"], 0)
        self.assertEqual(v["clique_violations"], 0)
        self.assertEqual(v["codewords_sha256"], data["best_witness_verification"]["codewords_sha256"])

    def test_04_ramsey_v28_live_witness_and_receipt(self):
        rm_path = DATA / "strat_85f9e03b61_ramsey_r3_10_v28_colab_live.json"
        ok_sha, msg = ver.check_sha256_receipt(rm_path)
        self.assertTrue(ok_sha, msg)
        data = json.loads(rm_path.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-85F9E03B61")
        self.assertEqual(data["version"], "v28")
        self.assertFalse(data["smoke_mode"])
        self.assertEqual(data["colab_telemetry"]["exit_code"], 0)
        self.assertEqual(data["colab_telemetry"]["active_sessions_after"], 0)
        self.assertTrue(data["stage1_bls_weighted_tabu_ruin"]["self_test_100_i10_i9_passed"])

        v_deg9 = ver.verify_ramsey_independent(data["best_deg9_adj_masks"])
        self.assertTrue(v_deg9["ok"])
        self.assertEqual(v_deg9["triangles"], 0)
        self.assertLessEqual(v_deg9["max_deg"], 9)
        self.assertEqual(v_deg9["exact_I10"], data["best_deg9_verification"]["exact_I10"])
        self.assertEqual(v_deg9["adj_sha256"], data["best_deg9_verification"]["adj_sha256"])

        v_any = ver.verify_ramsey_independent(data["best_unrestricted_adj_masks"])
        self.assertTrue(v_any["ok"])
        self.assertEqual(v_any["triangles"], 0)
        self.assertEqual(v_any["exact_I10"], data["best_unrestricted_verification"]["exact_I10"])
        self.assertEqual(v_any["adj_sha256"], data["best_unrestricted_verification"]["adj_sha256"])

        for r in data["stage2_6vertex_soft_cegar_cpsat"]["rounds"]:
            if "exact_slack_sum" in r:
                self.assertGreaterEqual(r["exact_slack_sum"], 0)
                self.assertLessEqual(r["exact_slack_sum"], r["cuts_total"])

    def test_05_cli_verifier_passes_end_to_end(self):
        proc = subprocess.run(
            [sys.executable, str(TOOLS / "verify_shannon_ramsey_strat_85f9e03b61.py"), "--self-test", "--verify"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + "\n" + proc.stderr)
        self.assertIn("SELF_TEST_3_OF_3_OK", proc.stdout)
        self.assertIn('"all_checks_passed": true', proc.stdout)


if __name__ == "__main__":
    unittest.main()
