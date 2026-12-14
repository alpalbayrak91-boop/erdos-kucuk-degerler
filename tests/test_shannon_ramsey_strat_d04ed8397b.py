import hashlib
import json
import pathlib
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data" / "verified_witnesses"
NB_PATH = ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v27_strat_d04ed8397b.ipynb"
VERIFIER = ROOT / "tools" / "verify_shannon_ramsey_strat_d04ed8397b.py"
SHANNON_JSON = DATA_DIR / "strat_d04ed8397b_shannon_c7_5_v27_colab_live.json"
RAMSEY_JSON = DATA_DIR / "strat_d04ed8397b_ramsey_r3_10_v27_colab_live.json"


def _independent_count_i10(adj_masks):
    n = len(adj_masks)
    all_mask = (1 << n) - 1
    non_adj = [((~adj_masks[i]) & all_mask) & ~(1 << i) for i in range(n)]
    total = 0

    def dfs(cand, k):
        nonlocal total
        if k == 0:
            total += 1
            return
        if cand.bit_count() < k:
            return
        m = cand
        while m:
            if m.bit_count() < k:
                break
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            dfs(m & non_adj[v], k - 1)

    dfs(all_mask, 10)
    return total


def _independent_count_triangles(adj_masks):
    n = len(adj_masks)
    tri = 0
    for i in range(n):
        mi = adj_masks[i]
        for j in range(i + 1, n):
            if (mi >> j) & 1:
                tri += ((mi & adj_masks[j]) >> (j + 1)).bit_count()
    return tri


class TestShannonRamseyStratD04ED8397B(unittest.TestCase):
    def test_01_sha256_receipts_match_disk(self):
        for jp in (SHANNON_JSON, RAMSEY_JSON):
            self.assertTrue(jp.exists(), f"Missing {jp}")
            sp = pathlib.Path(str(jp) + ".sha256")
            self.assertTrue(sp.exists(), f"Missing {sp}")
            expected = sp.read_text(encoding="utf-8").strip().split()[0]
            actual = hashlib.sha256(jp.read_bytes()).hexdigest()
            self.assertEqual(expected, actual)

    def test_02_notebook_valid_nbformat4(self):
        self.assertTrue(NB_PATH.exists())
        nb = json.loads(NB_PATH.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 4)

    def test_03_shannon_c7_5_v27_independent_verification(self):
        data = json.loads(SHANNON_JSON.read_text(encoding="utf-8"))
        self.assertEqual(data["paket"], "STRAT-D04ED8397B")
        self.assertEqual(data["colab_telemetry"]["exit_code"], 0)
        self.assertIn(data["colab_telemetry"]["active_sessions_after"], (0, None))
        self.assertEqual(data["colab_telemetry"]["external_spend_usd"], 0.0)
        self.assertGreater(data["stage2a_3x4_corridor_prism_cpsat"]["corridor_prisms_tested"], 0)
        self.assertGreater(data["stage2b_nonlinear_surface_leeball_cpsat"]["nonlinear_holes_tested"], 0)

        cw = data["best_witness"]["codewords"]
        self.assertGreaterEqual(len(cw), 367)
        for i in range(len(cw)):
            a = cw[i]
            for j in range(i + 1, len(cw)):
                b = cw[j]
                adj = all(min(abs(a[k] - b[k]), 7 - abs(a[k] - b[k])) <= 1 for k in range(5))
                self.assertFalse(adj, f"Conflict between {a} and {b}")

        in_set = bytearray(16807)
        for c in cw:
            v = (((c[0] * 7 + c[1]) * 7 + c[2]) * 7 + c[3]) * 7 + c[4]
            in_set[v] = 1
        for c0 in range(7):
            for c1 in range(7):
                for c2 in range(7):
                    for c3 in range(7):
                        for c4 in range(7):
                            cnt = 0
                            for m in range(32):
                                v = (
                                    ((((c0 + (m & 1)) % 7) * 7 + ((c1 + ((m >> 1) & 1)) % 7)) * 7
                                     + ((c2 + ((m >> 2) & 1)) % 7)) * 7
                                    + ((c3 + ((m >> 3) & 1)) % 7)
                                ) * 7 + ((c4 + ((m >> 4) & 1)) % 7)
                                cnt += in_set[v]
                            self.assertLessEqual(cnt, 1)

    def test_04_ramsey_r3_10_40_v27_independent_verification(self):
        data = json.loads(RAMSEY_JSON.read_text(encoding="utf-8"))
        self.assertEqual(data["paket"], "STRAT-D04ED8397B")
        self.assertTrue(data["stage1_cpp_parallel_tempering"]["self_test_100_i10_i9_passed"])
        self.assertEqual(data["colab_telemetry"]["exit_code"], 0)
        self.assertIn(data["colab_telemetry"]["active_sessions_after"], (0, None))
        self.assertEqual(data["colab_telemetry"]["external_spend_usd"], 0.0)

        w9 = data["best_deg9_witness"]
        adj9 = w9["adj_masks"]
        self.assertEqual(len(adj9), 40)
        degs9 = [m.bit_count() for m in adj9]
        self.assertGreaterEqual(min(degs9), 4)
        self.assertLessEqual(max(degs9), 9)
        self.assertEqual(_independent_count_triangles(adj9), 0)
        self.assertEqual(_independent_count_i10(adj9), w9["exact_I10"])
        self.assertLessEqual(w9["exact_I10"], 20)
        self.assertEqual(
            hashlib.sha256(json.dumps(adj9, separators=(",", ":")).encode()).hexdigest(),
            w9["sha256"],
        )

        wa = data["best_unrestricted_witness"]
        adja = wa["adj_masks"]
        self.assertEqual(_independent_count_triangles(adja), 0)
        self.assertEqual(_independent_count_i10(adja), wa["exact_I10"])
        self.assertLessEqual(wa["exact_I10"], 17)

    def test_05_standalone_verifier_cli_passes(self):
        proc = subprocess.run(
            [sys.executable, str(VERIFIER), "--self-test", "--verify"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("SELF_TEST_3_OF_3_OK", proc.stdout)
        self.assertIn('"all_checks_passed": true', proc.stdout)


if __name__ == "__main__":
    unittest.main()
