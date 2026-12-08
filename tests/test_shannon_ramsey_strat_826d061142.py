import hashlib
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data" / "verified_witnesses"
NB_PATH = ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v24_strat_826d061142.ipynb"
SHANNON_JSON = DATA_DIR / "strat_826d061142_shannon_c7_5_v24_colab_live.json"
RAMSEY_JSON = DATA_DIR / "strat_826d061142_ramsey_r3_10_v24_colab_live.json"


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


class TestShannonRamseyStrat826D061142(unittest.TestCase):
    def test_01_sha256_receipts_match_disk(self):
        for jp in (SHANNON_JSON, RAMSEY_JSON):
            self.assertTrue(jp.exists(), f"Missing {jp}")
            sp = pathlib.Path(str(jp) + ".sha256")
            self.assertTrue(sp.exists(), f"Missing {sp}")
            expected = sp.read_text().strip().split()[0]
            actual = hashlib.sha256(jp.read_bytes()).hexdigest()
            self.assertEqual(expected, actual)

    def test_02_notebook_valid_nbformat4(self):
        self.assertTrue(NB_PATH.exists())
        nb = json.loads(NB_PATH.read_text())
        self.assertEqual(nb["nbformat"], 4)
        self.assertGreaterEqual(len(nb["cells"]), 4)

    def test_03_shannon_c7_5_independent_verification(self):
        data = json.loads(SHANNON_JSON.read_text())
        self.assertEqual(data["paket"], "STRAT-826D061142")
        self.assertEqual(data["target_status"], "DOGRULANMADI")
        self.assertEqual(data["colab_telemetry"]["exit_code"], 0)
        self.assertEqual(data["colab_telemetry"]["active_sessions_after"], 0)
        self.assertEqual(data["stage3_large_hole_cpsat"]["infeasible_368_holes"], 48)
        self.assertEqual(data["stage3_large_hole_cpsat"]["timeout_holes"], 0)

        cw = data["best_witness"]["codewords"]
        self.assertEqual(len(cw), 367)
        # Pairwise conflict check
        for i in range(len(cw)):
            a = cw[i]
            for j in range(i + 1, len(cw)):
                b = cw[j]
                adj = all(min(abs(a[k] - b[k]), 7 - abs(a[k] - b[k])) <= 1 for k in range(5))
                self.assertFalse(adj, f"Conflict between {a} and {b}")
        # Full 16,807 32-clique check
        in_set = bytearray(16807)
        for c in cw:
            v = (((c[0]*7 + c[1])*7 + c[2])*7 + c[3])*7 + c[4]
            in_set[v] = 1
        for c0 in range(7):
            for c1 in range(7):
                for c2 in range(7):
                    for c3 in range(7):
                        for c4 in range(7):
                            cnt = 0
                            for m in range(32):
                                v = (((( (c0 + (m & 1)) % 7 )*7 + ((c1 + ((m >> 1) & 1)) % 7))*7 +
                                       ((c2 + ((m >> 2) & 1)) % 7))*7 + ((c3 + ((m >> 3) & 1)) % 7))*7 + ((c4 + ((m >> 4) & 1)) % 7)
                                cnt += in_set[v]
                            self.assertLessEqual(cnt, 1)

    def test_04_ramsey_r3_10_40_new_deg9_i10_20_record(self):
        data = json.loads(RAMSEY_JSON.read_text())
        self.assertEqual(data["paket"], "STRAT-826D061142")
        self.assertEqual(data["target_status"], "DOGRULANMADI")
        self.assertTrue(data["stage1_cpp_dual_seed"]["self_test_100_passed"])
        self.assertTrue(data["improved_over_v22_deg9_21"])
        self.assertEqual(data["colab_telemetry"]["exit_code"], 0)
        self.assertEqual(data["colab_telemetry"]["active_sessions_after"], 0)

        w = data["best_deg9_witness"]
        adj = w["adj_masks"]
        self.assertEqual(len(adj), 40)
        for i in range(40):
            self.assertEqual((adj[i] >> i) & 1, 0)
            for j in range(i + 1, 40):
                self.assertEqual((adj[i] >> j) & 1, (adj[j] >> i) & 1)
        degs = [m.bit_count() for m in adj]
        self.assertEqual(sum(degs) // 2, 176)
        self.assertGreaterEqual(min(degs), 4)
        self.assertLessEqual(max(degs), 9)
        self.assertEqual(_independent_count_triangles(adj), 0)
        self.assertEqual(_independent_count_i10(adj), 20)
        self.assertEqual(
            hashlib.sha256(json.dumps(adj, separators=(",", ":")).encode()).hexdigest(),
            w["sha256"],
        )

    def test_05_ramsey_r3_10_40_unrestricted_i10_17_verified(self):
        data = json.loads(RAMSEY_JSON.read_text())
        w = data["best_unrestricted_witness"]
        adj = w["adj_masks"]
        self.assertEqual(len(adj), 40)
        self.assertEqual(_independent_count_triangles(adj), 0)
        self.assertEqual(_independent_count_i10(adj), 17)


if __name__ == "__main__":
    unittest.main()
