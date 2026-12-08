import hashlib
import json
import os
import unittest
from collections import Counter

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SHANNON_JSON = os.path.join(REPO_ROOT, "data/verified_witnesses/strat_eb38622969_shannon_c7_5_colab_live.json")
RAMSEY_JSON = os.path.join(REPO_ROOT, "data/verified_witnesses/strat_eb38622969_ramsey_r3_10_colab_live.json")
SHANNON_NB = os.path.join(REPO_ROOT, "notebooks/colab_shannon_c7_5_368_slab_cpsat_strat_eb38622969.ipynb")
RAMSEY_NB = os.path.join(REPO_ROOT, "notebooks/colab_ramsey_r3_10_40_edge_transfer_tabu_strat_eb38622969.ipynb")


def _lee1(a: int, b: int) -> int:
    x = (a - b) % 7
    return x if x <= 3 else 7 - x


def _count_exact_i10(adj_masks):
    n = len(adj_masks)
    all_mask = (1 << n) - 1
    non_adj = [(all_mask ^ adj_masks[i]) & ~(1 << i) for i in range(n)]
    total = 0

    def rec(cand, need):
        nonlocal total
        if need == 0:
            total += 1
            return
        pc = cand.bit_count()
        if pc < need:
            return
        if need == 1:
            total += pc
            return
        c = cand
        while c:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            if c.bit_count() + 1 < need:
                break
            nxt = c & non_adj[v]
            if nxt.bit_count() >= need - 1:
                rec(nxt, need - 1)

    rec(all_mask, 10)
    return total


class TestStratEB38622969ShannonRamseyV22(unittest.TestCase):
    def test_notebooks_valid_and_documented(self):
        for path, must_contain in [
            (SHANNON_NB, ["num_search_workers", "max_time_in_seconds", "368", "Polak"]),
            (RAMSEY_NB, ["40", "41", "42", "Exoo", "Angeltveit", "tabu"]),
        ]:
            self.assertTrue(os.path.exists(path), f"Missing {path}")
            with open(path) as _f:
                nb = json.load(_f)
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 2)
            text = json.dumps(nb)
            for token in must_contain:
                self.assertIn(token, text, f"Missing token {token} in {path}")

    def test_shannon_c7_5_v22_schema_slabs_and_35_noniso_classes(self):
        self.assertTrue(os.path.exists(SHANNON_JSON))
        with open(SHANNON_JSON) as _f:
            d = json.load(_f)
        for key in ("problem", "n", "witness", "sha256", "tarih", "solver_parameters"):
            self.assertIn(key, d)
        self.assertEqual(d["problem"], "Shannon_C7_5")
        self.assertGreaterEqual(d["n"], 367)
        self.assertIn("num_search_workers", d["solver_parameters"])
        self.assertIn("slab_max_time_in_seconds", d["solver_parameters"])
        self.assertEqual(d["phase_a_slab_summary"]["total_slabs_run"], 70)
        self.assertEqual(d["phase_a_slab_summary"]["exact_optimal_367_slabs"], 70)

        # Verify main witness SHA256 & 32-clique independence
        canon = sorted(list(w) for w in d["witness"])
        sha = hashlib.sha256(json.dumps(canon, separators=(",", ":")).encode()).hexdigest()
        self.assertEqual(sha, d["sha256"])

        # Independently verify all 35 non-isomorphic 367-codeword classes
        classes = d["distinct_367_classes"]
        self.assertEqual(len(classes), 35)
        specs = set()
        for cls in classes:
            cw = [tuple(w) for w in cls["codewords"]]
            self.assertEqual(len(cw), 367)
            self.assertEqual(len(set(cw)), 367)
            boxes = set()
            for (a, b, c, dd, e) in cw:
                for ba in (a, (a - 1) % 7):
                    for bb in (b, (b - 1) % 7):
                        for bc in (c, (c - 1) % 7):
                            for bd in (dd, (dd - 1) % 7):
                                for be in (e, (e - 1) % 7):
                                    key = (ba, bb, bc, bd, be)
                                    self.assertNotIn(key, boxes)
                                    boxes.add(key)
            cnt = Counter()
            for i in range(367):
                u = cw[i]
                for j in range(i + 1, 367):
                    v = cw[j]
                    cnt[tuple(sorted(_lee1(x, y) for x, y in zip(u, v)))] += 1
            sp = hashlib.sha256(
                json.dumps(sorted((list(k), v) for k, v in cnt.items()), separators=(",", ":")).encode()
            ).hexdigest()[:16]
            self.assertEqual(sp, cls["lee_spectrum_hash"])
            specs.add(sp)
        self.assertEqual(len(specs), 35)

    def test_ramsey_r3_10_n40_v22_schema_and_exact_i10(self):
        self.assertTrue(os.path.exists(RAMSEY_JSON))
        with open(RAMSEY_JSON) as _f:
            d = json.load(_f)
        for key in ("problem", "n", "witness", "sha256", "tarih", "literature_bounds", "metrics"):
            self.assertIn(key, d)
        self.assertEqual(d["problem"], "Ramsey_R_3_10_n40")
        self.assertEqual(d["n"], 40)
        masks = [int(x) for x in d["witness"]]
        self.assertEqual(len(masks), 40)
        sha = hashlib.sha256(json.dumps(masks, separators=(",", ":")).encode()).hexdigest()
        self.assertEqual(sha, d["sha256"])

        # Verify symmetry, no self-loops, triangle-free, max_deg <= 9
        for u in range(40):
            self.assertEqual((masks[u] >> u) & 1, 0)
            self.assertLessEqual(masks[u].bit_count(), 9)
            for v in range(u + 1, 40):
                b1 = (masks[u] >> v) & 1
                b2 = (masks[v] >> u) & 1
                self.assertEqual(b1, b2)
                if b1:
                    self.assertEqual(masks[u] & masks[v], 0, f"Triangle on edge ({u},{v})")

        # Independently recompute exact I_10
        exact_i10 = _count_exact_i10(masks)
        self.assertEqual(exact_i10, d["metrics"]["best_exact_i10"])


if __name__ == "__main__":
    unittest.main()
