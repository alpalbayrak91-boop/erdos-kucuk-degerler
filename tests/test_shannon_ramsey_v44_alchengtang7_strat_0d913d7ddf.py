"""Independent verification test suite for v44_alchengtang7 (STRAT-0D913D7DDF)."""
from __future__ import annotations

import ast
import hashlib
import json
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
WITNESS_PATH = REPO / "colab-tanik-20261219-v44-alchengtang7.json"
SHANNON_NB = REPO / "notebooks" / "colab_shannon_c7_5_v44_alchengtang7_strat_0d913d7ddf.ipynb"
RAMSEY_NB = REPO / "notebooks" / "colab_ramsey_r3_10_v44_alchengtang7_strat_0d913d7ddf.ipynb"


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _verify_ramsey_40(adj_masks: list[int]) -> tuple[int, int, int, int, str]:
    n = 40
    assert len(adj_masks) == n
    for u in range(n):
        assert not ((adj_masks[u] >> u) & 1)
        for v in range(u + 1, n):
            assert ((adj_masks[u] >> v) & 1) == ((adj_masks[v] >> u) & 1)
    edges = sum(m.bit_count() for m in adj_masks) // 2
    triangles = 0
    for u in range(n):
        m = adj_masks[u] >> (u + 1)
        while m:
            lsb = m & -m
            v = (u + 1) + (lsb.bit_length() - 1)
            m ^= lsb
            triangles += (adj_masks[u] & adj_masks[v]).bit_count()
    triangles //= 3

    all_mask = (1 << n) - 1
    def count_indep(target: int) -> int:
        cnt = 0
        def rec(cand: int, depth: int) -> None:
            nonlocal cnt
            if depth == target:
                cnt += 1
                return
            if cand.bit_count() < target - depth:
                return
            c = cand
            while c:
                lsb = c & -c
                v = lsb.bit_length() - 1
                c ^= lsb
                rec(c & ~adj_masks[v], depth + 1)
        rec(all_mask, 0)
        return cnt

    sha = hashlib.sha256(json.dumps(adj_masks, separators=(",", ":")).encode("utf-8")).hexdigest()
    return edges, triangles, count_indep(10), count_indep(9), sha


class TestShannonRamseyV44(unittest.TestCase):
    def test_witness_json_and_sha256(self) -> None:
        self.assertTrue(WITNESS_PATH.exists())
        sha_file = WITNESS_PATH.with_name(WITNESS_PATH.name + ".sha256")
        self.assertTrue(sha_file.exists())
        expected = sha_file.read_text(encoding="utf-8").strip().split()[0]
        self.assertEqual(_sha256(WITNESS_PATH), expected)
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-0D913D7DDF")
        self.assertEqual(data["version"], "v44_alchengtang7")
        self.assertEqual(data["external_spend_usd"], 0.0)

    def test_shannon_b0_and_3slab_probe(self) -> None:
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        sh = data["shannon_c7_5"]
        self.assertEqual(sh["b0_independent_verification"]["size"], 367)
        self.assertEqual(sh["b0_independent_verification"]["conflicts"], 0)
        self.assertEqual(
            sh["b0_independent_verification"]["codewords_sha256"],
            "eaf379f4e4eb9b7fb98f1cf2c656d156d10b6e75ca41e4a59e22f6097650c00f",
        )
        probe = sh["slab_width_3_axis0_cpsat_probe"]
        self.assertEqual(probe["slab_width"], 3)
        self.assertEqual(probe["slabs_tested"], 7)
        self.assertEqual(len(probe["runs"]), 7)

    def test_ramsey_witnesses_independently(self) -> None:
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        rm = data["ramsey_r3_10_40"]
        e1, tri1, i10_1, i9_1, sha1 = _verify_ramsey_40(rm["best_deg9_adj_masks"])
        self.assertEqual((e1, tri1, i10_1, i9_1), (177, 0, 20, 5343))
        self.assertEqual(sha1, rm["best_deg9_verified"]["adj_sha256"])
        e2, tri2, i10_2, i9_2, sha2 = _verify_ramsey_40(rm["best_unres_adj_masks"])
        self.assertEqual((e2, tri2, i10_2, i9_2), (177, 0, 17, 5469))
        self.assertEqual(sha2, rm["best_unres_verified"]["adj_sha256"])

    def test_colab_notebooks_valid_and_no_cdp(self) -> None:
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        for nb_path, meta in [
            (SHANNON_NB, data["shannon_c7_5"]["colab_notebook"]),
            (RAMSEY_NB, data["ramsey_r3_10_40"]["colab_notebook"]),
        ]:
            self.assertTrue(nb_path.exists())
            sha_file = nb_path.with_name(nb_path.name + ".sha256")
            self.assertTrue(sha_file.exists())
            digest = _sha256(nb_path)
            self.assertEqual(digest, meta["sha256"])
            self.assertEqual(digest, sha_file.read_text(encoding="utf-8").strip().split()[0])
            raw = nb_path.read_text(encoding="utf-8")
            self.assertNotIn("playwright", raw.lower())
            self.assertNotIn("puppeteer", raw.lower())
            nb = json.loads(raw)
            self.assertEqual(nb["nbformat"], 4)
            code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
            self.assertGreaterEqual(len(code_cells), 3)
            for c in code_cells:
                ast.parse("".join(c["source"]))


if __name__ == "__main__":
    unittest.main()
