#!/usr/bin/env python3
"""Regression & full pairwise AP verification for Erdos #272 H4 Case III (c=5, N=33, z=17).
Verifies:
1. Synced 14-theorem Pure-Init Lean 4.36.0 file (Konu12Erdos272H4C5Exact20261215.lean) and audit script.
2. New 10-theorem Pure-Init Lean 4.36.0 champion file (Erdos272H4C5Champion526Witness20261221.lean).
3. Complete C(32, 5) = 201,376 (100,688 reflection-symmetry classes) scan certificate JSON.
4. Brute-force C(|F|, 2) pairwise non-empty AP intersection verification on all 7 top classes (max_G >= 524),
   including the unique global champion C = [9, 11, 15, 21, 23] (|G| = 526, |F| = 527, 138,601 pairs).
"""
import ast
import itertools
import json
import math
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def ap_mi(s) -> bool:
    v = sorted(s)
    if not v:
        return False
    if len(v) <= 2:
        return True
    d = v[1] - v[0]
    return all(v[i + 1] - v[i] == d for i in range(len(v) - 1))


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


class TestErdos272H4C5SyncAndChampion526(unittest.TestCase):
    def test_01_synced_artifacts_and_hygiene(self) -> None:
        lean14 = REPO_ROOT / "formal" / "Konu12Erdos272H4C5Exact20261215.lean"
        lean10 = REPO_ROOT / "formal" / "Erdos272H4C5Champion526Witness20261221.lean"
        audit_py = REPO_ROOT / "denetim" / "audit_e272_h4_c5_maxsat_n33_20261215.py"
        cpp_src = REPO_ROOT / "tools" / "e272_h4_c5_full_201376_scan.cpp"
        res_json = REPO_ROOT / "results" / "e272_h4_c5_full_201376_results_20261221.json"

        for p in (lean14, lean10, audit_py, cpp_src, res_json):
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            text = p.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"Forbidden dollar sign in {p}")

        t14 = strip_lean_comments(lean14.read_text(encoding="utf-8"))
        self.assertEqual(len(re.findall(r"(?m)^theorem\s+", t14)), 14)
        for bad in ("sorry", "native_decide", "axiom ", "set_option"):
            self.assertNotIn(bad, t14)

        t10 = strip_lean_comments(lean10.read_text(encoding="utf-8"))
        self.assertEqual(len(re.findall(r"(?m)^theorem\s+", t10)), 10)
        for bad in ("sorry", "native_decide", "axiom ", "set_option"):
            self.assertNotIn(bad, t10)

        py_tree = ast.parse(audit_py.read_text(encoding="utf-8"))
        assert_nodes = sum(1 for n in ast.walk(py_tree) if isinstance(n, ast.Assert))
        self.assertEqual(assert_nodes, 0)

    def test_02_full_201376_histogram_and_top_witnesses(self) -> None:
        res_json = REPO_ROOT / "results" / "e272_h4_c5_full_201376_results_20261221.json"
        data = json.loads(res_json.read_text(encoding="utf-8"))

        self.assertEqual(data["N"], 33)
        self.assertEqual(data["z"], 17)
        self.assertEqual(data["c"], 5)
        self.assertEqual(data["total_C32_5"], math.comb(32, 5))
        self.assertEqual(data["total_C32_5"], 201376)
        self.assertEqual(data["symmetry_classes_solved"], 100688)
        self.assertEqual(sum(data["histogram_symmetry_classes"].values()), 100688)
        self.assertEqual(data["global_max_G"], 526)
        self.assertEqual(data["global_max_F_with_Q"], 527)
        self.assertEqual(data["histogram_symmetry_classes"]["526"], 1)
        self.assertEqual(data["histogram_symmetry_classes"]["525"], 2)
        self.assertEqual(data["histogram_symmetry_classes"]["524"], 4)
        self.assertEqual(data["histogram_symmetry_classes"]["523"], 13)
        self.assertEqual(data["histogram_symmetry_classes"]["522"], 38)

        # Brute-force pairwise AP check on all 7 classes with max_G >= 524
        N, z = 33, 17
        U = frozenset(range(1, N + 1))
        top_entries = data["top_ge_524_with_witness"]
        self.assertEqual(len(top_entries), 7)

        for entry in top_entries:
            C = frozenset(entry["C_abs"])
            Q = frozenset(U - C - {z})
            Z = [frozenset(s) for s in entry["best_Z"]]
            X = [frozenset((z, q)) for q in sorted(Q)]
            Y_all = [
                frozenset((z, a, b))
                for a, b in itertools.combinations(sorted(U - {z}), 2)
                if not ({a, b} <= C)
            ]
            Y_AP = [t for t in Y_all if ap_mi(t)]
            Y_nonAP = [t for t in Y_all if not ap_mi(t)]
            Y_surv = [t for t in Y_nonAP if all(not (t <= s) for s in Z)]
            G_fam = X + Y_AP + Y_surv + Z
            F_fam = [Q] + G_fam
            self.assertEqual(len(G_fam), entry["max_G"])
            self.assertEqual(len(F_fam), entry["max_F"])
            self.assertEqual(len(set(F_fam)), len(F_fam))
            self.assertEqual(len(frozenset.intersection(*F_fam)), 0)
            self.assertEqual(frozenset.intersection(*G_fam), frozenset([z]))
            for i in range(len(F_fam)):
                ai = F_fam[i]
                for j in range(i + 1, len(F_fam)):
                    self.assertTrue(ap_mi(ai & F_fam[j]))


if __name__ == "__main__":
    unittest.main()
