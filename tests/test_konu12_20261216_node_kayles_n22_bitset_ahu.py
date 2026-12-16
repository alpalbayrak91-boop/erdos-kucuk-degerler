#!/usr/bin/env python3
"""
Unit test suite for Node-Kayles n=1..22 Bitset+AHU64 & Symbolic Centroid-Limb DP.
Compatible with `python3 -O -m unittest -v` (zero ast.Assert, zero ASCII-36 bytes).
"""

from __future__ import annotations

import ast
from itertools import product
import pathlib
import random
import shutil
import unittest

from tools.konu12_20261216_node_kayles_ahu64_bridge import (
    generate_unlabeled_trees_ahu64_py,
    prufer_to_adj_py,
    FIRST_NIMBER_WITNESSES,
    N21_MAX_NIMBER_WITNESS,
    VERIFIED_A000055,
    VERIFIED_MAX_NIMBER_M_N,
    VERIFIED_NIMBER_ONSET_N_MIN,
    VERIFIED_P_POS_A_N,
    VERIFIED_SPECTRA_N1_22,
    ahu_unrooted_key64_py,
    cross_check_nauty_geng,
    decode_ahu_key64_py,
    edges_to_adj,
    raw_subset_grundy_py,
    run_cpp_dual_solver,
)


def permute_adj(adj: list[list[int]], perm: list[int]) -> list[list[int]]:
    n = len(adj)
    out = [[] for _ in range(n)]
    for u in range(n):
        pu = perm[u]
        for v in adj[u]:
            out[pu].append(perm[v])
    return out


class TestNodeKaylesN22BitsetAhu(unittest.TestCase):
    def test_01_ahu64_injectivity_roundtrip_and_permutation_invariance_n1_12(self) -> None:
        unlabeled = generate_unlabeled_trees_ahu64_py(12)
        rng = random.Random(20261216)
        all_keys: set[int] = set()
        for n in range(1, 13):
            trees_n = unlabeled[n]
            self.assertEqual(len(trees_n), VERIFIED_A000055[n])
            keys_n: set[int] = set()
            for _, adj in trees_n:
                k64 = ahu_unrooted_key64_py(adj)
                self.assertNotIn(k64, keys_n)
                self.assertNotIn(k64, all_keys)
                keys_n.add(k64)
                all_keys.add(k64)

                dec_adj = decode_ahu_key64_py(k64)
                self.assertEqual(len(dec_adj), n)
                self.assertEqual(ahu_unrooted_key64_py(dec_adj), k64)

                for _ in range(5):
                    perm = list(range(n))
                    rng.shuffle(perm)
                    padj = permute_adj(adj, perm)
                    self.assertEqual(ahu_unrooted_key64_py(padj), k64)

    def test_02_prufer_bijection_ahu64_n1_7(self) -> None:
        for n in range(1, 8):
            if n == 1:
                keys = {ahu_unrooted_key64_py([[]])}
            elif n == 2:
                keys = {ahu_unrooted_key64_py([[1], [0]])}
            else:
                keys = {
                    ahu_unrooted_key64_py(prufer_to_adj_py(seq))
                    for seq in product(range(n), repeat=n - 2)
                }
            self.assertEqual(len(keys), VERIFIED_A000055[n])

    def test_03_all_first_nimber_witnesses_g0_to_g12_raw_bitmask(self) -> None:
        for target_g, (n, expected_ahu64, edges) in sorted(FIRST_NIMBER_WITNESSES.items()):
            self.assertEqual(n, VERIFIED_NIMBER_ONSET_N_MIN[target_g])
            adj = edges_to_adj(n, edges)
            py_key = ahu_unrooted_key64_py(adj)
            self.assertEqual(py_key, expected_ahu64)
            g_val, move_vals = raw_subset_grundy_py(n, edges)
            self.assertEqual(g_val, target_g)
            achieved = set(move_vals.values())
            for smaller in range(target_g):
                self.assertIn(smaller, achieved)
            self.assertNotIn(target_g, achieved)

        n21, key21, edges21 = N21_MAX_NIMBER_WITNESS
        self.assertEqual(n21, 21)
        self.assertEqual(ahu_unrooted_key64_py(edges_to_adj(n21, edges21)), key21)
        g21, moves21 = raw_subset_grundy_py(n21, edges21)
        self.assertEqual(g21, 11)
        for smaller in range(11):
            self.assertIn(smaller, set(moves21.values()))

    def test_04_double_star_universal_trichotomy(self) -> None:
        # Verifies DS(a, b) exact Grundy trichotomy {0, 1, 3} for all 1 <= a <= b, a+b+2 <= 16
        for a in range(1, 14):
            for b in range(a, 15 - a):
                n = a + b + 2
                edges = [(0, 1)]
                for i in range(a):
                    edges.append((0, 2 + i))
                for j in range(b):
                    edges.append((1, 2 + a + j))
                g_val, _ = raw_subset_grundy_py(n, edges)
                if a % 2 == 1 and b % 2 == 1:
                    expected = 0
                elif a % 2 == 0 and b % 2 == 0:
                    expected = 1
                else:
                    expected = 3
                self.assertEqual(g_val, expected)

    def test_05_spectrum_identities_and_high_tail_inversion_n1_22(self) -> None:
        cum_21 = sum(VERIFIED_A000055[n] for n in range(1, 22))
        cum_22 = sum(VERIFIED_A000055[n] for n in range(1, 23))
        self.assertEqual(cum_21, 3490529)
        self.assertEqual(cum_22, 9114285)
        for n in range(1, 23):
            spec = VERIFIED_SPECTRA_N1_22[n]
            self.assertEqual(sum(spec.values()), VERIFIED_A000055[n])
            self.assertEqual(spec.get(0, 0), VERIFIED_P_POS_A_N[n - 1])
            self.assertEqual(max(spec.keys()), VERIFIED_MAX_NIMBER_M_N[n - 1])
        # High-tail binary dyad inversion at n=20: N(20, 11) = 45 > N(20, 10) = 41
        self.assertEqual(VERIFIED_SPECTRA_N1_22[20][10], 41)
        self.assertEqual(VERIFIED_SPECTRA_N1_22[20][11], 45)
        self.assertGreater(VERIFIED_SPECTRA_N1_22[20][11], VERIFIED_SPECTRA_N1_22[20][10])

    def test_06_cpp17_dual_engine_and_nauty_crosscheck(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        cpp_file = repo_root / "tools" / "konu12_20261216_node_kayles_n22_bitset_ahu.cpp"
        if shutil.which("g++") and cpp_file.exists():
            res = run_cpp_dual_solver(cpp_path=cpp_file, max_n=16, raw_bf_max_n=10)
            self.assertEqual(res["engine12_mismatches"], 0)
            self.assertEqual(res["ahu_collisions"], 0)
            self.assertEqual(res["raw_bf_mismatches"], 0)
            self.assertEqual(res["seq_a"], VERIFIED_P_POS_A_N[:16])
            self.assertEqual(res["seq_M"], VERIFIED_MAX_NIMBER_M_N[:16])

        nauty_res = cross_check_nauty_geng(max_n=10)
        if nauty_res["available"]:
            self.assertEqual(nauty_res["collisions"], 0)
            self.assertEqual(nauty_res["checked_trees"], sum(VERIFIED_A000055[k] for k in range(1, 11)))

    def test_07_governance_zero_ascii36_and_zero_ast_assert(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        targets = [
            repo_root / "tools" / "konu12_20261216_node_kayles_n22_bitset_ahu.cpp",
            repo_root / "tools" / "konu12_20261216_node_kayles_ahu64_bridge.py",
            repo_root / "tests" / "test_konu12_20261216_node_kayles_n22_bitset_ahu.py",
            repo_root / "formal" / "NodeKaylesAhu64InjectivityAndDoubleStar20261216.lean",
        ]
        for path in targets:
            if path.exists():
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), text, f"ASCII-36 found in {path}")
                if path.suffix == ".py":
                    tree = ast.parse(text, filename=str(path))
                    assert_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.Assert)]
                    self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {path}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
