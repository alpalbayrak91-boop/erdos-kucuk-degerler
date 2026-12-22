#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Unit test suite for Erdos Problems #865, #1189, #980, and #1204 (Wave 10).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
ORCID: 0009-0008-9737-4477
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from erdos_865_1189_980_wave10_verifier import (
    ERDOS_865_EXACT_1_42,
    ERDOS_980_CUBIC_1_40,
    ERDOS_1189_IRREDUCIBLE_1_9,
    ERDOS_1189_K9_MIN_MAX30_SETS,
    ERDOS_1189_MIN_MAX_NK_5_9,
    ERDOS_1204_MINSUM_1_18,
    build_1189_universal_tree,
    canonical_witness_865,
    closed_form_L_865,
    enumerate_1189_exact_up_to_k7,
    first_40_primes_1_mod_3,
    is_irreducible_covering_set,
    is_pairwise_sum_triple_free,
    lcm_list,
    least_cubic_nonresidue_euler,
    least_cubic_nonresidue_table,
    solve_865_bottomup_hypergraph,
    solve_865_topdown_bitmask,
    solve_erdos1204_minsum_1_18,
)


class TestErdosWave10SmallValues(unittest.TestCase):
    def test_erdos865_dual_solver_and_42_witnesses(self) -> None:
        topdown = [solve_865_topdown_bitmask(n) for n in range(1, 23)]
        bottomup = [solve_865_bottomup_hypergraph(n) for n in range(1, 19)]
        self.assertEqual(topdown[:18], bottomup)
        self.assertEqual(tuple(topdown), ERDOS_865_EXACT_1_42[:22])

        sporadic = []
        for n in range(1, 43):
            wit = canonical_witness_865(n)
            self.assertEqual(len(wit), len(set(wit)))
            self.assertTrue(all(1 <= x <= n for x in wit))
            self.assertTrue(is_pairwise_sum_triple_free(wit))
            self.assertEqual(len(wit), ERDOS_865_EXACT_1_42[n - 1])
            gap = len(wit) - closed_form_L_865(n)
            self.assertIn(gap, (0, 1))
            if gap == 1:
                sporadic.append(n)
        self.assertEqual(sporadic, [13, 14, 21])

    def test_erdos1189_enumeration_and_nonmonotonic_min_nk(self) -> None:
        found = enumerate_1189_exact_up_to_k7()
        counts = tuple(len(found[k]) for k in range(1, 8))
        self.assertEqual(counts, ERDOS_1189_IRREDUCIBLE_1_9[:7])
        for k in (5, 6, 7):
            maxima = [max(s) for s in found[k]]
            self.assertEqual((min(maxima), max(maxima)), ERDOS_1189_MIN_MAX_NK_5_9[k])

        for mod_set in ERDOS_1189_K9_MIN_MAX30_SETS:
            ok, pairs = is_irreducible_covering_set(mod_set)
            self.assertTrue(ok)
            self.assertEqual(len(pairs), 9)
            self.assertEqual(max(mod_set), 30)

        for k in range(5, 10):
            tree = build_1189_universal_tree(k)
            mods = [m for (_, m) in tree]
            self.assertEqual(len(tree), k)
            self.assertEqual(len(set(mods)), k)
            self.assertEqual(max(mods), 3 * (1 << (k - 3)))
            period = lcm_list(mods)
            self.assertTrue(all(any((z - a) % m == 0 for (a, m) in tree) for z in range(period)))

    def test_erdos980_cubic_nonresidues_40_primes(self) -> None:
        primes = first_40_primes_1_mod_3()
        self.assertEqual(len(primes), 40)
        self.assertEqual(primes[0], 7)
        self.assertEqual(primes[28], 307)
        self.assertEqual(primes[-1], 433)
        seq_euler = tuple(least_cubic_nonresidue_euler(p) for p in primes)
        seq_table = tuple(least_cubic_nonresidue_table(p) for p in primes)
        self.assertEqual(seq_euler, seq_table)
        self.assertEqual(seq_euler, ERDOS_980_CUBIC_1_40)

    def test_erdos1204_minsum_1_to_18(self) -> None:
        vals, wits = solve_erdos1204_minsum_1_18()
        self.assertEqual(tuple(vals), ERDOS_1204_MINSUM_1_18)
        for k in range(1, 19):
            w = wits[k]
            self.assertEqual(len(w), k)
            self.assertEqual(sum(w), vals[k - 1])
            for p in (2, 3, 5, 7, 11, 13, 17):
                if p <= k:
                    self.assertLess(len({x % p for x in w}), p)


if __name__ == "__main__":
    unittest.main()
