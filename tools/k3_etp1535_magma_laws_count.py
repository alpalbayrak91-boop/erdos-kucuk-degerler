#!/usr/bin/env python3
"""Exact computation and brute-force verification for counting magma laws
of total order n up to variable relabeling and left-right exchange symmetry
(related to teorth/equational_theories PR #1535 / Issue #184).
Zero external dependencies.
"""

from __future__ import annotations

import math
import unittest
from typing import Dict, FrozenSet, List, Tuple, Union

Tree = Union[None, Tuple["Tree", "Tree"]]
Partition = FrozenSet[FrozenSet[int]]


def catalan_conv(n: int) -> int:
    c = [0] * (n + 1)
    c[0] = 1
    for i in range(1, n + 1):
        c[i] = sum(c[k] * c[i - 1 - k] for k in range(i))
    return c[n]


def catalan_closed(n: int) -> int:
    return math.comb(2 * n, n) // (n + 1)


def bell_number(n: int) -> int:
    b = [0] * (n + 1)
    b[0] = 1
    for m in range(n):
        b[m + 1] = sum(math.comb(m, k) * b[k] for k in range(m + 1))
    return b[n]


def reflection_invariant_partitions(length: int) -> int:
    max_k = length // 2
    r_even = [0] * (max_k + 1)
    r_even[0] = 1
    for k in range(1, max_k + 1):
        r_even[k] = sum(
            math.comb(k - 1, j) * (1 + (1 << (k - 1 - j))) * r_even[j]
            for j in range(k)
        )
    if length % 2 == 0:
        return r_even[max_k]
    return sum(math.comb(max_k, j) * r_even[j] for j in range(max_k + 1))


def ordered_magma_laws(n: int) -> int:
    return catalan_conv(n + 1) * bell_number(n + 2)


def fixed_magma_laws(n: int) -> int:
    if n % 2 == 1:
        return 0
    m = n // 2
    return catalan_conv(m) * reflection_invariant_partitions(2 * m + 2)


def burnside_orbit_count(n: int) -> int:
    num = ordered_magma_laws(n) + fixed_magma_laws(n)
    assert num % 2 == 0
    return num // 2


def generate_all_partitions(elements: List[int]) -> List[Partition]:
    if not elements:
        return [frozenset()]
    first, rest = elements[0], elements[1:]
    result: List[Partition] = []
    for part in generate_all_partitions(rest):
        result.append(part | {frozenset([first])})
        for block in part:
            result.append((part - {block}) | {block | {first}})
    return result


def apply_perm_to_partition(part: Partition, perm: List[int]) -> Partition:
    return frozenset(frozenset(perm[x] for x in block) for block in part)


def generate_binary_trees(internal_nodes: int) -> List[Tree]:
    if internal_nodes == 0:
        return [None]
    trees: List[Tree] = []
    for left_k in range(internal_nodes):
        right_k = internal_nodes - 1 - left_k
        for lt in generate_binary_trees(left_k):
            for rt in generate_binary_trees(right_k):
                trees.append((lt, rt))
    return trees


def mirror_tree(tree: Tree) -> Tree:
    if tree is None:
        return None
    return (mirror_tree(tree[1]), mirror_tree(tree[0]))


def leaf_count(tree: Tree) -> int:
    if tree is None:
        return 1
    return leaf_count(tree[0]) + leaf_count(tree[1])


def brute_force_law_counts(n: int) -> Dict[str, int]:
    total_leaves = n + 2
    all_parts = generate_all_partitions(list(range(total_leaves)))
    trees_by_k = {k: generate_binary_trees(k) for k in range(n + 1)}
    laws = [
        (t1, t2, part)
        for k in range(n + 1)
        for t1 in trees_by_k[k]
        for t2 in trees_by_k[n - k]
        for part in all_parts
    ]
    rev_perm = [total_leaves - 1 - i for i in range(total_leaves)]

    def pure_swap(law):
        t1, t2, part = law
        l1, l2 = leaf_count(t1), leaf_count(t2)
        perm = [l2 + i for i in range(l1)] + [j for j in range(l2)]
        return (t2, t1, apply_perm_to_partition(part, perm))

    def mirrored_swap(law):
        t1, t2, part = law
        return (mirror_tree(t2), mirror_tree(t1), apply_perm_to_partition(part, rev_perm))

    fix_pure = 0
    orbits_pure = set()
    fix_mirr = 0
    orbits_mirr = set()
    for law in laws:
        sw = pure_swap(law)
        if sw == law:
            fix_pure += 1
        orbits_pure.add(frozenset([law, sw]))
        msw = mirrored_swap(law)
        if msw == law:
            fix_mirr += 1
        orbits_mirr.add(frozenset([law, msw]))
    return {
        "ordered": len(laws),
        "fix_pure": fix_pure,
        "orbits_pure": len(orbits_pure),
        "fix_mirrored": fix_mirr,
        "orbits_mirrored": len(orbits_mirr),
    }


class TestMagmaLawCountingPR1535(unittest.TestCase):
    def test_catalan_identities(self) -> None:
        expected = [1, 1, 2, 5, 14, 42, 132, 429, 1430]
        for n, val in enumerate(expected):
            self.assertEqual(catalan_conv(n), val)
            self.assertEqual(catalan_closed(n), val)
        for m in range(10):
            self.assertEqual(catalan_conv(2 * m + 2) % 2, 0)
            self.assertEqual(catalan_conv(2 * m + 1) % 2, catalan_conv(m) % 2)

    def test_bell_numbers(self) -> None:
        expected = [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147]
        for n, val in enumerate(expected):
            self.assertEqual(bell_number(n), val)

    def test_reflection_partitions_L_1_to_8(self) -> None:
        expected_r = {0: 1, 1: 1, 2: 2, 3: 3, 4: 7, 5: 12, 6: 31, 7: 59, 8: 164}
        self.assertEqual(reflection_invariant_partitions(0), 1)
        for length in range(1, 9):
            parts = generate_all_partitions(list(range(length)))
            self.assertEqual(len(parts), bell_number(length))
            rev_perm = [length - 1 - i for i in range(length)]
            r_brute = sum(1 for p in parts if apply_perm_to_partition(p, rev_perm) == p)
            r_rec = reflection_invariant_partitions(length)
            self.assertEqual(r_brute, r_rec)
            self.assertEqual(r_rec, expected_r[length])
            self.assertEqual(bell_number(length) % 2, r_rec % 2)
            if length % 2 == 0:
                half = length // 2
                swap_perm = [(i + half) % length for i in range(length)]
                bs_brute = sum(1 for p in parts if apply_perm_to_partition(p, swap_perm) == p)
                self.assertEqual(bs_brute, r_brute)

    def test_burnside_values_n_0_to_7(self) -> None:
        expected = [2, 5, 41, 364, 4294, 57882, 888440, 15120105]
        for n, exp in enumerate(expected):
            self.assertEqual((ordered_magma_laws(n) + fixed_magma_laws(n)) % 2, 0)
            self.assertEqual(burnside_orbit_count(n), exp)

    def test_brute_force_n_0_to_4(self) -> None:
        for n in range(5):
            bf = brute_force_law_counts(n)
            self.assertEqual(bf["ordered"], ordered_magma_laws(n))
            self.assertEqual(bf["fix_pure"], fixed_magma_laws(n))
            self.assertEqual(bf["fix_mirrored"], fixed_magma_laws(n))
            self.assertEqual(bf["orbits_pure"], burnside_orbit_count(n))
            self.assertEqual(bf["orbits_mirrored"], burnside_orbit_count(n))


if __name__ == "__main__":
    unittest.main(verbosity=2)
