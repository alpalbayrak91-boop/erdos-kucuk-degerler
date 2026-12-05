"""COI=0 Clean-Room Neon Independent Referee for Erdos #882 T_882(n).

Package : FLEX-202612051619-764800
Account : veira8897 (Neon family, COI=0 != hortazork)
Source  : V15-TUR-20261205161918-95FBC0 (IS-KESIF-01)
Policy  : Producer solver code (erdos882/erdos882_exact_verify_hortazork_20261205.py)
          was NOT read. Implemented from scratch directly from the mathematical
          definition of subset-sum antichains in {1, ..., n}.
"""

from __future__ import annotations

import hashlib
import json
import time
import unittest
from typing import List, Tuple

CLAIMED_T882_0_25 = [
    1, 2, 3, 5, 7, 11, 14, 21, 27, 38, 50, 69, 85, 113, 143,
    184, 224, 285, 339, 428, 508, 631, 764, 936, 1092, 1319,
]

EXPECTED_T882_26_35 = [
    1572, 1892, 2224, 2655, 3076, 3649, 4223, 4972, 5790, 6730,
]


def is_subset_sum_antichain_bruteforce(subset: List[int]) -> bool:
    """Method A: Direct brute-force definition oracle.

    Returns True iff all 2^|A| - 1 nonempty subset sums of `subset` are
    pairwise distinct and no nonempty subset sum divides another.
    """
    k = len(subset)
    sums: List[int] = []
    for mask in range(1, 1 << k):
        s = 0
        for i in range(k):
            if (mask >> i) & 1:
                s += subset[i]
        sums.append(s)
    if len(set(sums)) != len(sums):
        return False
    sums.sort()
    m = len(sums)
    for i in range(m):
        si = sums[i]
        for j in range(i + 1, m):
            if sums[j] % si == 0:
                return False
    return True


def is_nondividing_a051014(subset: List[int]) -> bool:
    r"""OEIS A051014 predicate: no element a in A divides sum(S) for nonempty S <= A \ {a}."""
    k = len(subset)
    for idx in range(k):
        a = subset[idx]
        others = subset[:idx] + subset[idx + 1 :]
        m = len(others)
        for mask in range(1, 1 << m):
            s = 0
            for j in range(m):
                if (mask >> j) & 1:
                    s += others[j]
            if s % a == 0:
                return False
    return True


def compute_t882_bruteforce(n_max: int) -> List[int]:
    """Method A: Exact enumeration over all 2^n subsets of {1..n}."""
    out: List[int] = []
    for n in range(n_max + 1):
        cnt = 0
        for mask in range(1 << n):
            sub = [i + 1 for i in range(n) if (mask >> i) & 1]
            if is_subset_sum_antichain_bruteforce(sub):
                cnt += 1
        out.append(cnt)
    return out


def compute_t882_dfs(n_max: int) -> Tuple[List[int], List[int]]:
    """Method B: Exact bidirectional-divisibility DFS by increasing element.

    Returns (T_882(0..n_max), d_882(0..n_max)) where d_882(n) is the number of
    valid subset-sum antichains with max(A) = n (and d_882(0) = 1 for empty set).
    """
    counts_by_max = [0] * (n_max + 1)
    counts_by_max[0] = 1

    def dfs(start: int, sums: List[int], sums_set: set[int]) -> None:
        for x in range(start, n_max + 1):
            ok = True
            for s in sums:
                if x == s or (x > s and x % s == 0) or (s > x and s % x == 0):
                    ok = False
                    break
            if not ok:
                continue

            new_sums = [x]
            for s in sums:
                ns = s + x
                if ns in sums_set:
                    ok = False
                    break
                new_sums.append(ns)
            if not ok:
                continue

            for ns in new_sums[1:]:
                for s in sums:
                    if ns > s:
                        if ns % s == 0:
                            ok = False
                            break
                    else:
                        if s % ns == 0:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                continue

            m = len(new_sums)
            last_new = new_sums[-1]
            for i in range(m):
                u = new_sums[i]
                if u * 2 > last_new:
                    break
                for j in range(i + 1, m):
                    if new_sums[j] % u == 0:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue

            counts_by_max[x] += 1
            if x < n_max:
                merged = sorted(sums + new_sums)
                merged_set = sums_set.union(new_sums)
                dfs(x + 1, merged, merged_set)

    dfs(1, [], set())
    t_vals: List[int] = []
    acc = 0
    for n in range(n_max + 1):
        acc += counts_by_max[n]
        t_vals.append(acc)
    return t_vals, counts_by_max


def find_a051014_separation_n10() -> Tuple[List[int], List[int], List[List[int]]]:
    """Verifies equality T_882(n) = A051014(n) for n=0..9 and exact witnesses at n=10."""
    a051014_vals: List[int] = []
    t882_vals: List[int] = []
    witnesses_10: List[List[int]] = []
    for n in range(11):
        c_nd = 0
        c_t = 0
        for mask in range(1 << n):
            sub = [i + 1 for i in range(n) if (mask >> i) & 1]
            nd = is_nondividing_a051014(sub)
            t = is_subset_sum_antichain_bruteforce(sub)
            if nd:
                c_nd += 1
            if t:
                c_t += 1
            if n == 10 and nd and not t:
                witnesses_10.append(sub)
        a051014_vals.append(c_nd)
        t882_vals.append(c_t)
    return a051014_vals, t882_vals, witnesses_10


class TestErdos882T882NeonAudit(unittest.TestCase):
    def test_method_a_vs_method_b_n0_12(self) -> None:
        brute = compute_t882_bruteforce(12)
        dfs_vals, _ = compute_t882_dfs(12)
        self.assertEqual(brute, dfs_vals)
        self.assertEqual(brute, CLAIMED_T882_0_25[:13])

    def test_claimed_t882_n0_25_and_extension_n35(self) -> None:
        dfs_vals, d_vals = compute_t882_dfs(35)
        self.assertEqual(dfs_vals[:26], CLAIMED_T882_0_25)
        self.assertEqual(dfs_vals[26:], EXPECTED_T882_26_35)
        self.assertEqual(sum(d_vals), dfs_vals[-1])

    def test_a051014_first_separation_at_n10(self) -> None:
        a_vals, t_vals, wits = find_a051014_separation_n10()
        self.assertEqual(a_vals[:10], t_vals[:10])
        self.assertEqual(a_vals[10], 52)
        self.assertEqual(t_vals[10], 50)
        self.assertEqual(wits, [[3, 4, 10], [6, 7, 9, 10]])


def main() -> None:
    t0 = time.time()
    brute_13 = compute_t882_bruteforce(13)
    t1 = time.time()
    dfs_35, d_35 = compute_t882_dfs(35)
    t2 = time.time()
    a_vals, t_vals, wits = find_a051014_separation_n10()
    t3 = time.time()

    assert brute_13 == dfs_35[:14], "Method A vs Method B mismatch!"
    assert dfs_35[:26] == CLAIMED_T882_0_25, "Mismatch on claimed T_882(0..25)!"
    assert dfs_35[26:] == EXPECTED_T882_26_35, "Mismatch on extended T_882(26..35)!"

    sha_0_25 = hashlib.sha256(",".join(map(str, dfs_35[:26])).encode()).hexdigest()
    sha_0_35 = hashlib.sha256(",".join(map(str, dfs_35)).encode()).hexdigest()

    report = {
        "status": "ONAY",
        "referee_family": "neon",
        "referee_account": "veira8897",
        "package": "FLEX-202612051619-764800",
        "coi_zero": True,
        "method_a_n0_13_sec": round(t1 - t0, 4),
        "method_b_n0_35_sec": round(t2 - t1, 4),
        "a051014_sep_sec": round(t3 - t2, 4),
        "claimed_match_26_of_26": True,
        "T_882_0_25": dfs_35[:26],
        "T_882_26_35": dfs_35[26:],
        "d_882_0_35": d_35,
        "T_882_0_25_sha256": sha_0_25,
        "T_882_0_35_sha256": sha_0_35,
        "a051014_0_10": a_vals,
        "a051014_minus_t882_n10_witnesses": wits,
    }
    print(json.dumps(report, indent=2))

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestErdos882T882NeonAudit)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)


if __name__ == "__main__":
    main()
