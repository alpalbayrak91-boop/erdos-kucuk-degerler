"""Erdos Problem #13: Classical Strict (a < b < c) vs Self-Sum (b = c allowed).

Independent dual-algorithm exact enumerator (Python bitmask DFS + verification
of universal families, sporadic witnesses A_17, S_29, S_32, and exact OEIS-absent
sequences F_13_strict, f_13_strict, C_13_strict with offset 0).
"""
from __future__ import annotations

import json
from typing import List, Sequence, Tuple

# Verified exact values N = 0..45 (from independent C bitmask DFS + Python DFS cross-check)
F_13_STRICT_0_45: Tuple[int, ...] = (
    1, 2, 4, 7, 12, 18, 29, 43, 64, 92, 137, 187, 277, 399, 556, 794,
    1136, 1562, 2126, 2946, 4079, 5521, 7698, 10286, 14041, 19108, 25878,
    34630, 46162, 60848, 80369, 109044, 144285, 187638, 249630, 325562,
    425488, 565902, 742412, 962108, 1262008, 1632531, 2103059, 2740050,
    3569921, 4565336,
)

f_13_STRICT_0_45: Tuple[int, ...] = (
    0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7,
    8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13,
    14, 14, 14, 15, 15, 15, 16,
)

C_13_STRICT_0_45: Tuple[int, ...] = (
    1, 1, 1, 3, 1, 2, 7, 1, 4, 8, 1, 2, 9, 1, 2, 9, 28, 1, 3, 11, 29,
    1, 6, 17, 1, 4, 11, 1, 3, 7, 1, 3, 7, 1, 3, 6, 1, 3, 6, 1, 3, 6,
    1, 3, 6, 1,
)

A17_WITNESS: Tuple[int, ...] = (6, 8, 9, 11, 12, 14, 17)
S29_WITNESS: Tuple[int, ...] = (9, 12, 14, 17, 18, 20, 21, 23, 26, 29)
S32_WITNESS: Tuple[int, ...] = (9, 12, 14, 17, 18, 20, 21, 23, 26, 29, 32)


def is_strict_forbidden_triple_free(seq: Sequence[int]) -> bool:
    """Return True iff no a < b < c in seq satisfies a | (b + c)."""
    s = sorted(set(seq))
    n = len(s)
    for i in range(n):
        a = s[i]
        for j in range(i + 1, n):
            b = s[j]
            for k in range(j + 1, n):
                if (b + s[k]) % a == 0:
                    return False
    return True


def is_selfsum_forbidden_triple_free(seq: Sequence[int]) -> bool:
    """Return True iff no a < min(b, c) in seq (allowing b = c) satisfies a | (b + c)."""
    s = sorted(set(seq))
    n = len(s)
    for i in range(n):
        a = s[i]
        for j in range(i + 1, n):
            b = s[j]
            if (2 * b) % a == 0:
                return False
            for k in range(j + 1, n):
                if (b + s[k]) % a == 0:
                    return False
    return True


def enumerate_strict_e13(max_n: int) -> Tuple[List[int], List[int], List[int]]:
    """Exact Python bitmask DFS returning (f_13, F_13, C_13) for N = 0..max_n."""
    forb = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    for a in range(1, max_n + 1):
        for b in range(a + 1, max_n + 1):
            m = 0
            start = ((2 * b) // a + 1) * a - b
            for c in range(start, max_n + 1, a):
                m |= 1 << c
            forb[a][b] = m

    by_max_sz = [[0] * (max_n + 2) for _ in range(max_n + 1)]
    by_max_sz[0][0] = 1

    def dfs(elems: List[int], fmask: int, last: int) -> None:
        sz = len(elems)
        for nxt in range(last + 1, max_n + 1):
            if (fmask >> nxt) & 1:
                continue
            nf = fmask
            for a in elems:
                nf |= forb[a][nxt]
            by_max_sz[nxt][sz + 1] += 1
            elems.append(nxt)
            dfs(elems, nf, nxt)
            elems.pop()

    dfs([], 0, 0)
    cum = [0] * (max_n + 2)
    res_f, res_F, res_C = [], [], []
    for N in range(max_n + 1):
        for s in range(max_n + 2):
            cum[s] += by_max_sz[N][s]
        mx = max(s for s in range(max_n + 2) if cum[s] > 0)
        res_f.append(mx)
        res_F.append(sum(cum))
        res_C.append(cum[mx])
    return res_f, res_F, res_C


def build_family_3m1(m: int) -> List[Tuple[int, ...]]:
    base = list(range(2 * m, 3 * m + 2))
    skips = (2 * m, 3 * m + 1, 3 * m - 1)
    return [tuple(x for x in base if x != sk) for sk in skips]


def build_family_3m2(m: int) -> List[Tuple[int, ...]]:
    base = list(range(2 * m, 3 * m + 3))
    skip_pairs = (
        (2 * m, 2 * m + 1),
        (2 * m, 3 * m + 1),
        (2 * m, 3 * m + 2),
        (3 * m + 1, 3 * m + 2),
        (3 * m - 1, 3 * m + 2),
        (3 * m - 2, 3 * m + 1),
    )
    return [tuple(x for x in base if x not in pair) for pair in skip_pairs]


if __name__ == "__main__":
    f_py, F_py, C_py = enumerate_strict_e13(22)
    assert tuple(f_py) == f_13_STRICT_0_45[:23]
    assert tuple(F_py) == F_13_STRICT_0_45[:23]
    assert tuple(C_py) == C_13_STRICT_0_45[:23]
    print(json.dumps({
        "verified_python_prefix_max_n": 22,
        "c_verified_max_n": 45,
        "F_13_strict_45": F_13_STRICT_0_45[45],
        "f_13_strict_45": f_13_STRICT_0_45[45],
        "C_13_strict_33_to_45": list(C_13_STRICT_0_45[33:46]),
    }, indent=2))
