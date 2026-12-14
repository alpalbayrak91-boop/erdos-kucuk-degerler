"""Standalone stdlib-only verifier and exact k = n - 2 (g = 3) & PG(2,4) analyzer
for Erdos Problem 643 (t = 3), wave DALGA-E643-121417-fsporkulub.

Zero assert statements (ast.Assert == 0), zero ASCII-36 characters (chr(36) == 0),
and warning-clean under python -O -W error::DeprecationWarning -W error::SyntaxWarning.
"""

from __future__ import annotations

import itertools
from typing import Dict, List, Set, Tuple

A_ISO_KN2_N6_16: Dict[int, int] = {
    6: 6,
    7: 15,
    8: 41,
    9: 114,
    10: 265,
    11: 448,
    12: 625,
    13: 810,
    14: 987,
    15: 1172,
    16: 1349,
}

T_MAX_KN2_N6_16: Dict[int, int] = {
    6: 11,
    7: 15,
    8: 20,
    9: 27,
    10: 34,
    11: 43,
    12: 53,
    13: 63,
    14: 75,
    15: 87,
    16: 100,
}

KN2_EXTREMAL_WITNESSES: Dict[int, str] = {
    "6": "6: 0 1 3; 0 1 4; 0 1 5; 0 2 3; 0 2 4; 0 2 5; 1 2 4; 2 3 4; 3 4 5; 1 2 5; 1 2 3",
    "7": "7: 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 3 4; 0 5 6; 1 2 3; 1 2 4; 4 5 6; 1 2 6; 1 2 5",
    "8": "8: 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 3 4; 0 3 5; 0 4 6; 0 5 7; 0 6 7; 1 4 5; 3 4 5; 3 6 7; 1 2 7; 1 2 6",
    "9": "9: 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 3 4; 0 3 5; 0 3 6; 0 4 5; 0 4 7; 0 5 8; 0 6 7; 0 6 8; 0 7 8; 1 2 3; 1 2 6; 4 5 6; 3 7 8; 2 5 7; 2 4 8",
    "10": "10: 0 1 2; 0 1 3; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 5 6; 0 5 7; 0 6 8; 0 7 8; 1 2 3; 2 3 9; 7 8 9; 5 6 7; 4 5 8; 1 4 9",
    "11": "11: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 10; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 10; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 5 6; 0 5 7; 0 5 9; 0 6 8; 0 6 9; 0 7 8; 0 7 9; 0 8 9; 0 9 10; 3 4 9; 3 4 10; 6 7 10; 5 8 10; 2 7 8; 1 5 6; 1 2 9",
    "12": "12: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 2 11; 0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 11; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 11; 0 5 6; 0 5 7; 0 5 8; 0 5 9; 0 5 10; 0 5 11; 0 6 7; 0 6 8; 0 6 10; 0 7 9; 0 7 10; 0 8 9; 0 8 10; 0 9 11; 0 10 11; 4 5 10; 4 5 11; 6 9 10; 3 6 8; 7 8 11; 2 3 10; 1 6 11; 1 2 7",
    "13": "13: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 1 11; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 2 10; 0 2 12; 0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 3 12; 0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 12; 0 5 7; 0 5 8; 0 5 9; 0 5 10; 0 5 11; 0 5 12; 0 6 7; 0 6 8; 0 6 9; 0 6 10; 0 6 11; 0 6 12; 0 7 8; 0 7 9; 0 7 11; 0 8 10; 0 8 11; 0 9 10; 0 9 11; 0 10 11; 0 11 12; 5 6 11; 5 6 12; 8 9 12; 7 10 12; 4 9 10; 3 7 8; 3 4 11; 1 11 12",
    "14": "14: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 1 11; 0 1 12; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 2 10; 0 2 11; 0 2 12; 0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 3 11; 0 3 13; 0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 11; 0 4 13; 0 5 6; 0 5 7; 0 5 8; 0 5 9; 0 5 10; 0 5 11; 0 5 13; 0 6 8; 0 6 9; 0 6 10; 0 6 11; 0 6 12; 0 6 13; 0 7 8; 0 7 9; 0 7 10; 0 7 11; 0 7 12; 0 7 13; 0 8 9; 0 8 10; 0 8 12; 0 9 11; 0 9 12; 0 10 11; 0 10 12; 0 11 12; 0 12 13; 6 7 12; 6 7 13; 3 10 11; 9 10 13; 4 5 12; 2 5 9; 8 11 13; 1 4 8; 1 2 13",
    "15": "15: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 1 11; 0 1 12; 0 1 13; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 2 10; 0 2 11; 0 2 12; 0 2 13; 0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 3 11; 0 3 12; 0 3 14; 0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 11; 0 4 12; 0 4 14; 0 5 6; 0 5 7; 0 5 8; 0 5 9; 0 5 10; 0 5 11; 0 5 12; 0 5 14; 0 6 7; 0 6 8; 0 6 9; 0 6 10; 0 6 11; 0 6 12; 0 6 14; 0 7 9; 0 7 10; 0 7 11; 0 7 12; 0 7 13; 0 7 14; 0 8 9; 0 8 10; 0 8 11; 0 8 12; 0 8 13; 0 8 14; 0 9 10; 0 9 11; 0 9 13; 0 10 12; 0 10 13; 0 11 12; 0 11 13; 0 12 13; 0 13 14; 7 8 13; 7 8 14; 3 11 12; 10 11 14; 5 6 13; 9 12 14; 6 9 10; 2 4 5; 1 13 14",
    "16": "16: 0 1 2; 0 1 3; 0 1 4; 0 1 5; 0 1 6; 0 1 7; 0 1 8; 0 1 9; 0 1 10; 0 1 11; 0 1 12; 0 1 13; 0 1 14; 0 2 3; 0 2 4; 0 2 5; 0 2 6; 0 2 7; 0 2 8; 0 2 9; 0 2 10; 0 2 11; 0 2 12; 0 2 13; 0 2 14; 0 3 4; 0 3 5; 0 3 6; 0 3 7; 0 3 8; 0 3 9; 0 3 10; 0 3 11; 0 3 12; 0 3 13; 0 3 15; 0 4 5; 0 4 6; 0 4 7; 0 4 8; 0 4 9; 0 4 10; 0 4 11; 0 4 12; 0 4 13; 0 4 15; 0 5 6; 0 5 7; 0 5 8; 0 5 9; 0 5 10; 0 5 11; 0 5 12; 0 5 13; 0 5 15; 0 6 7; 0 6 8; 0 6 9; 0 6 10; 0 6 11; 0 6 12; 0 6 13; 0 6 15; 0 7 8; 0 7 9; 0 7 10; 0 7 11; 0 7 12; 0 7 13; 0 7 15; 0 8 10; 0 8 11; 0 8 12; 0 8 13; 0 8 14; 0 8 15; 0 9 10; 0 9 11; 0 9 12; 0 9 13; 0 9 14; 0 9 15; 0 10 11; 0 10 12; 0 10 14; 0 11 13; 0 11 14; 0 12 13; 0 12 14; 0 13 14; 0 14 15; 8 9 14; 8 9 15; 11 12 14; 6 7 14; 5 7 13; 10 13 15; 2 6 10; 1 3 4; 2 12 15"
}

PG24_HYPEROVAL_EXT79_WITNESS: str = "15: 0 1 2; 0 3 6; 0 4 8; 0 4 9; 0 4 10; 0 4 13; 0 5 7; 0 5 10; 0 5 12; 0 7 10; 0 7 12; 0 8 9; 0 8 13; 0 9 13; 0 10 12; 0 11 14; 1 3 8; 1 3 11; 1 3 12; 1 3 14; 1 4 6; 1 4 10; 1 4 14; 1 5 9; 1 6 10; 1 6 14; 1 7 13; 1 8 11; 1 8 12; 1 10 14; 1 11 12; 2 3 7; 2 3 9; 2 3 14; 2 4 12; 2 5 6; 2 5 7; 2 5 11; 2 5 13; 2 6 11; 2 6 13; 2 7 9; 2 7 14; 2 8 10; 2 9 14; 2 11 13; 3 4 5; 3 7 9; 3 7 14; 3 8 11; 3 8 12; 3 9 14; 3 10 13; 3 11 12; 4 6 10; 4 6 14; 4 7 11; 4 8 9; 4 8 13; 4 9 13; 4 10 14; 5 6 11; 5 6 13; 5 7 10; 5 7 12; 5 8 14; 5 10 12; 5 11 13; 6 7 8; 6 9 12; 6 10 14; 6 11 13; 7 9 14; 7 10 12; 8 9 13; 8 11 12; 8 11 13; 9 10 11; 12 13 14"


def closed_form_a_iso_kn2(n: int) -> int:
    """Exact period-2 linear closed form for A_iso(n, n - 2) for all n >= 11."""
    if n < 11:
        raise ValueError("closed form holds for n >= 11")
    parity_term = -2 if (n % 2 == 0) else 2
    return 181 * n - 1545 + parity_term


def parse_and_verify_witness(line: str) -> Tuple[bool, int, int, int]:
    """Verify an Erdos 643 single-line witness 'n: a b c; ...'.
    Returns (valid, n, num_triples, max_degree).
    """
    head, sep, body = line.partition(":")
    if not sep:
        return (False, -1, 0, 0)
    n = int(head.strip())
    masks: List[int] = []
    deg = [0] * n
    seen_triples: Set[Tuple[int, int, int]] = set()
    for part in body.replace(",", " ").split(";"):
        s = part.strip()
        if not s:
            continue
        toks = [int(x) for x in s.split()]
        if len(toks) != 3:
            return (False, n, 0, 0)
        a, b, c = sorted(toks)
        if not (0 <= a < b < c < n):
            return (False, n, 0, 0)
        t = (a, b, c)
        if t in seen_triples:
            return (False, n, 0, 0)
        seen_triples.add(t)
        masks.append((1 << a) | (1 << b) | (1 << c))
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
    seen_u6: Set[int] = set()
    m = len(masks)
    for i in range(m):
        mi = masks[i]
        for j in range(i + 1, m):
            mj = masks[j]
            if (mi & mj) == 0:
                u6 = mi | mj
                if u6 in seen_u6:
                    return (False, n, m, max(deg) if deg else 0)
                seen_u6.add(u6)
    return (True, n, m, max(deg) if deg else 0)


def build_pg24_lines() -> List[Tuple[int, int, int, int, int]]:
    """Construct the 21 lines of PG(2, 4) on {0..20} over GF(4)."""
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]

    def norm_vec(v: Tuple[int, int, int]) -> Tuple[int, int, int]:
        for x in v:
            if x != 0:
                inv = 1 if x == 1 else (3 if x == 2 else 2)
                return (mul[v[0]][inv], mul[v[1]][inv], mul[v[2]][inv])
        raise ValueError("zero vector")

    pts = sorted(
        {
            norm_vec((a, b, c))
            for a in range(4)
            for b in range(4)
            for c in range(4)
            if (a, b, c) != (0, 0, 0)
        }
    )
    lines = {
        tuple(
            sorted(
                idx
                for idx, p in enumerate(pts)
                if (mul[u[0]][p[0]] ^ mul[u[1]][p[1]] ^ mul[u[2]][p[2]]) == 0
            )
        )
        for u in pts
    }
    return sorted(lines)


def build_ag24_witness() -> str:
    """Construct AG(2, 4) (n = 16, 20 lines of 4 points = 80 triples) by deleting one PG(2, 4) line."""
    lines21 = build_pg24_lines()
    inf_line = set(lines21[0])
    rem = sorted(set(range(21)) - inf_line)
    remap = {old: new for new, old in enumerate(rem)}
    triples = []
    for ln in lines21[1:]:
        pts4 = sorted(remap[x] for x in ln if x not in inf_line)
        for t in itertools.combinations(pts4, 3):
            triples.append(t)
    triples.sort()
    return "16: " + "; ".join(f"{a} {b} {c}" for a, b, c in triples)
