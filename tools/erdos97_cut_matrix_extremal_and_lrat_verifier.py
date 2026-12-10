#!/usr/bin/env python3
"""Zero-dependency stdlib verifier for Fishburn-Reeds-Aggarwal convex polygon cut matrices
(Erdos Problem 97 / arXiv:1009.2216v3): 12-matrix 1-entry acute-angle basis completion,
exact n=1..4/5 enumeration, U_dl(7)=19 super-linear breakaway, and Pure-RUP LRAT checker."""
from __future__ import annotations
from itertools import combinations
from typing import Dict, List, Sequence, Tuple

Matrix = Tuple[Tuple[int, ...], ...]

S2: Matrix = ((1, 1), (1, 1))
G_AGG: Matrix = ((1, 1, 0), (0, 0, 1), (1, 0, 1))
H_AGG: Matrix = ((1, 0, 1), (1, 0, 0), (0, 1, 1))
C_AGG: Matrix = ((1, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1))
C1_AGG: Matrix = ((1, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1))
C2_AGG: Matrix = ((1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 0, 1, 1))
C3_AGG: Matrix = ((1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 1))
J3_MINUS: Matrix = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
W7_NONCYCLE: Matrix = ((1, 0, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 0))
E_AGG: Matrix = ((1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 0))

D7_INT_WITNESS: Tuple[Tuple[int, ...], ...] = (
    (1, 10, 13, 54, 60, 60, 60),
    (10, 18, 20, 60, 65, 62, 60),
    (13, 20, 21, 60, 64, 60, 57),
    (54, 60, 60, 68, 71, 66, 60),
    (60, 65, 64, 71, 73, 67, 60),
    (60, 62, 60, 66, 67, 60, 52),
    (60, 60, 55, 60, 60, 52, 1),
)

CUT20_10X10_WITNESS: Tuple[str, ...] = (
    "0000001011",
    "0000010101",
    "0000100110",
    "0000111000",
    "0011000001",
    "0101000010",
    "1001000100",
    "0110001000",
    "1010010000",
    "1100100000",
)

def make_staircase_s(n: int) -> Matrix:
    m = [[0] * n for _ in range(n)]
    m[n - 1][n - 1] = 1
    m[0][n - 1] = 1
    for i in range(1, n):
        m[i - 1][n - i - 1] = 1
        m[i][n - i - 1] = 1
    return tuple(tuple(r) for r in m)

def make_staircase_t(n: int) -> Matrix:
    m = [[0] * n for _ in range(n)]
    m[0][0] = 1
    m[n - 1][0] = 1
    for i in range(1, n):
        m[i - 1][n - i] = 1
        m[i][n - i] = 1
    return tuple(tuple(r) for r in m)

def is_1entry_acute(mat: Matrix) -> bool:
    d, e = len(mat), len(mat[0])
    if not (2 <= d <= 4 and 2 <= e <= 4):
        return False
    if mat[0][0] != 1 or mat[d - 1][e - 1] != 1:
        return False
    return (
        any(mat[r1][0] == 1 for r1 in range(1, d))
        and any(mat[0][c1] == 1 for c1 in range(1, e))
        and any(mat[r2][e - 1] == 1 for r2 in range(d - 1))
        and any(mat[d - 1][c2] == 1 for c2 in range(e - 1))
    )

def contains_pattern(a: Matrix, p: Matrix) -> bool:
    na, ma, np_, mp = len(a), len(a[0]), len(p), len(p[0])
    if np_ > na or mp > ma:
        return False
    ones = [(r, c) for r in range(np_) for c in range(mp) if p[r][c] == 1]
    for rows in combinations(range(na), np_):
        for cols in combinations(range(ma), mp):
            if all(a[rows[r]][cols[c]] == 1 for r, c in ones):
                return True
    return False

def minimal_1entry_acute_basis() -> List[Matrix]:
    cands: List[Matrix] = []
    for d in range(2, 5):
        for e in range(2, 5):
            for bits in range(1 << (d * e)):
                mat = tuple(tuple((bits >> (r * e + c)) & 1 for c in range(e)) for r in range(d))
                if is_1entry_acute(mat):
                    cands.append(mat)
    basis: List[Matrix] = []
    for m in sorted(cands, key=lambda x: (len(x) + len(x[0]), sum(sum(r) for r in x))):
        if not any(contains_pattern(m, b) for b in basis):
            basis.append(m)
    return basis

def verify_int_distance_like(mat: Tuple[Tuple[int, ...], ...], unit_val: int) -> int:
    n1, n2 = len(mat), len(mat[0])
    for r in range(n1):
        for c in range(n2):
            if mat[r][c] <= 0:
                raise ValueError(f"Non-positive entry at {(r, c)}")
    for r1, r2 in combinations(range(n1), 2):
        for c1, c2 in combinations(range(n2), 2):
            if not (mat[r1][c1] + mat[r2][c2] < mat[r1][c2] + mat[r2][c1]):
                raise ValueError(f"Diagonal violation at {(r1, r2, c1, c2)}")
            tl, br = mat[r1][c1], mat[r2][c2]
            acute = (
                any(tl >= mat[r][c1] for r in range(r1 + 1, r2 + 1))
                and any(tl >= mat[r1][c] for c in range(c1 + 1, c2 + 1))
                and any(br >= mat[r][c2] for r in range(r1, r2))
                and any(br >= mat[r2][c] for c in range(c1, c2))
            )
            if acute:
                raise ValueError(f"Acute-angle submatrix at {(r1, r2, c1, c2)}")
    return sum(1 for r in range(n1) for c in range(n2) if mat[r][c] == unit_val)

def count_avoiding_square(n: int, patterns: Sequence[Matrix]) -> int:
    seen = set()
    for p in patterns:
        np_, mp = len(p), len(p[0])
        if np_ > n or mp > n:
            continue
        ones = [(r, c) for r in range(np_) for c in range(mp) if p[r][c] == 1]
        for rows in combinations(range(n), np_):
            for cols in combinations(range(n), mp):
                mask = 0
                for r, c in ones:
                    mask |= 1 << (rows[r] * n + cols[c])
                seen.add(mask)
    min_masks: List[int] = []
    for m in sorted(seen, key=lambda x: x.bit_count()):
        if not any((q & m) == q for q in min_masks):
            min_masks.append(m)
    by_row: List[List[int]] = [[] for _ in range(n)]
    for m in min_masks:
        mx = max(idx // n for idx in range(n * n) if (m >> idx) & 1)
        by_row[mx].append(m)
    states = [0]
    for r in range(n):
        nxt = []
        shift = r * n
        checks = by_row[r]
        for st in states:
            for rb in range(1 << n):
                cand = st | (rb << shift)
                if not any((cand & fm) == fm for fm in checks):
                    nxt.append(cand)
        states = nxt
    return len(states)

def verify_pure_rup_lrat(clauses: Sequence[Sequence[int]], lrat_lines: Sequence[str]) -> int:
    db: Dict[int, Tuple[int, ...]] = {idx + 1: tuple(cl) for idx, cl in enumerate(clauses)}
    derived_empty = False
    for line in lrat_lines:
        toks = [int(x) for x in line.split()]
        if not toks:
            continue
        cid = toks[0]
        z1 = toks.index(0, 1)
        cl = tuple(toks[1:z1])
        z2 = toks.index(0, z1 + 1)
        hints = toks[z1 + 1 : z2]
        if any(h <= 0 for h in hints):
            raise ValueError(f"RAT hint forbidden (RAT=0 policy): {hints}")
        falsified = set(cl)
        conflict = False
        for h in hints:
            hcl = db.get(h)
            if hcl is None:
                raise ValueError(f"Unknown hint id {h} at step {cid}")
            rem = [l for l in hcl if l not in falsified]
            if len(rem) == 0:
                conflict = True
                break
            if len(rem) == 1:
                u = rem[0]
                if -u not in falsified:
                    falsified.add(-u)
            else:
                raise ValueError(f"Non-unit hint {h} at step {cid}")
        if not conflict:
            raise ValueError(f"Hint chain did not reach conflict at step {cid}")
        db[cid] = cl
        if len(cl) == 0:
            derived_empty = True
            break
    if not derived_empty:
        raise ValueError("Empty clause not derived")
    return len(lrat_lines)
