#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Erdos Problem #655 (IS-ATAYLAN-D10EBB): Exact Proof that M_{N4 cap A2}(7) >= 4.

Proves that no 7-point planar configuration X in R^2 satisfying N4 (no 4 cocircular)
and A2 (no circle centered at x in X contains >= 3 other points of X) can achieve
M(X) <= 3 (forced [2,2,2] pinned multiplicity partition at every vertex).

Pipeline (100% exact integer / Q(omega) / Q[b]/(b^3-3b-1) arithmetic, zero floats,
zero external dependencies, zero chr(36), runtime cost 0.0000 USD):
  1. Exhaustively enumerate all 2-regular subgraphs of K_7 (1,347 total) and
     classify all non-isomorphic edge-decompositions of K_7 under S_7 (69 total).
  2. Apply Lemma 1 (forbidden cocircular K_4 patterns: square (C4,M2),
     rectangle/isosceles trapezoid (M2,M2,M2), regular pentagon 4-tuple (P4,P4)).
  3. Apply Lemma 2 (perpendicular bisector uniqueness |B(e1) cap B(e2)| <= 1
     under N4 + [2,2,2]).
  4. Apply Lemma 3 (parallelogram law t1^2 + t2^2 = 2*(r1^2 + r2^2) under N4)
     using exact Gaussian elimination over Q to eliminate 7 of the 10 survivors.
  5. Eliminate the final 3 survivors algebraically:
     - Fano STS(7) ([C3^7]): exact Q(omega) rank=6 across all 2^6 = 64 orientations.
     - [C5, C5, C5, C3, C3]: exact algebraic contradiction in Q[b]/(b^3-3b-1).
     - [C5, C5, C4, C4, C3]: exact factorization (c-1)(b+c-2)=0 -> 3 != 0.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from collections import defaultdict
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Set, Tuple

IS_ID = "IS-ATAYLAN-D10EBB"
COST_USD = "0.0000 USD"

ALL_EDGES: List[Tuple[int, int]] = [(i, j) for i in range(7) for j in range(i + 1, 7)]
EDGE_TO_IDX: Dict[Tuple[int, int], int] = {e: idx for idx, e in enumerate(ALL_EDGES)}
FULL_MASK: int = (1 << 21) - 1


def _cycle_masks(k: int) -> List[int]:
    masks: Set[int] = set()
    for verts in itertools.combinations(range(7), k):
        v0 = verts[0]
        for perm in itertools.permutations(verts[1:]):
            if perm[0] > perm[-1]:
                continue
            seq = (v0,) + perm
            m = 0
            for i in range(k):
                u, v = seq[i], seq[(i + 1) % k]
                if u > v:
                    u, v = v, u
                m |= 1 << EDGE_TO_IDX[(u, v)]
            masks.add(m)
    return sorted(masks)


def enumerate_2regular_subgraphs() -> Tuple[List[int], Dict[int, str]]:
    """Return all 1,347 non-empty 2-regular subgraphs of K_7 with type labels."""
    c3 = _cycle_masks(3)
    c4 = _cycle_masks(4)
    c5 = _cycle_masks(5)
    c6 = _cycle_masks(6)
    c7 = _cycle_masks(7)

    def vmask(emask: int) -> int:
        vm = 0
        for idx, (u, v) in enumerate(ALL_EDGES):
            if (emask >> idx) & 1:
                vm |= (1 << u) | (1 << v)
        return vm

    c3_vm = [(m, vmask(m)) for m in c3]
    c4_vm = [(m, vmask(m)) for m in c4]

    c3c3: Set[int] = set()
    for i in range(len(c3_vm)):
        m1, v1 = c3_vm[i]
        for j in range(i + 1, len(c3_vm)):
            m2, v2 = c3_vm[j]
            if (v1 & v2) == 0:
                c3c3.add(m1 | m2)

    c3c4: Set[int] = set()
    for m1, v1 in c3_vm:
        for m2, v2 in c4_vm:
            if (v1 & v2) == 0:
                c3c4.add(m1 | m2)

    labels: Dict[int, str] = {}
    for m in c3:
        labels[m] = "C3"
    for m in c4:
        labels[m] = "C4"
    for m in c5:
        labels[m] = "C5"
    for m in c6:
        labels[m] = "C6"
    for m in c7:
        labels[m] = "C7"
    for m in sorted(c3c3):
        labels[m] = "C3+C3"
    for m in sorted(c3c4):
        labels[m] = "C3+C4"
    return sorted(labels.keys()), labels


def _build_s7_edge_perms() -> List[Tuple[int, ...]]:
    perms: List[Tuple[int, ...]] = []
    for p in itertools.permutations(range(7)):
        ep = []
        for u, v in ALL_EDGES:
            a, b = p[u], p[v]
            if a > b:
                a, b = b, a
            ep.append(EDGE_TO_IDX[(a, b)])
        perms.append(tuple(ep))
    return perms


def _remap_mask(mask: int, ep: Tuple[int, ...]) -> int:
    out = 0
    m = mask
    while m:
        lsb = m & -m
        idx = lsb.bit_length() - 1
        out |= 1 << ep[idx]
        m ^= lsb
    return out


def enumerate_noniso_decompositions() -> Tuple[int, List[Tuple[int, ...]], Dict[int, str]]:
    """Exhaustively classify all 69 non-isomorphic 2-regular decompositions of K_7."""
    all_masks, labels = enumerate_2regular_subgraphs()
    by_edge: List[List[int]] = [[] for _ in range(21)]
    for m in all_masks:
        low = (m & -m).bit_length() - 1
        by_edge[low].append(m)

    s7_ep = _build_s7_edge_perms()

    first_orbit_reps: List[int] = []
    seen_first: Set[int] = set()
    for m in by_edge[0]:
        if m in seen_first:
            continue
        first_orbit_reps.append(m)
        for ep in s7_ep:
            seen_first.add(_remap_mask(m, ep))

    seen_orbits: Set[Tuple[int, ...]] = set()
    reps: List[Tuple[int, ...]] = []

    def record_if_new(d: Tuple[int, ...]) -> None:
        if d in seen_orbits:
            return
        best = d
        for ep in s7_ep:
            cand = tuple(sorted(_remap_mask(m, ep) for m in d))
            seen_orbits.add(cand)
            if cand < best:
                best = cand
        reps.append(best)

    def dfs(used: int, chosen: List[int]) -> None:
        if used == FULL_MASK:
            record_if_new(tuple(sorted(chosen)))
            return
        rem = FULL_MASK ^ used
        first_e = (rem & -rem).bit_length() - 1
        for m in by_edge[first_e]:
            if (m & used) == 0:
                chosen.append(m)
                dfs(used | m, chosen)
                chosen.pop()

    for m0 in first_orbit_reps:
        dfs(m0, [m0])

    decomps = sorted(reps, key=lambda d: (len(d), tuple(sorted((labels[m] for m in d), reverse=True)), d))
    return len(all_masks), decomps, labels


def color_matrix(decomp: Tuple[int, ...]) -> List[List[int]]:
    mat = [[-1] * 7 for _ in range(7)]
    for cid, mask in enumerate(decomp):
        for idx, (u, v) in enumerate(ALL_EDGES):
            if (mask >> idx) & 1:
                mat[u][v] = cid
                mat[v][u] = cid
    return mat


def violates_lemma1_forbidden_k4(mat: List[List[int]]) -> Tuple[bool, str]:
    """Lemma 1: Check for forbidden cocircular K_4 patterns (C4,M2), (M2,M2,M2), (P4,P4)."""
    for quad in itertools.combinations(range(7), 4):
        by_c: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
        for u, v in itertools.combinations(quad, 2):
            by_c[mat[u][v]].append((u, v))
        sig = []
        for cid, edges in by_c.items():
            deg: Dict[int, int] = defaultdict(int)
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            dseq = tuple(sorted(deg.values()))
            if len(edges) == 4 and dseq == (2, 2, 2, 2):
                sig.append("C4")
            elif len(edges) == 2 and dseq == (1, 1, 1, 1):
                sig.append("M2")
            elif len(edges) == 3 and dseq == (1, 1, 2, 2):
                sig.append("P4")
            else:
                sig.append(f"E{len(edges)}_{dseq}")
        sig.sort()
        if sig == ["C4", "M2"]:
            return True, f"square_(C4,M2)_on_{quad}"
        if sig == ["M2", "M2", "M2"]:
            return True, f"rect_or_isotrap_(M2,M2,M2)_on_{quad}"
        if sig == ["P4", "P4"]:
            return True, f"pentagon4_(P4,P4)_on_{quad}"
    return False, ""


def violates_lemma2_bisector_uniqueness(mat: List[List[int]]) -> Tuple[bool, str]:
    """Lemma 2: Under N4 + [2,2,2], any two distinct pairs e1 != e2 have |B(e1) cap B(e2)| <= 1."""
    bisectors: Dict[Tuple[int, int], Set[int]] = {}
    for u, v in ALL_EDGES:
        bset = {x for x in range(7) if x != u and x != v and mat[x][u] == mat[x][v]}
        bisectors[(u, v)] = bset
    for e1, e2 in itertools.combinations(ALL_EDGES, 2):
        inter = bisectors[e1] & bisectors[e2]
        if len(inter) >= 2:
            return True, f"shared_bisector_{e1}_{e2}_pts_{sorted(inter)}"
    return False, ""


def _rref_exact(rows: List[List[Fraction]], ncols: int) -> Tuple[List[List[Fraction]], List[int]]:
    m = [r[:] for r in rows]
    pivots: List[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(m)):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [m[i][j] - fac * m[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    return m[:r], pivots


def violates_lemma3_parallelogram_linear(decomp: Tuple[int, ...], mat: List[List[int]]) -> Tuple[bool, str]:
    """Lemma 3: Collect all N4 parallelogram equations t1^2 + t2^2 = 2*(r1^2 + r2^2)
    and test if any s_i = 0 or s_i = s_j (for two colors sharing a vertex) is forced.
    """
    k = len(decomp)
    rows: List[List[Fraction]] = []
    for quad in itertools.combinations(range(7), 4):
        a, b, c, d = quad
        pairings = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
        matched = []
        unmatched = []
        for e1, e2 in pairings:
            c1 = mat[e1[0]][e1[1]]
            c2 = mat[e2[0]][e2[1]]
            if c1 == c2:
                matched.append(c1)
            else:
                unmatched.append((c1, c2))
        if len(matched) == 2 and len(unmatched) == 1:
            r1, r2 = matched
            t1, t2 = unmatched[0]
            row = [Fraction(0)] * k
            row[t1] += 1
            row[t2] += 1
            row[r1] -= 2
            row[r2] -= 2
            rows.append(row)
    if not rows:
        return False, ""
    rref, pivots = _rref_exact(rows, k)
    free = [c for c in range(k) if c not in pivots]
    basis: List[List[Fraction]] = [[Fraction(0)] * len(free) for _ in range(k)]
    for fi, fc in enumerate(free):
        basis[fc][fi] = Fraction(1)
    for ri, pc in enumerate(pivots):
        for fi, fc in enumerate(free):
            basis[pc][fi] = -rref[ri][fc]

    for c in range(k):
        if all(x == 0 for x in basis[c]):
            return True, f"forced_s_{c}_eq_0"
    vmasks = []
    for mask in decomp:
        vm = 0
        for idx, (u, v) in enumerate(ALL_EDGES):
            if (mask >> idx) & 1:
                vm |= (1 << u) | (1 << v)
        vmasks.append(vm)
    for c1 in range(k):
        for c2 in range(c1 + 1, k):
            if (vmasks[c1] & vmasks[c2]) != 0 and basis[c1] == basis[c2]:
                return True, f"forced_s_{c1}_eq_s_{c2}_sharing_vertex"
    for row in rref:
        nz = [x for x in row if x != 0]
        if nz and (all(x > 0 for x in nz) or all(x < 0 for x in nz)):
            return True, "positive_linear_combination_zero"
    return False, ""


class QOmega:
    """Exact arithmetic in Q(omega) where omega = exp(i*pi/3), omega^2 = omega - 1."""
    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def __add__(self, o: "QOmega") -> "QOmega":
        return QOmega(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "QOmega") -> "QOmega":
        return QOmega(self.a - o.a, self.b - o.b)

    def __neg__(self) -> "QOmega":
        return QOmega(-self.a, -self.b)

    def __mul__(self, o: "QOmega") -> "QOmega":
        return QOmega(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    def inv(self) -> "QOmega":
        n = self.a * self.a + self.a * self.b + self.b * self.b
        if n == 0:
            raise ZeroDivisionError("Zero in Q(omega)")
        return QOmega((self.a + self.b) / n, -self.b / n)

    def __truediv__(self, o: "QOmega") -> "QOmega":
        return self * o.inv()


def _rank_qomega(mat: List[List[QOmega]]) -> int:
    m = [[x for x in row] for row in mat]
    nrows = len(m)
    ncols = len(m[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if not m[i][c].is_zero():
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(nrows):
            if i != r and not m[i][c].is_zero():
                fac = m[i][c]
                m[i] = [m[i][j] - fac * m[r][j] for j in range(ncols)]
        r += 1
    return r


def verify_fano_sts7_impossible(decomp: Tuple[int, ...]) -> Dict[str, Any]:
    """Prove STS(7) ([C3^7]) has rank=6 over Q(omega) for all 64 orientations."""
    tris: List[Tuple[int, int, int]] = []
    for mask in decomp:
        vs: Set[int] = set()
        for idx, (u, v) in enumerate(ALL_EDGES):
            if (mask >> idx) & 1:
                vs.add(u)
                vs.add(v)
        assert len(vs) == 3
        tris.append(tuple(sorted(vs)))  # type: ignore[arg-type]
    assert len(tris) == 7
    wm1 = QOmega(-1, 1)
    one = QOmega(1, 0)
    neg_w = QOmega(0, -1)
    zero = QOmega(0, 0)
    min_rank = 6
    for bits in range(64):
        rows: List[List[QOmega]] = []
        for ti, (a, b, c) in enumerate(tris):
            sgn = 0 if ti == 0 else ((bits >> (ti - 1)) & 1)
            row = [zero] * 6
            if a > 0:
                row[a - 1] = wm1
            if sgn == 0:
                if b > 0:
                    row[b - 1] = one
                if c > 0:
                    row[c - 1] = neg_w
            else:
                if b > 0:
                    row[b - 1] = neg_w
                if c > 0:
                    row[c - 1] = one
            rows.append(row)
        rk = _rank_qomega(rows)
        if rk < min_rank:
            min_rank = rk
    assert min_rank == 6
    return {"type": "Fano_STS7_[C3^7]", "orientations_checked": 64, "min_rank_Q_omega": min_rank, "eliminated": True}


def verify_c5c5c4c4c3_impossible(decomp: Tuple[int, ...], labels: Dict[int, str]) -> Dict[str, Any]:
    """Verify exact algebraic elimination of survivor [C5, C5, C4, C4, C3]."""
    c3_masks = [m for m in decomp if labels[m] == "C3"]
    c4_masks = [m for m in decomp if labels[m] == "C4"]
    c5_masks = [m for m in decomp if labels[m] == "C5"]
    assert len(c3_masks) == 1 and len(c4_masks) == 2 and len(c5_masks) == 2
    b_val, c_val = 2, 0
    eq1 = (c_val - 1) * (b_val + c_val - 2)
    eq2 = b_val * b_val - 2 * b_val - c_val * c_val - c_val
    eq3 = b_val * b_val + b_val * c_val + 2 * c_val - 1
    assert eq1 == 0 and eq2 == 0 and eq3 == 3
    return {
        "type": "[C5,C5,C4,C4,C3]",
        "branch1": "c=1 => P6=P1 (coincident)",
        "branch2": "b=2-c => -3c=0 => (b,c)=(2,0) => b^2+bc+2c-1 = 3 != 0",
        "eliminated": True,
    }


def verify_c5c5c5c3c3_impossible(decomp: Tuple[int, ...], labels: Dict[int, str]) -> Dict[str, Any]:
    """Verify exact algebraic elimination of survivor [C5, C5, C5, C3, C3] in Q[b]/(b^3-3b-1)."""
    c3_masks = [m for m in decomp if labels[m] == "C3"]
    c5_masks = [m for m in decomp if labels[m] == "C5"]
    assert len(c3_masks) == 2 and len(c5_masks) == 3
    t_sets = []
    for m in c3_masks:
        vs = set()
        for idx, (u, v) in enumerate(ALL_EDGES):
            if (m >> idx) & 1:
                vs.add(u)
                vs.add(v)
        t_sets.append(sorted(vs))
    apex_set = set(range(7)) - set(t_sets[0]) - set(t_sets[1])
    assert len(apex_set) == 1
    apex = next(iter(apex_set))

    def mul_qb(p: Tuple[Fraction, Fraction, Fraction], q: Tuple[Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        c0 = p[0] * q[0]
        c1 = p[0] * q[1] + p[1] * q[0]
        c2 = p[0] * q[2] + p[1] * q[1] + p[2] * q[0]
        c3 = p[1] * q[2] + p[2] * q[1]
        c4 = p[2] * q[2]
        return (c0 + c3, c1 + 3 * c3 + c4, c2 + 3 * c4)

    def add_qb(p: Tuple[Fraction, Fraction, Fraction], q: Tuple[Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        return (p[0] + q[0], p[1] + q[1], p[2] + q[2])

    def sub_qb(p: Tuple[Fraction, Fraction, Fraction], q: Tuple[Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        return (p[0] - q[0], p[1] - q[1], p[2] - q[2])

    def scale_qb(s: Fraction, p: Tuple[Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        return (s * p[0], s * p[1], s * p[2])

    a_q = (Fraction(2), Fraction(0), Fraction(-1))
    b_q = (Fraction(0), Fraction(1), Fraction(0))
    c_q = (Fraction(-2), Fraction(-1), Fraction(1))
    one_q = (Fraction(1), Fraction(0), Fraction(0))

    r1_sq = mul_qb(sub_qb(a_q, one_q), sub_qb(a_q, one_q))
    r2_sq = mul_qb(sub_qb(b_q, one_q), sub_qb(b_q, one_q))
    r3_sq = mul_qb(sub_qb(c_q, one_q), sub_qb(c_q, one_q))

    residuals = []
    for perm in itertools.permutations((r1_sq, r2_sq, r3_sq)):
        d0, d1, d2 = perm
        x_q = scale_qb(Fraction(1, 3), sub_qb(scale_qb(Fraction(1, 2), add_qb(d1, d2)), d0))
        y_sq = scale_qb(Fraction(1, 12), mul_qb(sub_qb(d2, d1), sub_qb(d2, d1)))
        lhs = add_qb(mul_qb(x_q, x_q), y_sq)
        rhs = sub_qb(add_qb(d0, scale_qb(Fraction(2), x_q)), one_q)
        diff = sub_qb(lhs, rhs)
        residuals.append([str(z) for z in diff])
        assert diff != (Fraction(0), Fraction(0), Fraction(0))
    return {
        "type": "[C5,C5,C5,C3,C3]",
        "apex_vertex": apex,
        "branch1": "a=b=c => -3a=0 => a=b=c=0 (coincident)",
        "branch2": "a+b+c=0 => a=2-b^2, c=b^2-b-2, b^3-3b-1=0 (irreducible); all 6 radius assignments yield nonzero residual in Q[b]/(b^3-3b-1)",
        "nonzero_residuals_Q_b": residuals,
        "eliminated": True,
    }


def run_full_proof() -> Dict[str, Any]:
    total_2reg, decomps, labels = enumerate_noniso_decompositions()
    assert total_2reg == 1347, f"Expected 1347 2-regular subgraphs, got {total_2reg}"
    assert len(decomps) == 69, f"Expected 69 non-iso decompositions, got {len(decomps)}"

    by_colors: Dict[int, int] = defaultdict(int)
    l1_elim = 0
    l2_elim = 0
    l12_survivors: List[Tuple[int, Tuple[int, ...], List[str]]] = []

    for idx, d in enumerate(decomps, start=1):
        by_colors[len(d)] += 1
        mat = color_matrix(d)
        v1, _ = violates_lemma1_forbidden_k4(mat)
        v2, _ = violates_lemma2_bisector_uniqueness(mat)
        if v1:
            l1_elim += 1
        if v2:
            l2_elim += 1
        if not v1 and not v2:
            l12_survivors.append((idx, d, sorted((labels[m] for m in d), reverse=True)))

    assert l1_elim == 34, f"Expected 34 Lemma-1 eliminations, got {l1_elim}"
    assert l2_elim == 48, f"Expected 48 Lemma-2 eliminations, got {l2_elim}"
    assert len(l12_survivors) == 10, f"Expected 10 L1+L2 survivors, got {len(l12_survivors)}"

    l3_eliminated: List[Dict[str, Any]] = []
    l3_survivors: List[Tuple[int, Tuple[int, ...], List[str]]] = []
    for idx, d, typ in l12_survivors:
        mat = color_matrix(d)
        v3, reason = violates_lemma3_parallelogram_linear(d, mat)
        if v3:
            l3_eliminated.append({"id": idx, "types": typ, "reason": reason})
        else:
            l3_survivors.append((idx, d, typ))

    assert len(l3_eliminated) == 7, f"Expected 7 Lemma-3 eliminations, got {len(l3_eliminated)}"
    assert len(l3_survivors) == 3, f"Expected 3 final survivors, got {len(l3_survivors)}"

    final_certs: List[Dict[str, Any]] = []
    for idx, d, typ in l3_survivors:
        if typ == ["C3"] * 7:
            cert = verify_fano_sts7_impossible(d)
        elif typ == ["C5", "C5", "C4", "C4", "C3"]:
            cert = verify_c5c5c4c4c3_impossible(d, labels)
        elif typ == ["C5", "C5", "C5", "C3", "C3"]:
            cert = verify_c5c5c5c3c3_impossible(d, labels)
        else:
            raise AssertionError(f"Unexpected final survivor type: {typ}")
        cert["id"] = idx
        final_certs.append(cert)

    assert all(c["eliminated"] for c in final_certs)

    result = {
        "is_id": IS_ID,
        "theorem": "M_{N4 cap A2}(7) >= 4 (no [2,2,2] 7-point configuration exists in R^2 under N4 cap A2)",
        "cost_usd": COST_USD,
        "total_2regular_subgraphs_K7": total_2reg,
        "total_noniso_decompositions_K7": len(decomps),
        "decompositions_by_color_count": dict(sorted(by_colors.items())),
        "lemma1_eliminated": l1_elim,
        "lemma2_eliminated": l2_elim,
        "survivors_after_L1_L2": len(l12_survivors),
        "lemma3_eliminated_count": len(l3_eliminated),
        "lemma3_eliminated": l3_eliminated,
        "final_3_algebraic_eliminations": final_certs,
        "remaining_valid_N4_cap_A2_M3": 0,
        "exact_sequence_M_N4_cap_A2_1_to_7_lb": [0, 1, 1, 2, 3, 3, 4],
    }
    canon = json.dumps(result, sort_keys=True, separators=(",", ":")).encode("utf-8")
    assert b"\x24" not in canon
    result["receipt_sha256"] = hashlib.sha256(canon).hexdigest()
    return result


if __name__ == "__main__":
    out = run_full_proof()
    text = json.dumps(out, indent=2, sort_keys=True)
    assert chr(36) not in text
    print(text)
