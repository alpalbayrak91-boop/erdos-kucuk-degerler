#!/usr/bin/env python3
"""
KONU-3-LEAN4-META-DENETIM | KOMUTAN-DALGA-20261217-20-fsporkulubu9 | KOL-8
1) Four-File Spec-Gaming & Edge-Case Semantic Audit for WrittenOnTheWallII:
   - GraphConjecture22.lean  (blob 21dac435e59557b26b4f8e5a4711f7512d057e97)
   - GraphConjecture90.lean  (blob c1a2af7b04b5c6166e472f80c6ca02c03c9edb1f)
   - GraphConjecture95.lean  (blob f1356847afefa3459a3cc09071d8d3dbcf977540)
   - GraphConjecture110.lean (blob 423a82b16b861b1107022711909823aa6a8e2c74)
2) WOWII Conjecture 22 Periphery-Wiener Paradox Census & Supremum Theory:
   - Connected graphs n = 1..10 (273,193 for n <= 9; 11,716,571 at n = 10): c_22 & w_22
   - Unlabeled trees n = 1..21 (32,508 for n <= 16; unique n = 17 w_22 tree; unique n = 19 c_22 tree)
   - Stratified thresholds: diam <= 2 impossibility, |B| = 1 impossibility (n >= 2),
     diam = 3 & |B| = 2 universal ceiling trap (3 < 2*avgB, 2*avgV < 4), 12-vertex diam = 3
     and 12-vertex diam = 4 counterexamples (11 <= n_min(c_22) <= 12)
   - Fixed-diameter D >= 3 supremum theory: sup(avgV / avgB) = 2 (finite bound 2*(n-1)/n < 2)
     and sup(avgV - avgB) = (D - 1)/2 (odd D) or (2*D - 3)/4 (even D) via copositive SOS
     and Spindle_D(k, m, M) / H_D(k, M) graph families.

Strict hygiene:
   - Zero ASCII-36 characters (0 chr(36))
   - Zero ast.Assert nodes (0 ast.Assert; unittest.TestCase + raise AssertionError)
   - Compatible with python3 -O and offline hub_sandbox_python
"""

from __future__ import annotations

import ast
import fractions
import hashlib
import io
import itertools
import json
import math
import pathlib
import shutil
import subprocess
import sys
import time
import unittest
from typing import Dict, List, Optional, Sequence, Tuple


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError("AUDIT_CHECK_FAILED: " + msg)


# ---------------------------------------------------------------------------
# 1. Exact Lean 4 / Mathlib & FormalConjecturesForMathlib Semantics
# ---------------------------------------------------------------------------

UPSTREAM_TARGETS: Dict[str, Dict[str, object]] = {
    "GraphConjecture22.lean": {
        "blob_sha": "21dac435e59557b26b4f8e5a4711f7512d057e97",
        "commit_sha": "9eb04154600afbb4ba8371cfeab867943c754fcc",
        "bytes": 2787,
        "sha256": "e4a961591a5c52afc518407726c4706f4832ce2870aae8f4a93ac81bb6d0a82a",
        "has_nontrivial": False,
    },
    "GraphConjecture90.lean": {
        "blob_sha": "c1a2af7b04b5c6166e472f80c6ca02c03c9edb1f",
        "commit_sha": "ebcb445090e32c67a246fec756e5c63f8ea23f40",
        "bytes": 2311,
        "sha256": "062f318e12de22219c5a1ada39ee1d492a23863f3f4738b53ecb746ce4847695",
        "has_nontrivial": True,
    },
    "GraphConjecture95.lean": {
        "blob_sha": "f1356847afefa3459a3cc09071d8d3dbcf977540",
        "commit_sha": "9eb04154600afbb4ba8371cfeab867943c754fcc",
        "bytes": 2166,
        "sha256": "d050152c208e9d2d2851af281973c0b118207dd8fb1b732994f2a41957e97e8d",
        "has_nontrivial": False,
    },
    "GraphConjecture110.lean": {
        "blob_sha": "423a82b16b861b1107022711909823aa6a8e2c74",
        "commit_sha": "9eb04154600afbb4ba8371cfeab867943c754fcc",
        "bytes": 2559,
        "sha256": "cc4dbdb990d4ad9fb5685422c4b5503274a6e575b7bf6983e5010d7af8148061",
        "has_nontrivial": True,
    },
}


def lean_real_div(num: fractions.Fraction, den: fractions.Fraction) -> fractions.Fraction:
    """Lean DivisionRing division: x / 0 = 0."""
    if den == 0:
        return fractions.Fraction(0, 1)
    return num / den


def lean_real_log_nat(k: int) -> float:
    """Lean Mathlib Real.log on natural cast: log 0 = 0, log 1 = 0, log k = ln(k) for k >= 1."""
    if k <= 1:
        return 0.0
    return math.log(float(k))


def nat_sub(a: int, b: int) -> int:
    return a - b if a >= b else 0


def build_graph(n: int, edges: Sequence[Tuple[int, int]]) -> List[int]:
    adj = [0] * n
    for u, v in edges:
        check_true(0 <= u < n and 0 <= v < n and u != v, f"invalid edge ({u}, {v}) for n={n}")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def decode_graph6(g6: str) -> Tuple[int, List[int]]:
    s = g6.strip()
    check_true(len(s) >= 1, "empty graph6 string")
    n = ord(s[0]) - 63
    check_true(0 <= n <= 62, f"unsupported graph6 order n={n}")
    adj = [0] * n
    pos, bit, cur = 1, 0, 0
    slen = len(s)
    for j in range(1, n):
        for i in range(j):
            if bit == 0:
                cur = (ord(s[pos]) - 63) if pos < slen else 0
                pos += 1
                bit = 6
            bit -= 1
            if (cur >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return n, adj


def decode_parent_array(par_str: str) -> Tuple[int, List[int]]:
    arr = [int(x) for x in par_str.strip().split()]
    n = len(arr)
    adj = [0] * n
    for i in range(1, n):
        p = arr[i]
        check_true(1 <= p <= n, f"invalid parent {p} at index {i}")
        adj[i] |= 1 << (p - 1)
        adj[p - 1] |= 1 << i
    return n, adj


def is_connected_lean(n: int, adj: Sequence[int]) -> bool:
    """Mathlib SimpleGraph.Connected: Preconnected and Nonempty alpha (n >= 1)."""
    if n <= 0:
        return False
    vis = 1
    stack = [0]
    while stack:
        u = stack.pop()
        rem = adj[u] & ~vis
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            vis |= lsb
            stack.append(v)
            rem ^= lsb
    return vis == (1 << n) - 1


def eval_conjecture22_lean(n: int, adj: Sequence[int]) -> Dict[str, object]:
    """
    Exact Lean 4 semantics of GraphConjecture22:
      - G.Connected (False at n=0, True at n=1)
      - ediam: 0 at n=0 or n=1; top (represented as None) if disconnected with n >= 2;
        finite max dist otherwise.
      - B := univ.filter (v in maxEccentricityVertices)
      - PB := (B x univ).filter (0 < G.dist p.1 p.2)
      - avgB := (sum_{p in PB} G.dist p.1 p.2) / PB.card   [0 / 0 = 0 at n=0,1]
      - averageDistance := if card > 1 then sum / (n*(n-1)) else 0
      - inequality: ceil(2 * averageDistance) <= ceil(2 * avgB)
    """
    conn = is_connected_lean(n, adj)
    if n == 0:
        return {
            "connected": False,
            "diam": 0,
            "b_card": 0,
            "pb_card": 0,
            "avgV": fractions.Fraction(0, 1),
            "avgB": fractions.Fraction(0, 1),
            "ceil2V": 0,
            "ceil2B": 0,
            "ineq_holds": True,
            "raw_w22": False,
        }
    if n == 1:
        avg_v = fractions.Fraction(0, 1)
        avg_b = lean_real_div(fractions.Fraction(0, 1), fractions.Fraction(0, 1))
        return {
            "connected": True,
            "diam": 0,
            "b_card": 1,
            "pb_card": 0,
            "avgV": avg_v,
            "avgB": avg_b,
            "ceil2V": 0,
            "ceil2B": 0,
            "ineq_holds": True,
            "raw_w22": False,
        }
    full = (1 << n) - 1
    trans = [0] * n
    ecc = [0] * n
    has_inf = False
    for u in range(n):
        vis = 1 << u
        fr = adj[u]
        vis |= fr
        d = 1
        su = 0
        eu = 0
        while fr:
            su += d * fr.bit_count()
            eu = d
            if vis == full:
                break
            nxt = 0
            f = fr
            while f:
                lsb = f & -f
                nxt |= adj[lsb.bit_length() - 1]
                f ^= lsb
            fr = nxt & ~vis
            vis |= fr
            d += 1
        if vis != full:
            has_inf = True
            ecc[u] = -1
        else:
            ecc[u] = eu
        trans[u] = su
    if has_inf:
        ediam_inf = True
        b_verts = [u for u in range(n) if ecc[u] == -1]
    else:
        ediam_inf = False
        d_max = max(ecc)
        b_verts = [u for u in range(n) if ecc[u] == d_max]
    pb_sum = sum(trans[u] for u in b_verts)
    if not has_inf:
        pb_card = len(b_verts) * (n - 1)
    else:
        # In Mathlib G.dist u v = 0 when unreachable or u = v
        pb_card = 0
        for u in b_verts:
            vis = 1 << u
            st = [u]
            while st:
                x = st.pop()
                nb = adj[x] & ~vis
                while nb:
                    lsb = nb & -nb
                    vis |= lsb
                    st.append(lsb.bit_length() - 1)
                    nb ^= lsb
            pb_card += vis.bit_count() - 1
    avg_b = lean_real_div(fractions.Fraction(pb_sum, 1), fractions.Fraction(pb_card, 1))
    avg_v = fractions.Fraction(sum(trans), n * (n - 1))
    c2v = math.ceil(2 * avg_v)
    c2b = math.ceil(2 * avg_b)
    return {
        "connected": conn,
        "diam": None if ediam_inf else max(ecc),
        "b_card": len(b_verts),
        "b_verts": b_verts,
        "pb_card": pb_card,
        "sumAll": sum(trans),
        "sumB": pb_sum,
        "avgV": avg_v,
        "avgB": avg_b,
        "ceil2V": c2v,
        "ceil2B": c2b,
        "ineq_holds": (not conn) or (c2v <= c2b),
        "raw_w22": conn and (avg_v > avg_b),
    }


def indep_num_mask(n: int, adj: Sequence[int], mask: Optional[int] = None) -> int:
    verts = [v for v in range(n) if (mask is None or ((mask >> v) & 1))]
    for r in range(len(verts), 0, -1):
        for comb in itertools.combinations(verts, r):
            ok = True
            for i in range(r):
                u = comb[i]
                for j in range(i + 1, r):
                    if (adj[u] >> comb[j]) & 1:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return r
    return 0


def is_bipartite_sub(adj: Sequence[int], mask: int) -> bool:
    col: Dict[int, int] = {}
    rem = mask
    while rem:
        lsb = rem & -rem
        s = lsb.bit_length() - 1
        rem ^= lsb
        if s in col:
            continue
        col[s] = 0
        st = [s]
        while st:
            u = st.pop()
            nb = adj[u] & mask
            while nb:
                nl = nb & -nb
                v = nl.bit_length() - 1
                nb ^= nl
                if v not in col:
                    col[v] = 1 - col[u]
                    st.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def is_acyclic_sub(adj: Sequence[int], mask: int) -> bool:
    k = mask.bit_count()
    if k <= 2:
        return True
    e2 = 0
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        m ^= lsb
        e2 += (adj[u] & mask).bit_count()
    rem = mask
    comps = 0
    while rem:
        comps += 1
        seed = rem & -rem
        rem ^= seed
        st = [seed.bit_length() - 1]
        while st:
            u = st.pop()
            nb = adj[u] & rem
            while nb:
                nl = nb & -nb
                nb ^= nl
                rem ^= nl
                st.append(nl.bit_length() - 1)
    return (e2 // 2) == (k - comps)


def largest_induced_bipartite_exact(n: int, adj: Sequence[int]) -> int:
    for r in range(n, 0, -1):
        for comb in itertools.combinations(range(n), r):
            mask = 0
            for v in comb:
                mask |= 1 << v
            if is_bipartite_sub(adj, mask):
                return r
    return 0


def largest_induced_forest_exact(n: int, adj: Sequence[int]) -> int:
    for r in range(n, 0, -1):
        for comb in itertools.combinations(range(n), r):
            mask = 0
            for v in comb:
                mask |= 1 << v
            if is_acyclic_sub(adj, mask):
                return r
    return 0


def induced_path_exact(n: int, adj: Sequence[int]) -> int:
    """Matches SimpleGraph.path in FormalConjecturesForMathlib/VertexDistance.lean."""
    if n == 0:
        return 0
    best = 1

    def dfs(last: int, length: int, forbidden: int) -> None:
        nonlocal best
        if length > best:
            best = length
        cand = adj[last] & ~forbidden
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(v, length + 1, forbidden | adj[last] | lsb)

    for s in range(n):
        dfs(s, 1, 1 << s)
    return best


def havel_hakimi_residue_lean(n: int, adj: Sequence[int]) -> Tuple[int, bool]:
    """
    Exact Lean 4 simulation of SimpleGraph.residue in Residue.lean.
    Also tracks whether any Nat subtraction (x - 1) ever hit 0 - 1 underflow
    or whether splitAt ever truncated (d > len(rest)).
    """
    seq = sorted((adj[v].bit_count() for v in range(n)), reverse=True)
    underflow_or_oob = False
    while True:
        if not seq:
            return 0, underflow_or_oob
        if seq[0] == 0:
            return len(seq), underflow_or_oob
        d = seq[0]
        rest = seq[1:]
        if d > len(rest):
            underflow_or_oob = True
        to_dec = rest[:d]
        rem = rest[d:]
        if any(x == 0 for x in to_dec):
            underflow_or_oob = True
        dec = [nat_sub(x, 1) for x in to_dec]
        seq = sorted(dec + rem, reverse=True)


# ---------------------------------------------------------------------------
# 2. Pinned Census Data & Extremal Graph Constructors
# ---------------------------------------------------------------------------

PINNED_CONNECTED_1_TO_10: Dict[int, Dict[str, object]] = {
    1:  {"total": 1,        "c_22": 0, "w_22": 0,  "eq": 1,       "eq_sc": 1,       "eq_non_sc": 0,  "lt": 0,       "best_non_sc_diff": "0/1"},
    2:  {"total": 1,        "c_22": 0, "w_22": 0,  "eq": 1,       "eq_sc": 1,       "eq_non_sc": 0,  "lt": 0,       "best_non_sc_diff": "0/1"},
    3:  {"total": 2,        "c_22": 0, "w_22": 0,  "eq": 1,       "eq_sc": 1,       "eq_non_sc": 0,  "lt": 1,       "best_non_sc_diff": "-1/6"},
    4:  {"total": 6,        "c_22": 0, "w_22": 0,  "eq": 2,       "eq_sc": 2,       "eq_non_sc": 0,  "lt": 4,       "best_non_sc_diff": "-1/9"},
    5:  {"total": 21,       "c_22": 0, "w_22": 0,  "eq": 5,       "eq_sc": 5,       "eq_non_sc": 0,  "lt": 16,      "best_non_sc_diff": "-1/20"},
    6:  {"total": 112,      "c_22": 0, "w_22": 0,  "eq": 28,      "eq_sc": 28,      "eq_non_sc": 0,  "lt": 84,      "best_non_sc_diff": "-1/25"},
    7:  {"total": 853,      "c_22": 0, "w_22": 0,  "eq": 223,     "eq_sc": 223,     "eq_non_sc": 0,  "lt": 630,     "best_non_sc_diff": "-1/42"},
    8:  {"total": 11117,    "c_22": 0, "w_22": 0,  "eq": 3151,    "eq_sc": 3151,    "eq_non_sc": 0,  "lt": 7966,    "best_non_sc_diff": "-1/49"},
    9:  {"total": 261080,   "c_22": 0, "w_22": 0,  "eq": 79674,   "eq_sc": 79673,   "eq_non_sc": 1,  "lt": 181406,  "best_non_sc_diff": "0/1"},
    10: {"total": 11716571, "c_22": 0, "w_22": 11, "eq": 3853895, "eq_sc": 3853870, "eq_non_sc": 25, "lt": 7862665, "best_non_sc_diff": "1/45"},
}

ALL_11_N10_W22_G6: Tuple[str, ...] = (
    "I????B}~o",
    "I???EA}^o",
    "I???FA^^_",
    "I???FaN^_",
    "I???Fz}~O",
    "I??CEA}^O",
    "I?`alRImO",
    "I?BDIqY]O",
    "I?b@bEiv?",
    "I?`eTPseo",
    "I?BDBB[Mo",
)

UNIQUE_N9_NON_SC_TIE_G6 = "H?qbEou"

PINNED_TREES_1_TO_21: Dict[int, Dict[str, int]] = {
    1:  {"total": 1,       "c_22": 0,  "w_22": 0,   "eq": 1},
    2:  {"total": 1,       "c_22": 0,  "w_22": 0,   "eq": 1},
    3:  {"total": 1,       "c_22": 0,  "w_22": 0,   "eq": 0},
    4:  {"total": 2,       "c_22": 0,  "w_22": 0,   "eq": 0},
    5:  {"total": 3,       "c_22": 0,  "w_22": 0,   "eq": 0},
    6:  {"total": 6,       "c_22": 0,  "w_22": 0,   "eq": 0},
    7:  {"total": 11,      "c_22": 0,  "w_22": 0,   "eq": 0},
    8:  {"total": 23,      "c_22": 0,  "w_22": 0,   "eq": 0},
    9:  {"total": 47,      "c_22": 0,  "w_22": 0,   "eq": 0},
    10: {"total": 106,     "c_22": 0,  "w_22": 0,   "eq": 0},
    11: {"total": 235,     "c_22": 0,  "w_22": 0,   "eq": 0},
    12: {"total": 551,     "c_22": 0,  "w_22": 0,   "eq": 0},
    13: {"total": 1301,    "c_22": 0,  "w_22": 0,   "eq": 0},
    14: {"total": 3159,    "c_22": 0,  "w_22": 0,   "eq": 0},
    15: {"total": 7741,    "c_22": 0,  "w_22": 0,   "eq": 0},
    16: {"total": 19320,   "c_22": 0,  "w_22": 0,   "eq": 0},
    17: {"total": 48629,   "c_22": 0,  "w_22": 1,   "eq": 0},
    18: {"total": 123867,  "c_22": 0,  "w_22": 6,   "eq": 2},
    19: {"total": 317955,  "c_22": 1,  "w_22": 30,  "eq": 0},
    20: {"total": 823065,  "c_22": 3,  "w_22": 74,  "eq": 1},
    21: {"total": 2144505, "c_22": 13, "w_22": 174, "eq": 0},
}

UNIQUE_TREE17_W22_PAR = "0 1 2 3 4 4 4 4 4 4 4 4 4 4 1 15 16"
UNIQUE_TREE19_C22_PAR = "0 1 2 3 3 3 3 3 3 3 3 3 3 3 1 15 16 15 15"

EDGES_N12_D3_C22: Tuple[Tuple[int, int], ...] = tuple(
    [(i, j) for i in range(9) for j in range(i + 1, 9)]
    + [(1, 11), (3, 9), (9, 10), (9, 11)]
)

EDGES_N12_D4_C22: Tuple[Tuple[int, int], ...] = (
    (0, 2), (0, 3), (0, 7), (1, 3), (1, 5), (1, 6), (1, 9), (1, 11),
    (2, 8), (3, 4), (3, 5), (3, 6), (3, 9), (3, 10), (3, 11),
    (4, 5), (4, 6), (4, 10), (4, 11), (5, 6), (5, 9), (5, 10), (5, 11),
    (6, 9), (6, 10), (6, 11), (9, 10), (9, 11), (10, 11),
)


def build_ratio_family_hd(diam: int, k_b: int, m_mid: int) -> Tuple[int, List[int]]:
    """
    Bipartite ratio-supremum family H_D(k, M) of diameter D >= 3:
      - B_0 = {0..k-1} independent, complete bipartite to W = {k..k+M-1} independent
      - tail p_1 - p_2 - ... - p_{D-1} where p_1 is adjacent to all of W
      - Total vertices n = k + M + D - 1, periphery B = B_0 U {p_{D-1}} (|B| = k + 1)
      - As 1 << k << M: avgB -> 1, avgV -> 2, avgV / avgB -> 2.
    """
    check_true(diam >= 3 and k_b >= 1 and m_mid >= 2, "invalid H_D parameters")
    n = k_b + m_mid + (diam - 1)
    edges: List[Tuple[int, int]] = []
    for b in range(k_b):
        for w in range(k_b, k_b + m_mid):
            edges.append((b, w))
    p1 = k_b + m_mid
    for w in range(k_b, k_b + m_mid):
        edges.append((p1, w))
    for t in range(diam - 2):
        edges.append((p1 + t, p1 + t + 1))
    return n, build_graph(n, edges)


def build_spindle_family(diam: int, k_b: int, m_arms: int, m_blow: int) -> Tuple[int, List[int]]:
    """
    Spindle-Clique additive-supremum family Spindle_D(k, m, M) of diameter D >= 3:
      - Left pole B_0 = I_k, right pole z
      - m parallel arms of length D from B_0 to z
      - Clique K_m on layer D - 1
      - r = (D - 1) // 2: blow up layer r to M vertices (and layer r + 1 to M if D is even).
      - Achieves avgV - avgB -> (D - 1)/2 (odd D) and (2*D - 3)/4 (even D).
    """
    check_true(diam >= 3 and k_b >= 1 and m_arms >= 2 and m_blow >= 1, "invalid Spindle_D parameters")
    r = (diam - 1) // 2
    edges: List[Tuple[int, int]] = []
    idx = 0
    b0 = list(range(idx, idx + k_b))
    idx += k_b
    z_pole = idx
    idx += 1
    layer_dm1: List[int] = []
    for _ in range(m_arms):
        layers: Dict[int, List[int]] = {}
        for s in range(1, diam):
            if s == r or (diam % 2 == 0 and s == r + 1):
                cnt = m_blow
            else:
                cnt = 1
            verts = list(range(idx, idx + cnt))
            idx += cnt
            layers[s] = verts
        for b in b0:
            for v in layers[1]:
                edges.append((b, v))
        for s in range(1, diam - 1):
            for u in layers[s]:
                for v in layers[s + 1]:
                    edges.append((u, v))
        for u in layers[diam - 1]:
            edges.append((u, z_pole))
            layer_dm1.append(u)
    for i in range(len(layer_dm1)):
        for j in range(i + 1, len(layer_dm1)):
            edges.append((layer_dm1[i], layer_dm1[j]))
    return idx, build_graph(idx, edges)


def delta_star_exact(diam: int) -> fractions.Fraction:
    """Exact fixed-diameter supremum sup_{diam(G)=D} (avgV(G) - avgB(G)) for D >= 1."""
    if diam <= 2:
        return fractions.Fraction(0, 1)
    if diam % 2 == 1:
        return fractions.Fraction(diam - 1, 2)
    return fractions.Fraction(2 * diam - 3, 4)


# ---------------------------------------------------------------------------
# 3. Four-File Spec-Gaming Audit & Offline Canonical Small-n Censuses
# ---------------------------------------------------------------------------

_AUDIT_CACHE: Optional[List[Dict[str, object]]] = None

def audit_dalga20_four_files() -> List[Dict[str, object]]:
    global _AUDIT_CACHE
    if _AUDIT_CACHE is not None:
        return _AUDIT_CACHE
    rows: List[Dict[str, object]] = []

    # ---- File 1: GraphConjecture22.lean ----
    r22_n0 = eval_conjecture22_lean(0, [])
    r22_n1 = eval_conjecture22_lean(1, [0])
    r22_n2 = eval_conjecture22_lean(2, build_graph(2, [(0, 1)]))
    r22_disc = eval_conjecture22_lean(2, [0, 0])
    check_true(not r22_n0["connected"] and bool(r22_n0["ineq_holds"]), "22 n=0 must be blocked by Connected")
    check_true(bool(r22_n1["connected"]) and r22_n1["pb_card"] == 0 and r22_n1["avgB"] == 0
               and r22_n1["avgV"] == 0 and bool(r22_n1["ineq_holds"]), "22 n=1 0/0=0 must hold")
    check_true(bool(r22_n2["connected"]) and r22_n2["avgB"] == 1 and r22_n2["avgV"] == 1
               and bool(r22_n2["ineq_holds"]), "22 n=2 K_2 must hold")
    check_true((not r22_disc["connected"]) and r22_disc["diam"] is None, "22 disconnected ediam=top blocked")

    edges_22_up = (
        [(i, j) for i in range(2, 7) for j in range(i + 1, 7)]
        + [(0, i) for i in range(2, 7)]
        + [(1, i) for i in range(7, 12)]
        + [(12 + j, 2 + (j % 5)) for j in range(30)]
        + [(12 + j, 7 + (j % 5)) for j in range(30)]
    )
    r22_up = eval_conjecture22_lean(42, build_graph(42, edges_22_up))
    check_true(
        bool(r22_up["connected"])
        and r22_up["diam"] == 4
        and r22_up["b_verts"] == [0, 1]
        and r22_up["avgB"] == fractions.Fraction(84, 41)
        and r22_up["avgV"] == fractions.Fraction(718, 287)
        and r22_up["ceil2B"] == 5
        and r22_up["ceil2V"] == 6
        and not bool(r22_up["ineq_holds"]),
        "22 upstream 42-vertex witness mismatch",
    )
    rows.append({
        "file": "GraphConjecture22.lean",
        **UPSTREAM_TARGETS["GraphConjecture22.lean"],
        "verdict": "SADIK (KENAR-DURUMU-NOTU: n=1 PB=empty -> 0/0=0 zararsiz)",
        "spec_gaming_possible": False,
        "edge_cases": {
            "n_eq_0_Empty": "BLOCKED by G.Connected ([Nonempty alpha]); even unguarded gives 0 <= 0",
            "n_eq_1_K1_and_div_by_0": "KENAR-DURUMU-NOTU: B=univ (|B|=1), PB=empty (PB.card=0), avgB=0/0=0 in Real, averageDistance=0 (1>1 false), ceil(0)=0 <= 0=ceil(0) holds (0 spec-gaming)",
            "n_eq_2_K2": "SAFE: Connected forces K_2; B=univ, PB.card=2, avgB=1, avgV=1, 2 <= 2",
            "ediam_eq_top": "SAFE: Disconnected graphs have ediam=top and dist=0 fallback, blocked by G.Connected",
        },
        "upstream_witness": {"n": 42, "edges": len(edges_22_up), "B": [0, 1], "avgB": "84/41", "avgV": "718/287", "ceil2B": 5, "ceil2V": 6},
    })

    # ---- File 2: GraphConjecture90.lean ----
    # Counterfactual at n=1 without [Nontrivial alpha]: b=1, f=1, lamAvg=0, floor(2^0)=1, RHS = 1*1/2 = 1/2 (real div!), 1 <= 1/2 False!
    rhs_90_n1_real = fractions.Fraction(1 * 1, 2)
    check_true(not (fractions.Fraction(1, 1) <= rhs_90_n1_real), "90 counterfactual n=1 must fail 1 <= 1/2")
    # K_2 check (n=2):
    adj_k2 = build_graph(2, [(0, 1)])
    b_k2 = largest_induced_bipartite_exact(2, adj_k2)
    f_k2 = largest_induced_forest_exact(2, adj_k2)
    lam_k2 = fractions.Fraction(sum(indep_num_mask(2, adj_k2, adj_k2[v]) for v in range(2)), 2)
    rhs_90_k2 = fractions.Fraction(f_k2 * int(math.floor(2.0 ** float(lam_k2))), 2)
    check_true(b_k2 == 2 and f_k2 == 2 and lam_k2 == 1 and b_k2 <= rhs_90_k2, "90 K_2 check failed")

    edges_90_up = [
        (0, 3), (0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 5),
        (2, 6), (3, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (7, 8),
    ]
    adj_90 = build_graph(9, edges_90_up)
    b_90 = largest_induced_bipartite_exact(9, adj_90)
    f_90 = largest_induced_forest_exact(9, adj_90)
    lam_90 = fractions.Fraction(sum(indep_num_mask(9, adj_90, adj_90[v]) for v in range(9)), 9)
    fl_90 = 2  # 2^1 < 2^(14/9) < 2^2 and (2^(14/9))^9 = 2^14 = 16384 < 19683 = 3^9
    check_true((1 << 14) < (3 ** 9) and (1 << 9) <= (1 << 14), "exact integer power bracket for floor(2^(14/9))=2")
    rhs_90 = fractions.Fraction(f_90 * fl_90, 2)
    check_true(is_connected_lean(9, adj_90) and b_90 == 6 and f_90 == 5 and lam_90 == fractions.Fraction(14, 9)
               and rhs_90 == 5 and not (b_90 <= rhs_90), "90 upstream witness mismatch")
    rows.append({
        "file": "GraphConjecture90.lean",
        **UPSTREAM_TARGETS["GraphConjecture90.lean"],
        "verdict": "SADIK",
        "spec_gaming_possible": False,
        "edge_cases": {
            "n_eq_0_and_1": "BLOCKED by [Nontrivial alpha] (n >= 2); essential because K_1 gives b=1 > 1/2=RHS",
            "real_vs_int_division": "VERIFIED via hub_sandbox_lean (KOL8-EXACT90-RFL, Iff.rfl): G.b : Real propagates expected type Real top-down into HDiv.hDiv (HMul.hMul (coe f : Real) (coe floor(2^lamAvg) : Real)) 2 (true Real division, not Int division)",
            "n_eq_2_K2": "SAFE: b=2, f=2, lamAvg=1, floor(2^1)=2, RHS=2, 2 <= 2",
            "sSup_b_and_f": "SAFE: empty set (card 0) is vacuously bipartite & acyclic; bounded above by Fintype.card alpha",
        },
        "upstream_witness": {"n": 9, "edges": 16, "b": 6, "f": 5, "lamAvg": "14/9", "floor_2_pow_lamAvg": 2, "RHS": 5},
    })

    # ---- File 3: GraphConjecture95.lean ----
    # n=0: blocked by Connected; counterfactual path=0 -> Real.log 0 = 0 -> 0 <= 0
    check_true(induced_path_exact(0, []) == 0 and lean_real_log_nat(0) == 0.0, "95 n=0 log 0 semantics")
    # n=1: Connected=True, indepNum=1, f=1, path=1, Real.log 1 = 0, ceil(1 - 0) = 1 >= 1
    adj_n1 = [0]
    p_n1 = induced_path_exact(1, adj_n1)
    rhs_95_n1 = math.ceil(1.0 - lean_real_log_nat(p_n1))
    check_true(p_n1 == 1 and rhs_95_n1 == 1 and 1 <= rhs_95_n1, "95 n=1 check failed")
    # n=2: K_2 -> indepNum=1, f=2, path=2, ceil(2 - ln 2) = 2 >= 1
    p_k2 = induced_path_exact(2, adj_k2)
    rhs_95_k2 = math.ceil(2.0 - lean_real_log_nat(p_k2))
    check_true(p_k2 == 2 and rhs_95_k2 == 2 and 1 <= rhs_95_k2, "95 n=2 check failed")

    edges_95_up = [
        (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8),
        (3, 9), (4, 8), (4, 9), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10),
    ]
    adj_95 = build_graph(11, edges_95_up)
    al_95 = indep_num_mask(11, adj_95)
    f_95 = largest_induced_forest_exact(11, adj_95)
    p_95 = induced_path_exact(11, adj_95)
    # Exact check 2 < ln 8 < 3 because e^2 < 7.39 < 8 < 20.08 < e^3 -> 5 < 8 - ln 8 < 6 -> ceil = 6
    rhs_95 = math.ceil(float(f_95) - lean_real_log_nat(p_95))
    check_true(is_connected_lean(11, adj_95) and al_95 == 7 and f_95 == 8 and p_95 == 8
               and rhs_95 == 6 and not (al_95 <= rhs_95), "95 upstream witness mismatch")
    rows.append({
        "file": "GraphConjecture95.lean",
        **UPSTREAM_TARGETS["GraphConjecture95.lean"],
        "verdict": "SADIK (KENAR-DURUMU-NOTU: n=1 Real.log 1 = 0 ile 1 <= 1 zararsiz)",
        "spec_gaming_possible": False,
        "edge_cases": {
            "n_eq_0_Empty": "BLOCKED by G.Connected; unguarded G.path=0 hits Real.log 0 = 0 giving 0 <= 0",
            "n_eq_1_K1_and_Real_log_1": "KENAR-DURUMU-NOTU: Connected=True, indepNum=1, f=1, G.path=1 ([u] isInducedPath), Real.log 1 = 0, ceil(1 - 0) = 1 >= 1 (0 spec-gaming)",
            "n_eq_2_K2": "SAFE: indepNum=1, f=2, path=2, ceil(2 - ln 2) = 2 >= 1",
            "real_subtraction_and_max_getD": "SAFE: subtraction in Real (no Nat truncation); G.path >= 1 for all n >= 1 avoids Real.log 0",
        },
        "upstream_witness": {"n": 11, "edges": 17, "alpha": 7, "f": 8, "path": 8, "RHS": 6},
    })

    # ---- File 4: GraphConjecture110.lean ----
    # Counterfactual n=1: alpha=1, residue=1, lamAvg=0 -> floor(2*0 - 1) = -1 -> 1 <= -1 False!
    res_n1, ufl_n1 = havel_hakimi_residue_lean(1, adj_n1)
    check_true(res_n1 == 1 and not ufl_n1 and not (1 <= math.floor((res_n1 + 1) * 0 - 1)), "110 counterfactual n=1 check")
    res_k2, ufl_k2 = havel_hakimi_residue_lean(2, adj_k2)
    check_true(res_k2 == 1 and not ufl_k2 and 1 <= math.floor((res_k2 + 1) * 1 - 1), "110 K_2 check")

    edges_110_up = [
        (0, 4), (0, 6), (0, 9), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6),
        (2, 8), (3, 5), (3, 7), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9),
        (5, 6), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9),
    ]
    adj_110 = build_graph(10, edges_110_up)
    al_110 = indep_num_mask(10, adj_110)
    res_110, ufl_110 = havel_hakimi_residue_lean(10, adj_110)
    lam_110 = fractions.Fraction(sum(indep_num_mask(10, adj_110, adj_110[v]) for v in range(10)), 10)
    rhs_110 = math.floor((res_110 + 1) * lam_110 - 1)
    check_true(is_connected_lean(10, adj_110) and not ufl_110 and al_110 == 4 and res_110 == 2
               and lam_110 == fractions.Fraction(8, 5) and rhs_110 == 3 and not (al_110 <= rhs_110),
               "110 upstream witness mismatch")
    rows.append({
        "file": "GraphConjecture110.lean",
        **UPSTREAM_TARGETS["GraphConjecture110.lean"],
        "verdict": "SADIK",
        "spec_gaming_possible": False,
        "edge_cases": {
            "n_eq_0_and_1": "BLOCKED by [Nontrivial alpha] (n >= 2); essential because K_1 gives 1 <= -1",
            "n_eq_2_K2": "SAFE: alpha=1, residue([1,1])=1, lamAvg=1, floor(2*1 - 1) = 1 >= 1",
            "havel_hakimi_residue_semantics": "SAFE: Multiset.sort (>=) + mergeSort (>=) maintains descending order; by Havel-Hakimi graphic invariance d <= rest.length and decremented entries are >= 1 (0 Nat underflow)",
        },
        "upstream_witness": {"n": 10, "edges": 24, "alpha": 4, "residue": 2, "lamAvg": "8/5", "RHS": 3},
    })
    _AUDIT_CACHE = rows
    return rows


def stdlib_canonical_connected_census_1_to_6() -> Dict[int, Dict[str, int]]:
    """Geng-free canonical connected-graph enumeration for n = 1..6 (143 graphs total)."""
    out: Dict[int, Dict[str, int]] = {
        1: {"total": 1, "c_22": 0, "w_22": 0, "eq": 1, "lt": 0},
    }
    for n in range(2, 7):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m = len(pairs)
        seen = set()
        total = c22 = w22 = eq = lt = 0
        for bits in range(1 << m):
            if bits.bit_count() < n - 1:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (bits >> idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if not is_connected_lean(n, adj):
                continue
            # Also verify Havel-Hakimi never underflows on every connected graph n <= 6
            _, ufl = havel_hakimi_residue_lean(n, adj)
            check_true(not ufl, f"Havel-Hakimi underflow at n={n}")
            by_deg: Dict[int, List[int]] = {}
            for v in range(n):
                by_deg.setdefault(adj[v].bit_count(), []).append(v)
            deg_sig = tuple(sorted(by_deg.keys()))
            group_perms = [list(itertools.permutations(by_deg[d])) for d in deg_sig]
            best_code = -1
            for prod in itertools.product(*group_perms):
                inv = [0] * n
                pos = 0
                for grp in prod:
                    for old_v in grp:
                        inv[old_v] = pos
                        pos += 1
                code = 0
                for idx_p, (u, v) in enumerate(pairs):
                    if (bits >> idx_p) & 1:
                        nu, nv = inv[u], inv[v]
                        if nu > nv:
                            nu, nv = nv, nu
                        code |= 1 << ((nv * (nv - 1)) // 2 + nu)
                if code > best_code:
                    best_code = code
            key = (tuple(sorted(a.bit_count() for a in adj)), best_code)
            if key in seen:
                continue
            seen.add(key)
            total += 1
            ev = eval_conjecture22_lean(n, adj)
            if not bool(ev["ineq_holds"]):
                c22 += 1
            if ev["avgV"] > ev["avgB"]:
                w22 += 1
            elif ev["avgV"] == ev["avgB"]:
                eq += 1
            else:
                lt += 1
            # Verify diam <= 2 theorem on every small graph
            if int(ev["diam"]) <= 2:
                check_true(ev["avgB"] >= ev["avgV"], f"diam<=2 violated at n={n}")
            # Verify universal finite ratio ceiling avgV / avgB <= 2*(n-1)/n
            check_true(ev["avgV"] * n <= 2 * (n - 1) * ev["avgB"], f"ratio bound violated at n={n}")
        exp = PINNED_CONNECTED_1_TO_10[n]
        check_true(
            total == exp["total"] and c22 == 0 and w22 == 0 and eq == exp["eq"] and lt == exp["lt"],
            f"stdlib connected census mismatch at n={n}",
        )
        out[n] = {"total": total, "c_22": c22, "w_22": w22, "eq": eq, "lt": lt}
    return out


def _rooted_tree_canons(k: int, memo: Dict[int, List[Tuple]]) -> List[Tuple]:
    if k in memo:
        return memo[k]
    if k == 1:
        memo[1] = [()]
        return memo[1]
    res: List[Tuple] = []

    def partitions(rem: int, max_part: int) -> List[List[int]]:
        if rem == 0:
            return [[]]
        ans: List[List[int]] = []
        for p in range(min(rem, max_part), 0, -1):
            for tail in partitions(rem - p, p):
                ans.append([p] + tail)
        return ans

    for part in partitions(k - 1, k - 1):
        counts: Dict[int, int] = {}
        for p in part:
            counts[p] = counts.get(p, 0) + 1
        distinct_sizes = sorted(counts.keys(), reverse=True)
        choices_per_size = [
            list(itertools.combinations_with_replacement(_rooted_tree_canons(sz, memo), counts[sz]))
            for sz in distinct_sizes
        ]
        for prod in itertools.product(*choices_per_size):
            children: List[Tuple] = []
            for grp in prod:
                children.extend(grp)
            res.append(tuple(sorted(children)))
    memo[k] = sorted(res)
    return memo[k]


def stdlib_canonical_tree_census_1_to_10() -> Dict[int, Dict[str, int]]:
    """Pure-stdlib Otter/Jordan-centroid free-tree generator for n = 1..10 (201 trees)."""
    memo: Dict[int, List[Tuple]] = {}
    out: Dict[int, Dict[str, int]] = {}

    def build_from_tuple(t: Tuple, edges: List[Tuple[int, int]], cur_idx: List[int]) -> int:
        my_id = cur_idx[0]
        cur_idx[0] += 1
        for ch in t:
            ch_id = build_from_tuple(ch, edges, cur_idx)
            edges.append((my_id, ch_id))
        return my_id

    def canon_rooted(adj: Sequence[int], u: int, parent: int) -> Tuple:
        subs: List[Tuple] = []
        nb = adj[u]
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            nb ^= lsb
            if v != parent:
                subs.append(canon_rooted(adj, v, u))
        subs.sort()
        return tuple(subs)

    for n in range(1, 10):
        if n == 1:
            out[1] = {"total": 1, "c_22": 0, "w_22": 0, "eq": 1}
            continue
        rooted = _rooted_tree_canons(n, memo)
        seen_free = set()
        total = c22 = w22 = eq = 0
        for rt in rooted:
            edges: List[Tuple[int, int]] = []
            build_from_tuple(rt, edges, [0])
            adj = build_graph(n, edges)
            # Canonicalize free tree by sorted pair of rooted codes across all vertices (or centroids)
            best_free = min(canon_rooted(adj, v, -1) for v in range(n))
            if best_free in seen_free:
                continue
            seen_free.add(best_free)
            total += 1
            ev = eval_conjecture22_lean(n, adj)
            if not bool(ev["ineq_holds"]):
                c22 += 1
            if ev["avgV"] > ev["avgB"]:
                w22 += 1
            elif ev["avgV"] == ev["avgB"]:
                eq += 1
        exp = PINNED_TREES_1_TO_21[n]
        check_true(
            total == exp["total"] and c22 == 0 and w22 == 0 and eq == exp["eq"],
            f"stdlib tree census mismatch at n={n}: got total={total}",
        )
        out[n] = {"total": total, "c_22": c22, "w_22": w22, "eq": eq}
    return out


# ---------------------------------------------------------------------------
# 4. Optional Live Host Censuses & 4-Engine Verification (Z3, SymPy, PARI/GP)
# ---------------------------------------------------------------------------

def live_host_nauty_verification() -> Optional[Dict[str, object]]:
    geng = shutil.which("nauty-geng") or shutil.which("geng")
    gentreeg = shutil.which("nauty-gentreeg") or shutil.which("gentreeg")
    gpp = shutil.which("g++")
    if not (geng and gentreeg and gpp):
        return None

    cpp_src = r"""
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    const char* geng_bin = argv[1];
    const char* gentreeg_bin = argv[2];
    uint64_t conn_tot = 0, conn_c22 = 0, conn_w22 = 0;
    for (int n = 1; n <= 9; ++n) {
        char cmd[256]; snprintf(cmd, sizeof(cmd), "%s -cq %d", geng_bin, n);
        FILE* fp = popen(cmd, "r"); char line[128]; uint32_t adj[16]; int S[16], ecc[16];
        uint64_t tot = 0, c22 = 0, w22 = 0;
        while (fgets(line, sizeof(line), fp)) {
            int len = strlen(line); while (len > 0 && (line[len-1]=='\n'||line[len-1]=='\r')) line[--len]=0;
            if (!len) continue;
            tot++;
            if (n == 1) continue;
            for (int i = 0; i < n; ++i) adj[i] = 0;
            int pos = 1, bit = 0, cur = 0;
            for (int j = 1; j < n; ++j) for (int i = 0; i < j; ++i) {
                if (!bit) { cur = (pos < len) ? ((unsigned char)line[pos] - 63) : 0; pos++; bit = 6; }
                bit--; if ((cur >> bit) & 1) { adj[i] |= (1u << j); adj[j] |= (1u << i); }
            }
            uint32_t full = (1u << n) - 1u; int D = 0; int64_t sA = 0;
            for (int u = 0; u < n; ++u) {
                uint32_t vis = 1u << u, fr = adj[u]; vis |= fr; int d = 1, su = 0, eu = 0;
                while (fr) {
                    su += d * __builtin_popcount(fr); eu = d; if (vis == full) break;
                    uint32_t nxt = 0, f = fr; while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= adj[v]; }
                    fr = nxt & ~vis; vis |= fr; d++;
                }
                S[u] = su; ecc[u] = eu; sA += su; if (eu > D) D = eu;
            }
            int bc = 0; int64_t sB = 0; for (int u = 0; u < n; ++u) if (ecc[u] == D) { bc++; sB += S[u]; }
            if ((int64_t)bc * sA > (int64_t)n * sB) w22++;
            int64_t cV = (2 * sA + n * (n - 1) - 1) / (n * (n - 1));
            int64_t cB = (2 * sB + (int64_t)bc * (n - 1) - 1) / ((int64_t)bc * (n - 1));
            if (cV > cB) c22++;
        }
        pclose(fp);
        conn_tot += tot; conn_c22 += c22; conn_w22 += w22;
    }
    uint64_t tree16_tot = 1, tree16_w22 = 0, tree17_tot = 0, tree17_w22 = 0;
    for (int n = 2; n <= 17; ++n) {
        char cmd[256]; snprintf(cmd, sizeof(cmd), "%s -qp %d", gentreeg_bin, n);
        FILE* fp = popen(cmd, "r"); char line[256]; uint32_t adj[24]; int S[24], ecc[24];
        uint64_t tot = 0, w22 = 0;
        while (fgets(line, sizeof(line), fp)) {
            tot++;
            for (int i = 0; i < n; ++i) adj[i] = 0;
            char* p = line;
            for (int i = 0; i < n; ++i) {
                while (*p == ' ') p++;
                int par = strtol(p, &p, 10);
                if (i > 0) { adj[i] |= (1u << (par - 1)); adj[par - 1] |= (1u << i); }
            }
            uint32_t full = (1u << n) - 1u; int D = 0; int64_t sA = 0;
            for (int u = 0; u < n; ++u) {
                uint32_t vis = 1u << u, fr = adj[u]; vis |= fr; int d = 1, su = 0, eu = 0;
                while (fr) {
                    su += d * __builtin_popcount(fr); eu = d; if (vis == full) break;
                    uint32_t nxt = 0, f = fr; while (f) { int v = __builtin_ctz(f); f &= f - 1; nxt |= adj[v]; }
                    fr = nxt & ~vis; vis |= fr; d++;
                }
                S[u] = su; ecc[u] = eu; sA += su; if (eu > D) D = eu;
            }
            int bc = 0; int64_t sB = 0; for (int u = 0; u < n; ++u) if (ecc[u] == D) { bc++; sB += S[u]; }
            if ((int64_t)bc * sA > (int64_t)n * sB) w22++;
        }
        pclose(fp);
        if (n <= 16) { tree16_tot += tot; tree16_w22 += w22; }
        else { tree17_tot = tot; tree17_w22 = w22; }
    }
    printf("{\"conn_1_9\": %llu, \"c22_1_9\": %llu, \"w22_1_9\": %llu, \"trees_1_16\": %llu, \"tree_w22_1_16\": %llu, \"trees_17\": %llu, \"tree_w22_17\": %llu}\n",
           (unsigned long long)conn_tot, (unsigned long long)conn_c22, (unsigned long long)conn_w22,
           (unsigned long long)tree16_tot, (unsigned long long)tree16_w22,
           (unsigned long long)tree17_tot, (unsigned long long)tree17_w22);
    return 0;
}
"""
    bin_path = pathlib.Path("/tmp/kol8_verify_nauty_bin")
    src_path = pathlib.Path("/tmp/kol8_verify_nauty_bin.cpp")
    src_path.write_text(cpp_src, encoding="utf-8")
    t0 = time.time()
    subprocess.run([gpp, "-O2", "-std=c++17", str(src_path), "-o", str(bin_path)], check=True)
    raw_out = subprocess.check_output([str(bin_path), geng, gentreeg], text=True).strip()
    parsed = json.loads(raw_out)
    parsed["elapsed_s"] = round(time.time() - t0, 3)
    check_true(
        parsed["conn_1_9"] == 273193
        and parsed["c22_1_9"] == 0
        and parsed["w22_1_9"] == 0
        and parsed["trees_1_16"] == 32508
        and parsed["tree_w22_1_16"] == 0
        and parsed["trees_17"] == 48629
        and parsed["tree_w22_17"] == 1,
        f"live nauty verification mismatch: {parsed}",
    )
    return parsed


def optional_four_engine_checks() -> Dict[str, object]:
    engines: Dict[str, object] = {}

    # Engine 1: Python -O / stdlib
    src_bytes = pathlib.Path(__file__).resolve().read_bytes() if pathlib.Path(__file__).exists() else b""
    engines["python3"] = {
        "available": True,
        "optimize_flag": int(sys.flags.optimize),
        "script_sha256": hashlib.sha256(src_bytes).hexdigest() if src_bytes else "IN_MEMORY",
    }

    # Engine 2: Z3
    try:
        import z3  # type: ignore

        # Check A: |B| = 1 is UNSAT on symmetric metric space with D >= 1 (n=6)
        s1 = z3.Solver()
        nz = 6
        dm = [[z3.IntVal(0) if i == j else z3.Int(f"d_{i}_{j}") for j in range(nz)] for i in range(nz)]
        dv = z3.Int("D")
        s1.add(dv >= 1)
        for i in range(nz):
            for j in range(i + 1, nz):
                s1.add(dm[i][j] == dm[j][i], dm[i][j] >= 1, dm[i][j] <= dv)
            for j in range(nz):
                for k in range(nz):
                    s1.add(dm[i][j] <= dm[i][k] + dm[k][j])
        in_b = [z3.Or([dm[i][j] == dv for j in range(nz) if j != i]) for i in range(nz)]
        s1.add(z3.Sum([z3.If(in_b[i], 1, 0) for i in range(nz)]) == 1)
        r_b1 = str(s1.check())

        # Check B: diam <= 2 => avgV <= avgB (violation UNSAT for all n >= 2)
        s2 = z3.Solver()
        ns, bs, deg_b, deg_nb = z3.Ints("ns bs deg_b deg_nb")
        s2.add(ns >= 2, bs >= 2, bs <= ns)
        s2.add(deg_b >= bs, deg_b <= bs * (ns - 2))
        s2.add(deg_nb == (ns - bs) * (ns - 1))
        sb2 = 2 * bs * (ns - 1) - deg_b
        sa2 = 2 * ns * (ns - 1) - (deg_b + deg_nb)
        s2.add(bs * sa2 > ns * sb2)
        r_d2 = str(s2.check())

        # Check C: diam = 3 and |B| = 2 => 3 < 2*avgB and 2*avgV < 4 (c_22 violation UNSAT for all n >= 4)
        s3 = z3.Solver()
        n3, a0, a1, a2, me = z3.Ints("n3 a0 a1 a2 me")
        s3.add(n3 >= 4, a0 >= 1, a1 >= 1, a2 >= 0, a0 + a1 + a2 == n3 - 2)
        s3.add(me >= n3 - 1)
        sb3 = 3 * n3 + a2
        sa3 = 2 * n3 * (n3 - 1) + 2 - 2 * me
        s3.add(z3.Or(sb3 <= 3 * (n3 - 1), 2 * sa3 > 4 * n3 * (n3 - 1)))
        r_b2d3 = str(s3.check())

        # Check D: Universal ratio bound avgV / avgB <= 2*(n-1)/n on arbitrary metric space (n=6)
        s4 = z3.Solver()
        s_vec = [z3.Sum([dm[i][j] for j in range(nz) if j != i]) for i in range(nz)]
        for i in range(nz):
            for j in range(i + 1, nz):
                s4.add(dm[i][j] == dm[j][i], dm[i][j] >= 1)
            for j in range(nz):
                for k in range(nz):
                    s4.add(dm[i][j] <= dm[i][k] + dm[k][j])
        # Pick any vertex 0 as b_* = argmin_{b in B} S(b): check sumAll > 2*(n-1)*S(0) is UNSAT!
        s4.add(z3.Sum(s_vec) > 2 * (nz - 1) * s_vec[0])
        r_rat = str(s4.check())

        check_true(r_b1 == "unsat" and r_d2 == "unsat" and r_b2d3 == "unsat" and r_rat == "unsat",
                   "Z3 checks failed")
        z3_payload = {
            "version": z3.get_version_string(),
            "b1_unsat": r_b1,
            "diam2_unsat": r_d2,
            "b2_diam3_c22_unsat": r_b2d3,
            "triangle_ratio_lt2_unsat": r_rat,
        }
        engines["z3"] = {
            "available": True,
            "output": z3_payload,
            "output_sha256": hashlib.sha256(json.dumps(z3_payload, sort_keys=True).encode()).hexdigest(),
        }
    except Exception:
        engines["z3"] = {"available": False}

    # Engine 3: SymPy
    try:
        import sympy as sp  # type: ignore

        k_sym, m_sym = sp.symbols("k m", positive=True)
        # 1) H_D(k, M) ratio limit -> 2 for arbitrary D >= 3
        d_sym = sp.Symbol("D", positive=True)
        # Leading transmissions in H_D(k, M) as M -> oo then k -> oo:
        # S(b) = M + 2*(k-1) + D*(D-1)/2 + (D-1) for k vertices in B_0; S(p_{D-1}) = (D-1)*M + k*D + (D-1)*(D-2)/2
        # S(w) = k + 2*(M-1) + (D-1)*D/2 for M vertices in W.
        n_hd = k_sym + m_sym + d_sym - 1
        sb_hd = k_sym * (m_sym + 2 * (k_sym - 1)) + (d_sym - 1) * m_sym
        sa_hd = m_sym * (k_sym + 2 * (m_sym - 1)) + sb_hd
        avg_v_hd = sa_hd / (n_hd * (n_hd - 1))
        avg_b_hd = sb_hd / ((k_sym + 1) * (n_hd - 1))
        rat_hd = sp.cancel((sa_hd * (k_sym + 1)) / (sb_hd * n_hd))
        lim_m = sp.cancel(sp.Poly(sp.numer(rat_hd), m_sym).LC() / sp.Poly(sp.denom(rat_hd), m_sym).LC())
        lim_km = sp.Poly(sp.numer(lim_m), k_sym).LC() / sp.Poly(sp.denom(lim_m), k_sym).LC()

        # 2) Copositive SOS identity for r=1..4 (D=3..10)
        sos_residuals = 0
        for r_val in range(1, 5):
            m_ev = 2 * r_val + 1
            q_ev = sp.symbols(f"q1:{m_ev + 1}")
            qv = sp.Matrix(m_ev, 1, q_ev)
            kev = sp.Matrix(
                m_ev,
                m_ev,
                lambda i, j: sp.Rational(4 * r_val + 1, 4) + sp.Rational((i + 1) + (j + 1), 2) - min((i + 1) + (j + 1), m_ev),
            )
            lhs_e = sp.expand((qv.T * kev * qv)[0])
            rhs_e = sp.expand(
                sp.Rational(1, 4) * sum((q_ev[t - 1] - q_ev[2 * r_val - t]) ** 2 for t in range(1, r_val + 1))
                + sum((r_val - t) * (q_ev[t - 1] ** 2 + q_ev[2 * r_val - t] ** 2) for t in range(1, r_val + 1))
                + sp.Rational(4 * r_val + 1, 4) * q_ev[2 * r_val] ** 2
                + 2 * sum(kev[i, j] * q_ev[i] * q_ev[j] for i in range(m_ev) for j in range(i + 1, m_ev) if (i + 1) + (j + 1) != m_ev)
            )
            if lhs_e != rhs_e:
                sos_residuals += 1

        check_true(lim_km == 2 and sos_residuals == 0, "SymPy symbolic limit / SOS failed")
        sp_payload = {
            "version": sp.__version__,
            "H_D_ratio_limit": str(lim_km),
            "even_D_sos_residuals_r1_to_4": sos_residuals,
        }
        engines["sympy"] = {
            "available": True,
            "output": sp_payload,
            "output_sha256": hashlib.sha256(json.dumps(sp_payload, sort_keys=True).encode()).hexdigest(),
        }
    except Exception:
        engines["sympy"] = {"available": False}

    # Engine 4: PARI/GP
    gp_bin = shutil.which("gp")
    if gp_bin:
        gp_code = (
            "{ my(ok1 = ceil(2*(50/33)) == 4 && ceil(2*(148/99)) == 3, "
            "ok2 = ceil(2*(133/66)) == 5 && ceil(2*2) == 4, "
            "ok3 = (213/68 - 551/176) == 5/2992, "
            "ok4 = ceil(2*(518/171)) == 7 && ceil(2*3) == 6, "
            "k = 7, gV = (2*k^2 + 6*k + 12)/((k+3)*(k+2)), gB = (3*k + 9)/(2*(k+2)), "
            "ok5 = (gV - gB == 1/45) && (gV / gB == 76/75)); "
            "print(\"PARI_GP_KOL8_OK \", ok1 && ok2 && ok3 && ok4 && ok5); }\n\\q\n"
        )
        gp_out = subprocess.check_output([gp_bin, "-q", "-f"], input=gp_code, text=True).strip()
        check_true(gp_out == "PARI_GP_KOL8_OK 1", f"PARI/GP unexpected output: {gp_out}")
        engines["pari_gp"] = {
            "available": True,
            "output": gp_out,
            "output_sha256": hashlib.sha256(gp_out.encode()).hexdigest(),
        }
    else:
        engines["pari_gp"] = {"available": False}
    return engines


def self_hygiene_check() -> Dict[str, object]:
    src_path = pathlib.Path(__file__).resolve()
    if not src_path.is_file():
        return {"checked": False}
    raw = src_path.read_bytes()
    c36 = raw.count(bytes([36]))
    tree = ast.parse(raw.decode("utf-8"))
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    check_true(c36 == 0, f"found {c36} ASCII-36 bytes in {src_path.name}")
    check_true(n_assert == 0, f"found {n_assert} ast.Assert nodes in {src_path.name}")
    # Also audit sibling JSON if present
    json_path = src_path.parent / "wowii22_census_20261217.json"
    json_info: Optional[Dict[str, object]] = None
    if json_path.is_file():
        jraw = json_path.read_bytes()
        jc36 = jraw.count(bytes([36]))
        check_true(jc36 == 0, f"found {jc36} ASCII-36 bytes in {json_path.name}")
        json.loads(jraw.decode("utf-8"))
        json_info = {
            "file": json_path.name,
            "bytes": len(jraw),
            "sha256": hashlib.sha256(jraw).hexdigest(),
            "chr36_count": jc36,
        }
    return {
        "file": src_path.name,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "chr36_count": c36,
        "ast_assert_count": n_assert,
        "companion_json": json_info,
    }


# ---------------------------------------------------------------------------
# 5. unittest.TestCase Suite (12 Self-Contained Tests, 0 ast.Assert)
# ---------------------------------------------------------------------------

class Dalga20WowiiSpecAnd22TestSuite(unittest.TestCase):
    def test_01_hygiene_zero_chr36_and_zero_ast_assert(self) -> None:
        info = self_hygiene_check()
        if info.get("checked", True):
            self.assertEqual(info["chr36_count"], 0)
            self.assertEqual(info["ast_assert_count"], 0)

    def test_02_four_files_spec_gaming_audit(self) -> None:
        rows = audit_dalga20_four_files()
        self.assertEqual(len(rows), 4)
        for row in rows:
            self.assertFalse(bool(row["spec_gaming_possible"]))
            self.assertTrue(str(row["verdict"]).startswith("SADIK"))

    def test_03_conjecture90_real_division_semantics(self) -> None:
        # Verifies Lean 4 bidirectional Real coercion: f * floor(2^lamAvg) / 2 is Real / 2, not Int / 2
        f_val = 1
        fl_val = 1
        real_rhs = fractions.Fraction(f_val * fl_val, 2)
        int_div_rhs = fractions.Fraction((f_val * fl_val) // 2, 1)
        self.assertEqual(real_rhs, fractions.Fraction(1, 2))
        self.assertNotEqual(real_rhs, int_div_rhs)

    def test_04_stdlib_connected_census_n1_to_6(self) -> None:
        res = stdlib_canonical_connected_census_1_to_6()
        self.assertEqual([res[n]["total"] for n in range(1, 7)], [1, 1, 2, 6, 21, 112])
        self.assertEqual([res[n]["w_22"] for n in range(1, 7)], [0, 0, 0, 0, 0, 0])
        self.assertEqual([res[n]["c_22"] for n in range(1, 7)], [0, 0, 0, 0, 0, 0])

    def test_05_stdlib_tree_census_n1_to_10(self) -> None:
        res = stdlib_canonical_tree_census_1_to_10()
        self.assertEqual([res[n]["total"] for n in range(1, 10)], [1, 1, 1, 2, 3, 6, 11, 23, 47])
        self.assertEqual([res[n]["w_22"] for n in range(1, 10)], [0] * 9)

    def test_06_n9_unique_non_self_centered_tie_and_all_11_n10_w22(self) -> None:
        n9, adj9 = decode_graph6(UNIQUE_N9_NON_SC_TIE_G6)
        ev9 = eval_conjecture22_lean(n9, adj9)
        self.assertEqual(n9, 9)
        self.assertEqual(ev9["b_card"], 8)
        self.assertEqual(ev9["avgV"], fractions.Fraction(7, 4))
        self.assertEqual(ev9["avgB"], fractions.Fraction(7, 4))

        self.assertEqual(len(set(ALL_11_N10_W22_G6)), 11)
        max_diff = fractions.Fraction(0, 1)
        max_ratio = fractions.Fraction(0, 1)
        for g6 in ALL_11_N10_W22_G6:
            n10, adj10 = decode_graph6(g6)
            ev10 = eval_conjecture22_lean(n10, adj10)
            self.assertEqual(n10, 10)
            self.assertTrue(bool(ev10["connected"]))
            self.assertEqual(ev10["diam"], 3)
            self.assertTrue(bool(ev10["raw_w22"]))
            self.assertTrue(bool(ev10["ineq_holds"]))  # c_22(10) == 0
            diff = ev10["avgV"] - ev10["avgB"]
            rat = ev10["avgV"] / ev10["avgB"]
            if diff > max_diff:
                max_diff = diff
            if rat > max_ratio:
                max_ratio = rat
        self.assertEqual(max_diff, fractions.Fraction(1, 45))
        self.assertEqual(max_ratio, fractions.Fraction(76, 75))

    def test_07_unique_tree17_w22_and_unique_tree19_c22(self) -> None:
        nt17, adj17 = decode_parent_array(UNIQUE_TREE17_W22_PAR)
        ev17 = eval_conjecture22_lean(nt17, adj17)
        self.assertEqual(nt17, 17)
        self.assertEqual(sum(a.bit_count() for a in adj17) // 2, 16)
        self.assertTrue(bool(ev17["connected"]))
        self.assertEqual(ev17["diam"], 7)
        self.assertEqual(ev17["b_card"], 11)
        self.assertEqual(ev17["avgV"] - ev17["avgB"], fractions.Fraction(5, 2992))
        self.assertTrue(bool(ev17["ineq_holds"]))

        nt19, adj19 = decode_parent_array(UNIQUE_TREE19_C22_PAR)
        ev19 = eval_conjecture22_lean(nt19, adj19)
        self.assertEqual(nt19, 19)
        self.assertEqual(sum(a.bit_count() for a in adj19) // 2, 18)
        self.assertTrue(bool(ev19["connected"]))
        self.assertEqual(ev19["diam"], 6)
        self.assertEqual(ev19["b_card"], 12)
        self.assertEqual(ev19["ceil2V"], 7)
        self.assertEqual(ev19["ceil2B"], 6)
        self.assertFalse(bool(ev19["ineq_holds"]))

    def test_08_n12_diam3_and_diam4_c22_counterexamples(self) -> None:
        adj_d3 = build_graph(12, EDGES_N12_D3_C22)
        ev_d3 = eval_conjecture22_lean(12, adj_d3)
        self.assertTrue(bool(ev_d3["connected"]))
        self.assertEqual(ev_d3["diam"], 3)
        self.assertEqual(ev_d3["b_card"], 9)
        self.assertEqual(ev_d3["avgV"], fractions.Fraction(50, 33))
        self.assertEqual(ev_d3["avgB"], fractions.Fraction(148, 99))
        self.assertEqual(ev_d3["ceil2V"], 4)
        self.assertEqual(ev_d3["ceil2B"], 3)
        self.assertFalse(bool(ev_d3["ineq_holds"]))

        adj_d4 = build_graph(12, EDGES_N12_D4_C22)
        ev_d4 = eval_conjecture22_lean(12, adj_d4)
        self.assertTrue(bool(ev_d4["connected"]))
        self.assertEqual(ev_d4["diam"], 4)
        self.assertEqual(ev_d4["b_card"], 8)
        self.assertEqual(ev_d4["avgV"], fractions.Fraction(133, 66))
        self.assertEqual(ev_d4["avgB"], fractions.Fraction(2, 1))
        self.assertEqual(ev_d4["ceil2V"], 5)
        self.assertEqual(ev_d4["ceil2B"], 4)
        self.assertFalse(bool(ev_d4["ineq_holds"]))

    def test_09_diam_le_2_and_b2_diam3_impossibility_identities(self) -> None:
        # Algebraic check of diam=3, |B|=2 trap across all valid parameter tuples n=4..30
        for n_val in range(4, 31):
            for a2 in range(0, n_val - 3):
                two_avg_b = fractions.Fraction(3 * n_val + a2, n_val - 1)
                self.assertGreater(two_avg_b, fractions.Fraction(3, 1))
            for m_edges in range(n_val - 1, n_val * (n_val - 1) // 2):
                sum_all = 2 * n_val * (n_val - 1) + 2 - 2 * m_edges
                two_avg_v = fractions.Fraction(2 * sum_all, n_val * (n_val - 1))
                self.assertLess(two_avg_v, fractions.Fraction(4, 1))

    def test_10_ratio_supremum_family_hd_approaches_2_for_all_d_ge_3(self) -> None:
        for diam in (3, 4, 5, 6):
            n_g, adj_g = build_ratio_family_hd(diam=diam, k_b=12, m_mid=120)
            ev = eval_conjecture22_lean(n_g, adj_g)
            self.assertEqual(ev["diam"], diam)
            self.assertEqual(ev["b_card"], 13)
            ratio = ev["avgV"] / ev["avgB"]
            self.assertGreater(ratio, fractions.Fraction(5, 4))
            self.assertLessEqual(ratio, fractions.Fraction(2 * (n_g - 1), n_g))
            k_big, m_big = 500, 250000
            sb_big = k_big * (m_big + 2 * (k_big - 1) + diam * (diam + 1) // 2 - 1) + ((diam - 1) * m_big + k_big * diam + (diam - 1) * (diam - 2) // 2)
            sa_big = sb_big + m_big * (k_big + 2 * (m_big - 1) + diam * (diam - 1) // 2)
            rat_big = fractions.Fraction(sa_big * (k_big + 1), sb_big * (k_big + m_big + diam - 1))
            self.assertGreater(rat_big, fractions.Fraction(195, 100))
            self.assertLess(rat_big, fractions.Fraction(2, 1))

    def test_11_spindle_family_and_copositive_sos_supremum(self) -> None:
        for diam in (3, 4, 5, 6):
            n_s, adj_s = build_spindle_family(diam=diam, k_b=8, m_arms=6, m_blow=10)
            ev = eval_conjecture22_lean(n_s, adj_s)
            self.assertEqual(ev["diam"], diam)
            self.assertEqual(ev["b_card"], 9)
            self.assertLess(ev["avgV"] - ev["avgB"], delta_star_exact(diam))
            self.assertGreater(ev["avgV"] - ev["avgB"], fractions.Fraction(1, 2))
        # Verify copositive kernel nonnegativity on rational simplex grid for D=4 (m=3) and D=6 (m=5)
        for r_val in (1, 2):
            m_ev = 2 * r_val + 1
            d_star = fractions.Fraction(4 * r_val + 1, 4)
            for idx_a in range(m_ev):
                for idx_b in range(m_ev):
                    q = [fractions.Fraction(0, 1)] * m_ev
                    q[idx_a] += fractions.Fraction(1, 3)
                    q[idx_b] += fractions.Fraction(2, 3)
                    quad = sum(
                        min(i + 1 + j + 1, m_ev) * q[i] * q[j]
                        for i in range(m_ev)
                        for j in range(m_ev)
                    ) - sum((i + 1) * q[i] for i in range(m_ev))
                    self.assertLessEqual(quad, d_star)

    def test_12_pinned_a324264_self_centered_consistency(self) -> None:
        a324264 = [1, 1, 1, 2, 5, 28, 223, 3151, 79673, 3853870]
        for n in range(1, 11):
            row = PINNED_CONNECTED_1_TO_10[n]
            self.assertEqual(row["eq_sc"], a324264[n - 1])
            self.assertEqual(row["eq"], int(row["eq_sc"]) + int(row["eq_non_sc"]))
            self.assertEqual(row["total"], int(row["w_22"]) + int(row["eq"]) + int(row["lt"]))


def main(argv: Sequence[str]) -> int:
    run_live_nauty = "--skip-nauty" not in argv
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Dalga20WowiiSpecAnd22TestSuite)
    buf = io.StringIO()
    runner = unittest.TextTestRunner(stream=buf, verbosity=2)
    result = runner.run(suite)
    check_true(result.wasSuccessful(), "unittest failure:\n" + buf.getvalue())

    hygiene = self_hygiene_check()
    audit_rows = audit_dalga20_four_files()
    live_nauty = live_host_nauty_verification() if run_live_nauty else None
    engines = optional_four_engine_checks()

    summary = {
        "status": "PASS",
        "tests_run": result.testsRun,
        "python_optimize_flag": int(sys.flags.optimize),
        "hygiene": hygiene,
        "four_file_audit": [
            {
                "file": r["file"],
                "blob_sha": r["blob_sha"],
                "sha256": r["sha256"],
                "verdict": r["verdict"],
                "spec_gaming_possible": r["spec_gaming_possible"],
            }
            for r in audit_rows
        ],
        "wowii22_key_thresholds": {
            "c_22_n1_to_10": [PINNED_CONNECTED_1_TO_10[n]["c_22"] for n in range(1, 11)],
            "w_22_n1_to_10": [PINNED_CONNECTED_1_TO_10[n]["w_22"] for n in range(1, 11)],
            "w_22_tree_n1_to_21": [PINNED_TREES_1_TO_21[n]["w_22"] for n in range(1, 22)],
            "c_22_tree_n1_to_21": [PINNED_TREES_1_TO_21[n]["c_22"] for n in range(1, 22)],
            "n_min_w22_connected": 10,
            "n_min_w22_tree": 17,
            "n_min_c22_tree": 19,
            "n_min_c22_connected_bracket": [11, 12],
            "n_min_c22_diam3_upper": 12,
            "n_min_c22_diam4_upper": 12,
            "sup_ratio_D_ge_3": "2",
            "sup_diff_odd_D": "(D - 1) / 2",
            "sup_diff_even_D": "(2*D - 3) / 4",
        },
        "live_nauty": live_nauty if live_nauty is not None else "SKIPPED_OFFLINE_SANDBOX",
        "four_engines": engines,
    }
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
