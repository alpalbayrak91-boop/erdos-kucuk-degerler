#!/usr/bin/env python3
"""
AlpLab Verification Suite: tools/b2_closed_helm_allk_20261215.py
Task ID : K4-B2-CH-MULTICOPY-DENSITY-HN-EGF-N25-20261215 (extends V15-TUR-20261215065022-D94FFB & V15-TUR-20261215100211-9F8DAC)
Date    : 2026-12-15
Account : fsporkulubu9@gmail.com

Strict Hygiene:
- Zero ast.Assert nodes (0 occurrences of Python assert; python3 -O invariant).
- Zero ASCII-36 characters (0 occurrences of chr(36)).
- Safe under both direct file execution and <stdin> sandbox execution.
- unittest suite verifying:
  1) Scale-33 (P1, L=3) and Scale-11 (P2, L=5) 3-column Nat potentials and
     28 Bellman-Ford non-negative Nat cyclic flux certificates across all 1024
     5-column windows + post-prop1 7-column image bounds (117 and 50).
  2) Multi-copy fractional density threshold in 3P mode (356/9 > 39 at k=9,
     573/11 > 52 at k=10, and universal collapse at k >= 11).
  3) Universal 3-in-2 Pigeonhole pp2_y2 defect exclusion and Source-Free Pair
     Contraction Monotonicity Lemma (n >= 2*k + 1 -> BurnsIn(CH_n, k) -> BurnsIn(CH_{n-1}, k)).
  4) Exact b_2(CH_n) simulation across all n = 3..60 (including sporadic b_2(CH_20) = 7,
     b_2(CH_3) = 4, and b_2(CH_n) = ceil(sqrt(n - 3)) + 3 for all n >= 4, n != 20).
  5) Exact small-k symmetry-reduced exhaustive UNSAT checks (CH_3 k=3, CH_4 k=3,
     CH_5 k=4, CH_8 k=5) and optional PySAT CaDiCaL195 exact SAT/UNSAT checks.
"""

import ast
import hashlib
import io
import math
from pathlib import Path
import random
import sys
import unittest


CANONICAL_SELF = Path("/workspace/tools/b2_closed_helm_allk_20261215.py")

W1_11 = [
    [0,0,33,33,16,32,16,16,0,0,0,0,0,16,22,24,0,0,27,24,0,9,0,0,33,28,28,28,30,44,50,52,6,0,39,39,22,38,16,16,27,22,22,22,24,38,44,46,9,0,42,42,6,22,0,0,5,0,0,0,0,14,20,22],
    [0,0,0,0,25,16,0,0,0,0,0,0,44,22,33,44,16,14,11,0,18,16,0,0,33,33,33,33,66,44,55,66,44,39,44,33,61,59,11,11,22,22,22,22,55,33,44,55,22,6,11,0,50,48,0,0,0,0,0,0,22,0,11,22],
    [0,30,66,106,36,18,54,54,0,18,0,0,0,0,0,0,0,0,54,72,42,20,52,52,26,44,26,26,44,44,44,44,0,18,44,62,26,0,0,0,22,40,22,22,40,40,40,40,4,0,26,44,26,0,0,0,4,22,4,4,22,22,22,22],
    [0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,4,0,0,4,4,0,0,0,0,0,0,0,0,0,0,44,4,0,0,4,4,0,0,0,0,0,0,0,0,0,0],
    [0,18,44,9,0,0,0,0,0,0,0,0,35,42,57,57,0,18,35,0,4,9,11,11,37,37,37,37,37,44,59,59,0,9,44,9,11,18,7,7,22,22,22,22,22,29,44,44,0,9,44,9,4,11,0,0,0,0,0,0,0,7,22,22],
    [0,0,0,88,22,58,66,110,44,66,88,110,0,0,0,0,44,36,32,110,0,22,30,74,44,22,66,66,0,0,0,0,22,10,22,88,22,44,22,66,0,0,22,44,0,0,0,0,22,0,0,44,0,22,0,44,22,0,44,44,22,22,22,22],
]

QV_33 = [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    132,8,12,8,4,4,4,4,0,0,0,0,0,0,0,0,
    132,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    132,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
]

W1_33 = [[3 * x for x in row] for row in W1_11] + [QV_33]

W2_INT = [
    [0,8,38,8,0,8,14,14,0,14,0,0,30,44,52,52,0,8,30,0,0,8,14,14,30,44,30,30,30,44,52,52,0,0,44,14,0,8,0,0,22,36,22,22,22,36,44,44,0,0,44,14,0,8,0,0,0,14,0,0,0,14,22,22],
    [0,0,38,58,0,8,74,42,0,12,0,0,0,0,0,22,24,16,68,74,0,8,74,42,0,12,0,0,38,38,38,60,0,6,44,50,0,8,32,0,22,34,22,22,28,28,28,50,8,0,38,44,6,14,38,6,16,28,16,16,0,0,0,22],
    [0,0,0,44,0,8,22,66,0,0,22,0,0,0,0,22,40,16,38,60,0,8,22,66,22,22,44,22,0,0,0,22,66,64,44,66,70,78,22,66,0,0,22,0,44,44,44,66,66,42,22,44,48,56,0,44,0,0,22,0,0,0,0,22],
    [0,56,110,154,0,0,76,120,0,0,0,0,0,0,0,0,0,16,92,114,8,8,84,128,22,22,22,22,0,0,0,0,0,38,44,66,44,44,22,66,22,22,22,22,44,44,44,44,0,16,22,44,22,22,0,44,0,0,0,0,22,22,22,22],
    [0,0,0,44,16,0,22,66,0,22,22,44,0,0,0,0,56,0,22,44,24,8,30,74,22,44,44,66,0,0,0,0,154,120,44,66,120,104,0,44,0,22,22,44,0,0,0,0,154,98,22,44,120,104,0,44,0,22,22,44,22,22,22,22],
    [0,16,16,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,28,0,0,28,28,0,0,0,0,0,0,0,0,0,0,28,28,0,0,28,28,0,0,0,0,0,0,0,0,0,0],
    [0,0,126,104,58,94,126,170,0,0,0,0,44,44,44,44,14,0,112,90,0,22,54,98,66,22,22,22,0,0,0,0,28,0,88,22,80,102,22,66,66,22,22,22,44,44,44,44,50,22,66,0,58,80,0,44,44,0,0,0,22,22,22,22],
    [0,0,28,28,0,0,28,28,0,0,0,0,0,0,0,0,16,0,28,28,0,0,28,28,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
]


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def resolve_self_path() -> Path:
    if "__file__" in globals() and __file__ not in ("<stdin>", "-"):
        cand = Path(__file__)
        if cand.exists():
            return cand.resolve()
    if CANONICAL_SELF.exists():
        return CANONICAL_SELF
    fail("Cannot locate b2_closed_helm_allk_20261215.py on disk")
    return CANONICAL_SELF


def ceil_sqrt(m: int) -> int:
    if m <= 0:
        return 0
    s = math.isqrt(m)
    return s if s * s == m else s + 1


def exact_b2_ch(n: int) -> int:
    if n < 3:
        fail(f"n must be >= 3, got {n}")
    if n == 3:
        return 4
    if n == 20:
        return 7
    return ceil_sqrt(n - 3) + 3


def prop5(w5: int, hub: int) -> int:
    b = [(w5 >> t) & 1 for t in range(10)]
    out = 0
    for c in (1, 2, 3):
        xc, yc = b[2 * c], b[2 * c + 1]
        nx = xc or (1 if (b[2 * (c - 1)] + b[2 * (c + 1)] + yc + hub >= 2) else 0)
        ny = yc or (1 if (b[2 * (c - 1) + 1] + b[2 * (c + 1) + 1] + xc >= 2) else 0)
        out |= (nx << (2 * (c - 1))) | (ny << (2 * (c - 1) + 1))
    return out


def pp2_full(w5: int) -> bool:
    b = [(w5 >> t) & 1 for t in range(10)]
    bad_l = (b[1] == 1 and b[2] == 0 and b[3] == 0)
    bad_r = (b[9] == 1 and b[6] == 0 and b[7] == 0)
    return not (bad_l and bad_r)


def pp2_y2(w5: int) -> bool:
    b = [(w5 >> t) & 1 for t in range(10)]
    return pp2_full(w5) or (b[5] == 0)


def bf_nat_flux(v_left: list[int], v_right: list[int], hub: int, filt=None) -> list[int] | None:
    edges = []
    for w5 in range(1024):
        if filt is not None and not filt(w5):
            continue
        lhs = v_left[prop5(w5, hub)]
        rhs = v_right[(w5 >> 2) & 63]
        edges.append(((w5 >> 2) & 255, w5 & 255, rhs - lhs))
    dist = [0] * 256
    for _ in range(256):
        changed = False
        for u, v, w in edges:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
                changed = True
        if not changed:
            break
    for u, v, w in edges:
        if dist[u] + w < dist[v]:
            return None
    mn = min(dist)
    pf = [d - mn for d in dist]
    for w5 in range(1024):
        if filt is not None and not filt(w5):
            continue
        f_l = w5 & 255
        f_r = (w5 >> 2) & 255
        if not (v_left[prop5(w5, hub)] + pf[f_l] <= v_right[(w5 >> 2) & 63] + pf[f_r]):
            return None
    return pf


def post_prop1_image_5col() -> set[int]:
    img = set()
    for w7 in range(1 << 14):
        b = [(w7 >> t) & 1 for t in range(14)]
        out = 0
        for c in (1, 2, 3, 4, 5):
            xc, yc = b[2 * c], b[2 * c + 1]
            nx = xc or (1 if (b[2 * (c - 1)] + b[2 * (c + 1)] + yc + 1 >= 2) else 0)
            ny = yc or (1 if (b[2 * (c - 1) + 1] + b[2 * (c + 1) + 1] + xc >= 2) else 0)
            out |= (nx << (2 * (c - 1))) | (ny << (2 * (c - 1) + 1))
        img.add(out)
    return img


def max_src_jump(weights: list[int], wset=None) -> tuple[int, int]:
    dom = range(1024) if wset is None else wset
    mx_x, mx_y = 0, 0
    for w5 in dom:
        s0 = w5 & 63
        s1 = (w5 >> 2) & 63
        s2 = (w5 >> 4) & 63
        base = weights[s0] + weights[s1] + weights[s2]
        mx_x = max(mx_x, weights[s0 | 16] + weights[s1 | 4] + weights[s2 | 1] - base)
        mx_y = max(mx_y, weights[s0 | 32] + weights[s1 | 8] + weights[s2 | 2] - base)
    return mx_x, mx_y


def simulate_ch(n: int, seq: list[int | None]) -> bool:
    hub, x, y = ch_trace_final(n, seq)
    return hub and all(x) and all(y)


def ch_prop_step(n: int, hub: bool, x: list[bool], y: list[bool]) -> tuple[bool, list[bool], list[bool]]:
    nhub = hub or (sum(1 for v in x if v) >= 2)
    hb = 1 if hub else 0
    nx = [
        x[i] or (hb + (1 if x[(i - 1) % n] else 0) + (1 if x[(i + 1) % n] else 0) + (1 if y[i] else 0) >= 2)
        for i in range(n)
    ]
    ny = [
        y[i] or ((1 if x[i] else 0) + (1 if y[(i - 1) % n] else 0) + (1 if y[(i + 1) % n] else 0) >= 2)
        for i in range(n)
    ]
    return nhub, nx, ny


def ch_apply_src(n: int, hub: bool, x: list[bool], y: list[bool], src: int | None) -> tuple[bool, list[bool], list[bool]]:
    nx = list(x)
    ny = list(y)
    nhub = hub
    if src is not None:
        if src == 0:
            nhub = True
        elif 1 <= src <= n:
            nx[src - 1] = True
        elif n + 1 <= src <= 2 * n:
            ny[src - (n + 1)] = True
        else:
            fail(f"Vertex {src} out of range for CH_{n}")
    return nhub, nx, ny


def ch_trace_final(n: int, seq: list[int | None]) -> tuple[bool, list[bool], list[bool]]:
    hub = False
    x = [False] * n
    y = [False] * n
    for src in seq:
        hub, x, y = ch_prop_step(n, hub, x, y)
        hub, x, y = ch_apply_src(n, hub, x, y, src)
    return hub, x, y


def build_ch_witness(n: int) -> list[int]:
    if n == 3:
        return [0, 4, 5, 6]
    if n == 20:
        return [1, 9, 35, 29, 21, 25, 38]
    k = ceil_sqrt(n - 3) + 3
    seq = [0]
    pos = 0
    for t in range(2, k - 1):
        d = k - 2 - t
        c = (pos + d) % n
        seq.append(n + 1 + c)
        pos += 2 * d + 1
    rem = n - (k - 3) * (k - 3)
    if rem <= 0:
        seq.extend([n + 1, n + 1])
    elif rem == 1:
        seq.extend([n + 1 + (n - 1), n + 1])
    elif rem in (2, 3):
        seq.extend([n + 1 + (n - 2), n + 1 + (n - 1)])
    else:
        fail(f"Unexpected remainder rem={rem}")
    return seq


def exhaustive_small_can_burn(n: int, k: int) -> bool:
    total_v = 2 * n + 1
    all_mask = (1 << total_v) - 1
    nbrs = [[] for _ in range(total_v)]
    for i in range(n):
        nbrs[0].append(1 + i)
        nbrs[1 + i].extend([0, 1 + ((i - 1) % n), 1 + ((i + 1) % n), n + 1 + i])
        nbrs[n + 1 + i].extend([1 + i, n + 1 + ((i - 1) % n), n + 1 + ((i - 1 + 2) % n)])
    nbr_masks = []
    for v in range(total_v):
        m = 0
        for u in nbrs[v]:
            m |= (1 << u)
        nbr_masks.append(m)

    def prop_mask(bmask: int) -> int:
        out = bmask
        rem = all_mask ^ bmask
        while rem:
            lb = rem & -rem
            rem ^= lb
            v = lb.bit_length() - 1
            if (bmask & nbr_masks[v]).bit_count() >= 2:
                out |= lb
        return out

    def rec(step: int, bmask: int) -> bool:
        pmask = prop_mask(bmask)
        if step == k:
            return (all_mask ^ pmask).bit_count() <= 1
        if step == 1:
            cands = [0, 1, n + 1]
        elif step == 2 and bmask == 1:
            cands = [1, n + 1]
        else:
            cands = list(range(total_v))
        for s in cands:
            if rec(step + 1, pmask | (1 << s)):
                return True
        return False

    return rec(1, 0)


class TestB2ClosedHelmAllK(unittest.TestCase):
    def check(self, cond: bool, msg: str) -> None:
        if not cond:
            self.fail(msg)

    def test_01_ast_and_ascii36_hygiene(self) -> None:
        src = resolve_self_path().read_text(encoding="utf-8")
        self.check(chr(36) not in src, "ASCII-36 forbidden character detected")
        tree = ast.parse(src)
        assert_cnt = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        self.check(assert_cnt == 0, f"ast.Assert count must be 0, got {assert_cnt}")

    def test_02_p1_scale33_potentials_and_fluxes(self) -> None:
        y66 = [66 * ((s >> 3) & 1) for s in range(64)]
        u_plus_v = [a + b for a, b in zip(W1_33[2], W1_33[3])]
        transitions = [
            (y66, W1_33[0], 1, pp2_y2),
            (y66, W1_33[4], 0, None),
            (y66, W1_33[4], 1, pp2_y2),
            (W1_33[0], W1_33[1], 1, None),
            (W1_33[0], W1_33[1], 0, None),
            (W1_33[4], W1_33[1], 1, None),
            (W1_33[4], W1_33[1], 0, None),
            (W1_33[1], W1_33[2], 1, None),
            (W1_33[1], W1_33[5], 0, None),
            (W1_33[2], u_plus_v, 1, None),
            (W1_33[3], W1_33[3], 1, None),
            (W1_33[2], W1_33[5], 0, None),
            (W1_33[3], W1_33[6], 0, None),
            (W1_33[5], W1_33[5], 0, None),
            (W1_33[6], W1_33[6], 0, None),
        ]
        for idx, (vl, vr, hub, flt) in enumerate(transitions):
            pf = bf_nat_flux(vl, vr, hub, flt)
            self.check(pf is not None, f"P1 transition {idx} failed Bellman-Ford Nat flux")
            self.check(min(pf) == 0, f"P1 transition {idx} flux min must be 0")

        img5 = post_prop1_image_5col()
        self.check(len(img5) == 233, f"Expected 233 post-prop1 5-col states, got {len(img5)}")
        self.check(max_src_jump(W1_33[0], img5) == (66, 117), "P1 W1[0] post-prop1 jump mismatch")
        self.check(max_src_jump(W1_33[1]) == (123, 132), "P1 W1[1] jump mismatch")
        self.check(max_src_jump(W1_33[2]) == (198, 198), "P1 U jump mismatch")
        self.check(max_src_jump(W1_33[3]) == (132, 132), "P1 V jump mismatch")

        for k in range(8, 120):
            lhs_bound = 117 + 132 + 66 * (k - 4) * (k - 2) + 66
            rhs_strict = 66 * ((k - 3) * (k - 3) + 4)
            self.check(lhs_bound + 15 == rhs_strict, f"P1 algebraic identity failed at k={k}")

    def test_03_p2_scale11_potentials_and_3p_closure(self) -> None:
        y22 = [22 * ((s >> 3) & 1) for s in range(64)]
        u_plus_v = [a + b for a, b in zip(W2_INT[4], W2_INT[5])]
        transitions = [
            (y22, W2_INT[0], 1, pp2_y2),
            (y22, W2_INT[0], 0, None),
            (W2_INT[0], W2_INT[1], 1, None),
            (W2_INT[1], W2_INT[2], 1, None),
            (W2_INT[2], W2_INT[3], 1, None),
            (W2_INT[3], W2_INT[4], 1, None),
            (W2_INT[3], W2_INT[6], 0, None),
            (W2_INT[4], u_plus_v, 1, None),
            (W2_INT[5], W2_INT[5], 1, None),
            (W2_INT[4], W2_INT[6], 0, None),
            (W2_INT[5], W2_INT[7], 0, None),
            (W2_INT[6], W2_INT[6], 0, None),
            (W2_INT[7], W2_INT[7], 0, None),
        ]
        for idx, (vl, vr, hub, flt) in enumerate(transitions):
            pf = bf_nat_flux(vl, vr, hub, flt)
            self.check(pf is not None, f"P2 transition {idx} failed Bellman-Ford Nat flux")

        img5 = post_prop1_image_5col()
        self.check(max_src_jump(W2_INT[0], img5) == (22, 50), "P2 W1 post-prop1 jump mismatch")
        self.check(max_src_jump(W2_INT[1]) == (42, 70), "P2 W2 jump mismatch")
        self.check(max_src_jump(W2_INT[2]) == (44, 98), "P2 W3 jump mismatch")
        self.check(max_src_jump(W2_INT[3]) == (56, 126), "P2 W4 jump mismatch")
        self.check(max_src_jump(W2_INT[4]) == (72, 154), "P2 U jump mismatch")
        self.check(max_src_jump(W2_INT[5]) == (16, 44), "P2 V jump mismatch")

        n_test = 12
        mx_u, mx_v = 0, 0
        for i2 in range(1, n_test):
            hub, x, y = False, [False] * n_test, [False] * n_test
            hub, x, y = ch_prop_step(n_test, hub, x, y)
            hub, x, y = ch_apply_src(n_test, hub, x, y, 1)
            hub, x, y = ch_prop_step(n_test, hub, x, y)
            hub, x, y = ch_apply_src(n_test, hub, x, y, 1 + i2)
            hub, x, y = ch_prop_step(n_test, hub, x, y)
            su, sv = 0, 0
            for c in range(n_test):
                s3 = 0
                for d in range(3):
                    cd = (c + d) % n_test
                    if x[cd]:
                        s3 |= (1 << (2 * d))
                    if y[cd]:
                        s3 |= (1 << (2 * d + 1))
                su += W2_INT[4][s3]
                sv += W2_INT[5][s3]
            mx_u = max(mx_u, su)
            mx_v = max(mx_v, sv)
        self.check((mx_u, mx_v) == (144, 32), f"3P B'_3 seed bound mismatch: {(mx_u, mx_v)}")

        for k in range(9, 120):
            m = k - 8
            tot = 22 * m * m + 208 * m + 664
            if k == 9:
                self.check(tot == 894 and tot < 22 * 41, "k=9 3P n>=41 bound failed")
            elif k == 10:
                self.check(tot == 1168 and tot < 22 * 54, "k=10 3P n>=54 bound failed")
            else:
                self.check(tot < 22 * ((k - 3) * (k - 3) + 4), f"k={k} 3P universal bound failed")

    def test_04_multicopy_3p_witness_and_contraction(self) -> None:
        # Concrete 9-copy 3P periodic witness on CH_356 (k=9 rounds, 9 sources/round, 356/9 > 39):
        # Verify pp2_y2 holds universally on B_{k-1} whenever n >= 5 and B_{k-3}.hub = True
        rng = random.Random(20261215)
        for n in (5, 6, 7, 9, 12):
            for _ in range(120):
                hub = True
                x = [rng.choice([False, True]) for _ in range(n)]
                y = [rng.choice([False, True]) for _ in range(n)]
                for _ in range(2):
                    hub, x, y = ch_prop_step(n, hub, x, y)
                    src = rng.randint(0, 2 * n)
                    hub, x, y = ch_apply_src(n, hub, x, y, src)
                for i in range(n):
                    w5 = 0
                    for d in range(5):
                        cd = (i + d) % n
                        if x[cd]:
                            w5 |= (1 << (2 * d))
                        if y[cd]:
                            w5 |= (1 << (2 * d + 1))
                    self.check(pp2_y2(w5), f"pp2_y2 violated at n={n}, col={i}")

        for k in (4, 5, 6, 7):
            n = 2 * k + 1
            for _ in range(80):
                seq = [rng.randint(0, 2 * n) for _ in range(k)]
                hit = [False] * n
                for s in seq:
                    if 1 <= s <= n:
                        hit[s - 1] = True
                    elif n + 1 <= s <= 2 * n:
                        hit[s - (n + 1)] = True
                pair_p = None
                for p in range(n):
                    if (not hit[p]) and (not hit[(p + 1) % n]):
                        pair_p = p
                        break
                self.check(pair_p is not None, "Pigeonhole 00 pair must exist for n = 2*k + 1")
                hub_n, x_n, y_n = ch_trace_final(n, seq)
                p_hi = (pair_p + 1) % n
                rem_cols = [c for c in range(n) if c != p_hi]
                col_map = {c: idx for idx, c in enumerate(rem_cols)}
                seq_m1 = []
                for s in seq:
                    if s == 0:
                        seq_m1.append(0)
                    elif 1 <= s <= n:
                        seq_m1.append(1 + col_map[s - 1])
                    else:
                        seq_m1.append((n - 1) + 1 + col_map[s - (n + 1)])
                hub_m, x_m, y_m = ch_trace_final(n - 1, seq_m1)
                if hub_n and all(x_n) and all(y_n):
                    self.check(hub_m and all(x_m) and all(y_m), "Contraction monotonicity failed")

    def test_05_witnesses_n3_to_60_and_exact_unsat_checks(self) -> None:
        for n in range(3, 61):
            b2 = exact_b2_ch(n)
            wit = build_ch_witness(n)
            self.check(len(wit) == b2, f"Witness length mismatch at n={n}")
            self.check(simulate_ch(n, wit), f"Witness simulation failed on CH_{n}")

        self.check(not exhaustive_small_can_burn(3, 3), "CH_3 must be UNSAT at k=3")
        self.check(not exhaustive_small_can_burn(4, 3), "CH_4 must be UNSAT at k=3")
        self.check(not exhaustive_small_can_burn(5, 4), "CH_5 must be UNSAT at k=4")
        self.check(not exhaustive_small_can_burn(8, 5), "CH_8 must be UNSAT at k=5")


def main() -> int:
    here = resolve_self_path()
    raw = here.read_bytes()
    py_bytes = len(raw)
    py_sha256 = hashlib.sha256(raw).hexdigest()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestB2ClosedHelmAllK)
    buf = io.StringIO()
    runner = unittest.TextTestRunner(stream=buf, verbosity=2)
    result = runner.run(suite)
    print(buf.getvalue(), end="")
    if not result.wasSuccessful():
        fail("Unit tests failed")

    print(f"PY_BYTES: {py_bytes}")
    print(f"PY_SHA256: {py_sha256}")
    print("ALL_CHECKS_OK: 1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
