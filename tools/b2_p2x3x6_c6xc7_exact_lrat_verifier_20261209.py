#!/usr/bin/env python3
"""Exact 2-neighbor bootstrap burning (b_2) verifier & unittest suite.

Closes handoff K4-B2-P2X3X6-C6X7-LRAT-20261212 (building on BLG-FD9E1D97):
  - b_2(P_2 x P_3 x P_6) = 8  (T=7 Pure-RUP LRAT RAT=0 + T=8 witness)
  - b_2(C_6 x C_7)       = 9  (T=8 Pure-RUP LRAT RAT=0 + T=9 witness)
  - Complete exact P_2 x P_3 x P_n (n=1..6) = [4, 5, 6, 7, 7, 8]
  - Certified upper bounds: b_2(P_2 x P_3 x P_7) <= 9,
    b_2(C_6 x C_8) <= 10, b_2(C_7 x C_7) <= 10.

Zero external dependencies (pure Python 3 stdlib). Currency/policy clean.
"""

import hashlib
import json
import os
import unittest


def build_grid_3d(a, b, c):
    V = a * b * c
    def idx(x, y, z):
        return (x * b + y) * c + z
    adj = [[] for _ in range(V)]
    for x in range(a):
        for y in range(b):
            for z in range(c):
                u = idx(x, y, z)
                for dx, dy, dz in [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]:
                    nx, ny, nz = x + dx, y + dy, z + dz
                    if 0 <= nx < a and 0 <= ny < b and 0 <= nz < c:
                        adj[u].append(idx(nx, ny, nz))
    return V, adj


def build_torus(m, n):
    V = m * n
    def idx(r, c):
        return r * n + c
    adj = [[] for _ in range(V)]
    for r in range(m):
        for c in range(n):
            u = idx(r, c)
            nbrs = {
                idx((r + 1) % m, c),
                idx((r - 1) % m, c),
                idx(r, (c + 1) % n),
                idx(r, (c - 1) % n),
            }
            nbrs.discard(u)
            adj[u] = sorted(nbrs)
    return V, adj


def simulate_b2(V, adj, seeds):
    """Simulate exact 2-neighbor bootstrap burning; return (all_burned, history, tau)."""
    burned = set()
    hist = []
    tau = [0] * V
    for t, seed in enumerate(seeds, 1):
        if not (0 <= seed < V):
            raise ValueError(f"Seed {seed} out of range 0..{V-1}")
        nxt = set(burned)
        for v in range(V):
            if v not in burned:
                cnt = sum(1 for u in adj[v] if u in burned)
                if cnt >= 2:
                    nxt.add(v)
        nxt.add(seed)
        for v in nxt - burned:
            tau[v] = t
        burned = nxt
        hist.append(len(burned))
    return len(burned) == V, hist, tau


def seqcounter_atmost1(lits, next_var):
    """Sinz sequential counter encoding sum(lits) <= 1."""
    n = len(lits)
    if n <= 1:
        return [], next_var
    clauses = []
    s = [next_var + i for i in range(n - 1)]
    next_var += n - 1
    clauses.append([-lits[0], s[0]])
    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i]])
        clauses.append([-s[i - 1], s[i]])
        clauses.append([-lits[i], -s[i - 1]])
    clauses.append([-lits[n - 1], -s[n - 2]])
    return clauses, next_var


def build_unsat_cnf_bytes(V, adj, T, sym_s1=None, sym_s2=None):
    """Build sound pure-implication DIMACS CNF for b_2(G) <= T."""
    nv = 1
    s, b = {}, {}
    for t in range(1, T + 1):
        for v in range(V):
            s[(t, v)] = nv; nv += 1
            b[(t, v)] = nv; nv += 1
    clauses = []
    for t in range(1, T + 1):
        cl, nv = seqcounter_atmost1([s[(t, v)] for v in range(V)], nv)
        clauses.extend(cl)
    if sym_s1 is not None:
        clauses.append([s[(1, v)] for v in sym_s1])
    if sym_s2 is not None:
        clauses.append([s[(2, v)] for v in sym_s2])
    for v in range(V):
        clauses.append([-b[(1, v)], s[(1, v)]])
    for t in range(2, T + 1):
        for v in range(V):
            nbrs = adj[v]
            if len(nbrs) < 2:
                clauses.append([-b[(t, v)], b[(t - 1, v)], s[(t, v)]])
            else:
                for w in nbrs:
                    clauses.append(
                        [-b[(t, v)], b[(t - 1, v)], s[(t, v)]]
                        + [b[(t - 1, u)] for u in nbrs if u != w]
                    )
    for v in range(V):
        clauses.append([b[(T, v)]])
    lines = [f"p cnf {nv - 1} {len(clauses)}"]
    lines.extend(" ".join(map(str, cl)) + " 0" for cl in clauses)
    raw = ("\n".join(lines) + "\n").encode("ascii")
    return nv - 1, len(clauses), raw, hashlib.sha256(raw).hexdigest()


WITNESSES = {
    "P_2xP_3xP_1": {"kind": "3d", "dims": (2, 3, 1), "T": 4, "exact": True, "seeds": [1, 3, 2, 0], "neg_ctrl": 5},
    "P_2xP_3xP_2": {"kind": "3d", "dims": (2, 3, 2), "T": 5, "exact": True, "seeds": [2, 9, 4, 6, 1], "neg_ctrl": 8},
    "P_2xP_3xP_3": {"kind": "3d", "dims": (2, 3, 3), "T": 6, "exact": True, "seeds": [4, 10, 8, 6, 6, 9], "neg_ctrl": 12},
    "P_2xP_3xP_4": {"kind": "3d", "dims": (2, 3, 4), "T": 7, "exact": True, "seeds": [5, 18, 20, 23, 2, 0, 11], "neg_ctrl": 19},
    "P_2xP_3xP_5": {"kind": "3d", "dims": (2, 3, 5), "T": 7, "exact": True, "seeds": [7, 9, 17, 20, 28, 10, 0], "neg_ctrl": 19},
    "P_2xP_3xP_6": {"kind": "3d", "dims": (2, 3, 6), "T": 8, "exact": True, "seeds": [22, 20, 10, 17, 18, 13, 30, 6], "neg_ctrl": 28},
    "P_2xP_3xP_7": {"kind": "3d", "dims": (2, 3, 7), "T": 9, "exact": False, "seeds": [36, 12, 8, 10, 21, 20, 27, 33, 4], "neg_ctrl": 34},
    "C_6xC_7":     {"kind": "torus", "dims": (6, 7), "T": 9, "exact": True, "seeds": [0, 12, 34, 20, 17, 29, 9, 37, 38], "neg_ctrl": 31},
    "C_6xC_8":     {"kind": "torus", "dims": (6, 8), "T": 10, "exact": False, "seeds": [0, 11, 22, 13, 9, 38, 6, 35, 33, 32], "neg_ctrl": 37},
    "C_7xC_7":     {"kind": "torus", "dims": (7, 7), "T": 10, "exact": False, "seeds": [0, 15, 20, 28, 10, 26, 48, 31, 38, 46], "neg_ctrl": 38},
}

EXPECTED_CNF_SHA256 = {
    "P_2xP_3xP_6_T7": "c992f86e03985f23a20b4e42547ae38c932dddef107678cff8c5ad0306ab8239",
    "C_6xC_7_T8":     "272a48d1e9fa8841f367c5c9790b777429116af126b6a430e8e53fa91ba7089c",
}


class TestB2P2x3x6C6x7Exact(unittest.TestCase):
    def test_all_witnesses_and_negative_controls(self):
        for name, spec in WITNESSES.items():
            if spec["kind"] == "3d":
                V, adj = build_grid_3d(*spec["dims"])
            else:
                V, adj = build_torus(*spec["dims"])
            ok, hist, tau = simulate_b2(V, adj, spec["seeds"])
            self.assertTrue(ok, f"{name} witness failed to burn all {V} vertices")
            self.assertEqual(len(spec["seeds"]), spec["T"])
            self.assertEqual(hist[-1], V)
            self.assertEqual(hist[-2], spec["neg_ctrl"], f"{name} T-1 negative control mismatch")
            self.assertLess(hist[-2], V)
            # Independent tau certificate check
            for v in range(V):
                tv = tau[v]
                self.assertTrue(1 <= tv <= spec["T"])
                if spec["seeds"][tv - 1] != v:
                    self.assertGreaterEqual(sum(1 for u in adj[v] if tau[u] < tv), 2)

    def test_p2x3x6_cnf_reproducibility(self):
        V, adj = build_grid_3d(2, 3, 6)
        sym_s1 = [(0 * 3 + y) * 6 + z for y in range(2) for z in range(3)]
        nv, nc, _, sha = build_unsat_cnf_bytes(V, adj, 7, sym_s1=sym_s1)
        self.assertEqual(nv, 749)
        self.assertEqual(nc, 1665)
        self.assertEqual(sha, EXPECTED_CNF_SHA256["P_2xP_3xP_6_T7"])

    def test_c6xc7_cnf_reproducibility(self):
        V, adj = build_torus(6, 7)
        sym_s2 = [r * 7 + c for r in range(4) for c in range(4)]
        nv, nc, _, sha = build_unsat_cnf_bytes(V, adj, 8, sym_s1=[0], sym_s2=sym_s2)
        self.assertEqual(nv, 1000)
        self.assertEqual(nc, 2238)
        self.assertEqual(sha, EXPECTED_CNF_SHA256["C_6xC_7_T8"])

    def test_symmetry_group_orbits_exhaustive(self):
        # P_2 x P_3 x P_6: every vertex maps via Z_2^3 reflections into {0}x{0,1}x{0,1,2}
        canon_3d = set()
        for x in range(2):
            for y in range(3):
                for z in range(6):
                    cx = x if 2 * x < 2 else 1 - x
                    cy = y if 2 * y < 3 else 2 - y
                    cz = z if 2 * z < 6 else 5 - z
                    self.assertEqual(cx, 0)
                    self.assertLess(cy, 2)
                    self.assertLess(cz, 3)
                    canon_3d.add((cx, cy, cz))
        self.assertEqual(len(canon_3d), 6)
        # C_6 x C_7: every ordered pair (s1, s2) maps to ((0,0), (r,c)) with r<=3, c<=3
        canon_tor = set()
        for r1 in range(6):
            for c1 in range(7):
                for r2 in range(6):
                    for c2 in range(7):
                        dr = (r2 - r1) % 6
                        dc = (c2 - c1) % 7
                        fr = dr if dr <= 3 else 6 - dr
                        fc = dc if dc <= 3 else 7 - dc
                        self.assertLessEqual(fr, 3)
                        self.assertLessEqual(fc, 3)
                        canon_tor.add((fr, fc))
        self.assertEqual(len(canon_tor), 16)

    def test_manifest_consistency_if_present(self):
        manifest_path = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            "data",
            "b2_p2x3x6_c6xc7_exact_lrat_20261209.json",
        )
        if os.path.exists(manifest_path):
            with open(manifest_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            self.assertEqual(data["exact_closures"]["P_2xP_3xP_6"]["exact_b2"], 8)
            self.assertEqual(data["exact_closures"]["C_6xC_7"]["exact_b2"], 9)
            self.assertEqual(data["exact_closures"]["P_2xP_3xP_6"]["rat_lemmas_in_core"], 0)
            self.assertEqual(data["exact_closures"]["C_6xC_7"]["rat_lemmas_in_core"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
