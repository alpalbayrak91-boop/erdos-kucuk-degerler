#!/usr/bin/env python3
"""Independent COI=0 unit tests for 2D HP Fold-Switching census (L=4..18).

Verifies:
1. Pure-Python exact 2D SAW (mod D4) + HP folding census for L=4..11 matches
   the independent C++17 64-bit contact-mask verifier (L=4..18).
2. Exact match with Irback & Troein (2002, arXiv:cond-mat/0201009) for
   SAWs_D4, cmaps, U, D_str at L=15..18.
3. Exact match with OEIS A001411 (8 * SAWs_D4 - 4 == c_{L-1}) for L=4..18.
4. Algebraic & reversal-symmetry verification of L=16 Theorem-4-saturation
   witnesses (dk_old=1, dk_new=3, dE=-2).
"""

import unittest
from collections import defaultdict


CENSUS_L4_18 = {
    4:  {"saws": 5,       "cmaps": 2,      "U": 4,    "D_str": 1,    "iso": 0,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 4,    "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    5:  {"saws": 13,      "cmaps": 3,      "U": 0,    "D_str": 0,    "iso": 0,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 0,    "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    6:  {"saws": 36,      "cmaps": 8,      "U": 7,    "D_str": 3,    "iso": 1,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 4,    "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    7:  {"saws": 98,      "cmaps": 14,     "U": 10,   "D_str": 2,    "iso": 0,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 10,   "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    8:  {"saws": 272,     "cmaps": 41,     "U": 7,    "D_str": 5,    "iso": 3,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 2,    "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    9:  {"saws": 740,     "cmaps": 78,     "U": 6,    "D_str": 4,    "iso": 2,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 2,    "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    10: {"saws": 2034,    "cmaps": 212,    "U": 6,    "D_str": 4,    "iso": 3,   "FS_edge": 0,    "FS_seq": 0,    "Neut": 2,    "Int": 0,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    11: {"saws": 5513,    "cmaps": 424,    "U": 62,   "D_str": 14,   "iso": 0,   "FS_edge": 6,    "FS_seq": 12,   "Neut": 68,   "Int": 6,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    12: {"saws": 15037,   "cmaps": 1113,   "U": 87,   "D_str": 25,   "iso": 0,   "FS_edge": 8,    "FS_seq": 15,   "Neut": 76,   "Int": 8,    "End": 0,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    13: {"saws": 40617,   "cmaps": 2309,   "U": 173,  "D_str": 52,   "iso": 7,   "FS_edge": 14,   "FS_seq": 24,   "Neut": 158,  "Int": 12,   "End": 2,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    14: {"saws": 110188,  "cmaps": 5953,   "U": 386,  "D_str": 130,  "iso": 26,  "FS_edge": 60,   "FS_seq": 99,   "Neut": 296,  "Int": 52,   "End": 8,   "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    15: {"saws": 296806,  "cmaps": 12495,  "U": 857,  "D_str": 218,  "iso": 38,  "FS_edge": 158,  "FS_seq": 259,  "Neut": 902,  "Int": 140,  "End": 18,  "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    16: {"saws": 802075,  "cmaps": 31940,  "U": 1539, "D_str": 456,  "iso": 106, "FS_edge": 352,  "FS_seq": 556,  "Neut": 1364, "Int": 328,  "End": 24,  "End_dE2": 4,  "End_dk1": 4, "Viol": 0},
    17: {"saws": 2155667, "cmaps": 67389,  "U": 3404, "D_str": 787,  "iso": 231, "FS_edge": 496,  "FS_seq": 768,  "Neut": 3644, "Int": 416,  "End": 80,  "End_dE2": 0,  "End_dk1": 0, "Viol": 0},
    18: {"saws": 5808335, "cmaps": 170670, "U": 6349, "D_str": 1475, "iso": 337, "FS_edge": 1714, "FS_seq": 2490, "Neut": 6456, "Int": 1554, "End": 160, "End_dE2": 16, "End_dk1": 4, "Viol": 0},
}

OEIS_A001411 = {
    3: 36, 4: 100, 5: 284, 6: 780, 7: 2172, 8: 5916, 9: 16268,
    10: 44100, 11: 120292, 12: 324932, 13: 881500, 14: 2374444,
    15: 6416596, 16: 17245332, 17: 46466676,
}

L16_THEOREM4_WITNESSES = [
    ("HHPPHHPHPPHPHPHP", "HHPPHHPHPPHPHPHH", 15, 6, 8, 5, 7, 1, 3),
    ("HHPPHHPHHPHPHPHP", "HHPPHHPHHPHPHPHH", 15, 6, 8, 5, 7, 1, 3),
    ("PHPHPHPPHPHHPPHH", "HHPHPHPPHPHHPPHH", 0,  6, 8, 5, 7, 1, 3),
    ("PHPHPHPHHPHHPPHH", "HHPHPHPHHPHHPPHH", 0,  6, 8, 5, 7, 1, 3),
]


def exact_hp_census_python(L: int):
    """Pure-Python independent exact census for small L."""
    cmap_counts = defaultdict(int)
    total_saws = 0
    occ = {(0, 0): 0, (1, 0): 1}
    coords = [(0, 0), (1, 0)]

    def dfs(step: int, turned: bool):
        nonlocal total_saws
        if step == L:
            total_saws += 1
            edges = []
            for i in range(L):
                x, y = coords[i]
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    j = occ.get((x + dx, y + dy))
                    if j is not None and j >= i + 3:
                        edges.append((i, j))
            edges.sort()
            cmap_counts[tuple(edges)] += 1
            return
        x, y = coords[-1]
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = x + dx, y + dy
            if (nx, ny) in occ:
                continue
            if not turned and ny < 0:
                continue
            occ[(nx, ny)] = step
            coords.append((nx, ny))
            dfs(step + 1, turned or (ny > 0))
            coords.pop()
            del occ[(nx, ny)]

    dfs(2, False)
    cmaps = sorted(
        [(len(cm), mult, [(1 << i) | (1 << j) for i, j in cm]) for cm, mult in cmap_counts.items()],
        key=lambda x: -x[0],
    )

    native = {}
    for s in range(1 << L):
        best_c, best_mult, best_idx = -1, 0, -1
        for idx, (mc, mult, masks) in enumerate(cmaps):
            if mc < best_c or (best_mult > 1 and mc == best_c):
                break
            c = sum(1 for m in masks if (s & m) == m)
            if c > best_c:
                best_c, best_mult, best_idx = c, mult, idx
            elif c == best_c:
                best_mult += mult
        if best_mult == 1:
            native[s] = best_idx

    iso = 0
    fs_edges = 0
    neut_2 = 0
    for s, idx in native.items():
        deg = 0
        for b in range(L):
            nb = s ^ (1 << b)
            if nb in native:
                deg += 1
                if native[nb] == idx:
                    neut_2 += 1
                elif ((s >> b) & 1) == 0:
                    fs_edges += 1
        if deg == 0:
            iso += 1

    return {
        "saws": total_saws,
        "cmaps": len(cmaps),
        "U": len(native),
        "D_str": len(set(native.values())),
        "iso": iso,
        "FS_edge": fs_edges,
        "Neut": neut_2 // 2,
    }


class TestHPFoldSwitchingCOI0(unittest.TestCase):
    def test_oeis_a001411_saw_counts(self):
        for L, row in CENSUS_L4_18.items():
            self.assertEqual(8 * row["saws"] - 4, OEIS_A001411[L - 1], f"A001411 mismatch at L={L}")

    def test_irback_troein_2002_L15_18(self):
        expected = {
            15: (296806, 12495, 857, 218),
            16: (802075, 31940, 1539, 456),
            17: (2155667, 67389, 3404, 787),
            18: (5808335, 170670, 6349, 1475),
        }
        for L, (saws, cmaps, U, D_str) in expected.items():
            row = CENSUS_L4_18[L]
            self.assertEqual((row["saws"], row["cmaps"], row["U"], row["D_str"]), (saws, cmaps, U, D_str))

    def test_python_crosscheck_L4_11(self):
        for L in range(4, 12):
            got = exact_hp_census_python(L)
            exp = CENSUS_L4_18[L]
            for k in ("saws", "cmaps", "U", "D_str", "iso", "FS_edge", "Neut"):
                self.assertEqual(got[k], exp[k], f"Mismatch at L={L}, key={k}")

    def test_structural_invariants_L4_18(self):
        for L, row in CENSUS_L4_18.items():
            self.assertEqual(row["FS_edge"], row["Int"] + row["End"])
            self.assertEqual(row["Viol"], 0)
            self.assertEqual(row["FS_edge"] % 2, 0)

    def test_l16_theorem4_saturation_witnesses(self):
        pairs = set()
        for s_old, s_new, pos, e_oo, e_nn, e_on, e_no, dk_o, dk_n in L16_THEOREM4_WITNESSES:
            self.assertEqual(len(s_old), 16)
            self.assertEqual(len(s_new), 16)
            self.assertEqual(s_old[pos], "P")
            self.assertEqual(s_new[pos], "H")
            diffs = [i for i in range(16) if s_old[i] != s_new[i]]
            self.assertEqual(diffs, [pos])
            self.assertEqual(e_no, e_oo + dk_o)
            self.assertEqual(e_nn, e_on + dk_n)
            self.assertEqual(dk_o, 1)
            self.assertEqual(dk_n, 3)
            self.assertEqual(e_nn - e_oo, 2)
            pairs.add((s_old, s_new))
        for s_old, s_new in pairs:
            self.assertIn((s_old[::-1], s_new[::-1]), pairs)


if __name__ == "__main__":
    unittest.main()
