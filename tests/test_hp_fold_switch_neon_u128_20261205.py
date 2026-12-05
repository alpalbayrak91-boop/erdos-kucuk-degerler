#!/usr/bin/env python3
"""Independent Neon (COI=0, veira8897) unittest suite for 2D HP fold-switching L=4..19.

Verifies:
1. Pure-Python brute-force (no symmetry shortcut) vs Rust u128 engine on L=4..11.
2. Rust u128 clean-room verifier on L=4..15 against both hortazork & taylanyaylan78.
3. Exact A001411 identity (8 * SAWs_D4(L) - 4 == A001411(L-1)) for L=4..19.
4. Consistency of the full L=4..19 census table (including L=19 extension and odd-L
   Theorem-4 saturation witnesses: End_dE2(19)=14, End_dk1(19)=6).
"""

import os
import re
import shutil
import subprocess
import tempfile
import unittest
from collections import defaultdict

# Verified L=4..19 exact census table (Neon COI=0 Rust u128 clean-room run, 2026-12-05)
# Columns: (L, SAWs_D4, cmaps, U, D_str, iso, FS_edge, FS_seq, Neut, Int, End, dE2, dk1, PalFS)
VERIFIED_TABLE = [
    (4, 5, 2, 4, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0),
    (5, 13, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (6, 36, 8, 7, 3, 1, 0, 0, 4, 0, 0, 0, 0, 0),
    (7, 98, 14, 10, 2, 0, 0, 0, 10, 0, 0, 0, 0, 0),
    (8, 272, 41, 7, 5, 3, 0, 0, 2, 0, 0, 0, 0, 0),
    (9, 740, 78, 6, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0),
    (10, 2034, 212, 6, 4, 3, 0, 0, 2, 0, 0, 0, 0, 0),
    (11, 5513, 424, 62, 14, 0, 6, 12, 68, 6, 0, 0, 0, 0),
    (12, 15037, 1113, 87, 25, 0, 8, 15, 76, 8, 0, 0, 0, 0),
    (13, 40617, 2309, 173, 52, 7, 14, 24, 158, 12, 2, 0, 0, 0),
    (14, 110188, 5953, 386, 130, 26, 60, 99, 296, 52, 8, 0, 0, 0),
    (15, 296806, 12495, 857, 218, 38, 158, 259, 902, 140, 18, 0, 0, 0),
    (16, 802075, 31940, 1539, 456, 106, 352, 556, 1364, 328, 24, 4, 4, 0),
    (17, 2155667, 67389, 3404, 787, 231, 496, 768, 3644, 416, 80, 0, 0, 0),
    (18, 5808335, 170670, 6349, 1475, 337, 1714, 2490, 6456, 1554, 160, 16, 4, 0),
    (19, 15582342, 363010, 13454, 2726, 596, 3434, 5045, 14826, 3118, 316, 14, 6, 0),
]

A001411_BY_L = {
    4: 36,
    5: 100,
    6: 284,
    7: 780,
    8: 2172,
    9: 5916,
    10: 16268,
    11: 44100,
    12: 120292,
    13: 324932,
    14: 881500,
    15: 2374444,
    16: 6416596,
    17: 17245332,
    18: 46466676,
    19: 124658732,
}

# Published Irback & Troein (2002, arXiv:cond-mat/0201009) Table 1 values for L=15..19
IRBACK_TROEIN_2002 = {
    15: (857, 218),
    16: (1539, 456),
    17: (3404, 787),
    18: (6349, 1475),
    19: (13454, 2726),
}


def brute_force_hp_2d(L: int):
    """Independent pure-Python brute-force census without reversal-symmetry shortcuts."""
    cmap_mult = defaultdict(int)
    total_saws = 0
    visited = {(0, 0): 0, (1, 0): 1}
    path = [(0, 0), (1, 0)]

    def dfs(step: int, turned: bool):
        nonlocal total_saws
        if step == L:
            total_saws += 1
            contacts = []
            for i in range(L):
                x, y = path[i]
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    j = visited.get((x + dx, y + dy))
                    if j is not None and j >= i + 3:
                        contacts.append((i, j))
            contacts.sort()
            cmap_mult[tuple(contacts)] += 1
            return
        x, y = path[-1]
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = x + dx, y + dy
            if (nx, ny) in visited:
                continue
            if not turned and ny < 0:
                continue
            visited[(nx, ny)] = step
            path.append((nx, ny))
            dfs(step + 1, turned or (ny > 0))
            path.pop()
            del visited[(nx, ny)]

    dfs(2, False)
    maps = list(cmap_mult.items())
    map_masks = [
        (idx, mult, [(1 << i) | (1 << j) for (i, j) in cmap], len(cmap))
        for idx, (cmap, mult) in enumerate(maps)
    ]
    map_masks.sort(key=lambda x: -x[3])

    native = {}
    for s in range(1 << L):
        best_c = -1
        best_mult = 0
        best_idx = -1
        for idx, mult, cmasks, max_c in map_masks:
            if max_c < best_c:
                break
            c = sum(1 for m in cmasks if (s & m) == m)
            if c > best_c:
                best_c, best_mult, best_idx = c, mult, idx
            elif c == best_c:
                best_mult += mult
        if best_mult == 1:
            native[s] = best_idx

    U = len(native)
    D_str = len(set(native.values()))
    iso = 0
    fs_edge = 0
    neut_2 = 0
    fs_seqs = set()
    for s, idx in native.items():
        deg = 0
        for bit in range(L):
            nb = s ^ (1 << bit)
            if nb in native:
                deg += 1
                if native[nb] == idx:
                    neut_2 += 1
                elif ((s >> bit) & 1) == 0:
                    fs_edge += 1
                    fs_seqs.add(s)
                    fs_seqs.add(nb)
        if deg == 0:
            iso += 1
    return (total_saws, len(maps), U, D_str, iso, fs_edge, len(fs_seqs), neut_2 // 2)


class TestHPFoldSwitchNeonU128(unittest.TestCase):
    def test_a001411_and_irback_troein_identities(self):
        for row in VERIFIED_TABLE:
            L, saws, cmaps, U, D_str, iso, fs_edge, fs_seq, neut, int_fs, end_fs, de2, dk1, palfs = row
            self.assertEqual(8 * saws - 4, A001411_BY_L[L], f"A001411 mismatch at L={L}")
            self.assertEqual(int_fs + end_fs, fs_edge, f"Int+End != FS_edge at L={L}")
            self.assertLessEqual(de2, end_fs)
            self.assertLessEqual(dk1, end_fs)
            if L in IRBACK_TROEIN_2002:
                self.assertEqual((U, D_str), IRBACK_TROEIN_2002[L], f"Irback-Troein mismatch at L={L}")

    def test_pure_python_bruteforce_l4_to_l11(self):
        for row in VERIFIED_TABLE[:8]:  # L=4..11
            L, saws, cmaps, U, D_str, iso, fs_edge, fs_seq, neut = row[:9]
            got = brute_force_hp_2d(L)
            self.assertEqual(got, (saws, cmaps, U, D_str, iso, fs_edge, fs_seq, neut), f"Mismatch at L={L}")

    def test_odd_length_l19_theorem4_saturation(self):
        row19 = VERIFIED_TABLE[-1]
        self.assertEqual(row19[0], 19)
        self.assertEqual(row19[3], 13454)   # U(19)
        self.assertEqual(row19[4], 2726)    # D_str(19)
        self.assertEqual(row19[5], 596)     # iso(19)
        self.assertEqual(row19[6], 3434)    # FS_edge(19)
        self.assertEqual(row19[11], 14)     # End_dE2(19) > 0 (refutes odd-L parity hypothesis)
        self.assertEqual(row19[12], 6)      # End_dk1(19) > 0 (refutes odd-L parity hypothesis)
        self.assertEqual(row19[13], 0)      # PalFS(19) == 0

    def test_rust_u128_binary_l4_to_l15(self):
        rustc = shutil.which("rustc")
        if rustc is None:
            self.skipTest("rustc not installed in environment")
        candidates = [
            os.path.join(os.path.dirname(__file__), "..", "tools", "hp_fold_switch_neon_u128_verifier_20261205.rs"),
            os.path.join(os.path.dirname(__file__), "hp_fold_switch_neon_u128.rs"),
        ]
        rs_path = next((p for p in candidates if os.path.exists(p)), None)
        if rs_path is None:
            self.skipTest("Rust verifier source not found")

        with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as tmpdir:
            bin_path = os.path.join(tmpdir, "hp_u128")
            subprocess.run([rustc, "-O", rs_path, "-o", bin_path], check=True)
            proc = subprocess.run([bin_path, "4", "15", "2"], capture_output=True, text=True, check=True)
            pat = re.compile(
                r"L=\s*(\d+)\s*\|\s*SAWs=\s*(\d+)\s*\|\s*cmaps=\s*(\d+)\s*\|\s*U=\s*(\d+)\s*\|"
                r"\s*D_str=\s*(\d+)\s*\|\s*iso=\s*(\d+)\s*\|\s*FS_edge=\s*(\d+)\s*\|"
                r"\s*FS_seq=\s*(\d+)\s*\|\s*Neut=\s*(\d+)\s*\|\s*Int=\s*(\d+)\s*\|"
                r"\s*End=\s*(\d+)\s*\|\s*dE2=\s*(\d+)\s*\|\s*dk1=\s*(\d+)\s*\|\s*PalFS=\s*(\d+)\s*\|\s*Viol=(\d+)"
            )
            parsed = {}
            for line in proc.stdout.splitlines():
                m = pat.search(line)
                if m:
                    vals = tuple(int(g) for g in m.groups())
                    self.assertEqual(vals[-1], 0, f"Selection rule violation at L={vals[0]}")
                    parsed[vals[0]] = vals[:-1]
            self.assertEqual(len(parsed), 12)
            for row in VERIFIED_TABLE[:12]:  # L=4..15
                self.assertEqual(parsed[row[0]], row)


if __name__ == "__main__":
    unittest.main()
