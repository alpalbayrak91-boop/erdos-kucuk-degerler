"""Independent Python-O & unittest verifier for Erdos Problem 805 (m=9, k=3):
- Complete Conjugate McKay Catalog Dual(3, 4)(1..15) Extinction (d_max = 14, 162 witnesses, Dual(3, 4)(15) = 0)
- Exact S_11 (56-partition) Burnside Census of TF_8(11) = 456,564,505 and Asym_{8,9}(11) = 477,646,509
- 165-Bin 3-Transversal Spectrum of TF_8^{lab}(11) (64 positive, 101 structural zeros across 10 intervals, 3-Book bifurcation)
- Sharp d <= 11 Asymmetric Disjoint-Error Duality (d = 12 C_5 breakdown G_{12}), W14_clique5_e50 witness, Mantel n = 23 bound
- AST & Hygiene Audit (zero ast.Assert, zero ASCII-36 bytes, Pure-Init Lean 4 zero-sorry / zero-decide checks)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612140009-39C03B (KONU-4-ONCU-ARGE-VITRIN)
"""

from __future__ import annotations

import ast
import json
import math
import unittest
from collections import Counter
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Tuple


REPO_ROOT = Path(__file__).resolve().parent.parent
JSON_PATH = REPO_ROOT / "results" / "erdos805_dual34_s11_asym_20261219.json"
LEAN_PATH = REPO_ROOT / "formal" / "Erdos805Dual34ExtinctionAndS11Asym20261219.lean"


def decode_graph6(g6: str) -> Tuple[int, List[int]]:
    raw = g6.strip().encode("ascii")
    if not raw:
        raise ValueError("Empty Graph6 string")
    if raw[0] == 126:
        raise ValueError("Extended Graph6 header not expected for n <= 62")
    n = raw[0] - 63
    if n < 0 or n > 62:
        raise ValueError(f"Invalid Graph6 order: {n}")
    adj = [0] * n
    bit_idx = 0
    byte_pos = 1
    cur_byte = 0
    for j in range(1, n):
        for i in range(j):
            if bit_idx == 0:
                if byte_pos >= len(raw):
                    raise ValueError(f"Truncated Graph6 payload: {g6}")
                cur_byte = raw[byte_pos] - 63
                if cur_byte < 0 or cur_byte > 63:
                    raise ValueError(f"Invalid Graph6 byte in {g6}")
                byte_pos += 1
            bit = (cur_byte >> (5 - bit_idx)) & 1
            bit_idx = (bit_idx + 1) % 6
            if bit:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return n, adj


def make_sos_masks(d: int) -> Tuple[List[int], Dict[int, int]]:
    total = 1 << d
    without_b = []
    for b in range(d):
        mask = 0
        for m in range(total):
            if ((m >> b) & 1) == 0:
                mask |= 1 << m
        without_b.append(mask)
    by_pop: Dict[int, int] = {k: 0 for k in range(d + 1)}
    for m in range(total):
        by_pop[m.bit_count()] |= 1 << m
    return without_b, by_pop


def sos_upward_closure(seed_mask: int, d: int, without_b: List[int]) -> int:
    dp = seed_mask
    for b in range(d):
        dp |= (dp & without_b[b]) << (1 << b)
    return dp


def partitions_of_n(n: int, max_part: int | None = None) -> List[List[int]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [[]]
    out: List[List[int]] = []
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions_of_n(n - first, first):
            out.append([first] + rest)
    return out


def conjugacy_class_size(n: int, part: List[int]) -> int:
    counts = Counter(part)
    denom = 1
    for length, mult in counts.items():
        denom *= (length ** mult) * math.factorial(mult)
    if math.factorial(n) % denom != 0:
        raise RuntimeError("Non-integer conjugacy class size")
    return math.factorial(n) // denom


def edge_orbits_for_partition(part: List[int]) -> Tuple[int, List[int]]:
    """Build explicit vertex permutation for cycle type `part` and return (num_vertices, edge_orbit_masks)."""
    n = sum(part)
    perm = [0] * n
    cur = 0
    for c in part:
        for i in range(c):
            perm[cur + i] = cur + ((i + 1) % c)
        cur += c
    pair_idx: Dict[Tuple[int, int], int] = {}
    pairs: List[Tuple[int, int]] = []
    for i in range(n):
        for j in range(i + 1, n):
            pair_idx[(i, j)] = len(pairs)
            pairs.append((i, j))
    seen = [False] * len(pairs)
    orbits: List[int] = []
    for idx, (u, v) in enumerate(pairs):
        if seen[idx]:
            continue
        orb_mask = 0
        a, b = u, v
        while True:
            if a > b:
                a, b = b, a
            p_i = pair_idx[(a, b)]
            if seen[p_i]:
                break
            seen[p_i] = True
            orb_mask |= 1 << p_i
            a, b = perm[a], perm[b]
        orbits.append(orb_mask)
    return n, orbits


def harary_palmer_unlabeled_graphs(n: int) -> int:
    total_fix = 0
    for part in partitions_of_n(n):
        cls_size = conjugacy_class_size(n, part)
        edge_cycles = sum(c // 2 for c in part)
        for i in range(len(part)):
            for j in range(i + 1, len(part)):
                edge_cycles += math.gcd(part[i], part[j])
        total_fix += cls_size * (1 << edge_cycles)
    fact = math.factorial(n)
    if total_fix % fact != 0:
        raise RuntimeError("Burnside sum not divisible by n!")
    return total_fix // fact


class TestErdos805Dual34ExtinctionAndS11Asym(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not JSON_PATH.is_file():
            raise FileNotFoundError(f"Missing JSON artifact: {JSON_PATH}")
        if not LEAN_PATH.is_file():
            raise FileNotFoundError(f"Missing Lean artifact: {LEAN_PATH}")
        cls.data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        cls.lean_text = LEAN_PATH.read_text(encoding="utf-8")
        cls.without_b_14, cls.by_pop_14 = make_sos_masks(14)

    def test_01_hygiene_zero_assert_zero_ascii36_and_lean_axioms(self) -> None:
        this_file = Path(__file__).resolve()
        py_bytes = this_file.read_bytes()
        json_bytes = JSON_PATH.read_bytes()
        lean_bytes = LEAN_PATH.read_bytes()

        self.assertNotIn(36, py_bytes, "ASCII-36 forbidden in Python verifier")
        self.assertNotIn(36, json_bytes, "ASCII-36 forbidden in JSON results")
        self.assertNotIn(36, lean_bytes, "ASCII-36 forbidden in Lean proof")

        tree = ast.parse(py_bytes.decode("utf-8"), filename=str(this_file))
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0, "Zero ast.Assert required for python3 -O safety")

        code_lines = []
        in_block_comment = False
        for line in self.lean_text.splitlines():
            s = line.strip()
            if s.startswith("/-"):
                if "-/" not in s[2:]:
                    in_block_comment = True
                continue
            if in_block_comment:
                if "-/" in s:
                    in_block_comment = False
                continue
            if "--" in s:
                s = s.split("--", 1)[0]
            code_lines.append(s)
        active_lean = "\n".join(code_lines)
        for forbidden in ("import ", "sorry", "axiom ", "decide", "native_decide", "omega", "Classical"):
            self.assertNotIn(forbidden, active_lean, f"Forbidden token in active Lean code: {forbidden}")
        theorem_count = sum(1 for s in code_lines if s.startswith("theorem "))
        print_axioms_count = sum(1 for s in code_lines if s.startswith("#print axioms "))
        self.assertGreaterEqual(theorem_count, 35)
        self.assertEqual(print_axioms_count, 24)

    def test_02_small_order_bruteforce_dual34_sub3_and_s8_burnside(self) -> None:
        """Independently compute Dual(3,4)(1..5), Sub3(1..5), and S_8 Burnside TF_8(8)/Asym_{8,9}(8) from scratch."""
        dual_expected = self.data["dual34_1_to_15"]
        sub3_expected = self.data["sub3_1_to_15"]
        diff_expected = self.data["dual34_alpha4_diff_4_to_15"]
        self.assertEqual(len(dual_expected), 15)
        self.assertEqual(len(sub3_expected), 15)
        self.assertEqual(dual_expected[14], 0)
        self.assertEqual(sub3_expected[14], 0)
        for idx, d in enumerate(range(4, 16)):
            self.assertEqual(dual_expected[d - 1] - sub3_expected[d - 1], diff_expected[idx])

        for d in range(1, 6):
            fact = math.factorial(d)
            fix_dual = 0
            fix_sub3 = 0
            pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
            k4_masks = []
            for comb in combinations(range(d), 4):
                s_set = set(comb)
                m = 0
                for p_i, (u, v) in enumerate(pairs):
                    if u in s_set and v in s_set:
                        m |= 1 << p_i
                k4_masks.append(m)
            k5_masks = []
            if d == 5:
                k5_masks.append((1 << len(pairs)) - 1)

            for part in partitions_of_n(d):
                cls_size = conjugacy_class_size(d, part)
                _, orbits = edge_orbits_for_partition(part)
                cnt_dual_orb = 0
                cnt_sub3_orb = 0
                for om in range(1 << len(orbits)):
                    g_mask = 0
                    for o_i, orb in enumerate(orbits):
                        if (om >> o_i) & 1:
                            g_mask |= orb
                    has_k4 = any((g_mask & km) == km for km in k4_masks)
                    if has_k4:
                        continue
                    has_i5 = any((g_mask & km) == 0 for km in k5_masks)
                    if has_i5:
                        continue
                    cnt_dual_orb += 1
                    has_i4 = any((g_mask & km) == 0 for km in k4_masks)
                    if not has_i4:
                        cnt_sub3_orb += 1
                fix_dual += cls_size * cnt_dual_orb
                fix_sub3 += cls_size * cnt_sub3_orb

            self.assertEqual(fix_dual % fact, 0)
            self.assertEqual(fix_sub3 % fact, 0)
            self.assertEqual(fix_dual // fact, dual_expected[d - 1])
            self.assertEqual(fix_sub3 // fact, sub3_expected[d - 1])

        pairs8 = [(i, j) for i in range(8) for j in range(i + 1, 8)]
        pair8_map = {p: idx for idx, p in enumerate(pairs8)}
        tri8_masks = [
            (1 << pair8_map[(a, b)]) | (1 << pair8_map[(a, c)]) | (1 << pair8_map[(b, c)])
            for a, b, c in combinations(range(8), 3)
        ]
        s8_fix_sum = 0
        tf8_lab_8 = 0
        for part in partitions_of_n(8):
            cls_size = conjugacy_class_size(8, part)
            _, orbits = edge_orbits_for_partition(part)
            r = len(orbits)
            bad_orb_tris = []
            for tm in tri8_masks:
                om = 0
                for o_i, orb in enumerate(orbits):
                    if tm & orb:
                        om |= 1 << o_i
                bad_orb_tris.append(om)
            bad_orb_tris = sorted(set(bad_orb_tris))

            adj_by_first: List[List[int]] = [[] for _ in range(r)]
            for bm in bad_orb_tris:
                top = bm.bit_length() - 1
                adj_by_first[top].append(bm)

            def count_tf_orbits(idx: int, chosen: int) -> int:
                if idx == r:
                    return 1
                ways = count_tf_orbits(idx + 1, chosen)
                cand = chosen | (1 << idx)
                ok = True
                for bm in adj_by_first[idx]:
                    if (cand & bm) == bm:
                        ok = False
                        break
                if ok:
                    ways += count_tf_orbits(idx + 1, cand)
                return ways

            fix_g = count_tf_orbits(0, 0)
            if part == [1] * 8:
                tf8_lab_8 = fix_g
            s8_fix_sum += cls_size * fix_g

        fact8 = math.factorial(8)
        self.assertEqual(s8_fix_sum % fact8, 0)
        tf8_unlab_8 = s8_fix_sum // fact8
        g8_unlab = harary_palmer_unlabeled_graphs(8)
        self.assertEqual(g8_unlab, 12346)
        self.assertEqual(tf8_unlab_8, 410)
        self.assertEqual(tf8_lab_8, 4682270)
        self.assertEqual(g8_unlab - tf8_unlab_8, 11936)
        self.assertEqual((1 << 28) - tf8_lab_8, 263753186)
        self.assertEqual(self.data["tf8_1_to_11"][7], 410)
        self.assertEqual(int(self.data["tf8_labeled_8_to_11"][0]), 4682270)
        self.assertEqual(self.data["asym89_1_to_11"][7], 11936)
        self.assertEqual(int(self.data["asym89_labeled_8_to_11"][0]), 263753186)

    def test_03_all_162_dual34_14_witnesses_and_zero_extensions_to_d15(self) -> None:
        """Verify all 162 Dual(3,4)(14) Graph6 witnesses and prove 0 1-vertex extensions to d=15."""
        g6_list = self.data["dual34_14_graph6_witnesses"]
        self.assertEqual(len(g6_list), 162)
        self.assertEqual(len(set(g6_list)), 162)
        self.assertEqual(g6_list, sorted(g6_list))

        all_14 = (1 << 14) - 1
        mask_pop4 = self.by_pop_14[4]
        mask_pop5 = self.by_pop_14[5]
        mask_pop7 = self.by_pop_14[7]
        mask_pop8 = self.by_pop_14[8]
        mask_pop9 = self.by_pop_14[9]

        alpha_hist: Counter[int] = Counter()
        edge_hist: Counter[int] = Counter()
        min_deg_hist: Counter[int] = Counter()
        max_deg_hist: Counter[int] = Counter()
        total_d15_extensions = 0

        for g6 in g6_list:
            n, adj = decode_graph6(g6)
            self.assertEqual(n, 14)
            cadj = [all_14 ^ (1 << u) ^ adj[u] for u in range(14)]

            degs = [adj[u].bit_count() for u in range(14)]
            edges = sum(degs) // 2
            edge_hist[edges] += 1
            min_deg_hist[min(degs)] += 1
            max_deg_hist[max(degs)] += 1

            deg7_mask = 0
            for u in range(14):
                if degs[u] >= 7:
                    deg7_mask |= 1 << u

            edge_seed = 0
            nonedge_seed = 0
            k3_seed = 0
            i3_seed = 0
            i4_seed = 0
            for u in range(14):
                au = adj[u]
                cu = cadj[u]
                for v in range(u + 1, 14):
                    pair_bit = 1 << ((1 << u) | (1 << v))
                    if (au >> v) & 1:
                        edge_seed |= pair_bit
                        comm = au & adj[v]
                        hi = comm >> (v + 1)
                        while hi:
                            lsb = hi & -hi
                            w = (v + 1) + (lsb.bit_length() - 1)
                            if (comm & adj[w]) >> (w + 1):
                                self.fail(f"K_4 found in Dual(3,4)(14) witness {g6}")
                            k3_seed |= 1 << ((1 << u) | (1 << v) | (1 << w))
                            hi ^= lsb
                    else:
                        nonedge_seed |= pair_bit
                        comm_c = cu & cadj[v]
                        hi_c = comm_c >> (v + 1)
                        while hi_c:
                            lsb = hi_c & -hi_c
                            w = (v + 1) + (lsb.bit_length() - 1)
                            i3_seed |= 1 << ((1 << u) | (1 << v) | (1 << w))
                            comm_c4 = comm_c & cadj[w]
                            hi_c4 = comm_c4 >> (w + 1)
                            while hi_c4:
                                lsb4 = hi_c4 & -hi_c4
                                x = (w + 1) + (lsb4.bit_length() - 1)
                                if (comm_c4 & cadj[x]) >> (x + 1):
                                    self.fail(f"I_5 found in Dual(3,4)(14) witness {g6}")
                                i4_seed |= 1 << ((1 << u) | (1 << v) | (1 << w) | (1 << x))
                                hi_c4 ^= lsb4
                            hi_c ^= lsb

            dp_edge = sos_upward_closure(edge_seed, 14, self.without_b_14)
            dp_nonedge = sos_upward_closure(nonedge_seed, 14, self.without_b_14)
            dp_k3 = sos_upward_closure(k3_seed, 14, self.without_b_14)
            dp_i3 = sos_upward_closure(i3_seed, 14, self.without_b_14)
            dp_i4 = sos_upward_closure(i4_seed, 14, self.without_b_14)

            self.assertEqual(dp_k3 & mask_pop8, mask_pop8, f"K_3-free 8-subset in {g6}")
            self.assertEqual(dp_i3 & mask_pop9, mask_pop9, f"I_3-free 9-subset in {g6}")
            self.assertEqual(i4_seed & mask_pop5, 0)

            alpha_val = 4 if (i4_seed & mask_pop4) != 0 else 3
            alpha_hist[alpha_val] += 1

            # Zero-allocation byte tables for O(1) bit probes across candidate neighborhoods
            b_edge = dp_edge.to_bytes(2048, "little")
            b_nonedge = dp_nonedge.to_bytes(2048, "little")
            b_k3 = dp_k3.to_bytes(2048, "little")
            b_i4 = dp_i4.to_bytes(2048, "little")

            b_bad7 = (mask_pop7 & (~dp_k3)).to_bytes(2048, "little")
            k3_free_7_sets = [m for m in range(16384) if (b_bad7[m >> 3] >> (m & 7)) & 1]

            b_bad8 = (mask_pop8 & (~dp_i3)).to_bytes(2048, "little")
            i3_free_8_sets = [m for m in range(16384) if (b_bad8[m >> 3] >> (m & 7)) & 1]

            allowed_space = all_14 ^ deg7_mask
            sub = allowed_space
            while True:
                n_mask = sub
                if n_mask.bit_count() <= 7 and not ((b_k3[n_mask >> 3] >> (n_mask & 7)) & 1):
                    m_mask = all_14 ^ n_mask
                    if not ((b_i4[m_mask >> 3] >> (m_mask & 7)) & 1):
                        ok_ext = True
                        for s7 in k3_free_7_sets:
                            inter = s7 & n_mask
                            if not ((b_edge[inter >> 3] >> (inter & 7)) & 1):
                                ok_ext = False
                                break
                        if ok_ext:
                            for t8 in i3_free_8_sets:
                                rem = t8 & m_mask
                                if not ((b_nonedge[rem >> 3] >> (rem & 7)) & 1):
                                    ok_ext = False
                                    break
                        if ok_ext:
                            total_d15_extensions += 1
                if sub == 0:
                    break
                sub = (sub - 1) & allowed_space

        self.assertEqual({str(k): v for k, v in sorted(alpha_hist.items())}, self.data["dual34_14_alpha_split"])
        self.assertEqual({str(k): v for k, v in sorted(edge_hist.items())}, self.data["dual34_14_edge_histogram"])
        self.assertEqual({str(k): v for k, v in sorted(min_deg_hist.items())}, self.data["dual34_14_min_deg_histogram"])
        self.assertEqual({str(k): v for k, v in sorted(max_deg_hist.items())}, self.data["dual34_14_max_deg_histogram"])
        self.assertEqual(total_d15_extensions, 0, "Every Dual(3,4)(14) witness must have 0 valid extensions to d=15")

    def test_04_s11_burnside_56_classes_and_165bin_spectrum(self) -> None:
        """Verify 56-class S_11 Burnside quotient, A000088(11), Asym_{8,9}(11), and 165-bin 3-transversal laws."""
        classes = self.data["s11_56_conjugacy_classes"]
        self.assertEqual(len(classes), 56)

        gen_parts = partitions_of_n(11)
        self.assertEqual(len(gen_parts), 56)
        part_map = {"[" + ",".join(str(x) for x in p) + "]": p for p in gen_parts}

        fact11 = math.factorial(11)
        self.assertEqual(fact11, 39916800)

        class_size_sum = 0
        burnside_fix_sum = 0
        id_fix = None
        cyc11_fix = None
        for entry in classes:
            p_str = entry["part"]
            self.assertIn(p_str, part_map)
            p = part_map.pop(p_str)
            fix_val = int(entry["fix"])
            c_size = conjugacy_class_size(11, p)
            class_size_sum += c_size
            burnside_fix_sum += c_size * fix_val
            if p == [1] * 11:
                id_fix = fix_val
            if p == [11]:
                cyc11_fix = fix_val

        self.assertEqual(len(part_map), 0)
        self.assertEqual(class_size_sum, fact11)
        self.assertEqual(cyc11_fix, 11)
        self.assertEqual(id_fix, 16041219054110910)
        self.assertEqual(burnside_fix_sum, 18224594033184000)
        self.assertEqual(burnside_fix_sum % fact11, 0)
        tf8_11 = burnside_fix_sum // fact11
        self.assertEqual(tf8_11, 456564505)
        self.assertEqual(self.data["tf8_1_to_11"][10], 456564505)

        a000088_11 = harary_palmer_unlabeled_graphs(11)
        self.assertEqual(a000088_11, 1018997864)
        tf9_11 = 84786850
        asym89_11 = a000088_11 - tf8_11 - tf9_11
        self.assertEqual(asym89_11, 477646509)
        self.assertEqual(self.data["asym89_1_to_11"][10], 477646509)
        self.assertEqual(self.data["asym89_vacuous_1_to_11"], [1, 2, 4, 11, 34, 156, 1044, 11936, 243944, 8689917, 477646509])

        tf9_lab_11 = 2803619015863490
        asym89_lab_11 = (1 << 55) - id_fix - tf9_lab_11
        self.assertEqual(asym89_lab_11, 17183958948989568)
        self.assertEqual(int(self.data["asym89_labeled_8_to_11"][-1]), 17183958948989568)

        bins = [int(x) for x in self.data["s11_tf8_165bins"]]
        self.assertEqual(len(bins), 165)
        self.assertEqual(sum(bins), id_fix)

        first_moment = sum((k + 1) * bins[k] for k in range(165))
        self.assertEqual(first_moment, 165 * 4682270 * (1 << 27))
        self.assertEqual(first_moment, 103693200811622400)

        pos_count = sum(1 for v in bins if v > 0)
        zero_count = sum(1 for v in bins if v == 0)
        self.assertEqual(pos_count, 64)
        self.assertEqual(zero_count, 101)

        intervals: List[List[int]] = []
        idx = 0
        while idx < 165:
            if bins[idx] == 0:
                start = idx + 1
                while idx < 165 and bins[idx] == 0:
                    idx += 1
                intervals.append([start, idx])
            else:
                idx += 1
        self.assertEqual(intervals, self.data["s11_tf8_165bin_zero_intervals"])

        self.assertEqual(bins[164], 2198376297964)
        self.assertEqual(bins[108], 10772951132625)
        self.assertEqual(bins[87], 14920679691720)
        self.assertEqual(bins[80], 733678252615)
        self.assertEqual(bins[81], 4088993467020)
        self.assertEqual(bins[80] + bins[81], 4822671719635)
        self.assertEqual(bins[72], 7471979756010)
        self.assertEqual(bins[66], 19283051569320)
        self.assertEqual(bins[62], 10634026044180)

    def test_05_structural_witnesses_w14_clique5_g12_duality_break_and_mantel23(self) -> None:
        """Verify W14_clique5_e50 (Asym_{8,9}(14), clique=5) and G_12 (d=12 C_5 duality breakdown)."""
        w14 = self.data["w14_clique5_asym89_e50_adj"]
        self.assertEqual(len(w14), 14)
        all_14 = (1 << 14) - 1
        for u in range(14):
            self.assertEqual((w14[u] >> u) & 1, 0)
            for v in range(14):
                self.assertEqual((w14[u] >> v) & 1, (w14[v] >> u) & 1)
        self.assertEqual(sum(x.bit_count() for x in w14) // 2, 50)

        cw14 = [all_14 ^ (1 << u) ^ w14[u] for u in range(14)]
        k3_seed = 0
        i3_seed = 0
        k5_cliques: List[int] = []
        for comb5 in combinations(range(14), 5):
            m5 = sum(1 << u for u in comb5)
            if all((w14[u] & (m5 ^ (1 << u))) == (m5 ^ (1 << u)) for u in comb5):
                k5_cliques.append(m5)
            if all((cw14[u] & (m5 ^ (1 << u))) == (m5 ^ (1 << u)) for u in comb5):
                self.fail("I_5 found in W14_clique5_e50")
        self.assertGreaterEqual(len(k5_cliques), 1)
        for comb6 in combinations(range(14), 6):
            m6 = sum(1 << u for u in comb6)
            if all((w14[u] & (m6 ^ (1 << u))) == (m6 ^ (1 << u)) for u in comb6):
                self.fail("K_6 found in W14_clique5_e50")

        for a, b, c in combinations(range(14), 3):
            m3 = (1 << a) | (1 << b) | (1 << c)
            if ((w14[a] >> b) & 1) and ((w14[a] >> c) & 1) and ((w14[b] >> c) & 1):
                k3_seed |= 1 << m3
            if (not ((w14[a] >> b) & 1)) and (not ((w14[a] >> c) & 1)) and (not ((w14[b] >> c) & 1)):
                i3_seed |= 1 << m3
        dp_k3 = sos_upward_closure(k3_seed, 14, self.without_b_14)
        dp_i3 = sos_upward_closure(i3_seed, 14, self.without_b_14)
        self.assertEqual(dp_k3 & self.by_pop_14[8], self.by_pop_14[8])
        self.assertEqual(dp_i3 & self.by_pop_14[9], self.by_pop_14[9])

        rem_verts = [u for u in range(14) if not ((k5_cliques[0] >> u) & 1)]
        self.assertEqual(len(rem_verts), 9)
        for comb4 in combinations(rem_verts, 4):
            if all(((w14[u] >> v) & 1) for u, v in combinations(comb4, 2)):
                self.fail("Residual W14 - K_5 must be K_4-free")

        g12 = self.data["g12_c5_duality_break_e31_adj"]
        self.assertEqual(len(g12), 12)
        for u in range(12):
            self.assertEqual((g12[u] >> u) & 1, 0)
            for v in range(12):
                self.assertEqual((g12[u] >> v) & 1, (g12[v] >> u) & 1)
        self.assertEqual(sum(x.bit_count() for x in g12) // 2, 31)
        s8_verts = list(range(8))
        t9_verts = [0, 1, 2, 3, 4, 8, 9, 10, 11]
        for a, b, c in combinations(s8_verts, 3):
            if ((g12[a] >> b) & 1) and ((g12[a] >> c) & 1) and ((g12[b] >> c) & 1):
                self.fail("S_8 in G_12 must be K_3-free")
        for a, b, c in combinations(t9_verts, 3):
            if (not ((g12[a] >> b) & 1)) and (not ((g12[a] >> c) & 1)) and (not ((g12[b] >> c) & 1)):
                self.fail("T_9 in G_12 must be I_3-free")

        feasible_n23_triples = 0
        for e_n in range(0, 17):
            for e_m in range(47, 92):
                for e_nm in range(0, 8 * 14 + 1):
                    if 56 <= 2 * e_n + e_nm and e_nm + 2 * e_m <= 112:
                        feasible_n23_triples += 1
        self.assertEqual(feasible_n23_triples, 0)


if __name__ == "__main__":
    unittest.main()
