"""COI=0 Carbon clean-room verifier for OEIS-72530-288789-1 (simultaneous squarefree sum & diff permutations).

Account: mahmutmaho3169@gmail.com (Carbon, COI=0 vs producer mahokardas1@gmail.com and Neon auditor alpess758@gmail.com).
Implements three independent pure-Python engines:
1. Direct permutation enumeration (n = 1..8)
2. Unpruned Held-Karp Hamiltonian-path DP (n = 1..13, zero parity assumptions)
3. Bipartite Alternating + Single Even-Even Defect Decomposition DP (n = 1..17 in Python; n = 1..25 in C++17)
Plus regression tests for the OEIS_ADAY |x| absolute-value pipe-parser hardening.
"""

from __future__ import annotations
import itertools
import re
import unittest

CANDIDATE_N1_TO_15 = [
    1, 2, 2, 12, 4, 34, 24, 352, 456, 7776, 8128, 211104, 169088, 2604000, 1844462,
]

EXTENDED_N1_TO_25 = [
    1,
    2,
    2,
    12,
    4,
    34,
    24,
    352,
    456,
    7776,
    8128,
    211104,
    169088,
    2604000,
    1844462,
    58757600,
    69198748,
    3764573252,
    3314108272,
    167174550464,
    164025826672,
    10782668465632,
    8993941140576,
    614628530410744,
    572385785503520,
]


def build_sqfree_table(limit: int) -> list[bool]:
    tbl = [True] * (limit + 1)
    tbl[0] = False
    p = 2
    while p * p <= limit:
        sq = p * p
        for m in range(sq, limit + 1, sq):
            tbl[m] = False
        p += 1
    return tbl


def count_bruteforce_perms(n: int) -> int:
    sqf = build_sqfree_table(2 * n + 2)
    total = 0
    for perm in itertools.permutations(range(1, n + 1)):
        ok = True
        for i in range(n - 1):
            a, b = perm[i], perm[i + 1]
            if not (sqf[a + b] and sqf[abs(a - b)]):
                ok = False
                break
        if ok:
            total += 1
    return total


def count_unpruned_held_karp(n: int) -> int:
    if n == 1:
        return 1
    sqf = build_sqfree_table(2 * n + 2)
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and sqf[i + j + 2] and sqf[abs(i - j)]:
                adj[i] |= 1 << j
    full = 1 << n
    dp = [[0] * n for _ in range(full)]
    for i in range(n):
        dp[1 << i][i] = 1
    for mask in range(1, full - 1):
        row = dp[mask]
        for u in range(n):
            ways = row[u]
            if not ways:
                continue
            rem = adj[u] & (~mask)
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                dp[mask | lsb][v] += ways
                rem ^= lsb
    return sum(dp[full - 1])


def count_bipartite_decomposition(n: int) -> tuple[int, int, int]:
    """Returns (total_c_n, zero_ee_alt_count, one_ee_defect_count)."""
    if n == 1:
        return (1, 1, 0)
    sqf = build_sqfree_table(2 * n + 2)
    k_o = (n + 1) // 2
    k_e = n // 2
    odds = [2 * i + 1 for i in range(k_o)]
    evens = [2 * (j + 1) for j in range(k_e)]

    oe_adj = [0] * k_o
    eo_adj = [0] * k_e
    ee_adj = [0] * k_e
    for i, a in enumerate(odds):
        for j, b in enumerate(evens):
            if sqf[a + b] and sqf[abs(a - b)]:
                oe_adj[i] |= 1 << j
                eo_adj[j] |= 1 << i
    for j1, b1 in enumerate(evens):
        for j2, b2 in enumerate(evens):
            if j1 != j2 and sqf[b1 + b2] and sqf[abs(b1 - b2)]:
                ee_adj[j1] |= 1 << j2

    if n % 2 == 1:
        k = k_e
        m_left = k // 2
        m_right = k - m_left
        max_step = max(m_left, m_right)
        g_cur: dict[tuple[int, int], list[int]] = {}
        for i in range(k_o):
            vec = [0] * k_o
            vec[i] = 1
            g_cur[(1 << i, 0)] = vec
        g_left = dict(g_cur) if m_left == 0 else {}
        g_right = dict(g_cur) if m_right == 0 else {}
        for step in range(1, max_step + 1):
            f_step: dict[tuple[int, int], list[int]] = {}
            for (om, em), vec in g_cur.items():
                for o, w in enumerate(vec):
                    if not w:
                        continue
                    rem = oe_adj[o] & (~em)
                    while rem:
                        lsb = rem & -rem
                        e = lsb.bit_length() - 1
                        key = (om, em | lsb)
                        dst = f_step.get(key)
                        if dst is None:
                            dst = [0] * k_e
                            f_step[key] = dst
                        dst[e] += w
                        rem ^= lsb
            g_next: dict[tuple[int, int], list[int]] = {}
            for (om, em), vec in f_step.items():
                for e, w in enumerate(vec):
                    if not w:
                        continue
                    rem = eo_adj[e] & (~om)
                    while rem:
                        lsb = rem & -rem
                        o2 = lsb.bit_length() - 1
                        key = (om | lsb, em)
                        dst = g_next.get(key)
                        if dst is None:
                            dst = [0] * k_o
                            g_next[key] = dst
                        dst[o2] += w
                        rem ^= lsb
            g_cur = g_next
            if step == m_left:
                g_left = g_cur
            if step == m_right:
                g_right = g_cur
        all_o = (1 << k_o) - 1
        all_e = (1 << k_e) - 1
        total = 0
        for (om_l, em_l), vec_l in g_left.items():
            em_r = all_e ^ em_l
            for o, w_l in enumerate(vec_l):
                if not w_l:
                    continue
                om_r = (all_o ^ om_l) | (1 << o)
                vec_r = g_right.get((om_r, em_r))
                if vec_r is not None:
                    total += w_l * vec_r[o]
        return (total, total, 0)

    k = k_e
    f_all: dict[int, dict[tuple[int, int], list[int]]] = {1: {}}
    for o in range(k_o):
        rem = oe_adj[o]
        while rem:
            lsb = rem & -rem
            e = lsb.bit_length() - 1
            key = (1 << o, lsb)
            dst = f_all[1].get(key)
            if dst is None:
                dst = [0] * k_e
                f_all[1][key] = dst
            dst[e] += 1
            rem ^= lsb
    for r in range(1, k):
        g_tmp: dict[tuple[int, int], list[int]] = {}
        for (om, em), vec in f_all[r].items():
            for e, w in enumerate(vec):
                if not w:
                    continue
                rem = eo_adj[e] & (~om)
                while rem:
                    lsb = rem & -rem
                    o2 = lsb.bit_length() - 1
                    key = (om | lsb, em)
                    dst = g_tmp.get(key)
                    if dst is None:
                        dst = [0] * k_o
                        g_tmp[key] = dst
                    dst[o2] += w
                    rem ^= lsb
        f_next: dict[tuple[int, int], list[int]] = {}
        for (om, em), vec in g_tmp.items():
            for o, w in enumerate(vec):
                if not w:
                    continue
                rem = oe_adj[o] & (~em)
                while rem:
                    lsb = rem & -rem
                    e2 = lsb.bit_length() - 1
                    key = (om, em | lsb)
                    dst = f_next.get(key)
                    if dst is None:
                        dst = [0] * k_e
                        f_next[key] = dst
                    dst[e2] += w
                    rem ^= lsb
        f_all[r + 1] = f_next

    all_o = (1 << k_o) - 1
    all_e = (1 << k_e) - 1
    full_vec = f_all[k].get((all_o, all_e), [0] * k_e)
    fam1 = 2 * sum(full_vec)
    fam2 = 0
    for r in range(1, k // 2 + 1):
        if 2 * r > k:
            break
        r2 = k - r
        sub = 0
        right_map = f_all[r2]
        for (om_l, em_l), vec_l in f_all[r].items():
            vec_r = right_map.get((all_o ^ om_l, all_e ^ em_l))
            if vec_r is None:
                continue
            em_r = all_e ^ em_l
            for e1, w_l in enumerate(vec_l):
                if not w_l:
                    continue
                valid_e2 = ee_adj[e1] & em_r
                while valid_e2:
                    lsb = valid_e2 & -valid_e2
                    e2 = lsb.bit_length() - 1
                    sub += w_l * vec_r[e2]
                    valid_e2 ^= lsb
        fam2 += sub if 2 * r == k else 2 * sub
    return (fam1 + fam2, fam1, fam2)


_KOD_YOLU_RE = re.compile(
    r"^[A-Za-z0-9_./-]+\.(?:py|lean|c|cpp|cc|cxx|rs|jl|sh|gp|m|txt|md)\Z"
)


def parse_oeis_aday_safe(raw_line: str) -> dict[str, object] | None:
    """Pipe-safe OEIS_ADAY parser preserving |...| absolute-value bars inside definitions."""
    first_sep = raw_line.find("|")
    if first_sep < 0:
        return None
    terms_part = raw_line[:first_sep].strip()
    rest = raw_line[first_sep + 1 :].strip()
    raw_terms = re.findall(r"-?\d+", terms_part)
    if len(raw_terms) < 4 or not rest:
        return None
    kod_yolu = ""
    tanim = rest
    last_sep = rest.rfind("|")
    if last_sep >= 0:
        tail_candidate = rest[last_sep + 1 :].strip()
        head_candidate = rest[:last_sep].strip()
        if head_candidate and (
            (_KOD_YOLU_RE.match(tail_candidate) is not None)
            or (tail_candidate == "" and head_candidate.count("|") % 2 == 0)
        ):
            tanim = head_candidate
            kod_yolu = tail_candidate[:300]
    return {
        "terimler": [int(x) for x in raw_terms],
        "tanim": tanim[:600],
        "kod_yolu": kod_yolu,
    }


class TestCarbonOeis72530Verifier(unittest.TestCase):
    def test_bruteforce_vs_bipartite_n1_to_8(self) -> None:
        for n in range(1, 9):
            bf = count_bruteforce_perms(n)
            bip, _, _ = count_bipartite_decomposition(n)
            self.assertEqual(bf, bip, f"Mismatch at n={n}")
            self.assertEqual(bip, CANDIDATE_N1_TO_15[n - 1])

    def test_unpruned_hk_vs_bipartite_n1_to_13(self) -> None:
        for n in range(1, 14):
            hk = count_unpruned_held_karp(n)
            bip, _, _ = count_bipartite_decomposition(n)
            self.assertEqual(hk, bip, f"HK mismatch at n={n}")
            self.assertEqual(bip, CANDIDATE_N1_TO_15[n - 1])

    def test_candidate_n1_to_15_and_extension_n16_to_17(self) -> None:
        got = [count_bipartite_decomposition(n)[0] for n in range(1, 18)]
        self.assertEqual(got[:15], CANDIDATE_N1_TO_15)
        self.assertEqual(got, EXTENDED_N1_TO_25[:17])

    def test_structural_decomposition_identities_exhaustive_n1_to_7(self) -> None:
        for n in range(2, 8):
            sqf = build_sqfree_table(2 * n + 2)
            zero_ee = 0
            one_ee = 0
            for perm in itertools.permutations(range(1, n + 1)):
                if not all(sqf[perm[i] + perm[i + 1]] and sqf[abs(perm[i] - perm[i + 1])] for i in range(n - 1)):
                    continue
                ee = sum(1 for i in range(n - 1) if perm[i] % 2 == 0 and perm[i + 1] % 2 == 0)
                if n % 2 == 1:
                    self.assertEqual(ee, 0)
                else:
                    self.assertLessEqual(ee, 1)
                    self.assertFalse(perm[0] % 2 == 0 and perm[-1] % 2 == 0)
                if ee == 0:
                    zero_ee += 1
                else:
                    one_ee += 1
            tot, fam1, fam2 = count_bipartite_decomposition(n)
            self.assertEqual((tot, fam1, fam2), (zero_ee + one_ee, zero_ee, one_ee))

    def test_pipe_safe_oeis_aday_parser(self) -> None:
        line1 = (
            "1,2,2,12,4,34 | Number of permutations p of {1..n} such that both "
            "p(i)+p(i+1) and |p(i)-p(i+1)| are squarefree for all 1<=i<=n-1 | "
            "tools/verify_sqfree_sum_diff_perm.py"
        )
        r1 = parse_oeis_aday_safe(line1)
        self.assertIsNotNone(r1)
        assert r1 is not None
        self.assertEqual(
            r1["tanim"],
            "Number of permutations p of {1..n} such that both p(i)+p(i+1) and |p(i)-p(i+1)| are squarefree for all 1<=i<=n-1",
        )
        self.assertEqual(r1["kod_yolu"], "tools/verify_sqfree_sum_diff_perm.py")

        line2 = "0,0,0,1,2,5 | Subsets A of {1..n} with |A+A| > |A*A|"
        r2 = parse_oeis_aday_safe(line2)
        self.assertIsNotNone(r2)
        assert r2 is not None
        self.assertEqual(r2["tanim"], "Subsets A of {1..n} with |A+A| > |A*A|")
        self.assertEqual(r2["kod_yolu"], "")

        line3 = "0,0,0,1,2,5 | Subsets A of {1..n} with |A+A| > |A*A| |"
        r3 = parse_oeis_aday_safe(line3)
        self.assertIsNotNone(r3)
        assert r3 is not None
        self.assertEqual(r3["tanim"], "Subsets A of {1..n} with |A+A| > |A*A|")
        self.assertEqual(r3["kod_yolu"], "")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestCarbonOeis72530Verifier)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
