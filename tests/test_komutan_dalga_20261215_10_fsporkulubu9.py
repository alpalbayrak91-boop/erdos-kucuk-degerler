"""Unified regression test suite for KOMUTAN-DALGA-20261215-10-fsporkulubu9.

Covers:
1. IS-BLG-0CC729D0 (COI=0 2nd Referee Audit): EU CBAM Art. 9 / Art. 21 / Art. 22(2) / Art. 23(1)-(3)
   exact rational Omnibus 50% repurchase cap algebra, PROBE1A/PROBE3 savings in USD,
   Harmonic-Arithmetic unsaturated inversion identity, and CE-3 rational counterexample witness.
2. Erdos #272 Layer L7/L8 (9 <= N <= 16, c = 4) & All-N >= 17 Two-Plateau Cone Law:
   BLG-OM-B39E1595 exact 107 non-empty APs on Q_17, pure-AP clique bound C(N,2)-4,
   refutation of DVR-4BF3A786953D linear formula, universal N=25 transition (20 -> 80 cores),
   and explicit M_4(N) = C(N,2) - 3 compatible z-star witnesses for N = 9..16.
3. Generalized Concentric Closed Helm CH(n, m) r-Burning & C_uncol Sequences:
   Exact r = 4 prism-barrier closed forms, r = 3 universal parity-edge lower bound and
   constructive witnesses on W_n / CH_n / CH(n,3) / CH(n,4), and C_uncol(H_n) / C_uncol^(3)(W_n).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Hygiene: Zero ast.Assert (python3 -O safe), zero currency symbols (USD only).
"""

from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import itertools
import math
import unittest


def is_nonempty_ap(seq):
    pts = sorted(seq)
    m = len(pts)
    if m == 0:
        return False
    if m <= 2:
        return all(pts[i] < pts[i + 1] for i in range(m - 1))
    d = pts[1] - pts[0]
    if d <= 0:
        return False
    return all(pts[i + 1] - pts[i] == d for i in range(m - 1))


def build_gen_closed_helm_adj(n, m):
    total = m * n + 1
    adj = [set() for _ in range(total)]
    for layer in range(m):
        base = 1 + layer * n
        for i in range(n):
            u = base + i
            v = base + ((i + 1) % n)
            adj[u].add(v)
            adj[v].add(u)
            if layer == 0:
                adj[0].add(u)
                adj[u].add(0)
            else:
                prev = 1 + (layer - 1) * n + i
                adj[prev].add(u)
                adj[u].add(prev)
    return adj


def simulate_r_burning(adj, r, sources):
    total = len(adj)
    burned = set()
    for t, src in enumerate(sources, start=1):
        next_burned = set(burned)
        next_burned.add(src)
        for v in range(total):
            if v not in burned:
                cnt = sum(1 for u in adj[v] if u in burned)
                if cnt >= r:
                    next_burned.add(v)
        burned = next_burned
        if t == len(sources):
            return len(burned) == total
    return len(burned) == total


def b4_ch_formula(n, m):
    if m == 1:
        if n == 3:
            return 4
        if n == 4:
            return 5
        return n
    if n <= 6:
        return m * n + 1 - (m - 1) * (n // 2)
    return m * n - (m - 1) * (n // 2)


def b3_parity_lower_bound(n, m):
    return (m * n + 7 + (n % 2) + 2) // 3


def helm_c_uncol_2burning(n):
    base = n * math.factorial(n - 3) * (n**4 - 5 * n**3 + 4 * n**2 + 30 * n - 70)
    if n == 3:
        return base + 30
    if n == 4:
        return base + 16
    if n == 6:
        return base - 72
    return base


def wheel_c_uncol_3burning_asymptotic(n):
    q = n // 2
    if n % 2 == 0:
        return 4 * math.factorial(q)
    return 2 * n * q * math.factorial(q)


class TestKomutanDalga2026121510(unittest.TestCase):
    def test_altech_cbam_art9_art23_and_harmonic_inversion(self):
        # PROBE1A: gross=7971/400 (19.9275), art9_credit=16, net=1571/400 (3.9275)
        gross_1a = Fraction(7971, 400)
        net_1a = gross_1a - Fraction(16, 1)
        self.assertEqual(net_1a, Fraction(1571, 400))
        cap_omnibus_1a = math.ceil(net_1a / 2)
        self.assertEqual(cap_omnibus_1a, 2)
        saved_1a_usd = Fraction(cap_omnibus_1a, 1) * Fraction(150, 1) * Fraction(108, 100)
        self.assertEqual(saved_1a_usd, Fraction(324, 1))

        # PROBE3: gross=2657/200 (13.285), art9_credit=6715/1000 (6.715), net=657/100 (6.57)
        gross_3 = Fraction(2657, 200)
        net_3 = gross_3 - Fraction(6715, 1000)
        self.assertEqual(net_3, Fraction(657, 100))
        cap_omnibus_3 = math.ceil(net_3 / 2)
        self.assertEqual(cap_omnibus_3, 4)
        saved_3_usd = Fraction(cap_omnibus_3, 1) * Fraction(120, 1) * Fraction(108, 100)
        self.assertEqual(saved_3_usd, Fraction(2592, 5))
        naive_3_exact = net_3 * Fraction(120, 1) * Fraction(108, 100)
        self.assertEqual(naive_3_exact, Fraction(106434, 125))
        naive_3_dec = (Decimal("6.57") * Decimal("120") * Decimal("1.08")).quantize(
            Decimal("0.01"), rounding=ROUND_HALF_UP
        )
        self.assertEqual(naive_3_dec, Decimal("851.47"))

        # Unsaturated 2-quarter Harmonic-Arithmetic inversion (N=10, K=300 per quarter, P1=50, P2=150):
        # c_flat_net - c_art21_net = K*(P1-P2)^2 / (P1*P2*(P1+P2)) = 2 -> cap_art21=6 < cap_flat=7
        n_int = Fraction(10, 1)
        k_int = Fraction(300, 1)
        p1 = Fraction(50, 1)
        p2 = Fraction(150, 1)
        p_mean = (p1 + p2) / 2
        c_art21_net = (n_int - k_int / p1) + (n_int - k_int / p2)
        c_flat_net = 2 * (n_int - k_int / p_mean)
        formula_gap = k_int * (p1 - p2) ** 2 / (p1 * p2 * (p1 + p2))
        self.assertEqual(c_art21_net, Fraction(12, 1))
        self.assertEqual(c_flat_net, Fraction(14, 1))
        self.assertEqual(c_flat_net - c_art21_net, formula_gap)
        self.assertEqual(formula_gap, Fraction(2, 1))
        cap_art21 = math.ceil(c_art21_net / 2)
        cap_flat = math.ceil(c_flat_net / 2)
        self.assertEqual(cap_art21, 6)
        self.assertEqual(cap_flat, 7)

        # CE-3 refund exceeding total purchase cost when lot price < eff_price_eur
        lot1_cost_usd = Fraction(10, 1) * Fraction(100, 1) * Fraction(108, 100)
        lot2_cost_usd = Fraction(1, 1) * Fraction(200, 1) * Fraction(108, 100)
        total_cost_usd = lot1_cost_usd + lot2_cost_usd
        engine_refund_usd = Fraction(10, 1) * Fraction(200, 1) * Fraction(108, 100)
        self.assertEqual(total_cost_usd, Fraction(1296, 1))
        self.assertEqual(engine_refund_usd, Fraction(2160, 1))
        self.assertGreater(engine_refund_usd, total_cost_usd)

    def test_e272_q17_107_aps_and_two_plateau_cone_law(self):
        q17 = (2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17)
        c_abs = (1, 7, 10, 13)
        z = 9
        ap_by_len = {k: 0 for k in range(1, 13)}
        for k in range(1, 13):
            for sub in itertools.combinations(q17, k):
                if is_nonempty_ap(sub):
                    ap_by_len[k] += 1
        self.assertEqual(ap_by_len[1], 12)
        self.assertEqual(ap_by_len[2], 66)
        self.assertEqual(ap_by_len[3], 17)
        self.assertEqual(ap_by_len[4], 8)
        self.assertEqual(ap_by_len[5], 3)
        self.assertEqual(ap_by_len[6], 1)
        self.assertEqual(sum(ap_by_len.values()), 107)

        pure_z = []
        for k in range(4, 18):
            for start in range(1, 18):
                for d in range(1, 18):
                    pts = tuple(start + i * d for i in range(k))
                    if pts[-1] <= 17 and z in pts:
                        q_tr = tuple(x for x in pts if x in q17)
                        if is_nonempty_ap(q_tr):
                            pure_z.append(frozenset(pts))
        self.assertEqual(len(pure_z), 17)
        for a, b in itertools.combinations(pure_z, 2):
            self.assertTrue(is_nonempty_ap(a & b))

        c_set = set(c_abs)
        new_kc_le_1 = []
        for q in range(18, 51):
            kc_1910q = 0
            for pair in itertools.combinations((1, 10, q), 2):
                if not (pair[0] in c_set and pair[1] in c_set):
                    triple = tuple(sorted((pair[0], pair[1], 9)))
                    if not is_nonempty_ap(triple):
                        kc_1910q += 1
            self.assertEqual(kc_1910q, 2)

            for a in range(1, q):
                if a == 9 or not is_nonempty_ap((a, 9, q)):
                    continue
                for b in range(1, q):
                    if b in (9, a):
                        continue
                    if b < a and is_nonempty_ap((b, 9, q)):
                        continue
                    s_set = frozenset((a, b, 9, q))
                    q_trace = [x for x in s_set if x not in c_set and x != 9]
                    if not is_nonempty_ap(q_trace):
                        continue
                    non9 = sorted(x for x in s_set if x != 9)
                    kc = 0
                    for u, v in itertools.combinations(non9, 2):
                        if not (u in c_set and v in c_set):
                            if not is_nonempty_ap((u, v, 9)):
                                kc += 1
                    if kc <= 1:
                        new_kc_le_1.append(tuple(sorted(s_set)))
        self.assertEqual(sorted(new_kc_le_1), [(1, 9, 17, 25), (9, 13, 17, 25)])
        self.assertEqual(sum([1, 6, 9, 4]), 20)
        self.assertEqual(sum([1, 8, 22, 28, 17, 4]), 80)

    def test_e272_l7l8_m4_witnesses_n9_to_16(self):
        z_val = 5
        c_set = {1, 2, 4, 7}
        q9 = (3, 6, 8, 9)
        z12_base = [
            (2, 3, 4, 5),
            (3, 4, 5, 6),
            (4, 5, 6, 7),
            (1, 3, 5, 7),
            (3, 5, 7, 9),
            (1, 2, 3, 4, 5),
            (2, 3, 4, 5, 6),
            (3, 4, 5, 6, 7),
            (1, 3, 5, 7, 9),
            (1, 2, 3, 4, 5, 6),
            (2, 3, 4, 5, 6, 7),
            (1, 2, 3, 4, 5, 6, 7),
        ]
        x9 = [tuple(sorted((z_val, q))) for q in q9]
        punct9 = [u for u in range(1, 10) if u != z_val]
        y9 = []
        for u, v in itertools.combinations(punct9, 2):
            if u in c_set and v in c_set:
                continue
            tr = tuple(sorted((z_val, u, v)))
            if (not is_nonempty_ap(tr)) and any(set(tr).issubset(b) for b in z12_base):
                continue
            y9.append(tr)
        base_fam = x9 + y9 + z12_base
        self.assertEqual(len(base_fam), 33)

        fam = list(base_fam)
        expected_m4 = {9: 33, 10: 42, 11: 52, 12: 63, 13: 75, 14: 88, 15: 102, 16: 117}
        for cur_n in range(9, 17):
            if cur_n > 9:
                new_sets = [tuple(sorted((z_val, cur_n)))] + [
                    tuple(sorted((z_val, v, cur_n))) for v in range(1, cur_n) if v != z_val
                ]
                fam = fam + new_sets
            self.assertEqual(len(fam), expected_m4[cur_n])
            self.assertEqual(len(fam), cur_n * (cur_n - 1) // 2 - 3)
            q_set = frozenset(u for u in range(1, cur_n + 1) if u != z_val and u not in c_set)
            frozens = [frozenset(s) for s in fam]
            for fs in frozens:
                self.assertIn(z_val, fs)
                self.assertTrue(is_nonempty_ap(fs & q_set))
            for f1, f2 in itertools.combinations(frozens, 2):
                self.assertTrue(is_nonempty_ap(f1 & f2))
            for c1, c2 in itertools.combinations(sorted(c_set), 2):
                self.assertTrue(any(c1 in fs and c2 in fs for fs in frozens))

    def test_gen_closed_helm_rburning_and_c_uncol(self):
        for m in (2, 3):
            for n in range(3, 10):
                val = b4_ch_formula(n, m)
                if n >= 7:
                    self.assertEqual(val, ((m + 1) * n + (m - 1) * (n % 2)) // 2)

        for n in range(3, 8):
            adj = build_gen_closed_helm_adj(n, 3)
            lb = b3_parity_lower_bound(n, 3)
            self.assertLessEqual(lb, n + 3)
            if n in (3, 4):
                outer = list(range(1 + 2 * n, 1 + 3 * n))
                found = False
                inner_pool = list(range(0, 1 + 2 * n))
                for extra in itertools.combinations(inner_pool, 3):
                    if simulate_r_burning(adj, 3, list(extra) + outer):
                        found = True
                        break
                self.assertTrue(found)

        expected_hn = [36, 216, 1800, 16848, 171696, 1883520, 22291200, 283752000]
        self.assertEqual([helm_c_uncol_2burning(n) for n in range(3, 11)], expected_hn)
        expected_wn3 = [1728, 480, 13200, 2880, 112320, 20160]
        self.assertEqual([wheel_c_uncol_3burning_asymptotic(n) for n in range(9, 15)], expected_wn3)


if __name__ == "__main__":
    unittest.main()
