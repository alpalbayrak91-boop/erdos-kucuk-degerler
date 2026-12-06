"""Cograph and Threshold Graph GF(2) Lights-Out Nullity (nu_2(G) = dim ker(A + I)).

Implements two independent methods:
  - Method A: Exhaustive canonical cotree / threshold binary generation + full GF(2) Gaussian elimination.
  - Method B: Exact O(1)-state cotree DP ((nu_2, sigma) transitions) and generating-function multiset DP.

No chr(36), no ast.Assert (safe under python -O).
"""

from collections import defaultdict
from math import comb
import time
import unittest


def gf2_nullity_sigma_kernel(adj_bits, n):
    rows = [adj_bits[i] | (1 << i) for i in range(n)]
    aug = [rows[i] | (1 << n) for i in range(n)]
    pivots, pivot_cols, r = [], set(), 0
    for c in range(n):
        piv = next((i for i in range(r, n) if (aug[i] >> c) & 1), -1)
        if piv == -1:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for i in range(n):
            if i != r and ((aug[i] >> c) & 1):
                aug[i] ^= aug[r]
        pivots.append((r, c))
        pivot_cols.add(c)
        r += 1
    nullity = n - r
    sigma = 0
    for pr, _pc in pivots:
        if (aug[pr] >> n) & 1:
            sigma ^= 1
    for i in range(r, n):
        if ((aug[i] >> n) & 1) != 0:
            raise RuntimeError("Sutner theorem violated: all-ones not in image")
    ker_vec = None
    if nullity > 0:
        free_c = [c for c in range(n) if c not in pivot_cols][0]
        vec = [0] * n
        vec[free_c] = 1
        for pr, pc in pivots:
            if (aug[pr] >> free_c) & 1:
                vec[pc] = 1
        ker_vec = vec
    return nullity, sigma, ker_vec


def is_true_twin_free(adj_bits, n):
    return len({adj_bits[i] | (1 << i) for i in range(n)}) == n


def cotree_to_adj(tree):
    if tree == "L":
        return [0], 1
    op, children = tree
    sub_adjs, total_n = [], 0
    for ch in children:
        a, m = cotree_to_adj(ch)
        sub_adjs.append((a, m, total_n))
        total_n += m
    adj = [0] * total_n
    for a, m, off in sub_adjs:
        for i in range(m):
            adj[off + i] = a[i] << off
    if op == 1:
        full_mask = (1 << total_n) - 1
        for a, m, off in sub_adjs:
            other_mask = full_mask ^ (((1 << m) - 1) << off)
            for i in range(m):
                adj[off + i] |= other_mask
    return adj, total_n


def cotree_dp_single(tree):
    if tree == "L":
        return (0, 1)
    op, children = tree
    nu_sum, sig_count = 0, 0
    for ch in children:
        nu, sig = cotree_dp_single(ch)
        nu_sum += nu
        sig_count += sig
    if op == 0:
        return (nu_sum, sig_count & 1)
    return (nu_sum, 0) if sig_count == 0 else (nu_sum + sig_count - 1, 1)


def generate_unlabeled_cographs(max_n):
    U = {n: [] for n in range(1, max_n + 1)}
    J = {n: [] for n in range(1, max_n + 1)}
    valid_U, valid_J = {1: ["L"]}, {1: ["L"]}

    def build_multisets(target_n, pool, op):
        res = []

        def rec(rem, max_s, max_i, cur):
            if rem == 0:
                if len(cur) >= 2:
                    res.append((op, tuple(cur)))
                return
            for s in range(min(rem, max_s), 0, -1):
                items = pool[s]
                if not items:
                    continue
                lim = min(max_i, len(items) - 1) if s == max_s else len(items) - 1
                for idx in range(lim, -1, -1):
                    cur.append(items[idx])
                    rec(rem - s, s, idx, cur)
                    cur.pop()

        rec(target_n, target_n - 1, 10**9, [])
        return res

    for n in range(2, max_n + 1):
        U[n] = build_multisets(n, valid_U, 0)
        J[n] = build_multisets(n, valid_J, 1)
        valid_U[n], valid_J[n] = J[n], U[n]
    all_c = {n: (["L"] if n == 1 else U[n] + J[n]) for n in range(1, max_n + 1)}
    con_c = {n: (["L"] if n == 1 else J[n]) for n in range(1, max_n + 1)}
    return all_c, con_c


def cograph_gf_dp(max_n):
    U_dist = {n: {} for n in range(1, max_n + 1)}
    J_dist = {n: {} for n in range(1, max_n + 1)}
    dp_U = [defaultdict(int) for _ in range(max_n + 1)]
    dp_J = [defaultdict(int) for _ in range(max_n + 1)]
    dp_U[0][(0, 0)] = 1
    dp_J[0][(0, 0)] = 1

    def add_U(s, nu_c, sig_c, M):
        if M == 0:
            return
        new_dp = [defaultdict(int, d) for d in dp_U]
        for sz in range(max_n - s, -1, -1):
            for (nu, p), cnt in dp_U[sz].items():
                for c in range(1, (max_n - sz) // s + 1):
                    new_dp[sz + c * s][(nu + c * nu_c, p ^ ((c * sig_c) & 1))] += (
                        cnt * comb(M + c - 1, c)
                    )
        for i in range(max_n + 1):
            dp_U[i] = new_dp[i]

    def add_J(s, nu_c, sig_c, M):
        if M == 0:
            return
        new_dp = [defaultdict(int, d) for d in dp_J]
        for sz in range(max_n - s, -1, -1):
            for (nu, h1), cnt in dp_J[sz].items():
                for c in range(1, (max_n - sz) // s + 1):
                    ways = comb(M + c - 1, c)
                    if sig_c == 0:
                        new_nu, new_h1 = nu + c * nu_c, h1
                    else:
                        new_nu = nu + c * nu_c + (c - 1 if h1 == 0 else c)
                        new_h1 = 1
                    new_dp[sz + c * s][(new_nu, new_h1)] += cnt * ways
        for i in range(max_n + 1):
            dp_J[i] = new_dp[i]

    add_U(1, 0, 1, 1)
    add_J(1, 0, 1, 1)
    for n in range(2, max_n + 1):
        U_dist[n] = dict(dp_U[n])
        J_dist[n] = dict(dp_J[n])
        for (nu, sig), cnt in J_dist[n].items():
            add_U(n, nu, sig, cnt)
        for (nu, sig), cnt in U_dist[n].items():
            add_J(n, nu, sig, cnt)
    return U_dist, J_dist


def threshold_adj(bits, n):
    adj = [0] * n
    for i in range(1, n):
        if bits[i - 1] == 1:
            adj[i] = (1 << i) - 1
            for j in range(i):
                adj[j] |= 1 << i
    return adj


def threshold_automaton(bits):
    nu, sig = 0, 1
    for b in bits:
        if b == 0:
            sig ^= 1
        else:
            if sig == 1:
                nu += 1
            sig = 1
    return nu, sig


def compute_cograph_sequences(max_n=18):
    U_dist, J_dist = cograph_gf_dp(max_n)
    seq_all_total = []
    seq_con_total = []
    seq_all_nu0 = []
    seq_con_nu0 = []
    seq_all_sum2nu = []
    seq_con_sum2nu = []
    for n in range(1, max_n + 1):
        if n == 1:
            d_all = {(0, 1): 1}
            d_con = {(0, 1): 1}
        else:
            d_all = defaultdict(int)
            for k, v in U_dist[n].items():
                d_all[k] += v
            for k, v in J_dist[n].items():
                d_all[k] += v
            d_con = J_dist[n]
        seq_all_total.append(sum(d_all.values()))
        seq_con_total.append(sum(d_con.values()))
        seq_all_nu0.append(sum(v for (nu, _s), v in d_all.items() if nu == 0))
        seq_con_nu0.append(sum(v for (nu, _s), v in d_con.items() if nu == 0))
        seq_all_sum2nu.append(sum((1 << nu) * v for (nu, _s), v in d_all.items()))
        seq_con_sum2nu.append(sum((1 << nu) * v for (nu, _s), v in d_con.items()))
    return {
        "all_total": seq_all_total,
        "con_total": seq_con_total,
        "all_nu0": seq_all_nu0,
        "con_nu0": seq_con_nu0,
        "all_sum2nu": seq_all_sum2nu,
        "con_sum2nu": seq_con_sum2nu,
    }


class TestCographLightsOutGF2(unittest.TestCase):
    def test_cograph_method_a_vs_method_b_n1_to_8(self):
        all_c, con_c = generate_unlabeled_cographs(8)
        U_dist, J_dist = cograph_gf_dp(8)
        expected_a000084 = [1, 2, 4, 10, 24, 66, 180, 522]
        expected_a000669 = [1, 1, 2, 5, 12, 33, 90, 261]
        smallest_ttf = None
        for n in range(1, 9):
            self.assertEqual(len(all_c[n]), expected_a000084[n - 1])
            self.assertEqual(len(con_c[n]), expected_a000669[n - 1])
            dA_all = defaultdict(int)
            dA_con = defaultdict(int)
            for tr in all_c[n]:
                adj, _ = cotree_to_adj(tr)
                nu_a, sig_a, ker = gf2_nullity_sigma_kernel(adj, n)
                nu_b, sig_b = cotree_dp_single(tr)
                self.assertEqual((nu_a, sig_a), (nu_b, sig_b))
                dA_all[(nu_a, sig_a)] += 1
                if smallest_ttf is None and nu_a > 0 and is_true_twin_free(adj, n):
                    smallest_ttf = (n, tr, nu_a, ker)
            for tr in con_c[n]:
                dA_con[cotree_dp_single(tr)] += 1
            dB_all = (
                {(0, 1): 1}
                if n == 1
                else {
                    k: U_dist[n].get(k, 0) + J_dist[n].get(k, 0)
                    for k in set(U_dist[n]) | set(J_dist[n])
                }
            )
            dB_con = {(0, 1): 1} if n == 1 else dict(J_dist[n])
            self.assertEqual(dict(dA_all), dB_all)
            self.assertEqual(dict(dA_con), dB_con)
        self.assertEqual(smallest_ttf[0], 4)
        self.assertEqual(smallest_ttf[2], 1)
        self.assertEqual(smallest_ttf[3], [1, 1, 1, 1])

    def test_threshold_method_a_vs_automaton_n1_to_12(self):
        for n in range(1, 13):
            nu0_all = 0
            nu0_con = 0
            for mask in range(1 << (n - 1)):
                bits = [(mask >> i) & 1 for i in range(n - 1)]
                nu_a, sig_a, _ = gf2_nullity_sigma_kernel(threshold_adj(bits, n), n)
                nu_b, sig_b = threshold_automaton(bits)
                self.assertEqual((nu_a, sig_a), (nu_b, sig_b))
                if nu_a == 0:
                    nu0_all += 1
                    if n == 1 or bits[-1] == 1:
                        nu0_con += 1
            self.assertEqual(nu0_all, 1 << ((n - 1) // 2))
            expected_con = 1 if n == 1 else (0 if n % 2 == 0 else (1 << ((n - 3) // 2)))
            self.assertEqual(nu0_con, expected_con)

    def test_cograph_sequences_n1_to_18(self):
        seqs = compute_cograph_sequences(18)
        self.assertEqual(
            seqs["all_nu0"],
            [1, 1, 2, 3, 7, 11, 29, 48, 136, 231, 683, 1199, 3638, 6511, 20131, 36642, 114777, 211566],
        )
        self.assertEqual(
            seqs["con_nu0"],
            [1, 0, 1, 1, 4, 3, 17, 14, 80, 64, 404, 339, 2153, 1829, 11917, 10341, 67948, 59761],
        )


if __name__ == "__main__":
    t0 = time.time()
    seqs = compute_cograph_sequences(18)
    print("all_nu0(1..18):", seqs["all_nu0"])
    print("con_nu0(1..18):", seqs["con_nu0"])
    print("all_sum2nu(1..18):", seqs["all_sum2nu"])
    print("con_sum2nu(1..18):", seqs["con_sum2nu"])
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestCographLightsOutGF2)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    print(f"TESTS: run={res.testsRun}, fail={len(res.failures)}, err={len(res.errors)}, elapsed={time.time()-t0:.2f}s")
    if not res.wasSuccessful():
        raise SystemExit(1)
