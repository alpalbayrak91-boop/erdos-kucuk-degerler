"""Cograph GF(2) Lights-Out Nullity Extension (n=1..22) and 3-Method Cross-Verification.

Producer-side extension and independent generating-function cross-check for
V15-TUR-20261206003438-4F9CC6 (OEIS-03438-4F9CC6-1..3).

Note on COI: Produced under mulayimabi98@gmail.com (same producer as
V15-TUR-20261206003438-4F9CC6), so this script provides producer-side
3-method verification and n=19..22 extension; it does NOT count as a COI=0
Carbon/Neon referee vote.

Three independent methods:
  - Method A: Exhaustive canonical unlabeled cotree enumeration + full GF(2)
              Gaussian elimination on (A + I) for n=1..9 (2,341 cographs).
  - Method B: Combinatorial multiset-knapsack DP over (nu_2, sigma) for n=1..22.
  - Method C: Exact 2-variable Polya/Euler generating-function logarithmic-
              derivative recursion (U0, U1, J0, J1) for n=1..22.

No chr(36), no ast.Assert (safe under python -O).
"""

from collections import defaultdict
from math import comb
import hashlib
import time
import unittest


def gf2_nullity_and_sigma(adj_bits, n):
    """Exact GF(2) Gaussian elimination on (A + I)x = 1."""
    aug = [(adj_bits[i] | (1 << i)) | (1 << n) for i in range(n)]
    pivots = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, n):
            if (aug[i] >> c) & 1:
                piv = i
                break
        if piv == -1:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for i in range(n):
            if i != r and ((aug[i] >> c) & 1):
                aug[i] ^= aug[r]
        pivots.append((r, c))
        r += 1
    for i in range(r, n):
        if (aug[i] >> n) & 1:
            raise RuntimeError("Sutner theorem violated: all-ones not in image")
    sigma = 0
    for pr, _pc in pivots:
        if (aug[pr] >> n) & 1:
            sigma ^= 1
    return n - r, sigma


def cotree_to_adj(tree):
    if tree == "L":
        return [0], 1
    op, children = tree
    sub_adjs = []
    total_n = 0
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


def generate_unlabeled_cographs(max_n):
    U = {n: [] for n in range(1, max_n + 1)}
    J = {n: [] for n in range(1, max_n + 1)}
    valid_U = {1: ["L"]}
    valid_J = {1: ["L"]}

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
        valid_U[n] = J[n]
        valid_J[n] = U[n]
    all_c = {n: (["L"] if n == 1 else U[n] + J[n]) for n in range(1, max_n + 1)}
    con_c = {n: (["L"] if n == 1 else J[n]) for n in range(1, max_n + 1)}
    return all_c, con_c


def method_b_knapsack_dp(max_n):
    """Method B: Combinatorial multiset-knapsack DP over (nu_2, sigma)."""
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


def method_c_euler_gf(max_n):
    """Method C: Exact 2-variable Polya/Euler generating-function recursion."""
    U0 = [defaultdict(int) for _ in range(max_n + 1)]
    U1 = [defaultdict(int) for _ in range(max_n + 1)]
    J0 = [defaultdict(int) for _ in range(max_n + 1)]
    J1 = [defaultdict(int) for _ in range(max_n + 1)]

    C0 = [defaultdict(int) for _ in range(max_n + 1)]
    C1 = [defaultdict(int) for _ in range(max_n + 1)]
    D0 = [defaultdict(int) for _ in range(max_n + 1)]
    D1 = [defaultdict(int) for _ in range(max_n + 1)]
    C1[1][0] = 1
    D1[1][0] = 1

    jB_Up = [defaultdict(int) for _ in range(max_n + 1)]
    jB_Um = [defaultdict(int) for _ in range(max_n + 1)]
    jB_J0 = [defaultdict(int) for _ in range(max_n + 1)]
    jB_J1 = [defaultdict(int) for _ in range(max_n + 1)]

    M_Up = [defaultdict(int) for _ in range(max_n + 1)]
    M_Um = [defaultdict(int) for _ in range(max_n + 1)]
    M_J0 = [defaultdict(int) for _ in range(max_n + 1)]
    M_J1 = [defaultdict(int) for _ in range(max_n + 1)]
    M_Up[0][0] = 1
    M_Um[0][0] = 1
    M_J0[0][0] = 1
    M_J1[0][0] = 1

    def feed(d):
        for k in range(1, max_n // d + 1):
            j = d * k
            sign = 1 if (k % 2 == 0) else -1
            for nu, c in C0[d].items():
                jB_Up[j][nu * k] += d * c
                jB_Um[j][nu * k] += d * c
            for nu, c in C1[d].items():
                jB_Up[j][nu * k] += d * c
                jB_Um[j][nu * k] += sign * d * c
            for nu, c in D0[d].items():
                jB_J0[j][nu * k] += d * c
            for nu, c in D1[d].items():
                jB_J1[j][nu * k + k] += d * c

    def step_M(M, jB, n):
        acc = defaultdict(int)
        for j in range(1, n + 1):
            if not jB[j] or not M[n - j]:
                continue
            for nu1, c1 in jB[j].items():
                for nu2, c2 in M[n - j].items():
                    acc[nu1 + nu2] += c1 * c2
        res = defaultdict(int)
        for nu, val in acc.items():
            if val != 0:
                if val % n != 0:
                    raise RuntimeError(f"Non-integer Euler step at n={n}, nu={nu}")
                res[nu] = val // n
        M[n] = res

    feed(1)
    step_M(M_Up, jB_Up, 1)
    step_M(M_Um, jB_Um, 1)
    step_M(M_J0, jB_J0, 1)
    step_M(M_J1, jB_J1, 1)

    for n in range(2, max_n + 1):
        step_M(M_Up, jB_Up, n)
        step_M(M_Um, jB_Um, n)
        step_M(M_J0, jB_J0, n)
        step_M(M_J1, jB_J1, n)

        for nu in set(M_Up[n]) | set(M_Um[n]):
            vp = M_Up[n].get(nu, 0)
            vm = M_Um[n].get(nu, 0)
            if (vp + vm) % 2 != 0:
                raise RuntimeError("Parity violation in M_U")
            u0 = (vp + vm) // 2
            u1 = (vp - vm) // 2
            if u0:
                U0[n][nu] = u0
            if u1:
                U1[n][nu] = u1

        for nu, v in M_J0[n].items():
            if v:
                J0[n][nu] = v

        acc_j1 = defaultdict(int)
        for a in range(0, n):
            b = n - a
            if not M_J0[a] or not M_J1[b]:
                continue
            for nu1, c1 in M_J0[a].items():
                for nu2, c2 in M_J1[b].items():
                    acc_j1[nu1 + nu2 - 1] += c1 * c2
        for nu, v in acc_j1.items():
            if v:
                J1[n][nu] = v

        C0[n] = dict(J0[n])
        C1[n] = dict(J1[n])
        D0[n] = dict(U0[n])
        D1[n] = dict(U1[n])
        feed(n)
        step_M(M_Up, jB_Up, n)
        step_M(M_Um, jB_Um, n)
        step_M(M_J0, jB_J0, n)
        step_M(M_J1, jB_J1, n)

    U_dist = {n: {} for n in range(1, max_n + 1)}
    J_dist = {n: {} for n in range(1, max_n + 1)}
    for n in range(2, max_n + 1):
        for nu, v in U0[n].items():
            U_dist[n][(nu, 0)] = v
        for nu, v in U1[n].items():
            U_dist[n][(nu, 1)] = v
        for nu, v in J0[n].items():
            J_dist[n][(nu, 0)] = v
        for nu, v in J1[n].items():
            J_dist[n][(nu, 1)] = v
    return U_dist, J_dist


def extract_sequences(U_dist, J_dist, max_n):
    seqs = {
        "all_total": [],
        "con_total": [],
        "all_nu0": [],
        "con_nu0": [],
        "all_sum2nu": [],
        "con_sum2nu": [],
        "all_sumnu": [],
        "con_sumnu": [],
    }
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
        seqs["all_total"].append(sum(d_all.values()))
        seqs["con_total"].append(sum(d_con.values()))
        seqs["all_nu0"].append(sum(v for (nu, _s), v in d_all.items() if nu == 0))
        seqs["con_nu0"].append(sum(v for (nu, _s), v in d_con.items() if nu == 0))
        seqs["all_sum2nu"].append(sum((1 << nu) * v for (nu, _s), v in d_all.items()))
        seqs["con_sum2nu"].append(sum((1 << nu) * v for (nu, _s), v in d_con.items()))
        seqs["all_sumnu"].append(sum(nu * v for (nu, _s), v in d_all.items()))
        seqs["con_sumnu"].append(sum(nu * v for (nu, _s), v in d_con.items()))
    return seqs


class TestCographLightsOutExt22(unittest.TestCase):
    def test_method_a_vs_b_vs_c_n1_to_9(self):
        all_c, con_c = generate_unlabeled_cographs(9)
        Ub, Jb = method_b_knapsack_dp(9)
        Uc, Jc = method_c_euler_gf(9)
        expected_a000084 = [1, 2, 4, 10, 24, 66, 180, 522, 1532]
        expected_a000669 = [1, 1, 2, 5, 12, 33, 90, 261, 766]
        total_checked = 0
        for n in range(1, 10):
            self.assertEqual(len(all_c[n]), expected_a000084[n - 1])
            self.assertEqual(len(con_c[n]), expected_a000669[n - 1])
            dA_all = defaultdict(int)
            dA_con = defaultdict(int)
            for tr in all_c[n]:
                adj, _ = cotree_to_adj(tr)
                dA_all[gf2_nullity_and_sigma(adj, n)] += 1
                total_checked += 1
            for tr in con_c[n]:
                adj, _ = cotree_to_adj(tr)
                dA_con[gf2_nullity_and_sigma(adj, n)] += 1
            if n == 1:
                dB_all, dB_con = {(0, 1): 1}, {(0, 1): 1}
                dC_all, dC_con = {(0, 1): 1}, {(0, 1): 1}
            else:
                dB_all = {
                    k: Ub[n].get(k, 0) + Jb[n].get(k, 0)
                    for k in set(Ub[n]) | set(Jb[n])
                }
                dB_con = dict(Jb[n])
                dC_all = {
                    k: Uc[n].get(k, 0) + Jc[n].get(k, 0)
                    for k in set(Uc[n]) | set(Jc[n])
                }
                dC_con = dict(Jc[n])
            self.assertEqual(dict(dA_all), dB_all)
            self.assertEqual(dict(dA_all), dC_all)
            self.assertEqual(dict(dA_con), dB_con)
            self.assertEqual(dict(dA_con), dC_con)
        self.assertEqual(total_checked, 2341)

    def test_method_b_vs_c_exact_distribution_n1_to_22(self):
        Ub, Jb = method_b_knapsack_dp(22)
        Uc, Jc = method_c_euler_gf(22)
        for n in range(2, 23):
            self.assertEqual(Ub[n], Uc[n])
            self.assertEqual(Jb[n], Jc[n])

    def test_reproduce_n1_to_18_and_extend_n19_to_22(self):
        Uc, Jc = method_c_euler_gf(22)
        seqs = extract_sequences(Uc, Jc, 22)
        self.assertEqual(
            seqs["all_nu0"],
            [
                1, 1, 2, 3, 7, 11, 29, 48, 136, 231, 683, 1199,
                3638, 6511, 20131, 36642, 114777, 211566,
                669440, 1246487, 3975757, 7462958,
            ],
        )
        self.assertEqual(
            seqs["con_nu0"],
            [
                1, 0, 1, 1, 4, 3, 17, 14, 80, 64, 404, 339,
                2153, 1829, 11917, 10341, 67948, 59761,
                396263, 352808, 2353002, 2115011,
            ],
        )
        self.assertEqual(
            seqs["all_sum2nu"],
            [
                1, 3, 8, 27, 83, 301, 1049, 3956, 14886, 58133, 228593, 917929,
                3713906, 15213557, 62776607, 261149606, 1092907561, 4601021422,
                19464207924, 82718418307, 352932964823, 1511371254720,
            ],
        )
        self.assertEqual(
            seqs["con_sum2nu"],
            [
                1, 2, 5, 15, 46, 159, 561, 2090, 7864, 30690, 120700, 484387,
                1960191, 8028919, 33129095, 137816697, 576747422, 2428007429,
                10271293409, 43649982280, 186237388352, 797516574509,
            ],
        )


if __name__ == "__main__":
    t0 = time.time()
    Uc, Jc = method_c_euler_gf(22)
    seqs = extract_sequences(Uc, Jc, 22)
    for k in ("all_nu0", "con_nu0", "all_sum2nu", "con_sum2nu", "all_sumnu", "con_sumnu"):
        s = ",".join(str(x) for x in seqs[k])
        h = hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]
        print(f"{k}(1..22) [sha256={h}]: {s}")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestCographLightsOutExt22)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    print(f"TESTS: run={res.testsRun}, fail={len(res.failures)}, err={len(res.errors)}, elapsed={time.time()-t0:.2f}s")
    if not res.wasSuccessful():
        raise SystemExit(1)
