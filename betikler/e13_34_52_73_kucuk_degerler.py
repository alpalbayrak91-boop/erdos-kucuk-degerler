#!/usr/bin/env python3
"""
AlpLab KONU-10-DISIPLINLERARASI-BILIM: IS-GUNDEM-01 & IS-TAHMIN-GUNLUK Verifier
Exact Small-Value Sequences & Dual-Algorithm Verification for 4 Zero-Collision
FormalConjectures Erdos Problems (#13, #34, #52, #73) + Pure-AST Supermodular Gate PBT.
"""
import itertools
import json
import math
import random


# ============================================================================
# 1. ERDOS PROBLEM #13 (FormalConjectures/ErdosProblems/13.lean)
#    IsForbiddenTripleFree A: forall a,b,c in A, a < min(b,c) -> not (a | b+c)
# ============================================================================
def erdos13_branch_and_bound(N: int, r: int = 2):
    """Algorithm A: Top-down branch-and-bound from N down to 1."""
    best_card = 0
    best_count = 0
    total_valid_nonempty = 0

    def dfs(x: int, current: list):
        nonlocal best_card, best_count, total_valid_nonempty
        if x == 0:
            c = len(current)
            if c > 0:
                total_valid_nonempty += 1
            if c > best_card:
                best_card = c
                best_count = 1
            elif c == best_card:
                best_count += 1
            return
        ok = True
        L = len(current)
        if r == 2:
            for i in range(L):
                b = current[i]
                for j in range(i, L):
                    if (b + current[j]) % x == 0:
                        ok = False
                        break
                if not ok:
                    break
        else:
            for comb in itertools.combinations_with_replacement(current, r):
                if sum(comb) % x == 0:
                    ok = False
                    break
        if ok:
            current.append(x)
            dfs(x - 1, current)
            current.pop()
        dfs(x - 1, current)

    dfs(N, [])
    return best_card, best_count, total_valid_nonempty + 1


def erdos13_bruteforce_bitmask(N: int, r: int = 2):
    """Algorithm B: Independent bottom-up bitmask enumeration over 2^N subsets."""
    best_card = 0
    best_count = 0
    total_valid = 0
    for mask in range(1 << N):
        elems = [i + 1 for i in range(N) if (mask >> i) & 1]
        ok = True
        for idx_a, a in enumerate(elems):
            larger = elems[idx_a + 1 :]
            if len(larger) == 0:
                break
            for comb in itertools.combinations_with_replacement(larger, r):
                if sum(comb) % a == 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            total_valid += 1
            c = len(elems)
            if c > best_card:
                best_card = c
                best_count = 1
            elif c == best_card:
                best_count += 1
    return best_card, best_count, total_valid


# ============================================================================
# 2. ERDOS PROBLEM #34 (FormalConjectures/ErdosProblems/34.lean)
#    consecutiveSums(n, p) = { sum_{u <= k <= v} (p(k)+1) : 0 <= u <= v < n }
# ============================================================================
def erdos34_prefix_diff(n: int):
    """Algorithm A: Prefix-difference set cardinality over S_n."""
    s_min = 10**9
    s_max = -1
    c_min = 0
    c_max = 0
    total_sums = 0
    for p in itertools.permutations(range(1, n + 1)):
        pref = [0] * (n + 1)
        for i in range(n):
            pref[i + 1] = pref[i] + p[i]
        distinct = {pref[j] - pref[i] for i in range(n) for j in range(i + 1, n + 1)}
        card = len(distinct)
        total_sums += card
        if card < s_min:
            s_min = card
            c_min = 1
        elif card == s_min:
            c_min += 1
        if card > s_max:
            s_max = card
            c_max = 1
        elif card == s_max:
            c_max += 1
    return s_min, s_max, c_min, c_max, total_sums


def erdos34_direct_slices(n: int):
    """Algorithm B: Direct interval slicing sum(p[u:v+1]) for n <= 6."""
    s_min = 10**9
    s_max = -1
    c_min = 0
    c_max = 0
    total_sums = 0
    for p in itertools.permutations(range(1, n + 1)):
        distinct = set()
        for u in range(n):
            acc = 0
            for v in range(u, n):
                acc += p[v]
                distinct.add(acc)
        card = len(distinct)
        total_sums += card
        if card < s_min:
            s_min = card
            c_min = 1
        elif card == s_min:
            c_min += 1
        if card > s_max:
            s_max = card
            c_max = 1
        elif card == s_max:
            c_max += 1
    return s_min, s_max, c_min, c_max, total_sums


# ============================================================================
# 3. ERDOS PROBLEM #52 (FormalConjectures/ErdosProblems/52.lean)
#    Sum-Product statistics on nonempty A subseteq {1, ..., n}
# ============================================================================
def erdos52_sum_product_stats(n: int):
    add_gt = 0
    mul_gt = 0
    eq_cnt = 0
    sum_max = 0
    for mask in range(1, 1 << n):
        A = [i + 1 for i in range(n) if (mask >> i) & 1]
        sa = len({a + b for a in A for b in A})
        sm = len({a * b for a in A for b in A})
        if sa > sm:
            add_gt += 1
        elif sm > sa:
            mul_gt += 1
        else:
            eq_cnt += 1
        sum_max += max(sa, sm)
    return add_gt, mul_gt, eq_cnt, sum_max


# ============================================================================
# 4. ERDOS PROBLEM #73 (FormalConjectures/ErdosProblems/73.lean)
#    Reed's Mangoes and Blueberries (1999): forall S subseteq V, |S| <= 2*alpha(G[S]) + k
# ============================================================================
def erdos73_stats(n: int, k: int = 1):
    edges = list(itertools.combinations(range(n), 2))
    m = len(edges)
    valid_graphs = 0
    max_edges = 0
    for gmask in range(1 << m):
        adj = [0] * n
        ecount = 0
        for idx, (u, v) in enumerate(edges):
            if (gmask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                ecount += 1
        indep = [0] * (1 << n)
        ok = True
        for smask in range(1, 1 << n):
            lsb = (smask & -smask).bit_length() - 1
            rest = smask ^ (1 << lsb)
            best = indep[rest]
            cand = 1 + indep[rest & ~adj[lsb]]
            if cand > best:
                best = cand
            indep[smask] = best
            if smask.bit_count() > 2 * best + k:
                ok = False
                break
        if ok:
            valid_graphs += 1
            if ecount > max_edges:
                max_edges = ecount
    return valid_graphs, max_edges


# ============================================================================
# 5. PURE-AST SUPERMODULAR GATE 10,000-SAMPLE PBT
# ============================================================================
def run_supermodular_gate_pbt(samples: int = 10000, seed: int = 20261130):
    rng = random.Random(seed)
    passes = 0
    for _ in range(samples):
        b1 = rng.randint(0, 1)
        b2 = rng.randint(0, 1)
        b3 = rng.randint(0, 1)
        b4 = rng.randint(0, 1)
        phi = 160 * (b1 + b2 + b3 + b4) + 120 * b1 * b3 + 120 * b2 * b4
        gate = (b1 == 1) and (b2 == 1) and (b3 == 1) and (b4 == 1)
        assert (phi >= 880) == gate
        assert (phi == 880) == gate
        if not gate:
            assert phi <= 760
        passes += 1
    return passes


def main():
    # Verify Erdos #13 dual algorithms for N=1..10 (r=2) and N=1..8 (r=3)
    f13_r2, c13_r2, F13_r2 = [], [], []
    for N in range(1, 13):
        b1, cnt1, tot1 = erdos13_branch_and_bound(N, r=2)
        if N <= 10:
            b2, cnt2, tot2 = erdos13_bruteforce_bitmask(N, r=2)
            assert (b1, cnt1, tot1) == (b2, cnt2, tot2), f"Mismatch at N={N}"
        assert b1 == (N + 2) // 3
        f13_r2.append(b1)
        c13_r2.append(cnt1)
        F13_r2.append(tot1)

    f13_r3, c13_r3 = [], []
    for N in range(1, 13):
        b1, cnt1, _ = erdos13_branch_and_bound(N, r=3)
        if N <= 8:
            b2, cnt2, _ = erdos13_bruteforce_bitmask(N, r=3)
            assert (b1, cnt1) == (b2, cnt2)
        f13_r3.append(b1)
        c13_r3.append(cnt1)

    # Verify Erdos #34 dual algorithms for n=1..7
    smin34, smax34, cmin34, cmax34, T34 = [], [], [], [], []
    for n in range(1, 8):
        r1 = erdos34_prefix_diff(n)
        if n <= 6:
            r2 = erdos34_direct_slices(n)
            assert r1 == r2
        smin34.append(r1[0])
        smax34.append(r1[1])
        cmin34.append(r1[2])
        cmax34.append(r1[3])
        T34.append(r1[4])

    # Verify Erdos #52 for n=1..8
    add52, mul52, eq52, sum52 = [], [], [], []
    for n in range(1, 9):
        ag, mg, eq, sm = erdos52_sum_product_stats(n)
        assert ag + mg + eq == (1 << n) - 1
        add52.append(ag)
        mul52.append(mg)
        eq52.append(eq)
        sum52.append(sm)

    # Verify Erdos #73 for n=1..6 (k=1)
    N73_1, E73_1 = [], []
    for n in range(1, 7):
        vg, me = erdos73_stats(n, k=1)
        assert me == ((n + 1) ** 2) // 4 - 1
        N73_1.append(vg)
        E73_1.append(me)

    pbt_passes = run_supermodular_gate_pbt(10000)

    out = {
        "erdos_13_r2_max_card_N1_12": f13_r2,
        "erdos_13_r2_extremal_count_N1_12": c13_r2,
        "erdos_13_r2_total_valid_N1_12": F13_r2,
        "erdos_13_r3_max_card_N1_12": f13_r3,
        "erdos_13_r3_extremal_count_N1_12": c13_r3,
        "erdos_34_S_min_n1_7": smin34,
        "erdos_34_S_max_n1_7": smax34,
        "erdos_34_C_min_n1_7": cmin34,
        "erdos_34_C_max_n1_7": cmax34,
        "erdos_34_T_total_n1_7": T34,
        "erdos_52_add_gt_mul_n1_8": add52,
        "erdos_52_mul_gt_add_n1_8": mul52,
        "erdos_52_eq_n1_8": eq52,
        "erdos_52_sum_max_n1_8": sum52,
        "erdos_73_k1_valid_graphs_n1_6": N73_1,
        "erdos_73_k1_max_edges_n1_6": E73_1,
        "pbt_passes": pbt_passes,
        "status": "ALL_ASSERTIONS_PASSED",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
