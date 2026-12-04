"""Exact rational verifier for Moran Birth-Death (Bd) weak-selection
amplifiers and suppressors on connected undirected graphs (n=2..6) and trees (n=3..8),
plus full 2^5-state exact Markov chain cross-check on the unique n=5 transient suppressor G5*.
Pure Python standard library (zero external dependencies).
"""
from fractions import Fraction
from itertools import permutations
import hashlib
import sys


def canonical_key(n, edges):
    adj_bits = [0] * n
    for u, v in edges:
        adj_bits[u] |= (1 << v)
        adj_bits[v] |= (1 << u)
    degs = [bin(b).count("1") for b in adj_bits]
    # Partition vertices by (degree, sorted neighbor degrees) to prune permutations
    sig = []
    for u in range(n):
        nb_degs = tuple(sorted(degs[v] for v in range(n) if (adj_bits[u] >> v) & 1))
        sig.append((degs[u], nb_degs))
    groups = {}
    for u, s in enumerate(sig):
        groups.setdefault(s, []).append(u)
    ordered_groups = [groups[k] for k in sorted(groups)]

    def gen_perms(g_idx, cur):
        if g_idx == len(ordered_groups):
            yield cur
            return
        for p in permutations(ordered_groups[g_idx]):
            yield from gen_perms(g_idx + 1, cur + list(p))

    best = None
    for perm in gen_perms(0, []):
        bits = 0
        idx = 0
        for i in range(n):
            pi = perm[i]
            for j in range(i + 1, n):
                if (adj_bits[pi] >> perm[j]) & 1:
                    bits |= (1 << idx)
                idx += 1
        if best is None or bits < best:
            best = bits
    return (tuple(sorted(sig)), best)


def enum_connected_up_to(max_n):
    by_n = {1: [[]]}
    for n in range(2, max_n + 1):
        seen = set()
        res = []
        for prev_edges in by_n[n - 1]:
            for mask in range(1, 1 << (n - 1)):
                new_edges = list(prev_edges)
                for u in range(n - 1):
                    if (mask >> u) & 1:
                        new_edges.append((u, n - 1))
                key = canonical_key(n, new_edges)
                if key not in seen:
                    seen.add(key)
                    res.append(new_edges)
        by_n[n] = res
    return by_n


def enum_trees_up_to(max_n):
    by_n = {1: [[]]}
    for n in range(2, max_n + 1):
        seen = set()
        res = []
        for prev_edges in by_n[n - 1]:
            for u in range(n - 1):
                new_edges = prev_edges + [(u, n - 1)]
                key = canonical_key(n, new_edges)
                if key not in seen:
                    seen.add(key)
                    res.append(new_edges)
        by_n[n] = res
    return by_n


def exact_coalescence_alpha(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(a) for a in adj]
    inv_d = [Fraction(1, d) for d in deg]
    sum_inv_d = sum(inv_d)
    pi = [x / sum_inv_d for x in inv_d]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pidx = {p: k for k, p in enumerate(pairs)}
    m = len(pairs)
    A = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    b = [Fraction(n) for _ in range(m)]
    for row, (i, j) in enumerate(pairs):
        s_i = sum(inv_d[k] for k in adj[i])
        s_j = sum(inv_d[k] for k in adj[j])
        A[row][row] += s_i + s_j
        for k in adj[i]:
            if k != j:
                p = (k, j) if k < j else (j, k)
                A[row][pidx[p]] -= inv_d[k]
        for k in adj[j]:
            if k != i:
                p = (i, k) if i < k else (k, i)
                A[row][pidx[p]] -= inv_d[k]
    M = [A[r] + [b[r]] for r in range(m)]
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(m + 1)]
    tau = {}
    for row, (i, j) in enumerate(pairs):
        tau[(i, j)] = M[row][m]
        tau[(j, i)] = M[row][m]
    alpha = Fraction(0)
    for i in range(n):
        for j in adj[i]:
            alpha += (pi[j] / deg[i]) * tau[(i, j)]
    return alpha / (n * n)


def exact_markov_rho(n, edges, r_val):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(a) for a in adj]
    N = (1 << n) - 2
    A = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    b = [Fraction(0) for _ in range(N)]
    full = (1 << n) - 1
    for mask in range(1, full):
        row = mask - 1
        k_mut = bin(mask).count("1")
        F = Fraction(n - k_mut) + r_val * k_mut
        out_rate = Fraction(0)
        for i in range(n):
            bit_i = (mask >> i) & 1
            fit_i = r_val if bit_i else Fraction(1)
            for j in adj[i]:
                bit_j = (mask >> j) & 1
                if bit_i != bit_j:
                    prob = (fit_i / F) / deg[i]
                    out_rate += prob
                    nmask = mask ^ (1 << j)
                    if nmask == full:
                        b[row] += prob
                    elif nmask > 0:
                        A[row][nmask - 1] -= prob
        A[row][row] += out_rate
    M = [A[r] + [b[r]] for r in range(N)]
    for col in range(N):
        piv = next(r for r in range(col, N) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(N):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(N + 1)]
    return sum(M[(1 << i) - 1][N] for i in range(n)) / n


def kn_rho(n, r_val):
    return (1 - Fraction(1) / r_val) / (1 - Fraction(1) / (r_val ** n))


def main():
    by_n = enum_connected_up_to(6)
    expected_totals = {2: 1, 3: 2, 4: 6, 5: 21, 6: 112}
    expected_supps = {2: 0, 3: 0, 4: 0, 5: 1, 6: 7}
    expected_amps = {2: 0, 3: 1, 4: 4, 5: 18, 6: 100}
    expected_isos = {2: 1, 3: 1, 4: 2, 5: 2, 6: 5}

    print("=== CONNECTED GRAPHS n=2..6 (EXACT RATIONAL) ===")
    g5_star = None
    for n in range(2, 7):
        graphs = by_n[n]
        assert len(graphs) == expected_totals[n], (n, len(graphs))
        kn = Fraction(n - 1, 2 * n)
        amp = iso = supp = nonreg_iso = 0
        for edges in graphs:
            a = exact_coalescence_alpha(n, edges)
            degs = [0] * n
            for u, v in edges:
                degs[u] += 1
                degs[v] += 1
            is_reg = len(set(degs)) == 1
            if a > kn:
                amp += 1
            elif a == kn:
                iso += 1
                if not is_reg:
                    nonreg_iso += 1
            else:
                supp += 1
                if n == 5:
                    g5_star = (a, edges, sorted(degs))
        assert amp == expected_amps[n]
        assert iso == expected_isos[n]
        assert supp == expected_supps[n]
        assert nonreg_iso == 0
        print(f"n={n}: total={len(graphs):3d} | amp={amp:3d} | iso={iso} (nonreg=0) | supp={supp}")

    # Cross-check unique n=5 weak suppressor G5* with exact 2^5 Markov chain
    assert g5_star is not None
    a5, e5, d5 = g5_star
    assert a5 == Fraction(15314, 38335)
    assert a5 - Fraction(2, 5) == Fraction(-4, 7667)
    eps = Fraction(1, 100000)
    deriv_m = (exact_markov_rho(5, e5, 1 + eps) - exact_markov_rho(5, e5, 1 - eps)) / (2 * eps)
    assert abs(float(a5 - deriv_m)) < 1e-10
    rho_15 = exact_markov_rho(5, e5, Fraction(3, 2))
    rho_20 = exact_markov_rho(5, e5, Fraction(2, 1))
    assert rho_15 < kn_rho(5, Fraction(3, 2))
    assert rho_20 > kn_rho(5, Fraction(2, 1))
    print(f"G5* VERIFIED: alpha={a5}, deficit={a5 - Fraction(2, 5)}, degs={d5}")
    print(f"  Markov r=3/2: diff={float(rho_15 - kn_rho(5, Fraction(3, 2))):+.6e} (SUPPRESSOR)")
    print(f"  Markov r=2/1: diff={float(rho_20 - kn_rho(5, Fraction(2, 1))):+.6e} (AMPLIFIER -> TRANSIENT)")

    # Verify all trees n=3..8
    trees_by_n = enum_trees_up_to(8)
    expected_trees = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23}
    print("=== ALL NON-ISOMORPHIC TREES n=3..8 (EXACT RATIONAL) ===")
    for n in range(3, 9):
        trees = trees_by_n[n]
        assert len(trees) == expected_trees[n], (n, len(trees))
        kn = Fraction(n - 1, 2 * n)
        alphas = [exact_coalescence_alpha(n, e) for e in trees]
        assert all(a > kn for a in alphas)
        print(f"n={n}: trees={len(trees):2d} | all_strict_amp=True | min={float(min(alphas)):.6f} | max={float(max(alphas)):.6f}")

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
