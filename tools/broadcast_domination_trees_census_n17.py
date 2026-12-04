#!/usr/bin/env python3
"""
Exact enumeration of broadcast domination number gamma_b(T), standard domination
number gamma(T), radius rad(T), diameter diam(T), and radial trees over all
unlabeled free trees (OEIS A000055) for n = 1..17.

Zero external dependencies (Python 3 standard library only).
Convention for n = 1 (K_1): diam(K_1) = 0, rad(K_1) = 0, gamma_b(K_1) = 1,
gamma(K_1) = 1. Radial/non-radial counts R(n), N(n) apply to n >= 2
(R(1) = 0, N(1) = 0).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOMUTAN-DALGA-20261204-04-hortazork (KONU-10-DISIPLINLERARASI-BILIM)
"""

from collections import Counter, deque
import json
import sys
import time

OEIS_A000055 = [
    0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106,
    235, 551, 1301, 3159, 7741, 19320, 48629,
]

EXPECTED_R_N1_17 = [
    0, 1, 1, 2, 3, 5, 10, 20, 41, 90, 201,
    467, 1102, 2664, 6528, 16262, 40925,
]
EXPECTED_N_N1_17 = [
    0, 0, 0, 0, 0, 1, 1, 3, 6, 16, 34,
    84, 199, 495, 1213, 3058, 7704,
]
EXPECTED_A_N1_17 = [
    0, 0, 0, 0, 0, 1, 3, 7, 19, 53, 133,
    348, 913, 2384, 6207, 16278, 42612,
]
EXPECTED_SB_N1_17 = [
    1, 1, 1, 3, 5, 11, 23, 54, 120, 295, 704,
    1769, 4435, 11400, 29410, 77004, 202578,
]


def build_rooted_trees(max_k):
    """Generate all canonical unlabeled rooted trees up to order max_k (OEIS A000081).
    Each rooted tree is encoded as a non-increasing tuple of child tree IDs."""
    by_size = [[] for _ in range(max_k + 1)]
    trees = [()]  # ID 0: single-vertex tree
    by_size[1].append(0)

    for k in range(2, max_k + 1):
        def gen(rem, max_sz, max_tid, acc):
            if rem == 0:
                tid = len(trees)
                trees.append(tuple(acc))
                by_size[k].append(tid)
                return
            upper_sz = rem if rem < max_sz else max_sz
            for sz in range(upper_sz, 0, -1):
                cands = by_size[sz]
                if sz == max_sz:
                    for t in cands:
                        if t <= max_tid:
                            acc.append(t)
                            gen(rem - sz, sz, t, acc)
                            acc.pop()
                else:
                    for t in cands:
                        acc.append(t)
                        gen(rem - sz, sz, t, acc)
                        acc.pop()

        gen(k - 1, k - 1, 10**9, [])
    return trees, by_size


def iter_free_trees(n, trees, by_size):
    """Yield every unlabeled free tree of order n exactly once via Jordan centroid
    decomposition (unicentroidal + bicentroidal), as a rooted children list
    in topological pre-order (parent index < child index)."""
    if n == 1:
        yield [[]]
        return

    def expand(tid, adj):
        u = len(adj)
        adj.append([])
        for ctid in trees[tid]:
            v = expand(ctid, adj)
            adj[u].append(v)
        return u

    max_branch = (n - 1) // 2

    def gen_uni(rem, max_sz, max_tid, acc):
        if rem == 0:
            adj = [[]]
            for ctid in acc:
                v = expand(ctid, adj)
                adj[0].append(v)
            yield adj
            return
        upper_sz = rem if rem < max_sz else max_sz
        for sz in range(upper_sz, 0, -1):
            cands = by_size[sz]
            if sz == max_sz:
                for t in cands:
                    if t <= max_tid:
                        acc.append(t)
                        yield from gen_uni(rem - sz, sz, t, acc)
                        acc.pop()
            else:
                for t in cands:
                    acc.append(t)
                    yield from gen_uni(rem - sz, sz, t, acc)
                    acc.pop()

    yield from gen_uni(n - 1, max_branch, 10**9, [])

    if n % 2 == 0:
        half = by_size[n // 2]
        m = len(half)
        for i in range(m):
            ti = half[i]
            for j in range(i, m):
                tj = half[j]
                adj = []
                r1 = expand(ti, adj)
                r2 = expand(tj, adj)
                adj[r1].append(r2)
                yield adj


def tree_diam_rad(children):
    """Compute exact (diam(T), rad(T)) in O(n) via bottom-up height DP."""
    n = len(children)
    if n == 1:
        return 0, 0
    h = [0] * n
    diam = 0
    for u in range(n - 1, -1, -1):
        m1 = m2 = -1
        for c in children[u]:
            hc = h[c]
            if hc > m1:
                m2 = m1
                m1 = hc
            elif hc > m2:
                m2 = hc
        if m1 >= 0:
            h[u] = m1 + 1
            d = m1 + m2 + 2 if m2 >= 0 else m1 + 1
            if d > diam:
                diam = d
    return diam, (diam + 1) // 2


def tree_gamma(children):
    """Compute exact domination number gamma(T) in O(n) via 3-state tree DP."""
    n = len(children)
    INF = 10**9
    dp0 = [1] * n
    dp1 = [INF] * n
    dp2 = [0] * n
    for u in range(n - 1, -1, -1):
        d0, d1, d2 = 1, INF, 0
        for c in children[u]:
            c0, c1, c2 = dp0[c], dp1[c], dp2[c]
            m01 = c0 if c0 < c1 else c1
            m012 = m01 if m01 < c2 else c2
            nd0 = d0 + m012
            a = d1 + m01
            b = d2 + c0
            nd1 = a if a < b else b
            nd2 = d2 + c1
            d0, d1, d2 = nd0, nd1, nd2
        dp0[u], dp1[u], dp2[u] = d0, d1, d2
    return dp0[0] if dp0[0] < dp1[0] else dp1[0]


def tree_gamma_b(children, rad):
    """Compute exact broadcast domination number gamma_b(T) in O(n * rad(T))
    via rooted-tree supply/demand DP with prefix-minimum merges."""
    n = len(children)
    if n == 1:
        return 1
    M = rad
    INF = 10**9
    S = [None] * n
    D = [None] * n

    for u in range(n - 1, -1, -1):
        su = [INF] * (M + 1)
        for s in range(1, M + 1):
            su[s] = s
        du = [INF] * (M + 1)
        du[1] = 0

        for c in children[u]:
            sc = S[c]
            dc = D[c]
            nsu = [INF] * (M + 1)
            ndu = [INF] * (M + 1)

            psu = [INF] * (M + 1)
            psc = [INF] * (M + 1)
            pdu = [INF] * (M + 1)
            pdc = [INF] * (M + 1)
            mu = mc = mdu = mdc = INF
            for k in range(M + 1):
                if su[k] < mu:
                    mu = su[k]
                psu[k] = mu
                if sc[k] < mc:
                    mc = sc[k]
                psc[k] = mc
                if k >= 1:
                    if du[k] < mdu:
                        mdu = du[k]
                    pdu[k] = mdu
                    if dc[k] < mdc:
                        mdc = dc[k]
                    pdc[k] = mdc

            for s in range(M + 1):
                lim = s + 1 if s < M else M
                val = su[s] + psc[lim]
                if val < nsu[s]:
                    nsu[s] = val
            for sc_i in range(1, M + 1):
                res = sc_i - 1
                val = sc[sc_i] + psu[res]
                if val < nsu[res]:
                    nsu[res] = val

            for s in range(1, M + 1):
                val = su[s] + pdc[s]
                if val < nsu[s]:
                    nsu[s] = val
            for d in range(1, M):
                val = dc[d] + psu[d - 1]
                if val < ndu[d + 1]:
                    ndu[d + 1] = val

            for s in range(1, M + 1):
                val = sc[s] + pdu[s]
                if val < nsu[s - 1]:
                    nsu[s - 1] = val
            for d in range(1, M + 1):
                val = du[d] + psc[d - 1]
                if val < ndu[d]:
                    ndu[d] = val

            for d in range(2, M + 1):
                val = du[d] + pdc[d - 1]
                if val < ndu[d]:
                    ndu[d] = val
            for d in range(1, M):
                res = d + 1
                val = dc[d] + pdu[res]
                if val < ndu[res]:
                    ndu[res] = val

            su, du = nsu, ndu
        S[u], D[u] = su, du

    return min(S[0])


def to_undirected_adj(children):
    """Convert rooted children list to sorted undirected adjacency dictionary."""
    n = len(children)
    adj = [[] for _ in range(n)]
    for u in range(n):
        for v in children[u]:
            adj[u].append(v)
            adj[v].append(u)
    return {u: sorted(adj[u]) for u in range(n)}


def brute_force_verify(children):
    """Independent branch-and-bound / brute-force verifier for small trees."""
    n = len(children)
    adj = to_undirected_adj(children)
    dist = [[0] * n for _ in range(n)]
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        dist[s] = d
    ecc = [max(dist[u]) for u in range(n)]
    diam = max(ecc)
    rad = min(ecc)

    full_mask = (1 << n) - 1
    nbr_mask = [0] * n
    for u in range(n):
        m = 1 << u
        for v in adj[u]:
            m |= 1 << v
        nbr_mask[u] = m

    best_g = n
    for mask in range(1, 1 << n):
        c = mask.bit_count()
        if c >= best_g:
            continue
        cov = 0
        for u in range(n):
            if (mask >> u) & 1:
                cov |= nbr_mask[u]
        if cov == full_mask:
            best_g = c

    if n == 1:
        return diam, rad, 1, 1, {0: 1}

    cov_mask = [[0] * (rad + 1) for _ in range(n)]
    for u in range(n):
        for r in range(1, rad + 1):
            m = 0
            for v in range(n):
                if dist[u][v] <= r:
                    m |= 1 << v
            cov_mask[u][r] = m

    best_gb = rad
    center = ecc.index(rad)
    best_f = {center: rad}
    cur_f = {}

    def dfs(u, cost, covered):
        nonlocal best_gb, best_f
        if covered == full_mask:
            if cost < best_gb:
                best_gb = cost
                best_f = dict(cur_f)
            return
        if cost + 1 >= best_gb or u == n:
            return
        dfs(u + 1, cost, covered)
        max_r = min(rad, best_gb - 1 - cost)
        for r in range(1, max_r + 1):
            nc = covered | cov_mask[u][r]
            if nc != covered:
                cur_f[u] = r
                dfs(u + 1, cost + r, nc)
                del cur_f[u]

    dfs(0, 0, 0)
    return diam, rad, best_g, best_gb, best_f


def run_census(max_n=17, verify_upto=10):
    """Run full census up to max_n and return structured results dict."""
    t0 = time.perf_counter()
    trees, by_size = build_rooted_trees(max(1, max_n // 2))

    verified_trees = 0
    for n in range(1, min(verify_upto, max_n) + 1):
        for ch in iter_free_trees(n, trees, by_size):
            diam, rad = tree_diam_rad(ch)
            g = tree_gamma(ch)
            gb = tree_gamma_b(ch, rad)
            bd, br, bg, bgb, _ = brute_force_verify(ch)
            if (diam, rad, g, gb) != (bd, br, bg, bgb):
                raise AssertionError(f"DP/BF mismatch at n={n}: {(diam, rad, g, gb)} vs {(bd, br, bg, bgb)}")
            verified_trees += 1

    rows = []
    witnesses = {"6_1": [], "7_1": [], "12_2": []}
    for n in range(1, max_n + 1):
        total = R_n = N_n = A_n = Sb_n = 0
        max_gap = -10**9
        max_adv = 0
        hist = Counter()
        for ch in iter_free_trees(n, trees, by_size):
            total += 1
            diam, rad = tree_diam_rad(ch)
            g = tree_gamma(ch)
            gb = tree_gamma_b(ch, rad)
            if n >= 2:
                if gb == rad:
                    R_n += 1
                else:
                    N_n += 1
            if gb < g:
                A_n += 1
            Sb_n += gb
            gap = rad - gb
            if gap > max_gap:
                max_gap = gap
            adv = g - gb
            if adv > max_adv:
                max_adv = adv
            hist[gb] += 1
            wkey = f"{n}_{gap}"
            if wkey in witnesses:
                _, _, _, _, f_opt = brute_force_verify(ch)
                witnesses[wkey].append({
                    "diam": diam,
                    "rad": rad,
                    "gamma_b": gb,
                    "gamma": g,
                    "adj": to_undirected_adj(ch),
                    "opt_broadcast": f_opt,
                })
        if n < len(OEIS_A000055) and total != OEIS_A000055[n]:
            raise AssertionError(f"A000055 mismatch at n={n}: {total} != {OEIS_A000055[n]}")
        rows.append({
            "n": n,
            "trees": total,
            "R": R_n,
            "N": N_n,
            "A": A_n,
            "S_b": Sb_n,
            "max_gap": max_gap,
            "max_adv": max_adv,
            "gamma_b_hist": {str(k): v for k, v in sorted(hist.items())},
        })

    return {
        "max_n": max_n,
        "verified_trees_bf": verified_trees,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "R": [r["R"] for r in rows],
        "N": [r["N"] for r in rows],
        "A": [r["A"] for r in rows],
        "S_b": [r["S_b"] for r in rows],
        "rows": rows,
        "witnesses": witnesses,
    }


if __name__ == "__main__":
    max_n = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    res = run_census(max_n=max_n, verify_upto=min(10, max_n))
    print(json.dumps({
        "max_n": res["max_n"],
        "verified_trees_bf": res["verified_trees_bf"],
        "elapsed_s": res["elapsed_s"],
        "R": res["R"],
        "N": res["N"],
        "A": res["A"],
        "S_b": res["S_b"],
    }, indent=2))
