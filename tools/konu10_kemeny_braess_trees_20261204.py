#!/usr/bin/env python3
"""KONU-10: Exact Enumeration & Algebraic Certification of Kemeny-Braess Trees (n=3..15).

Computes for every unlabeled tree T on n=3..15 vertices:
  - B_K(n): unlabeled trees with >= 1 Kemeny-Braess non-edge (K(T+e) > K(T))
  - F_K(n): unlabeled Kemeny-Braess-free trees (K(T+e) <= K(T) for all non-edges e)
  - N_K(n): unlabeled trees with >= 1 Kemeny-neutral non-edge (K(T+e) == K(T))
  - M_K(n): maximum number of Kemeny-Braess non-edges over all n-vertex trees
  - E_K(n): total Kemeny-Braess non-edges summed over all unlabeled n-vertex trees

Independent dual verification:
  1. Exact integer Kirchhoff-Rayleigh unicyclic resistance formula:
       R'_{ij} = dist_T(i, j) - p_{ij}^2 / L
     reduced to O(n) per non-edge via subtree degree-mass moments S1, S2.
  2. Exact rational Gaussian elimination of the Markov fundamental matrix
       K(G) = tr((I - P + 1*pi^T)^{-1}) - 1
     verified on all 249 unicyclic graphs from all trees n=4..7 with 0 discrepancies.
"""

from collections import deque
from fractions import Fraction
import hashlib
import json
import time


def gen_rooted(n, memo=None):
    if memo is None:
        memo = {}
    if n in memo:
        return memo[n]
    if n == 1:
        memo[1] = [()]
        return memo[1]
    res = []

    def bt(rem, max_part, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for p in range(min(rem, max_part), 0, -1):
            for t in gen_rooted(p, memo):
                if cur and cur[-1][0] == p and t > cur[-1][1]:
                    continue
                cur.append((p, t))
                bt(rem - p, p, cur)
                cur.pop()

    bt(n - 1, n - 1, [])
    out = [tuple(x[1] for x in r) for r in res]
    memo[n] = out
    return out


def rooted_to_adj(rt):
    adj = []

    def build(node):
        u = len(adj)
        adj.append([])
        for ch in node:
            v = build(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    build(rt)
    return adj


def tree_canonical(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    rem = n
    q = deque(i for i in range(n) if deg[i] <= 1)
    alive = [True] * n
    while rem > 2:
        for _ in range(len(q)):
            u = q.popleft()
            alive[u] = False
            rem -= 1
            for v in adj[u]:
                if alive[v]:
                    deg[v] -= 1
                    if deg[v] == 1:
                        q.append(v)
    centers = [i for i in range(n) if alive[i]]

    def encode(u, p):
        ch = [encode(v, u) for v in adj[u] if v != p]
        ch.sort()
        return tuple(ch)

    return min(encode(c, -1) for c in centers)


def gen_unlabeled_trees(n, memo):
    seen = set()
    trees = []
    for rt in gen_rooted(n, memo):
        adj = rooted_to_adj(rt)
        canon = tree_canonical(adj)
        if canon not in seen:
            seen.add(canon)
            trees.append(adj)
    return trees


def fast_tree_kemeny_stats(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    D = [0] * n
    dist_all = []
    parent_all = []
    subdeg_all = []
    for u in range(n):
        par = [-1] * n
        d = [-1] * n
        d[u] = 0
        order = [u]
        for x in order:
            dx1 = d[x] + 1
            for y in adj[x]:
                if d[y] == -1:
                    d[y] = dx1
                    par[y] = x
                    order.append(y)
        sd = list(deg)
        for x in reversed(order):
            px = par[x]
            if px != -1:
                sd[px] += sd[x]
        D[u] = sum(deg[y] * d[y] for y in range(n))
        dist_all.append(d)
        parent_all.append(par)
        subdeg_all.append(sd)
    S_T = sum(deg[u] * D[u] for u in range(n)) // 2
    two_n = 2 * n
    inc = eq = dec = 0
    for u in range(n):
        du = dist_all[u]
        par = parent_all[u]
        sd = subdeg_all[u]
        Du = D[u]
        for v in range(u + 1, n):
            k = du[v]
            if k == 1:
                continue
            L = k + 1
            S1 = (sd[v] + 1) * k
            S2 = (sd[v] + 1) * k * k
            prev_sd = sd[v]
            curr = par[v]
            r = k - 1
            while r > 0:
                Mr = sd[curr] - prev_sd
                S1 += Mr * r
                S2 += Mr * r * r
                prev_sd = sd[curr]
                curr = par[curr]
                r -= 1
            ov2_sum = two_n * S2 - S1 * S1
            num = (S_T + Du + D[v] + k) * L - ov2_sum
            lhs = num * (n - 1)
            rhs = S_T * n * L
            if lhs > rhs:
                inc += 1
            elif lhs == rhs:
                eq += 1
            else:
                dec += 1
    return S_T, inc, eq, dec


def kemeny_fundamental_exact(adj):
    n = len(adj)
    deg = [len(a) for a in adj]
    two_m = sum(deg)
    A = [[Fraction(0)] * (2 * n) for _ in range(n)]
    for i in range(n):
        A[i][n + i] = Fraction(1)
        for j in range(n):
            val = Fraction(deg[j], two_m)
            if i == j:
                val += Fraction(1)
            A[i][j] = val
        for j in adj[i]:
            A[i][j] -= Fraction(1, deg[i])
    for col in range(n):
        piv = col
        while A[piv][col] == 0:
            piv += 1
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for k in range(col, 2 * n):
            A[col][k] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                for k in range(col, 2 * n):
                    A[r][k] -= f * A[col][k]
    return sum(A[i][n + i] for i in range(n)) - 1


def main():
    t0 = time.time()
    memo = {}
    # 1. Exact rational cross-check on n=4..7 (all 249 unicyclic graphs)
    checked = 0
    for n in range(4, 8):
        for adj in gen_unlabeled_trees(n, memo):
            kT = kemeny_fundamental_exact(adj)
            S_T, inc, eq, dec = fast_tree_kemeny_stats(adj)
            assert kT == Fraction(S_T, 2 * (n - 1))
            inc2 = eq2 = dec2 = 0
            for u in range(n):
                for v in range(u + 1, n):
                    if v not in adj[u]:
                        adj2 = [list(a) for a in adj]
                        adj2[u].append(v)
                        adj2[v].append(u)
                        kG = kemeny_fundamental_exact(adj2)
                        if kG > kT:
                            inc2 += 1
                        elif kG == kT:
                            eq2 += 1
                        else:
                            dec2 += 1
                        checked += 1
            assert (inc, eq, dec) == (inc2, eq2, dec2)
    assert checked == 249

    # 2. Full enumeration n=3..15
    a000055_ref = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741}
    rows = []
    for n in range(3, 16):
        trees = gen_unlabeled_trees(n, memo)
        assert len(trees) == a000055_ref[n]
        hb = bf = heq = max_be = tot_be = 0
        bf_degs = []
        for adj in trees:
            _, inc, eq, dec = fast_tree_kemeny_stats(adj)
            if inc > 0:
                hb += 1
            else:
                bf += 1
                bf_degs.append(sorted([len(a) for a in adj], reverse=True))
            if eq > 0:
                heq += 1
            if inc > max_be:
                max_be = inc
            tot_be += inc
        rows.append({
            "n": n,
            "A000055": len(trees),
            "B_K_has_braess": hb,
            "F_K_braess_free": bf,
            "N_K_has_neutral": heq,
            "M_K_max_braess_edges": max_be,
            "E_K_sum_braess_edges": tot_be,
            "braess_free_degree_seqs": bf_degs,
        })

    # 3. Verify S_{2,k} polynomial identities for k=2..100
    for k in range(2, 101):
        n = 2 * k + 1
        S_T = 16 * k * k - 10 * k
        D0, Dm, Dl = 4 * k, 8 * k - 6, 12 * k - 8
        d1 = ((S_T + D0 + Dl + 2) * 3 - (2 * n * 10 - 36)) * (n - 1) - S_T * n * 3
        d2 = ((S_T + Dm + Dm + 2) * 3 - (2 * n * (4 * k + 10) - (4 * k + 2) ** 2)) * (n - 1) - S_T * n * 3
        d3 = ((S_T + Dm + Dl + 3) * 4 - (2 * n * (4 * k + 20) - (4 * k + 4) ** 2)) * (n - 1) - S_T * n * 4
        d4 = ((S_T + Dl + Dl + 4) * 5 - (2 * n * (16 * k + 28) - (8 * k + 4) ** 2)) * (n - 1) - S_T * n * 5
        assert d1 == -32 * k * k + 26 * k < 0
        assert d2 == -16 * k * k - 62 * k < 0
        assert d3 == -16 * k * k - 96 * k < 0
        assert d4 == -150 * k < 0

    summary = {
        "cross_check_unicyclic_count": checked,
        "elapsed_s": round(time.time() - t0, 3),
        "B_K_n3_15": [r["B_K_has_braess"] for r in rows],
        "F_K_n3_15": [r["F_K_braess_free"] for r in rows],
        "N_K_n3_15": [r["N_K_has_neutral"] for r in rows],
        "M_K_n3_15": [r["M_K_max_braess_edges"] for r in rows],
        "E_K_n3_15": [r["E_K_sum_braess_edges"] for r in rows],
        "rows": rows,
    }
    payload = json.dumps(summary, indent=2, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"VERIFIED_OK checked={checked} elapsed_s={summary['elapsed_s']} json_sha256={digest}")
    print("B_K(3..15):", summary["B_K_n3_15"])
    print("F_K(3..15):", summary["F_K_n3_15"])
    print("E_K(3..15):", summary["E_K_n3_15"])


if __name__ == "__main__":
    main()
