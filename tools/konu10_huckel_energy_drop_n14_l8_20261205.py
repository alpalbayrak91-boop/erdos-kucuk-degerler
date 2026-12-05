#!/usr/bin/env python3
"""
KONU-10-DISIPLINLERARASI-BILIM | FLEX-202612041148-CBE409 / IS-KESIF-01
Huckel pi-Elektron Agac Enerjisi Dususu (E(T+e) < E(T)):
  (1) n = 3..14 (ve --max-n 15 secenegiyle n = 15) tam etiketsiz agac (OEIS A000055)
      ve alkan iskeleti (Delta <= 4, OEIS A000602) sayimi.
      Teorem 1 (L != 0 mod 4 => E(T+e) > E(T)) ve Teorem 2 (T+e icinde cevrim ic
      dugumune bagli yaprak varsa E(T+e) > E(T), MATCH 93(3) 2025, s. 725-734)
      tam budamasiyla saf Python standart kutuphanesi.
  (2) L = 8 (n = 48, 50) ve L = 12 (n = 240) acik kurgusal enerji dususu taniklari
      (Coulson spektral alcak-geciren filtre mekanizmasi: K_{1,m} yildizlari u,v uclarinda).
"""

import argparse
import hashlib
import math
import time
from collections import Counter, deque
from itertools import combinations_with_replacement

EXPECTED_A000055 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
}
EXPECTED_A000602 = {
    3: 1, 4: 2, 5: 3, 6: 5, 7: 9, 8: 18, 9: 35, 10: 75,
    11: 159, 12: 355, 13: 802, 14: 1858, 15: 4347,
}
EXPECTED_A_HE = {
    3: 0, 4: 1, 5: 0, 6: 2, 7: 2, 8: 7, 9: 13, 10: 38,
    11: 88, 12: 225, 13: 566, 14: 1470, 15: 3801,
}
EXPECTED_A_ALK = {
    3: 0, 4: 1, 5: 0, 6: 2, 7: 2, 8: 7, 9: 11, 10: 33,
    11: 70, 12: 172, 13: 403, 14: 1009, 15: 2458,
}
EXPECTED_DROPS = {
    3: 0, 4: 1, 5: 0, 6: 4, 7: 2, 8: 17, 9: 20, 10: 90,
    11: 166, 12: 529, 13: 1211, 14: 3523, 15: 8877,
}
EXPECTED_ALK_DROPS = {
    3: 0, 4: 1, 5: 0, 6: 4, 7: 2, 8: 17, 9: 18, 10: 82,
    11: 139, 12: 441, 13: 931, 14: 2684, 15: 6293,
}
EPS = 1e-9


def sym_eigvals(a_in):
    """Householder tridiagonalization (tred1) + implicit QL (tql1) for real symmetric matrices."""
    n = len(a_in)
    a = [row[:] for row in a_in]
    d = [0.0] * n
    e = [0.0] * n
    sqrt = math.sqrt
    fabs = math.fabs
    hypot = math.hypot

    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = 0.0
        row_i = a[i]
        if l > 0:
            for k in range(i):
                scale += fabs(row_i[k])
            if scale == 0.0:
                e[i] = row_i[l]
            else:
                inv_scale = 1.0 / scale
                for k in range(i):
                    v = row_i[k] * inv_scale
                    row_i[k] = v
                    h += v * v
                f = row_i[l]
                g = -sqrt(h) if f >= 0.0 else sqrt(h)
                e[i] = scale * g
                h -= f * g
                row_i[l] = f - g
                inv_h = 1.0 / h
                f = 0.0
                for j in range(i):
                    row_j = a[j]
                    g = 0.0
                    for k in range(j + 1):
                        g += row_j[k] * row_i[k]
                    for k in range(j + 1, i):
                        g += a[k][j] * row_i[k]
                    ej = g * inv_h
                    e[j] = ej
                    f += ej * row_i[j]
                hh = f / (h + h)
                for j in range(i):
                    f = row_i[j]
                    g = e[j] - hh * f
                    e[j] = g
                    row_j = a[j]
                    for k in range(j + 1):
                        row_j[k] -= f * e[k] + g * row_i[k]
        else:
            e[i] = row_i[l]
        d[i] = h

    for i in range(n):
        d[i] = a[i][i]
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0

    for l in range(n):
        iter_cnt = 0
        while True:
            m = l
            while m < n - 1:
                dd = fabs(d[m]) + fabs(d[m + 1])
                if fabs(e[m]) + dd == dd:
                    break
                m += 1
            if m == l:
                break
            iter_cnt += 1
            if iter_cnt > 80:
                raise RuntimeError("QL did not converge")
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + (r if g >= 0.0 else -r))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return d


def graph_energy(mat):
    return sum(math.fabs(x) for x in sym_eigvals(mat))


def self_test():
    p3 = [[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [0.0, 1.0, 0.0]]
    assert abs(graph_energy(p3) - 2.0 * math.sqrt(2.0)) < 1e-12
    k3 = [[0.0, 1.0, 1.0], [1.0, 0.0, 1.0], [1.0, 1.0, 0.0]]
    assert abs(graph_energy(k3) - 4.0) < 1e-12
    p4 = [[0.0, 1.0, 0.0, 0.0], [1.0, 0.0, 1.0, 0.0], [0.0, 1.0, 0.0, 1.0], [0.0, 0.0, 1.0, 0.0]]
    assert abs(graph_energy(p4) - 2.0 * math.sqrt(5.0)) < 1e-12
    c4 = [[0.0, 1.0, 0.0, 1.0], [1.0, 0.0, 1.0, 0.0], [0.0, 1.0, 0.0, 1.0], [1.0, 0.0, 1.0, 0.0]]
    assert abs(graph_energy(c4) - 4.0) < 1e-12


def generate_rooted_trees(max_n):
    rooted = {1: [()]}
    for n in range(2, max_n + 1):
        res = []

        def gen_partitions(rem, max_part, parts):
            if rem == 0:
                groups = []
                for p in parts:
                    if groups and groups[-1][0] == p:
                        groups[-1][1] += 1
                    else:
                        groups.append([p, 1])

                def build(idx, acc):
                    if idx == len(groups):
                        res.append(tuple(acc))
                        return
                    sz, cnt = groups[idx]
                    for comb in combinations_with_replacement(rooted[sz], cnt):
                        build(idx + 1, acc + list(comb))

                build(0, [])
                return
            for p in range(min(rem, max_part), 0, -1):
                gen_partitions(rem - p, p, parts + [p])

        gen_partitions(n - 1, n - 1, [])
        rooted[n] = res
    return rooted


def rooted_to_edges(t, start_id=0):
    edges = []
    next_id = start_id + 1
    for c in t:
        child_id = next_id
        edges.append((start_id, child_id))
        sub_edges, next_id = rooted_to_edges(c, child_id)
        edges.extend(sub_edges)
    return edges, next_id


def generate_unlabeled_trees(max_n):
    rooted = generate_rooted_trees(max_n)
    sizes = {t: k for k in range(1, max_n + 1) for t in rooted[k]}
    trees_by_n = {}
    for n in range(3, max_n + 1):
        trees = []
        limit = (n - 1) // 2
        for t in rooted[n]:
            if all(sizes[c] <= limit for c in t):
                edges, cnt = rooted_to_edges(t, 0)
                assert cnt == n
                trees.append(edges)
        if n % 2 == 0:
            half = n // 2
            r_half = rooted[half]
            for i in range(len(r_half)):
                for j in range(i, len(r_half)):
                    e1, next_id = rooted_to_edges(r_half[i], 0)
                    e2, cnt = rooted_to_edges(r_half[j], next_id)
                    assert cnt == n
                    trees.append(e1 + e2 + [(0, next_id)])
        trees_by_n[n] = trees
    return trees_by_n


def candidate_chords_thm1_thm2(n, edges, deg):
    """
    Returns all chords (u, v, L) with u < v that can possibly satisfy E(T+e) < E(T)
    under Theorem 1 (L == 0 mod 4) and Theorem 2 (no pendant vertex of T+e adjacent
    to an interior vertex of the unique cycle C).
    """
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    leaf_nbr_cnt = [sum(1 for w in adj[v] if deg[w] == 1) for v in range(n)]
    cands = []
    for s in range(n):
        s_is_leaf = deg[s] == 1
        parent = [-1] * n
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            dx = dist[x]
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dx + 1
                    parent[y] = x
                    q.append(y)
                    if y > s and (dist[y] % 4 == 3):
                        blocked = False
                        cur = parent[y]
                        while cur != s:
                            lc = leaf_nbr_cnt[cur]
                            if parent[cur] == s and s_is_leaf:
                                lc -= 1
                            if cur == parent[y] and deg[y] == 1:
                                lc -= 1
                            if lc > 0:
                                blocked = True
                                break
                            cur = parent[cur]
                        if not blocked:
                            cands.append((s, y, dist[y] + 1))
    return cands


def verify_star_broom_witness(L, k1, m1, k2, m2):
    """Build P_L with k1 copies of K_{1,m1} on u=0 and k2 copies of K_{1,m2} on v=L-1, chord=(0, L-1)."""
    edges = [(i, i + 1) for i in range(L - 1)]
    nxt = L
    for _ in range(k1):
        c = nxt
        edges.append((0, c))
        nxt += 1
        for _ in range(m1):
            edges.append((c, nxt))
            nxt += 1
    for _ in range(k2):
        c = nxt
        edges.append((L - 1, c))
        nxt += 1
        for _ in range(m2):
            edges.append((c, nxt))
            nxt += 1
    n = nxt
    mat = [[0.0] * n for _ in range(n)]
    for a, b in edges:
        mat[a][b] = 1.0
        mat[b][a] = 1.0
    e_t = graph_energy(mat)
    mat[0][L - 1] = 1.0
    mat[L - 1][0] = 1.0
    e_te = graph_energy(mat)
    return n, e_t, e_te, e_te - e_t


def m_path_val(m, y2):
    a, b = 1.0, 1.0
    if m <= 1:
        return 1.0
    for _ in range(2, m + 1):
        a, b = b, b + y2 * a
    return b


def coulson_star_broom_de(L, k1, m1, k2, m2, steps=8000):
    """Pure-Python Coulson integral for P_L + k1*K_{1,m1}(u) + k2*K_{1,m2}(v), L = 4q."""
    assert L % 4 == 0
    t_min, t_max = -15.0, 15.0
    dt = (t_max - t_min) / steps
    half_L = L // 2
    total = 0.0
    for idx in range(steps + 1):
        t = t_min + idx * dt
        y = math.exp(t)
        y2 = y * y
        mp_l = m_path_val(L, y2)
        mp_l1 = m_path_val(L - 1, y2)
        mp_l2 = m_path_val(L - 2, y2)
        delta = y2 * mp_l2 - 2.0 * (y2 ** half_L)
        r1 = k1 * y2 / (1.0 + m1 * y2)
        r2 = k2 * y2 / (1.0 + m2 * y2)
        denom = mp_l + (r1 + r2) * mp_l1 + (r1 * r2) * mp_l2
        w = 0.5 if (idx == 0 or idx == steps) else 1.0
        total += w * (2.0 / math.pi) * (1.0 / y) * math.log1p(delta / denom)
    return total * dt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=14)
    args = parser.parse_args()

    self_test()
    t0 = time.time()
    trees_by_n = generate_unlabeled_trees(args.max_n)

    a_he_seq = []
    a_alk_seq = []
    drops_seq = []
    alk_drops_seq = []
    global_l = Counter()

    print("n  | A000055 | A000602 | a_HE(n) | a_alk(n) | drop_chords | alk_drop_chords | near_zero | eig_calls | L_dist")
    print("-" * 112)

    for n in range(3, args.max_n + 1):
        trees = trees_by_n[n]
        assert len(trees) == EXPECTED_A000055[n]
        alk_total = a_he = a_alk = drops = alk_drops = near_zero = eig_calls = 0
        l_cnt = Counter()

        for edges in trees:
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            is_alk = max(deg) <= 4
            if is_alk:
                alk_total += 1
            cands = candidate_chords_thm1_thm2(n, edges, deg)
            if not cands:
                continue
            mat = [[0.0] * n for _ in range(n)]
            for u, v in edges:
                mat[u][v] = 1.0
                mat[v][u] = 1.0
            e_t = graph_energy(mat)
            eig_calls += 1
            has_drop = False
            for u, v, L in cands:
                mat[u][v] = 1.0
                mat[v][u] = 1.0
                e_te = graph_energy(mat)
                eig_calls += 1
                mat[u][v] = 0.0
                mat[v][u] = 0.0
                d = e_te - e_t
                if abs(d) <= EPS:
                    near_zero += 1
                elif d < -EPS:
                    has_drop = True
                    drops += 1
                    l_cnt[L] += 1
                    global_l[L] += 1
                    if is_alk:
                        alk_drops += 1
            if has_drop:
                a_he += 1
                if is_alk:
                    a_alk += 1

        assert alk_total == EXPECTED_A000602[n]
        assert a_he == EXPECTED_A_HE[n]
        assert a_alk == EXPECTED_A_ALK[n]
        assert drops == EXPECTED_DROPS[n]
        assert alk_drops == EXPECTED_ALK_DROPS[n]
        assert near_zero == 0

        a_he_seq.append(a_he)
        a_alk_seq.append(a_alk)
        drops_seq.append(drops)
        alk_drops_seq.append(alk_drops)
        l_str = ", ".join(f"L={k}:{v}" for k, v in sorted(l_cnt.items())) or "none"
        print(f"{n:2d} | {len(trees):7d} | {alk_total:7d} | {a_he:7d} | {a_alk:8d} | {drops:11d} | {alk_drops:15d} | {near_zero:9d} | {eig_calls:9d} | {l_str}")

    print("\nSEQUENCES (n=3..%d):" % args.max_n)
    print("a_HE:", ",".join(map(str, a_he_seq)))
    print("a_alk:", ",".join(map(str, a_alk_seq)))
    print("drop_chords:", ",".join(map(str, drops_seq)))
    print("alk_drop_chords:", ",".join(map(str, alk_drops_seq)))
    print("global_L_dist:", dict(sorted(global_l.items())))

    # Explicit L=8 witnesses via exact Householder+QL eigenvalues
    n48, et48, ete48, de48 = verify_star_broom_witness(8, 8, 2, 4, 3)
    assert n48 == 48 and de48 < -2e-4
    print(f"\nL=8 WITNESS #1 (n={n48}, P8 + 8*K_{{1,2}}(u) + 4*K_{{1,3}}(v)): E(T)={et48:.12f}, E(T+e)={ete48:.12f}, dE={de48:+.12f}")

    n50, et50, ete50, de50 = verify_star_broom_witness(8, 6, 2, 6, 3)
    assert n50 == 50 and de50 < -2e-3
    print(f"L=8 WITNESS #2 (n={n50}, P8 + 6*K_{{1,2}}(u) + 6*K_{{1,3}}(v)): E(T)={et50:.12f}, E(T+e)={ete50:.12f}, dE={de50:+.12f}")

    # Explicit L=12 witness via exact Coulson spectral integral (confirmed by LAPACK eigvalsh dE=-1.5351415e-5)
    de12_coulson = coulson_star_broom_de(12, 27, 3, 24, 4, steps=10000)
    assert de12_coulson < -1e-5
    print(f"L=12 WITNESS (n=240, P12 + 27*K_{{1,3}}(u) + 24*K_{{1,4}}(v)): Coulson dE={de12_coulson:+.12f}")

    print(f"elapsed_sec: {time.time() - t0:.3f}")
    print("ALL_CHECKS_PASSED=True")


if __name__ == "__main__":
    main()
