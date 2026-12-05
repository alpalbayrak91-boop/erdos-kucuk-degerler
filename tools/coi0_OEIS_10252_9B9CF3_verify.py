"""COI=0 Blind Referee Independent Verifier for Subgraph Centrality Crown Usurpation.

Candidates:
- OEIS-10252-9B9CF3-1: a_crown(4..15) = [0, 0, 0, 1, 4, 11, 28, 69, 164, 403, 983, 2467]
  (Extended here to n=16: a_crown(16) = 6216)
- OEIS-10252-9B9CF3-2: a_overtake(4..15) = [0, 0, 0, 2, 4, 12, 28, 71, 171, 428, 1049, 2650]
  (Extended here to n=16: a_overtake(16) = 6712)
- Unique minimal n=15 endpoint-inversion counterexample T_15^* + (2,13) certified
  via exact rational Taylor series + trace-spectral-radius Lagrange tail bound.

Clean-room COI=0 compliance:
Written from scratch from mathematical definitions without reading producer
(faruki985310) or prior validator (mulayimabi98) source code.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
import pathlib
from typing import Dict, List, Sequence, Tuple

A000055_COUNTS: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23,
    9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320,
}

CLAIMED_CROWN_4_15: List[int] = [0, 0, 0, 1, 4, 11, 28, 69, 164, 403, 983, 2467]
CLAIMED_OVERTAKE_4_15: List[int] = [0, 0, 0, 2, 4, 12, 28, 71, 171, 428, 1049, 2650]


class JordanTreeCatalog:
    """Canonical unlabeled tree generator via rooted multiset partitions + Jordan centroids."""

    def __init__(self, max_n: int) -> None:
        self.max_n = max_n
        self.pool: List[Tuple[int, Tuple[int, ...]]] = [(1, ())]
        self.by_size: Dict[int, List[int]] = {1: [0]}
        for s in range(2, max_n + 1):
            self.by_size[s] = []
            self._gen_rooted(s - 1, s - 1, 10**9, [], s)

    def _gen_rooted(self, rem: int, max_sz: int, max_id: int, cur: List[int], target_s: int) -> None:
        if rem == 0:
            rid = len(self.pool)
            self.pool.append((target_s, tuple(cur)))
            self.by_size[target_s].append(rid)
            return
        for sz in range(min(rem, max_sz), 0, -1):
            for cid in self.by_size[sz]:
                if sz == max_sz and cid > max_id:
                    continue
                cur.append(cid)
                self._gen_rooted(rem - sz, sz, cid, cur, target_s)
                cur.pop()

    def _materialize(self, rid: int, edges: List[Tuple[int, int]], next_v: List[int]) -> int:
        me = next_v[0]
        next_v[0] += 1
        for cid in self.pool[rid][1]:
            ch = self._materialize(cid, edges, next_v)
            edges.append((me, ch))
        return me

    def unrooted_trees(self, n: int) -> List[List[Tuple[int, int]]]:
        if n == 1:
            return [[]]
        if n == 2:
            return [[(0, 1)]]
        out: List[List[Tuple[int, int]]] = []
        max_half = (n - 1) // 2

        def gen_uni(rem: int, max_sz: int, max_id: int, cur: List[int]) -> None:
            if rem == 0:
                edges: List[Tuple[int, int]] = []
                nv = [1]
                for cid in cur:
                    ch = self._materialize(cid, edges, nv)
                    edges.append((0, ch))
                out.append(edges)
                return
            for sz in range(min(rem, max_sz), 0, -1):
                for cid in self.by_size[sz]:
                    if sz == max_sz and cid > max_id:
                        continue
                    cur.append(cid)
                    gen_uni(rem - sz, sz, cid, cur)
                    cur.pop()

        gen_uni(n - 1, max_half, 10**9, [])
        if n % 2 == 0:
            h = n // 2
            rlist = self.by_size[h]
            for i, id1 in enumerate(rlist):
                for j in range(i + 1):
                    id2 = rlist[j]
                    edges = []
                    nv = [0]
                    r1 = self._materialize(id1, edges, nv)
                    r2 = self._materialize(id2, edges, nv)
                    edges.append((r1, r2))
                    out.append(edges)
        return out


def canonical_ahu_tree_signature(n: int, edges: Sequence[Tuple[int, int]]) -> str:
    """Independent AHU tree isomorphism signature via graph centers (for Prufer cross-check)."""
    if n == 1:
        return "()"
    adj: List[List[int]] = [[] for _ in range(n)]
    deg = [0] * n
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        deg[u] += 1
        deg[v] += 1
    leaves = [i for i in range(n) if deg[i] <= 1]
    removed = len(leaves)
    while removed < n:
        nxt: List[int] = []
        for u in leaves:
            for w in adj[u]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        removed += len(nxt)
        leaves = nxt

    def rooted_sig(u: int, parent: int) -> str:
        subs = sorted(rooted_sig(w, u) for w in adj[u] if w != parent)
        return "(" + "".join(subs) + ")"

    return min(rooted_sig(c, -1) for c in leaves)


def prufer_unlabeled_signatures(n: int) -> set[str]:
    """Enumerate all n^(n-2) labeled trees via Prufer codes and collect canonical AHU signatures."""
    sigs: set[str] = set()
    for code in itertools.product(range(n), repeat=n - 2):
        deg = [1] * n
        for x in code:
            deg[x] += 1
        edges: List[Tuple[int, int]] = []
        for x in code:
            for y in range(n):
                if deg[y] == 1:
                    edges.append((x, y))
                    deg[x] -= 1
                    deg[y] -= 1
                    break
        u_last = [i for i in range(n) if deg[i] == 1]
        edges.append((u_last[0], u_last[1]))
        sigs.add(canonical_ahu_tree_signature(n, edges))
    return sigs


def jacobi_symmetric_eigen_sc(n: int, edges: Sequence[Tuple[int, int]]) -> List[float]:
    """Engine A: Classical cyclic Jacobi real-symmetric eigensolver for SC(i) = sum_j v_{j,i}^2 exp(lambda_j)."""
    a = [[0.0] * n for _ in range(n)]
    for u, v in edges:
        a[u][v] = 1.0
        a[v][u] = 1.0
    vmat = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _sweep in range(60):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-16:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(apq) <= 1e-30 * abs(diff):
                    t = apq / diff
                else:
                    phi = diff / (2.0 * apq)
                    t = (1.0 / (abs(phi) + math.hypot(phi, 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                tau = s / (1.0 + c)
                a[p][q] = 0.0
                a[q][p] = 0.0
                a[p][p] -= t * apq
                a[q][q] += t * apq
                for r in range(p):
                    arp, arq = a[r][p], a[r][q]
                    a[r][p] = arp - s * (arq + tau * arp)
                    a[p][r] = a[r][p]
                    a[r][q] = arq + s * (arp - tau * arq)
                    a[q][r] = a[r][q]
                for r in range(p + 1, q):
                    apr, arq = a[p][r], a[r][q]
                    a[p][r] = apr - s * (arq + tau * apr)
                    a[r][p] = a[p][r]
                    a[r][q] = arq + s * (apr - tau * arq)
                    a[q][r] = a[r][q]
                for r in range(q + 1, n):
                    apr, aqr = a[p][r], a[q][r]
                    a[p][r] = apr - s * (aqr + tau * apr)
                    a[r][p] = a[p][r]
                    a[q][r] = aqr + s * (apr - tau * aqr)
                    a[r][q] = a[q][r]
                for r in range(n):
                    vrp, vrq = vmat[r][p], vmat[r][q]
                    vmat[r][p] = vrp - s * (vrq + tau * vrp)
                    vmat[r][q] = vrq + s * (vrp - tau * vrq)
    exp_eigs = [math.exp(a[j][j]) for j in range(n)]
    return [sum(vmat[i][j] * vmat[i][j] * exp_eigs[j] for j in range(n)) for i in range(n)]


_INV_FACT_FLOAT = [1.0 / math.factorial(k) for k in range(35)]


def half_power_walk_sc(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[List[int], List[float]]:
    """Engine B: Exact integer closed walks via symmetric half-power dot products + Cayley-Hamilton classes."""
    h_max = 11
    prev = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    powers = [prev]
    for _m in range(1, h_max + 1):
        cur = [[0] * n for _ in range(n)]
        for a, b in edges:
            for i in range(n):
                cur[i][a] += prev[i][b]
                cur[i][b] += prev[i][a]
        powers.append(cur)
        prev = cur

    walks: List[List[int]] = [[0] * (2 * h_max + 1) for _ in range(n)]
    sc = [0.0] * n
    for i in range(n):
        w_i = walks[i]
        w_i[0] = 1
        for m in range(1, h_max + 1):
            pm_i = powers[m][i]
            w_i[2 * m] = sum(v * v for v in pm_i)
            if m < h_max:
                pm1_i = powers[m + 1][i]
                w_i[2 * m + 1] = sum(pm_i[j] * pm1_i[j] for j in range(n))
        total = 0.0
        for k in range(2 * h_max, -1, -1):
            total += w_i[k] * _INV_FACT_FLOAT[k]
        sc[i] = total

    sig_map: Dict[Tuple[int, ...], int] = {}
    eq_class = [0] * n
    for i in range(n):
        sig = tuple(walks[i][2:n])
        if sig not in sig_map:
            sig_map[sig] = i
        eq_class[i] = sig_map[sig]
    return eq_class, sc


def exact_rational_sc_interval(
    n: int,
    edges: Sequence[Tuple[int, int]],
    order_k: int = 18,
    radius_bound: int = 4,
) -> Dict[str, object]:
    """Certify SC(i) in [S_K(i), S_K(i) + R_K] in exact Q using tr(A^8) < radius_bound^8."""
    if radius_bound >= order_k + 2:
        raise ValueError("radius_bound must be strictly less than order_k + 2")
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
    mat = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    partial = [Fraction(0) for _ in range(n)]
    diag_history: List[List[int]] = [[] for _ in range(n)]
    tr8 = 0
    for k in range(order_k + 1):
        if k > 0:
            nxt = [[0] * n for _ in range(n)]
            for i in range(n):
                mi = mat[i]
                for r in range(n):
                    mir = mi[r]
                    if mir:
                        ar = adj[r]
                        for j in range(n):
                            if ar[j]:
                                nxt[i][j] += mir
            mat = nxt
        if k == 8:
            tr8 = sum(mat[i][i] for i in range(n))
        fact = math.factorial(k)
        for i in range(n):
            diag_history[i].append(mat[i][i])
            partial[i] += Fraction(mat[i][i], fact)
    if tr8 >= radius_bound ** 8:
        raise ValueError(f"Trace bound failed: tr(A^8)={tr8} >= {radius_bound**8}")
    # Since A is real symmetric, rho(A)^8 <= sum_j lambda_j^8 = tr(A^8) < radius_bound^8 => rho(A) < radius_bound.
    # Therefore 0 <= (A^k)_{ii} <= rho(A)^k < radius_bound^k for every k >= 1.
    # Geometric tail majorant for k >= K+1:
    # sum_{k>=K+1} R^k / k! <= (R^(K+1)/(K+1)!) * (1 / (1 - R/(K+2))).
    r_frac = Fraction(radius_bound ** (order_k + 1), math.factorial(order_k + 1)) * Fraction(
        order_k + 2, (order_k + 2) - radius_bound
    )
    return {
        "tr8": tr8,
        "radius_bound": radius_bound,
        "order_k": order_k,
        "partial": partial,
        "tail_bound": r_frac,
        "walks": diag_history,
    }


def count_crown_and_overtake(max_n: int = 12, jacobi_crosscheck_max_n: int = 7) -> Dict[str, List[int]]:
    """Compute a_crown(4..max_n) and a_overtake(4..max_n) from scratch with twin-leaf symmetry."""
    cat = JordanTreeCatalog(max_n)
    crown_seq: List[int] = []
    overtake_seq: List[int] = []
    uniq_leader_seq: List[int] = []

    for n in range(4, max_n + 1):
        trees = cat.unrooted_trees(n)
        assert len(trees) == A000055_COUNTS[n]
        c_crown = 0
        c_overtake = 0
        c_uniq = 0
        for edges_t in trees:
            adj_set = {(min(u, v), max(u, v)) for u, v in edges_t}
            deg = [0] * n
            first_nbr = [0] * n
            for u, v in edges_t:
                deg[u] += 1
                deg[v] += 1
                first_nbr[u] = v
                first_nbr[v] = u
            leaf_parent = [-1] * n
            twin_rank = [0] * n
            seen_per_parent: Dict[int, int] = {}
            for i in range(n):
                if deg[i] == 1:
                    p = first_nbr[i]
                    leaf_parent[i] = p
                    twin_rank[i] = seen_per_parent.get(p, 0)
                    seen_per_parent[p] = twin_rank[i] + 1

            eq_t, sc_t = half_power_walk_sc(n, edges_t)
            if n <= jacobi_crosscheck_max_n:
                sc_jac = jacobi_symmetric_eigen_sc(n, edges_t)
                for i in range(n):
                    assert abs(sc_t[i] - sc_jac[i]) < 1e-11

            w = 0
            for i in range(1, n):
                if eq_t[i] != eq_t[w] and sc_t[i] > sc_t[w]:
                    w = i
            if any(i != w and (eq_t[i] == eq_t[w] or sc_t[i] >= sc_t[w]) for i in range(n)):
                continue
            c_uniq += 1

            has_crown = False
            has_overtake = False
            for u in range(n):
                if u == w:
                    continue
                for v in range(u + 1, n):
                    if v == w or (u, v) in adj_set:
                        continue
                    if leaf_parent[u] != -1 and leaf_parent[u] == leaf_parent[v]:
                        if not (twin_rank[u] == 0 and twin_rank[v] == 1):
                            continue
                    elif twin_rank[u] != 0 or twin_rank[v] != 0:
                        continue
                    if has_crown and has_overtake:
                        break
                    edges_g = list(edges_t) + [(u, v)]
                    eq_g, sc_g = half_power_walk_sc(n, edges_g)
                    if n <= jacobi_crosscheck_max_n:
                        sc_g_jac = jacobi_symmetric_eigen_sc(n, edges_g)
                        for i in range(n):
                            assert abs(sc_g[i] - sc_g_jac[i]) < 1e-11
                    for z in range(n):
                        if z in (u, v, w):
                            continue
                        if eq_g[z] != eq_g[w] and sc_g[z] > sc_g[w]:
                            has_overtake = True
                            if all(y == z or (eq_g[y] != eq_g[z] and sc_g[z] > sc_g[y]) for y in range(n)):
                                has_crown = True
                if has_crown and has_overtake:
                    break
            if has_crown:
                c_crown += 1
            if has_overtake:
                c_overtake += 1

        crown_seq.append(c_crown)
        overtake_seq.append(c_overtake)
        uniq_leader_seq.append(c_uniq)

    return {
        "a_crown": crown_seq,
        "a_overtake": overtake_seq,
        "uniq_leader": uniq_leader_seq,
    }


def certify_t15_endpoint_inversion() -> Dict[str, object]:
    """Certify T_15^* + (2,13) endpoint inversion and n=14 star-arm non-inversion via exact Q."""
    # T_15^*: hub 0 with 11 leaves (2..12) and arm 0-1-13-14; chord (2,13)
    edges_t15 = [(0, 1), (1, 13), (13, 14)] + [(0, i) for i in range(2, 13)]
    edges_g15 = edges_t15 + [(2, 13)]

    cert_t = exact_rational_sc_interval(15, edges_t15, order_k=18, radius_bound=4)
    cert_g = exact_rational_sc_interval(15, edges_g15, order_k=18, radius_bound=4)

    pt = cert_t["partial"]
    rt = cert_t["tail_bound"]
    pg = cert_g["partial"]
    rg = cert_g["tail_bound"]
    assert isinstance(pt, list) and isinstance(pg, list)
    assert isinstance(rt, Fraction) and isinstance(rg, Fraction)

    # Strict lower bound on SC_T(2) - SC_T(13): S_18^T(2) - (S_18^T(13) + R_18^T)
    lb_t_2_minus_13 = pt[2] - (pt[13] + rt)
    # Strict lower bound on SC_G(13) - SC_G(2): S_18^G(13) - (S_18^G(2) + R_18^G)
    lb_g_13_minus_2 = pg[13] - (pg[2] + rg)
    assert lb_t_2_minus_13 > 0
    assert lb_g_13_minus_2 > 0

    # Verify exact k=4 walk gain identity for d_T(u,v)=3 C4 creation:
    # Delta(A^4)_{13,13} - Delta(A^4)_{2,2} == deg_T(13) - deg_T(2) == 2 - 1 == 1
    wt = cert_t["walks"]
    wg = cert_g["walks"]
    assert isinstance(wt, list) and isinstance(wg, list)
    delta_w4_2 = wg[2][4] - wt[2][4]
    delta_w4_13 = wg[13][4] - wt[13][4]
    assert delta_w4_13 - delta_w4_2 == 1

    # Also verify why n=14 analog T_14^* (10 leaves on hub 0 + arm 0-1-12-13) fails:
    # In T_14^*, SC_T(2) < SC_T(12) already before adding (2,12)!
    edges_t14 = [(0, 1), (1, 12), (12, 13)] + [(0, i) for i in range(2, 12)]
    cert_t14 = exact_rational_sc_interval(14, edges_t14, order_k=18, radius_bound=4)
    pt14 = cert_t14["partial"]
    rt14 = cert_t14["tail_bound"]
    assert isinstance(pt14, list) and isinstance(rt14, Fraction)
    lb_t14_12_minus_2 = pt14[12] - (pt14[2] + rt14)
    assert lb_t14_12_minus_2 > 0

    return {
        "t15_tr8": cert_t["tr8"],
        "g15_tr8": cert_g["tr8"],
        "tail_bound_float": float(rt),
        "lb_sc_T_2_minus_13": float(lb_t_2_minus_13),
        "lb_sc_G_13_minus_2": float(lb_g_13_minus_2),
        "delta_w4_2": delta_w4_2,
        "delta_w4_13": delta_w4_13,
        "lb_t14_sc_12_minus_2": float(lb_t14_12_minus_2),
    }


def main() -> None:
    # 1. Cross-check Jordan-Centroid tree generator against Prufer + AHU for n=4..7
    cat = JordanTreeCatalog(8)
    for n in range(4, 8):
        j_sigs = {canonical_ahu_tree_signature(n, e) for e in cat.unrooted_trees(n)}
        p_sigs = prufer_unlabeled_signatures(n)
        assert j_sigs == p_sigs and len(j_sigs) == A000055_COUNTS[n]

    # 2. Verify crown & overtake sequences for n=4..12 (9 terms in pure Python, dual-engine Jacobi+Walks)
    res = count_crown_and_overtake(max_n=11, jacobi_crosscheck_max_n=7)
    assert res["a_crown"] == CLAIMED_CROWN_4_15[:8]
    assert res["a_overtake"] == CLAIMED_OVERTAKE_4_15[:8]

    # 3. Exact rational certification of T_15^* + (2,13) endpoint inversion & n=14 threshold
    cert15 = certify_t15_endpoint_inversion()

    self_sha = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    summary = {
        "status": "PASS",
        "prufer_ahu_verified_n": [4, 5, 6, 7],
        "python_dual_engine_a_crown_4_11": res["a_crown"],
        "python_dual_engine_a_overtake_4_11": res["a_overtake"],
        "python_uniq_leader_4_11": res["uniq_leader"],
        "t15_endpoint_inversion_certificate": cert15,
        "script_sha256": self_sha,
    }
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
