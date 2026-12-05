"""Exact 2-domination (gamma_2) verifier and WOWII PR #9281 tightness auditor."""
import json
import math
from collections import Counter


def exact_gamma2_from_adj(n, adj):
    forced = 0
    for v in range(n):
        if adj[v].bit_count() <= 1:
            forced |= 1 << v
    D = forced
    while True:
        undom = 0
        for v in range(n):
            if not ((D >> v) & 1) and (adj[v] & D).bit_count() < 2:
                undom |= 1 << v
        if undom == 0:
            break
        best_u, best_sc = -1, -1
        for u in range(n):
            if not ((D >> u) & 1):
                sc = (adj[u] & undom).bit_count() + (2 if ((undom >> u) & 1) else 0)
                if sc > best_sc:
                    best_sc, best_u = sc, u
        D |= 1 << best_u
    best = [D.bit_count()]
    best_set = [D]
    nbrs = [
        sorted([u for u in range(n) if (adj[v] >> u) & 1], key=lambda x: -adj[x].bit_count())
        for v in range(n)
    ]

    def dfs(D_mask, D_size, forbidden):
        if D_size >= best[0]:
            return
        target, min_opts, target_need, target_avail = -1, 999, 0, 0
        for v in range(n):
            if (D_mask >> v) & 1:
                continue
            c = (adj[v] & D_mask).bit_count()
            if c < 2:
                need = 2 - c
                avail = adj[v] & ~D_mask & ~forbidden
                avail_cnt = avail.bit_count()
                can_self = 0 if ((forbidden >> v) & 1) else 1
                if avail_cnt < need and not can_self:
                    return
                if avail_cnt < need and can_self:
                    dfs(D_mask | (1 << v), D_size + 1, forbidden)
                    return
                opts = avail_cnt + can_self
                if opts < min_opts:
                    min_opts, target, target_need, target_avail = opts, v, need, avail
        if target == -1:
            if D_size < best[0]:
                best[0], best_set[0] = D_size, D_mask
            return
        if D_size + 1 >= best[0]:
            return
        v = target
        if not ((forbidden >> v) & 1):
            dfs(D_mask | (1 << v), D_size + 1, forbidden)
            forbidden_v = forbidden | (1 << v)
        else:
            forbidden_v = forbidden
        avail_list = [u for u in nbrs[v] if (target_avail >> u) & 1]
        if target_need == 1:
            f = forbidden_v
            for u in avail_list:
                dfs(D_mask | (1 << u), D_size + 1, f)
                f |= 1 << u
        else:
            m = len(avail_list)
            f_outer = forbidden_v
            for i in range(m):
                u1 = avail_list[i]
                f_inner = f_outer
                for j in range(i + 1, m):
                    u2 = avail_list[j]
                    if D_size + 2 < best[0]:
                        dfs(D_mask | (1 << u1) | (1 << u2), D_size + 2, f_inner)
                    f_inner |= 1 << u2
                f_outer |= 1 << u1

    dfs(forced, forced.bit_count(), 0)
    return best[0], best_set[0]


def adj_from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def build_tutte_cubic_16():
    # 1 hub (0) connected to 3 copies of 5-vertex odd component (K5 minus 2 disjoint edges + bridge)
    edges = []
    for k in range(3):
        base = 1 + 5 * k
        v0, v1, v2, v3, v4 = base, base + 1, base + 2, base + 3, base + 4
        edges.append((0, v0))
        # v0 connects to v1, v2 (deg 3); v1..v4 form K4 minus (v1,v2)? Wait: cubic 5-vertex gadget:
        # degrees inside gadget: v0=2, v1=3, v2=3, v3=3, v4=3 -> sum=14 -> 7 edges inside
        edges.extend([
            (v0, v1), (v0, v2),
            (v1, v3), (v1, v4),
            (v2, v3), (v2, v4),
            (v3, v4),
        ])
    return 16, edges


def verify_tight_witnesses():
    # Star_10
    star10 = adj_from_edges(10, [(0, i) for i in range(1, 10)])
    g2_star10, _ = exact_gamma2_from_adj(10, star10)
    # Complete_10
    k10 = adj_from_edges(10, [(i, j) for i in range(10) for j in range(i + 1, 10)])
    g2_k10, _ = exact_gamma2_from_adj(10, k10)
    # TutteCubic_16
    n_tc, e_tc = build_tutte_cubic_16()
    tc_adj = adj_from_edges(n_tc, e_tc)
    degs_tc = [a.bit_count() for a in tc_adj]
    assert all(d == 3 for d in degs_tc), degs_tc
    g2_tc, _ = exact_gamma2_from_adj(n_tc, tc_adj)
    # Tutte-Berge bound: deleting hub 0 leaves 3 odd components of size 5 -> deficiency >= 3-1 = 2 -> mu <= (16-2)/2 = 7
    out = {
        "star10_gamma2": g2_star10,
        "star10_384b_rhs": math.floor(10 - 1 / 2),
        "complete10_gamma2": g2_k10,
        "complete10_387_rhs": 10 - 9 + 1,
        "tutte_cubic_16_n": n_tc,
        "tutte_cubic_16_3regular": all(d == 3 for d in degs_tc),
        "tutte_cubic_16_gamma2": g2_tc,
        "tutte_cubic_16_mu_tutte_berge": 7,
    }
    assert g2_star10 == 9 and g2_k10 == 2 and g2_tc == 7
    return out


if __name__ == "__main__":
    print(json.dumps(verify_tight_witnesses(), indent=2))
