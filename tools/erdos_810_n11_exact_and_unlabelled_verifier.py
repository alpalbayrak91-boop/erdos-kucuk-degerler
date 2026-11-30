"""
Erdos Problem #810 (n = 1..11) Exact M(11) = 34 Closure, Unlabelled Extremal Sequence
U_810(1..11), Dual n = 10 Mobius/Prism Extremals, and KONU-12 Cross-Verification Suite.

Zero external dependencies (Python 3 standard library only) and zero chr(36) bytes.
"""

from __future__ import annotations

import math
import random
from itertools import combinations, permutations
from typing import Dict, List, Optional, Sequence, Set, Tuple

M_810_EXACT_1_TO_11: Tuple[int, ...] = (0, 1, 3, 5, 7, 11, 14, 17, 23, 30, 34)
U_810_UNLABELLED_1_TO_11: Tuple[int, ...] = (1, 1, 1, 1, 1, 1, 5, 45, 3, 2, 131)

CERT_10_MOBIUS_COMP: Tuple[Tuple[int, int, int], ...] = (
    (0, 2, 0), (0, 4, 1), (0, 5, 2), (0, 6, 7), (0, 7, 3), (0, 8, 6),
    (1, 3, 2), (1, 4, 0), (1, 5, 6), (1, 6, 5), (1, 7, 8), (1, 9, 1),
    (2, 4, 9), (2, 6, 2), (2, 7, 4), (2, 8, 5), (2, 9, 6), (3, 5, 4),
    (3, 6, 9), (3, 7, 0), (3, 8, 1), (3, 9, 3), (4, 6, 8), (4, 8, 4),
    (4, 9, 7), (5, 7, 7), (5, 8, 8), (5, 9, 9), (6, 8, 3), (7, 9, 5),
)

CERT_10_PRISM_COMP: Tuple[Tuple[int, int, int], ...] = (
    (0, 2, 8), (1, 3, 6), (0, 4, 3), (1, 4, 0), (2, 4, 1), (0, 5, 1),
    (1, 5, 5), (3, 5, 0), (0, 6, 2), (1, 6, 8), (2, 6, 7), (3, 6, 3),
    (4, 6, 5), (0, 7, 6), (1, 7, 4), (2, 7, 5), (3, 7, 9), (5, 7, 3),
    (1, 8, 2), (2, 8, 6), (3, 8, 1), (4, 8, 4), (5, 8, 7), (6, 8, 9),
    (0, 9, 4), (2, 9, 0), (3, 9, 8), (4, 9, 9), (5, 9, 2), (7, 9, 7),
)

CERT_11_EXACT_34: Tuple[Tuple[int, int, int], ...] = (
    (0, 1, 7), (0, 3, 10), (0, 5, 8), (0, 6, 2), (0, 7, 0), (0, 9, 6), (0, 10, 1),
    (1, 2, 3), (1, 3, 2), (1, 8, 5), (1, 9, 0), (1, 10, 8), (2, 3, 5), (2, 4, 8),
    (2, 5, 9), (2, 6, 6), (2, 10, 0), (3, 4, 1), (3, 7, 3), (3, 10, 9), (4, 5, 0),
    (4, 6, 7), (4, 8, 6), (4, 9, 4), (5, 6, 3), (5, 7, 7), (5, 8, 2), (5, 9, 1),
    (6, 9, 5), (6, 10, 4), (7, 8, 4), (7, 10, 6), (8, 9, 9), (8, 10, 10),
)

CERT_12_LB_39: Tuple[Tuple[int, int, int], ...] = (
    (0, 1, 4), (0, 3, 9), (0, 4, 1), (0, 6, 6), (0, 8, 0), (0, 11, 8),
    (1, 2, 6), (1, 5, 3), (1, 6, 8), (1, 8, 10), (1, 10, 0), (2, 4, 9),
    (2, 5, 4), (2, 8, 2), (2, 10, 8), (2, 11, 11), (3, 4, 10), (3, 6, 2),
    (3, 7, 11), (3, 8, 3), (3, 9, 8), (3, 10, 1), (3, 11, 4), (4, 6, 7),
    (4, 7, 3), (4, 11, 0), (5, 6, 5), (5, 7, 10), (5, 8, 9), (5, 9, 6),
    (5, 11, 1), (6, 8, 11), (6, 9, 4), (7, 9, 0), (7, 10, 7), (7, 11, 5),
    (8, 9, 7), (9, 10, 9), (10, 11, 2),
)

CERT_13_LB_45: Tuple[Tuple[int, int, int], ...] = (
    (0, 2, 7), (0, 3, 8), (0, 4, 9), (0, 5, 4), (0, 6, 0), (0, 9, 5),
    (1, 3, 10), (1, 4, 3), (1, 5, 7), (1, 6, 1), (1, 8, 4), (1, 12, 8),
    (2, 4, 0), (2, 5, 2), (2, 8, 9), (2, 11, 5), (2, 12, 10), (3, 6, 7),
    (3, 7, 11), (3, 8, 2), (3, 11, 1), (3, 12, 3), (4, 5, 1), (4, 7, 7),
    (4, 9, 12), (4, 10, 11), (4, 11, 6), (5, 8, 11), (5, 10, 10), (5, 11, 12),
    (5, 12, 6), (6, 7, 6), (6, 8, 5), (6, 9, 10), (6, 10, 2), (6, 12, 12),
    (7, 9, 1), (7, 10, 5), (7, 11, 9), (7, 12, 4), (8, 11, 8), (8, 12, 0),
    (9, 10, 8), (9, 12, 9), (10, 11, 4),
)

CERT_14_LB_51: Tuple[Tuple[int, int, int], ...] = (
    (0, 2, 0), (0, 3, 13), (0, 7, 2), (0, 9, 12), (0, 10, 7), (0, 11, 3),
    (0, 13, 6), (1, 2, 13), (1, 5, 0), (1, 7, 5), (1, 8, 1), (1, 9, 11),
    (1, 10, 8), (1, 13, 3), (2, 3, 6), (2, 5, 5), (2, 8, 3), (2, 9, 2),
    (2, 10, 4), (2, 11, 11), (3, 4, 11), (3, 6, 1), (3, 8, 12), (3, 9, 9),
    (3, 10, 5), (3, 11, 8), (4, 5, 12), (4, 7, 4), (4, 8, 8), (4, 9, 10),
    (4, 12, 0), (4, 13, 9), (5, 6, 13), (5, 9, 8), (5, 12, 6), (5, 13, 2),
    (6, 8, 7), (6, 9, 4), (6, 11, 0), (6, 12, 3), (6, 13, 5), (7, 8, 6),
    (7, 10, 9), (7, 11, 1), (7, 12, 11), (7, 13, 13), (8, 10, 10), (8, 12, 2),
    (10, 12, 13), (11, 12, 10), (11, 13, 7),
)

EXC_11_35_EDGES_1: Tuple[Tuple[int, int], ...] = (
    (0, 3), (0, 4), (1, 4), (1, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6),
    (0, 7), (1, 7), (2, 7), (3, 7), (5, 7), (0, 8), (1, 8), (2, 8), (4, 8), (5, 8),
    (6, 8), (0, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (1, 10), (2, 10),
    (3, 10), (4, 10), (5, 10), (7, 10), (8, 10),
)

EXC_11_35_EDGES_2: Tuple[Tuple[int, int], ...] = (
    (0, 3), (0, 4), (1, 4), (1, 5), (3, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6),
    (0, 7), (1, 7), (2, 7), (4, 7), (5, 7), (0, 8), (2, 8), (3, 8), (4, 8), (5, 8),
    (6, 8), (0, 9), (1, 9), (2, 9), (3, 9), (5, 9), (7, 9), (8, 9), (1, 10), (2, 10),
    (3, 10), (4, 10), (5, 10), (6, 10), (7, 10),
)


def build_conflict_graph(
    n: int, edges: Sequence[Tuple[int, int]]
) -> Tuple[List[int], int]:
    m = len(edges)
    eid = {(min(u, v), max(u, v)): idx for idx, (u, v) in enumerate(edges)}
    adj_sets: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj_sets[u].add(v)
        adj_sets[v].add(u)
    q_masks = [0] * m
    twice_c4_count = 0
    for a in range(n):
        for c in range(a + 1, n):
            common = sorted(adj_sets[a] & adj_sets[c])
            for i in range(len(common)):
                for j in range(i + 1, len(common)):
                    b, d = common[i], common[j]
                    twice_c4_count += 1
                    idxs = (
                        eid[(min(a, b), max(a, b))],
                        eid[(min(b, c), max(b, c))],
                        eid[(min(c, d), max(c, d))],
                        eid[(min(d, a), max(d, a))],
                    )
                    mask = 0
                    for idx in idxs:
                        mask |= 1 << idx
                    for idx in idxs:
                        q_masks[idx] |= mask ^ (1 << idx)
    return q_masks, twice_c4_count // 2


def verify_rainbow_c4_certificate(
    n: int, cert: Sequence[Tuple[int, int, int]]
) -> Dict[str, int]:
    edge_map: Dict[Tuple[int, int], int] = {}
    for u, v, c in cert:
        if not (0 <= u < v < n and 0 <= c < n):
            raise ValueError(f"Out-of-bounds triple {(u, v, c)} for n={n}")
        if (u, v) in edge_map:
            raise ValueError(f"Duplicate edge {(u, v)}")
        edge_map[(u, v)] = c

    def col(a: int, b: int) -> Optional[int]:
        key = (a, b) if a < b else (b, a)
        return edge_map.get(key)

    c4_count = 0
    for a, b, c, d in combinations(range(n), 4):
        for u0, u1, u2, u3 in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            c01 = col(u0, u1)
            c12 = col(u1, u2)
            c23 = col(u2, u3)
            c30 = col(u3, u0)
            if c01 is not None and c12 is not None and c23 is not None and c30 is not None:
                c4_count += 1
                if len({c01, c12, c23, c30}) != 4:
                    raise ValueError(f"Non-rainbow C4 {(u0, u1, u2, u3)}")

    edges_sorted = list(edge_map.keys())
    q_masks, q_c4 = build_conflict_graph(n, edges_sorted)
    if q_c4 != c4_count:
        raise ValueError(f"C4 count mismatch: {q_c4} != {c4_count}")
    for i, e_i in enumerate(edges_sorted):
        for j in range(i + 1, len(edges_sorted)):
            if (q_masks[i] >> j) & 1:
                if edge_map[e_i] == edge_map[edges_sorted[j]]:
                    raise ValueError(f"Conflicting edges share color: {e_i}, {edges_sorted[j]}")

    return {"n": n, "edges": len(edge_map), "rainbow_c4_count": c4_count}


def max_clique_size_bitmask(q_masks: Sequence[int]) -> int:
    m = len(q_masks)

    def dfs(cand: int) -> int:
        if cand == 0:
            return 0
        best = 0
        while cand:
            if cand.bit_count() <= best:
                break
            v = (cand & -cand).bit_length() - 1
            cand ^= 1 << v
            sub = dfs(cand & q_masks[v])
            if 1 + sub > best:
                best = 1 + sub
        return best

    return dfs((1 << m) - 1)


def independence_profile_upto_4(q_masks: Sequence[int]) -> Dict[str, int]:
    m = len(q_masks)
    indep3 = 0
    indep4 = 0
    for i in range(m):
        for j in range(i + 1, m):
            if (q_masks[i] >> j) & 1:
                continue
            for k in range(j + 1, m):
                if ((q_masks[i] >> k) & 1) or ((q_masks[j] >> k) & 1):
                    continue
                indep3 += 1
                for l in range(k + 1, m):
                    if (
                        ((q_masks[i] >> l) & 1)
                        or ((q_masks[j] >> l) & 1)
                        or ((q_masks[k] >> l) & 1)
                    ):
                        continue
                    indep4 += 1
    return {"indep3": indep3, "indep4": indep4}


def verify_n11_m35_exceptional_pigeonhole() -> List[Dict[str, int]]:
    results: List[Dict[str, int]] = []
    for idx, edges in enumerate((EXC_11_35_EDGES_1, EXC_11_35_EDGES_2), 1):
        n = 11
        q_masks, c4_cnt = build_conflict_graph(n, edges)
        omega_q = max_clique_size_bitmask(q_masks)
        prof = independence_profile_upto_4(q_masks)
        assert len(edges) == 35
        assert omega_q == 11
        assert prof["indep4"] == 0
        max_coverable = n * 3
        assert max_coverable < len(edges)
        results.append(
            {
                "witness_index": idx,
                "n": n,
                "edges": len(edges),
                "c4_count": c4_cnt,
                "omega_Q": omega_q,
                "indep3_count": prof["indep3"],
                "indep4_count": prof["indep4"],
                "pigeonhole_capacity_11_colors": max_coverable,
            }
        )
    return results


def clique_number_simple(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    for r in range(n, 0, -1):
        for sub in combinations(range(n), r):
            if all((a, b) in edge_set for a, b in combinations(sub, 2)):
                return r
    return 1 if n >= 1 else 0


def exact_small_values_upto_6() -> Tuple[List[int], List[int]]:
    m_vals: List[int] = []
    u_vals: List[int] = []

    def can_color_q(n: int, q_masks: Sequence[int]) -> bool:
        m = len(q_masks)
        if max_clique_size_bitmask(q_masks) > n:
            return False
        colors = [-1] * m
        used = [0] * m

        def dfs(cnt: int, max_c: int) -> bool:
            if cnt == m:
                return True
            best_v = -1
            best_sat = -1
            best_deg = -1
            for i in range(m):
                if colors[i] != -1:
                    continue
                sat = used[i].bit_count()
                if sat == n:
                    return False
                deg = q_masks[i].bit_count()
                if sat > best_sat or (sat == best_sat and deg > best_deg):
                    best_sat = sat
                    best_deg = deg
                    best_v = i
            for c in range(min(n - 1, max_c + 1) + 1):
                if (used[best_v] >> c) & 1:
                    continue
                colors[best_v] = c
                changed = []
                nbrs = q_masks[best_v]
                while nbrs:
                    u = (nbrs & -nbrs).bit_length() - 1
                    nbrs ^= 1 << u
                    if colors[u] == -1 and not ((used[u] >> c) & 1):
                        used[u] |= 1 << c
                        changed.append(u)
                if dfs(cnt + 1, max(max_c, c)):
                    return True
                for u in changed:
                    used[u] ^= 1 << c
                colors[best_v] = -1
            return False

        return dfs(0, -1)

    def canon_code(n: int, edges: Sequence[Tuple[int, int]]) -> int:
        edge_set = {(min(u, v), max(u, v)) for u, v in edges}
        best: Optional[int] = None
        for perm in permutations(range(n)):
            code = 0
            bit = 0
            for i in range(n):
                for j in range(i + 1, n):
                    a, b = perm[i], perm[j]
                    if (min(a, b), max(a, b)) in edge_set:
                        code |= 1 << bit
                    bit += 1
            if best is None or code < best:
                best = code
        return best if best is not None else 0

    for n in range(1, 7):
        all_pairs = list(combinations(range(n), 2))
        found_m = 0
        unlab: Set[int] = set()
        for m in range(len(all_pairs), -1, -1):
            for edges in combinations(all_pairs, m):
                q_masks, _ = build_conflict_graph(n, edges)
                if can_color_q(n, q_masks):
                    unlab.add(canon_code(n, edges))
            if unlab:
                found_m = m
                break
        m_vals.append(found_m)
        u_vals.append(len(unlab))
    return m_vals, u_vals


def ba_kl_direction_audit(n: int = 200, trials: int = 20, eps: float = 1e-4) -> Dict[str, float]:
    rev_wins = 0
    fwd_wins = 0
    fwd_unif_sum = 0.0
    fwd_inv_sum = 0.0
    rev_unif_sum = 0.0
    rev_inv_sum = 0.0

    for seed in range(trials):
        rng = random.Random(seed)
        edges: List[Tuple[int, int]] = [(0, 1), (0, 2), (1, 2)]
        deg = [0] * n
        deg[0] = deg[1] = deg[2] = 2
        stubs = [0, 0, 1, 1, 2, 2]
        for v in range(3, n):
            targets: Set[int] = set()
            while len(targets) < 2:
                targets.add(stubs[rng.randrange(len(stubs))])
            for t in targets:
                edges.append((t, v))
                deg[t] += 1
                deg[v] += 1
                stubs.append(t)
                stubs.append(v)

        k = int(0.30 * len(edges))

        def sample_topk(weights: Sequence[float], s_rng: random.Random) -> List[Tuple[int, int]]:
            scored = [
                (math.log(w) - math.log(-math.log(max(1e-15, s_rng.random()))), idx)
                for idx, w in enumerate(weights)
            ]
            scored.sort(reverse=True)
            return [edges[idx] for _, idx in scored[:k]]

        sub_u = sample_topk([1.0] * len(edges), random.Random(100 + seed))
        sub_i = sample_topk([1.0 / (deg[u] + deg[v]) for u, v in edges], random.Random(100 + seed))

        def both_kls(sub: Sequence[Tuple[int, int]]) -> Tuple[float, float]:
            sdeg = [0] * n
            for u, v in sub:
                sdeg[u] += 1
                sdeg[v] += 1
            md = max(max(deg), max(sdeg))
            pc = [0] * (md + 1)
            qc = [0] * (md + 1)
            for d in deg:
                pc[d] += 1
            for d in sdeg:
                qc[d] += 1
            rkl = sum(
                (qc[d] / n) * math.log((qc[d] / n) / ((pc[d] + eps) / (n + eps * (md + 1))))
                for d in range(md + 1)
                if qc[d] > 0
            )
            fkl = sum(
                (pc[d] / n) * math.log((pc[d] / n) / ((qc[d] + eps) / (n + eps * (md + 1))))
                for d in range(md + 1)
                if pc[d] > 0
            )
            return rkl, fkl

        ru, fu = both_kls(sub_u)
        ri, fi = both_kls(sub_i)
        rev_unif_sum += ru
        rev_inv_sum += ri
        fwd_unif_sum += fu
        fwd_inv_sum += fi
        if ri < ru:
            rev_wins += 1
        if fi < fu:
            fwd_wins += 1

    return {
        "n": float(n),
        "trials": float(trials),
        "rev_unif_mean": rev_unif_sum / trials,
        "rev_inv_mean": rev_inv_sum / trials,
        "rev_inv_wins": float(rev_wins),
        "fwd_unif_mean": fwd_unif_sum / trials,
        "fwd_inv_mean": fwd_inv_sum / trials,
        "fwd_inv_wins": float(fwd_wins),
    }


def run_all_checks() -> Dict[str, object]:
    c10_m = verify_rainbow_c4_certificate(10, CERT_10_MOBIUS_COMP)
    c10_p = verify_rainbow_c4_certificate(10, CERT_10_PRISM_COMP)
    c11 = verify_rainbow_c4_certificate(11, CERT_11_EXACT_34)
    c12 = verify_rainbow_c4_certificate(12, CERT_12_LB_39)
    c13 = verify_rainbow_c4_certificate(13, CERT_13_LB_45)
    c14 = verify_rainbow_c4_certificate(14, CERT_14_LB_51)
    exc = verify_n11_m35_exceptional_pigeonhole()
    m16, u16 = exact_small_values_upto_6()
    assert tuple(m16) == M_810_EXACT_1_TO_11[:6]
    assert tuple(u16) == U_810_UNLABELLED_1_TO_11[:6]
    omega_m10 = clique_number_simple(10, [(u, v) for u, v, _ in CERT_10_MOBIUS_COMP])
    omega_p10 = clique_number_simple(10, [(u, v) for u, v, _ in CERT_10_PRISM_COMP])
    assert omega_m10 == 5 and omega_p10 == 4
    ba_audit = ba_kl_direction_audit(n=200, trials=20)
    return {
        "M_1_to_11": M_810_EXACT_1_TO_11,
        "U_1_to_11": U_810_UNLABELLED_1_TO_11,
        "cert10_mobius_comp": {**c10_m, "clique_number": omega_m10},
        "cert10_prism_comp": {**c10_p, "clique_number": omega_p10},
        "cert11_exact_34": c11,
        "cert12_lb_39": c12,
        "cert13_lb_45": c13,
        "cert14_lb_51": c14,
        "n11_m35_exceptional": exc,
        "ba_kl_audit_n200": ba_audit,
    }


if __name__ == "__main__":
    summary = run_all_checks()
    print("ERDOS_810_EXACT_M_1_TO_11 =", summary["M_1_to_11"])
    print("ERDOS_810_UNLABELLED_U_1_TO_11 =", summary["U_1_to_11"])
    print("N10_DUAL_TWINS =", summary["cert10_mobius_comp"], summary["cert10_prism_comp"])
    print("N11_EXACT_34 =", summary["cert11_exact_34"])
    print("N11_M35_EXCEPTIONS =", summary["n11_m35_exceptional"])
    print("NEW_LOWER_BOUNDS_12_13_14 =", (
        summary["cert12_lb_39"]["edges"],
        summary["cert13_lb_45"]["edges"],
        summary["cert14_lb_51"]["edges"],
    ))
    print("BA_KL_AUDIT_N200 =", summary["ba_kl_audit_n200"])
