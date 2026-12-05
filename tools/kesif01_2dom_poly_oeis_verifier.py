"""Exact verifier for IS-KESIF-01: 2-Dominating Set Polynomial D_2(G; x),
log-concavity counterexample E_2 + 3*K_3 (|V|=11), and OEIS candidate sequences
md_2(L_n), d_2(W_n), md_2(W_n).
"""
import json


def brute_2dom_poly_and_minimal(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    coeffs = [0] * (n + 1)
    dom = []
    for S in range(1 << n):
        if all(((S >> i) & 1) or (adj[i] & S).bit_count() >= 2 for i in range(n)):
            coeffs[S.bit_count()] += 1
            dom.append(S)
    dom_set = set(dom)
    md = sum(
        1
        for S in dom
        if all((S ^ (1 << i)) not in dom_set for i in range(n) if (S >> i) & 1)
    )
    return coeffs, len(dom), md


def verify_all():
    # 1. Counterexample E_2 + 3*K_3 (|V| = 11, |E| = 27)
    e2_3k3_edges = []
    for a, b, c in [(2, 3, 4), (5, 6, 7), (8, 9, 10)]:
        e2_3k3_edges.extend([(a, b), (b, c), (a, c)])
    for u in (0, 1):
        for v in range(2, 11):
            e2_3k3_edges.append((u, v))
    coeffs, d2_ce, md2_ce = brute_2dom_poly_and_minimal(11, e2_3k3_edges)
    assert coeffs == [0, 0, 1, 9, 90, 246, 369, 315, 165, 55, 11, 1], coeffs
    assert coeffs[3] ** 2 == 81 < 90 == coeffs[2] * coeffs[4]

    # 2. Wheel W_n = C_n + K_1 (n = 3..11) brute-force + order-5 recurrence check
    w_d2, w_md2 = [], []
    for n in range(3, 12):
        edges = [(i, (i + 1) % n) for i in range(n)] + [(n, i) for i in range(n)]
        _, d2, md2 = brute_2dom_poly_and_minimal(n + 1, edges)
        w_d2.append(d2)
        w_md2.append(md2)
    assert w_d2 == [11, 18, 32, 57, 100, 178, 317, 566, 1014]
    assert w_md2 == [6, 6, 10, 8, 21, 22, 33, 42, 66]
    for i in range(5, len(w_d2)):
        assert w_d2[i] == 2 * w_d2[i - 1] + w_d2[i - 2] - w_d2[i - 3] - 2 * w_d2[i - 4] - w_d2[i - 5]

    # 3. Ladder L_n = P_n x K_2 (n = 1..7) brute-force + order-4 recurrence check
    l_d2, l_md2 = [], []
    for n in range(1, 8):
        edges = [(2 * i, 2 * i + 1) for i in range(n)]
        for i in range(n - 1):
            edges.append((2 * i, 2 * (i + 1)))
            edges.append((2 * i + 1, 2 * (i + 1) + 1))
        _, d2, md2 = brute_2dom_poly_and_minimal(2 * n, edges)
        l_d2.append(d2)
        l_md2.append(md2)
    assert l_d2 == [1, 7, 18, 55, 163, 484, 1439]
    assert l_md2 == [1, 2, 5, 8, 19, 37, 75]
    for i in range(4, len(l_d2)):
        assert l_d2[i] == 2 * l_d2[i - 1] + 3 * l_d2[i - 2] - l_d2[i - 4]

    return {
        "counterexample": "E_2 + 3*K_3",
        "n": 11,
        "edges": len(e2_3k3_edges),
        "coeffs": coeffs,
        "d2": d2_ce,
        "md2": md2_ce,
        "lc_violation_k3": coeffs[3] ** 2 - coeffs[2] * coeffs[4],
        "wheel_d2_3_to_11": w_d2,
        "wheel_md2_3_to_11": w_md2,
        "ladder_d2_1_to_7": l_d2,
        "ladder_md2_1_to_7": l_md2,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
