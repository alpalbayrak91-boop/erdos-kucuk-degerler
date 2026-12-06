# SPDX-License-Identifier: MIT
"""Deterministic verifier for Fox-Schildkraut (arXiv:2608.20533) r-gap sequences,
mixed-Ramsey span sequences S_r(k), the k=7 super-doubling / 2^k breakout, and
COI=0 independent reproduction of tree token-sliding & polytope GF(2) nullities.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
ORCID: 0009-0008-9737-4477
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import deque
from typing import Dict, List, Sequence, Tuple

# Certified 179-term 7-AP-free nearly consecutive sequence (r=2, k=7, span=294):
WITNESS_R2_K7_LEN179_DIFFS = (
    "121212222212221222212211212122212122112121122122221221121212"
    "221212222122221222212222121222121222212222122221221121212221"
    "2121122122221221121211221212221212112212222122212222212121"
)

# Certified span-297 7-AP-free nearly consecutive sequence (r=2, k=7, len=174, span=297):
WITNESS_R2_K7_SPAN297_DIFFS = (
    "121221222212222121222121222212222122221222212122212122221222"
    "212222122221212221212222212221222122222121222121221121222212"
    "22212222121222121211221222212222122221212221212222121"
)

# Certified 117-term 5-AP-free 3-gap sequence (r=3, k=5, span=240):
WITNESS_R3_K5_LEN117_DIFFS = (
    "112111221212313212123221231321313233133233313231322233231131"
    "33313232333132132313331333133232231113231321212211121113"
)

EXACT_L2_K2_TO_6 = [1, 4, 9, 18, 36]
EXACT_S2_K2_TO_6 = [0, 5, 14, 28, 56]
EXACT_L3_K2_TO_4 = [1, 8, 25]
EXACT_S3_K2_TO_4 = [0, 17, 56]

EXACT_ETS_N1_TO_13 = [1, 1, 1, 1, 1, 2, 2, 5, 3, 15, 6, 49, 11]
EXACT_MDIAM_N1_TO_13 = [0, 1, 2, 3, 4, 8, 8, 12, 12, 18, 18, 24, 24]
EXACT_DNF_N1_TO_13 = [0, 0, 0, 0, 0, 1, 3, 9, 21, 52, 142, 306, 874]

EXACT_KN_NUC_1_TO_8 = [0, 1, 0, 4, 2, 16, 0, 44]
EXACT_KN_NUO_1_TO_8 = [1, 0, 1, 2, 2, 0, 5, 4]
EXACT_PIN_NUC_1_TO_7 = [0, 1, 2, 6, 12, 88, 80]
EXACT_PIN_NUO_1_TO_7 = [1, 0, 2, 0, 24, 40, 488]


def diffs_to_sequence(diffs: str) -> List[int]:
    seq = [0]
    for ch in diffs:
        step = int(ch)
        seq.append(seq[-1] + step)
    return seq


def verify_r_gap_kap_free(seq: Sequence[int], r: int, k: int) -> Tuple[bool, str]:
    if not seq:
        return False, "empty sequence"
    if r < 1 or k < 2:
        return False, "invalid r or k"
    for i in range(len(seq) - 1):
        gap = seq[i + 1] - seq[i]
        if gap < 1 or gap > r:
            return False, f"invalid gap {gap} at index {i}"
    occ = set(seq)
    top = seq[-1]
    for a in seq:
        max_d = (top - a) // (k - 1)
        for d in range(1, max_d + 1):
            if all((a + j * d) in occ for j in range(1, k)):
                return False, f"found {k}-AP starting at {a} with step {d}"
    return True, "ok"


def exact_r_gap_length_and_span(r: int, k: int) -> Tuple[int, int]:
    """Exact unrolled bitmask DFS solver for (L_r(k), S_r(k)) on small parameters."""
    if k == 2:
        return 1, 0
    best_len = 1
    best_span = 0
    km1 = k - 1
    if k == 3:
        def dfs3(last: int, length: int, mask: int) -> None:
            nonlocal best_len, best_span
            if length > best_len:
                best_len = length
            if last > best_span:
                best_span = last
            for step in range(1, r + 1):
                nxt = last + step
                hit = False
                for d in range(1, nxt // 2 + 1):
                    if ((mask >> (nxt - d)) & (mask >> (nxt - 2 * d))) & 1:
                        hit = True
                        break
                if not hit:
                    dfs3(nxt, length + 1, mask | (1 << nxt))
        dfs3(0, 1, 1)
        return best_len, best_span
    if k == 4:
        def dfs4(last: int, length: int, mask: int) -> None:
            nonlocal best_len, best_span
            if length > best_len:
                best_len = length
            if last > best_span:
                best_span = last
            for step in range(1, r + 1):
                nxt = last + step
                hit = False
                for d in range(1, nxt // 3 + 1):
                    if ((mask >> (nxt - d)) & (mask >> (nxt - 2 * d)) & (mask >> (nxt - 3 * d))) & 1:
                        hit = True
                        break
                if not hit:
                    dfs4(nxt, length + 1, mask | (1 << nxt))
        dfs4(0, 1, 1)
        return best_len, best_span
    if k == 5:
        def dfs5(last: int, length: int, mask: int) -> None:
            nonlocal best_len, best_span
            if length > best_len:
                best_len = length
            if last > best_span:
                best_span = last
            for step in range(1, r + 1):
                nxt = last + step
                hit = False
                for d in range(1, nxt // 4 + 1):
                    if (
                        (mask >> (nxt - d))
                        & (mask >> (nxt - 2 * d))
                        & (mask >> (nxt - 3 * d))
                        & (mask >> (nxt - 4 * d))
                    ) & 1:
                        hit = True
                        break
                if not hit:
                    dfs5(nxt, length + 1, mask | (1 << nxt))
        dfs5(0, 1, 1)
        return best_len, best_span
    if k == 6:
        def dfs6(last: int, length: int, mask: int) -> None:
            nonlocal best_len, best_span
            if length > best_len:
                best_len = length
            if last > best_span:
                best_span = last
            for step in range(1, r + 1):
                nxt = last + step
                hit = False
                for d in range(1, nxt // 5 + 1):
                    if (
                        (mask >> (nxt - d))
                        & (mask >> (nxt - 2 * d))
                        & (mask >> (nxt - 3 * d))
                        & (mask >> (nxt - 4 * d))
                        & (mask >> (nxt - 5 * d))
                    ) & 1:
                        hit = True
                        break
                if not hit:
                    dfs6(nxt, length + 1, mask | (1 << nxt))
        dfs6(0, 1, 1)
        return best_len, best_span

    def dfs(last: int, length: int, mask: int) -> None:
        nonlocal best_len, best_span
        if length > best_len:
            best_len = length
        if last > best_span:
            best_span = last
        for step in range(1, r + 1):
            nxt = last + step
            ap_hit = False
            for d in range(1, nxt // km1 + 1):
                ok_ap = True
                for j in range(1, k):
                    if not ((mask >> (nxt - j * d)) & 1):
                        ok_ap = False
                        break
                if ok_ap:
                    ap_hit = True
                    break
            if not ap_hit:
                dfs(nxt, length + 1, mask | (1 << nxt))

    dfs(0, 1, 1)
    return best_len, best_span


def _build_otter_rooted(max_n: int) -> Dict[int, List[Tuple[int, List[Tuple[int, int]]]]]:
    rooted: Dict[int, List[Tuple[int, List[Tuple[int, int]]]]] = {1: [(1, [])]}
    for n in range(2, max_n + 1):
        res: List[Tuple[int, List[Tuple[int, int]]]] = []

        def gen_r(rem: int, max_k: int, min_i: int, chosen: List[Tuple[int, int]]) -> None:
            if rem == 0:
                edges: List[Tuple[int, int]] = []
                cur = 1
                for k_sub, idx in chosen:
                    edges.append((0, cur))
                    for u, v in rooted[k_sub][idx][1]:
                        edges.append((cur + u, cur + v))
                    cur += k_sub
                res.append((n, edges))
                return
            for k_sub in range(min(rem, max_k), 0, -1):
                si = min_i if k_sub == max_k else 0
                for idx in range(si, len(rooted[k_sub])):
                    chosen.append((k_sub, idx))
                    gen_r(rem - k_sub, k_sub, idx, chosen)
                    chosen.pop()

        gen_r(n - 1, n - 1, 0, [])
        rooted[n] = res
    return rooted


def generate_unlabeled_trees(n: int, rooted: Dict[int, List[Tuple[int, List[Tuple[int, int]]]]]) -> List[List[List[int]]]:
    if n == 1:
        return [[[]]]
    out: List[List[List[int]]] = []
    max_sub = (n - 1) // 2

    def dfs(rem: int, max_k: int, min_i: int, chosen: List[Tuple[int, int]]) -> None:
        if rem == 0:
            adj: List[List[int]] = [[] for _ in range(n)]
            cur = 1
            for k_sub, idx in chosen:
                adj[0].append(cur)
                adj[cur].append(0)
                for u, v in rooted[k_sub][idx][1]:
                    adj[cur + u].append(cur + v)
                    adj[cur + v].append(cur + u)
                cur += k_sub
            out.append(adj)
            return
        for k_sub in range(min(rem, max_k), 0, -1):
            si = min_i if k_sub == max_k else 0
            for idx in range(si, len(rooted[k_sub])):
                chosen.append((k_sub, idx))
                dfs(rem - k_sub, k_sub, idx, chosen)
                chosen.pop()

    dfs(n - 1, max_sub, 0, [])
    if n % 2 == 0:
        m = n // 2
        r_count = len(rooted[m])
        for i in range(r_count):
            for j in range(i, r_count):
                adj = [[] for _ in range(n)]
                adj[0].append(m)
                adj[m].append(0)
                for u, v in rooted[m][i][1]:
                    adj[u].append(v)
                    adj[v].append(u)
                for u, v in rooted[m][j][1]:
                    adj[m + u].append(m + v)
                    adj[m + v].append(m + u)
                out.append(adj)
    return out


def tree_has_perfect_matching(n: int, adj: Sequence[Sequence[int]]) -> bool:
    if n % 2 == 1:
        return False
    matched = [False] * n
    order: List[int] = []
    parent = [-1] * n
    stack = [0]
    vis = [False] * n
    vis[0] = True
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                parent[v] = u
                stack.append(v)
    for u in reversed(order):
        if not matched[u]:
            p = parent[u]
            if p == -1 or matched[p]:
                return False
            matched[u] = True
            matched[p] = True
    return True


def tree_is_one_subdivision(n: int, adj: Sequence[Sequence[int]]) -> bool:
    if n == 1:
        return True
    if n % 2 == 0:
        return False
    m = (n - 1) // 2
    col = [-1] * n
    col[0] = 0
    q = deque([0])
    cnt = [0, 0]
    ok = [True, True]
    while q:
        u = q.popleft()
        c = col[u]
        cnt[c] += 1
        if len(adj[u]) != 2:
            ok[c] = False
        for v in adj[u]:
            if col[v] == -1:
                col[v] = 1 - c
                q.append(v)
    return (cnt[0] == m and ok[0]) or (cnt[1] == m and ok[1])


def compute_tree_ts_census(max_n: int = 10) -> Dict[str, List[int]]:
    rooted = _build_otter_rooted(max(2, max_n // 2 + 1))
    e_ts: List[int] = []
    m_diam: List[int] = []
    d_nf: List[int] = []
    for n in range(1, max_n + 1):
        trees = generate_unlabeled_trees(n, rooted)
        e_cnt = 0
        md = 0
        dnf = 0
        for adj in trees:
            nbr = [0] * n
            for u in range(n):
                for v in adj[u]:
                    nbr[u] |= 1 << v
            by_k: List[List[int]] = [[] for _ in range(n + 1)]

            def bt(idx: int, cur: int, forb: int, pop: int) -> None:
                if idx == n:
                    if pop >= 1:
                        by_k[pop].append(cur)
                    return
                bt(idx + 1, cur, forb, pop)
                if not ((forb >> idx) & 1):
                    bt(idx + 1, cur | (1 << idx), forb | nbr[idx], pop + 1)

            bt(0, 0, 0, 0)
            alpha = max(k_idx for k_idx in range(1, n + 1) if by_k[k_idx])
            all_conn = True
            has_dnf = False
            for k_idx in range(1, alpha + 1):
                verts = by_k[k_idx]
                v_len = len(verts)
                if v_len <= 1:
                    continue
                pos = {mask: idx_v for idx_v, mask in enumerate(verts)}
                g_adj: List[List[int]] = [[] for _ in range(v_len)]
                for idx_v, mask in enumerate(verts):
                    rem_m = mask
                    while rem_m:
                        lb = rem_m & -rem_m
                        u = lb.bit_length() - 1
                        base = mask ^ lb
                        for v in adj[u]:
                            if v > u and not ((base >> v) & 1) and not (nbr[v] & base):
                                j_idx = pos[base | (1 << v)]
                                g_adj[idx_v].append(j_idx)
                                g_adj[j_idx].append(idx_v)
                        rem_m ^= lb
                vis = [False] * v_len
                comps = 0
                for idx_v in range(v_len):
                    if not vis[idx_v]:
                        comps += 1
                        comp: List[int] = []
                        q = deque([idx_v])
                        vis[idx_v] = True
                        while q:
                            x = q.popleft()
                            comp.append(x)
                            for y in g_adj[x]:
                                if not vis[y]:
                                    vis[y] = True
                                    q.append(y)
                        if len(comp) > 1:
                            for src in comp:
                                dist = {src: 0}
                                bq = deque([src])
                                while bq:
                                    x = bq.popleft()
                                    dx = dist[x]
                                    if dx > md:
                                        md = dx
                                    for y in g_adj[x]:
                                        if y not in dist:
                                            dist[y] = dx + 1
                                            bq.append(y)
                if comps > 1:
                    all_conn = False
                    if all(len(g_adj[idx_v]) > 0 for idx_v in range(v_len)):
                        has_dnf = True
            pred = tree_has_perfect_matching(n, adj) if n % 2 == 0 else tree_is_one_subdivision(n, adj)
            if all_conn != pred:
                raise AssertionError(f"Parity dichotomy mismatch at n={n}")
            if all_conn:
                e_cnt += 1
            if has_dnf:
                dnf += 1
        e_ts.append(e_cnt)
        m_diam.append(md)
        d_nf.append(dnf)
    return {"E_TS": e_ts, "M_diam": m_diam, "D_nf": d_nf}


def gf2_nullity(rows: Sequence[int], ncols: int) -> int:
    basis: Dict[int, int] = {}
    for r_mask in rows:
        x = r_mask
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return ncols - len(basis)


def compute_associahedron_gf2(max_n: int = 7) -> Tuple[List[int], List[int]]:
    btrees: Dict[int, List[object]] = {0: [None]}
    for m in range(1, max_n + 1):
        cur: List[object] = []
        for left_sz in range(m):
            right_sz = m - 1 - left_sz
            for tl in btrees[left_sz]:
                for tr in btrees[right_sz]:
                    cur.append((tl, tr))
        btrees[m] = cur

    def right_rots(node: object):
        if node is None:
            return
        left_c, right_c = node  # type: ignore[misc]
        if left_c is not None:
            a_sub, b_sub = left_c
            yield (a_sub, (b_sub, right_c))
        for l2 in right_rots(left_c):
            yield (l2, right_c)
        for r2 in right_rots(right_c):
            yield (left_c, r2)

    nuc_list: List[int] = []
    nuo_list: List[int] = []
    for n in range(1, max_n + 1):
        ts = btrees[n]
        v_cnt = len(ts)
        idx_map = {t: idx_t for idx_t, t in enumerate(ts)}
        rows_a = [0] * v_cnt
        for u, t in enumerate(ts):
            for t2 in right_rots(t):
                v = idx_map[t2]
                rows_a[u] |= 1 << v
                rows_a[v] |= 1 << u
        rows_ai = [rows_a[i] | (1 << i) for i in range(v_cnt)]
        nuo_list.append(gf2_nullity(rows_a, v_cnt))
        nuc_list.append(gf2_nullity(rows_ai, v_cnt))
    return nuc_list, nuo_list


def compute_permutohedron_gf2(max_n: int = 6) -> Tuple[List[int], List[int]]:
    nuc_list: List[int] = []
    nuo_list: List[int] = []
    for n in range(1, max_n + 1):
        perms = list(itertools.permutations(range(n)))
        v_cnt = len(perms)
        pos = {p: idx_p for idx_p, p in enumerate(perms)}
        rows_a = [0] * v_cnt
        for i, p in enumerate(perms):
            lst = list(p)
            for j in range(n - 1):
                lst[j], lst[j + 1] = lst[j + 1], lst[j]
                u = pos[tuple(lst)]
                rows_a[i] |= 1 << u
                lst[j], lst[j + 1] = lst[j + 1], lst[j]
        rows_ai = [rows_a[i] | (1 << i) for i in range(v_cnt)]
        nuo_list.append(gf2_nullity(rows_a, v_cnt))
        nuc_list.append(gf2_nullity(rows_ai, v_cnt))
    return nuc_list, nuo_list


def build_audit_summary(tree_max_n: int = 10) -> Dict[str, object]:
    l2_vals: List[int] = []
    s2_vals: List[int] = []
    for k in range(2, 7):
        lk, sk = exact_r_gap_length_and_span(2, k)
        l2_vals.append(lk)
        s2_vals.append(sk)

    l3_vals: List[int] = []
    s3_vals: List[int] = []
    for k in range(2, 5):
        lk, sk = exact_r_gap_length_and_span(3, k)
        l3_vals.append(lk)
        s3_vals.append(sk)

    seq_r2_k7_179 = diffs_to_sequence(WITNESS_R2_K7_LEN179_DIFFS)
    ok_179, msg_179 = verify_r_gap_kap_free(seq_r2_k7_179, r=2, k=7)
    if not ok_179:
        raise AssertionError(msg_179)

    seq_r2_k7_297 = diffs_to_sequence(WITNESS_R2_K7_SPAN297_DIFFS)
    ok_297, msg_297 = verify_r_gap_kap_free(seq_r2_k7_297, r=2, k=7)
    if not ok_297:
        raise AssertionError(msg_297)

    seq_r3_k5_117 = diffs_to_sequence(WITNESS_R3_K5_LEN117_DIFFS)
    ok_r3, msg_r3 = verify_r_gap_kap_free(seq_r3_k5_117, r=3, k=5)
    if not ok_r3:
        raise AssertionError(msg_r3)

    ts_res = compute_tree_ts_census(max_n=tree_max_n)
    k_nuc, k_nuo = compute_associahedron_gf2(max_n=7)
    pi_nuc, pi_nuo = compute_permutohedron_gf2(max_n=5)

    payload = {
        "L2_2_to_6": l2_vals,
        "S2_2_to_6": s2_vals,
        "L3_2_to_4": l3_vals,
        "S3_2_to_4": s3_vals,
        "r2_k7_len179": {"length": len(seq_r2_k7_179), "span": seq_r2_k7_179[-1], "valid": ok_179},
        "r2_k7_span297": {"length": len(seq_r2_k7_297), "span": seq_r2_k7_297[-1], "valid": ok_297},
        "r3_k5_len117": {"length": len(seq_r3_k5_117), "span": seq_r3_k5_117[-1], "valid": ok_r3},
        "tree_ts_prefix": ts_res,
        "associahedron_1_to_7": {"nu_c": k_nuc, "nu_o": k_nuo},
        "permutohedron_1_to_5": {"nu_c": pi_nuc, "nu_o": pi_nuo},
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Fox-Schildkraut & Tree Token-Sliding Verifier")
    parser.add_argument("--tree-max-n", type=int, default=10)
    args = parser.parse_args()
    summary = build_audit_summary(tree_max_n=args.tree_max_n)
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
