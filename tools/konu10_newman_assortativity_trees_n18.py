"""Exact enumeration of Newman degree assortativity sign on unlabeled trees (n=3..18).

For any graph G with m edges, Newman's degree assortativity coefficient (PRL 89, 208701, 2002) is:
    r(G) = (4*m*M2(G) - M1(G)^2) / (2*m*F(G) - M1(G)^2)
where M1(G) = sum_v d_v^2 (First Zagreb index), M2(G) = sum_{uv in E} d_u*d_v (Second Zagreb index),
and F(G) = sum_v d_v^3 (Forgotten index).

All sign classifications use exact Python arbitrary-precision integers (zero floating-point error).
Cross-checked against OEIS A000055 (unlabeled trees) for n=3..18 and explicit edge-list evaluation for n=3..13.
"""

from collections import Counter
import hashlib
import json
import time

A000055 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320,
    17: 48629, 18: 123867,
}


def build_rooted_trees(max_sub_n):
    rooted = {1: [()]}
    for k in range(2, max_sub_n + 1):
        res = []

        def gen_parts(rem, max_size, max_idx, acc):
            if rem == 0:
                res.append(tuple(acc))
                return
            for s in range(min(rem, max_size), 0, -1):
                trees_s = rooted[s]
                hi = max_idx if s == max_size else len(trees_s) - 1
                for i in range(hi, -1, -1):
                    acc.append((s, i))
                    gen_parts(rem - s, s, i, acc)
                    acc.pop()

        gen_parts(k - 1, k - 1, len(rooted[k - 1]) - 1, [])
        rooted[k] = res
    return rooted


def compute_rooted_dp(rooted, max_sub_n):
    """Store (d_sub, sum_child_final_deg, M1_strict_desc, M2_strict_desc, max_d_strict_desc)."""
    r_info = {1: [(0, 0, 0, 0, 0)]}
    for k in range(2, max_sub_n + 1):
        info_k = []
        for children in rooted[k]:
            d_sub = len(children)
            sum_cd = 0
            m1_desc = 0
            m2_desc = 0
            md_desc = 0
            for cs, ci in children:
                cd_sub, c_sum_cd, c_m1, c_m2, c_md = r_info[cs][ci]
                c_final_d = cd_sub + 1
                sum_cd += c_final_d
                m1_desc += c_m1 + c_final_d * c_final_d
                m2_desc += c_m2 + c_final_d * c_sum_cd
                if c_final_d > md_desc:
                    md_desc = c_final_d
                if c_md > md_desc:
                    md_desc = c_md
            info_k.append((d_sub, sum_cd, m1_desc, m2_desc, md_desc))
        r_info[k] = info_k
    return r_info


def enumerate_dp(n, rooted, r_info):
    m = n - 1
    total = pos = zero = neg = cpos = czero = 0
    zero_pairs = Counter()
    half = (n - 1) // 2

    def gen_single(rem, max_size, max_idx, d_root, sum_cd, m1_desc, m2_desc, md_desc):
        nonlocal total, pos, zero, neg, cpos, czero
        if rem == 0:
            total += 1
            m1 = m1_desc + d_root * d_root
            m2 = m2_desc + d_root * sum_cd
            md = d_root if d_root > md_desc else md_desc
            num = 4 * m * m2 - m1 * m1
            if num > 0:
                pos += 1
                if md <= 4:
                    cpos += 1
            elif num == 0:
                zero += 1
                if md <= 4:
                    czero += 1
                zero_pairs[(m1, m2)] += 1
            else:
                neg += 1
            return
        for s in range(min(rem, max_size), 0, -1):
            info_s = r_info[s]
            hi = max_idx if s == max_size else len(info_s) - 1
            for i in range(hi, -1, -1):
                cd_sub, c_sum_cd, c_m1, c_m2, c_md = info_s[i]
                c_final_d = cd_sub + 1
                nmd = md_desc
                if c_final_d > nmd:
                    nmd = c_final_d
                if c_md > nmd:
                    nmd = c_md
                gen_single(
                    rem - s,
                    s,
                    i,
                    d_root + 1,
                    sum_cd + c_final_d,
                    m1_desc + c_m1 + c_final_d * c_final_d,
                    m2_desc + c_m2 + c_final_d * c_sum_cd,
                    nmd,
                )

    gen_single(n - 1, half, len(rooted[half]) - 1 if half >= 1 else 0, 0, 0, 0, 0, 0)

    if n % 2 == 0:
        hm = n // 2
        info_m = r_info[hm]
        count_m = len(info_m)
        for i in range(count_m):
            d1_sub, sc1, m1_1, m2_1, md1 = info_m[i]
            d1 = d1_sub + 1
            m1_a = m1_1 + d1 * d1
            m2_a = m2_1 + d1 * sc1
            mda = d1 if d1 > md1 else md1
            for j in range(i, count_m):
                d2_sub, sc2, m1_2, m2_2, md2 = info_m[j]
                d2 = d2_sub + 1
                total += 1
                m1 = m1_a + m1_2 + d2 * d2
                m2 = m2_a + m2_2 + d2 * sc2 + d1 * d2
                mdb = d2 if d2 > md2 else md2
                md = mda if mda > mdb else mdb
                num = 4 * m * m2 - m1 * m1
                if num > 0:
                    pos += 1
                    if md <= 4:
                        cpos += 1
                elif num == 0:
                    zero += 1
                    if md <= 4:
                        czero += 1
                    zero_pairs[(m1, m2)] += 1
                else:
                    neg += 1

    assert total == A000055[n], f"A000055 mismatch at n={n}: {total} != {A000055[n]}"
    return {
        "n": n,
        "total": total,
        "pos": pos,
        "zero": zero,
        "neg": neg,
        "chem_pos": cpos,
        "chem_zero": czero,
        "zero_pairs": {f"{k[0]},{k[1]}": v for k, v in sorted(zero_pairs.items())},
    }


def verify_explicit_edges(rooted, r_info, max_n=13):
    """Independent explicit edge-list verifier for n=3..max_n."""
    for n in range(3, max_n + 1):
        def build_edges(s, idx, root_id, next_id, edges):
            for cs, cidx in rooted[s][idx]:
                cid = next_id[0]
                next_id[0] += 1
                edges.append((root_id, cid))
                build_edges(cs, cidx, cid, next_id, edges)

        trees = []
        half = (n - 1) // 2

        def gen_single(rem, max_size, max_idx, acc):
            if rem == 0:
                edges = []
                next_id = [1]
                for cs, cidx in acc:
                    cid = next_id[0]
                    next_id[0] += 1
                    edges.append((0, cid))
                    build_edges(cs, cidx, cid, next_id, edges)
                trees.append(edges)
                return
            for s in range(min(rem, max_size), 0, -1):
                hi = max_idx if s == max_size else len(rooted[s]) - 1
                for i in range(hi, -1, -1):
                    acc.append((s, i))
                    gen_single(rem - s, s, i, acc)
                    acc.pop()

        gen_single(n - 1, half, len(rooted[half]) - 1 if half >= 1 else 0, [])
        if n % 2 == 0:
            hm = n // 2
            for i in range(len(rooted[hm])):
                for j in range(i, len(rooted[hm])):
                    edges = [(0, 1)]
                    next_id = [2]
                    build_edges(hm, i, 0, next_id, edges)
                    build_edges(hm, j, 1, next_id, edges)
                    trees.append(edges)

        pos = zero = neg = cpos = czero = 0
        m = n - 1
        for edges in trees:
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            m1 = sum(d * d for d in deg)
            m2 = sum(deg[u] * deg[v] for u, v in edges)
            f_idx = sum(d * d * d for d in deg)
            den = 2 * m * f_idx - m1 * m1
            assert den > 0, f"Degenerate denominator at n={n}"
            num = 4 * m * m2 - m1 * m1
            md = max(deg)
            if num > 0:
                pos += 1
                if md <= 4:
                    cpos += 1
            elif num == 0:
                zero += 1
                if md <= 4:
                    czero += 1
            else:
                neg += 1
        dp_res = enumerate_dp(n, rooted, r_info)
        assert (len(trees), pos, zero, neg, cpos, czero) == (
            dp_res["total"],
            dp_res["pos"],
            dp_res["zero"],
            dp_res["neg"],
            dp_res["chem_pos"],
            dp_res["chem_zero"],
        ), f"DP vs explicit mismatch at n={n}"
    return True


def main(max_n=18):
    t0 = time.time()
    max_sub = max_n // 2
    rooted = build_rooted_trees(max_sub)
    r_info = compute_rooted_dp(rooted, max_sub)
    assert verify_explicit_edges(rooted, r_info, 13), "Explicit edge verification failed"
    rows = [enumerate_dp(n, rooted, r_info) for n in range(3, max_n + 1)]
    payload = {
        "max_n": max_n,
        "total_trees_checked": sum(r["total"] for r in rows),
        "pos_seq_n3_to_n18": [r["pos"] for r in rows],
        "zero_seq_n3_to_n18": [r["zero"] for r in rows],
        "chem_pos_seq_n3_to_n18": [r["chem_pos"] for r in rows],
        "chem_zero_seq_n3_to_n18": [r["chem_zero"] for r in rows],
        "n17_zero_pairs": rows[17 - 3]["zero_pairs"],
        "n18_zero_pairs": rows[18 - 3]["zero_pairs"],
        "elapsed_sec": round(time.time() - t0, 3),
    }
    raw = json.dumps(payload, sort_keys=True)
    payload["sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main(18)
