#!/usr/bin/env python3
"""Clean-room Carbon blind-referee verifier for OEIS-21705-EB66F1-1 and exact n=3..24 extension.

Target candidate:
  - aday_id: OEIS-21705-EB66F1-1
  - Definition: Erdos Problem #600 exact threshold e(n, 13) for n = 3..21 (offset = 3)
  - Claimed 19 terms (n = 3..21):
      [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 99, 113, 121, 136, 145, 161, 171]
  - Extended 22 exact terms proved here (n = 3..24):
      [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 99, 113, 121, 136, 145, 161, 171, 183, 199, 217]

Referee metadata:
  - Account / Model: mahmutmaho3169@gmail.com | Gemini Carbon (COI=0 vs producer alchengtang7)
  - Dependencies: Python 3.12 standard library only (deterministic, CI-safe).
"""
from __future__ import annotations

import hashlib
import json
import time
import urllib.error
import urllib.parse
import urllib.request
from itertools import combinations, combinations_with_replacement
from math import ceil, comb
from typing import Callable, Dict, List, Mapping, Optional, Sequence, Tuple

ADAY_ID = "OEIS-21705-EB66F1-1"
OFFSET = 3
R_TARGET = 13

CLAIMED_TERMS_N3_21: Tuple[int, ...] = (
    4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92,
    99, 113, 121, 136, 145, 161, 171,
)

EXTENDED_TERMS_N3_24: Tuple[int, ...] = (
    4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92,
    99, 113, 121, 136, 145, 161, 171, 183, 199, 217,
)

OEIS_JSON_API_URL = "https://oeis.org/search"
OEIS_USER_AGENT = "AlpLab-OEIS-Gate/1.0"


def canonical_terms_sha256(terms: Sequence[int]) -> str:
    norm = [int(x) for x in terms]
    payload = json.dumps(norm, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def _clique_disjoint_union_edges(sizes: Sequence[int]) -> List[Tuple[int, int]]:
    edges: List[Tuple[int, int]] = []
    cur = 0
    for sz in sizes:
        for u in range(cur, cur + sz):
            for v in range(u + 1, cur + sz):
                edges.append((u, v))
        cur += sz
    return edges


def build_extremal_complement_r13(n: int) -> List[Tuple[int, int]]:
    """Constructs an explicit extremal complement H_n on n vertices achieving m*(n, 13)."""
    if n < 3 or n > 24:
        raise ValueError(f"Unsupported n={n}; expected 3 <= n <= 24.")
    if n <= 14:
        return []
    clique_table: Dict[int, Tuple[int, ...]] = {
        15: (1, 2, 2, 2, 2, 2, 2, 2),
        16: (2, 2, 2, 2, 2, 2, 2, 2),
        17: (2, 3, 3, 3, 3, 3),
        18: (3, 3, 3, 3, 3, 3),
        19: (3, 4, 4, 4, 4),
        20: (4, 4, 4, 4, 4),
        23: (5, 6, 6, 6),
        24: (6, 6, 6, 6),
    }
    if n in clique_table:
        return _clique_disjoint_union_edges(clique_table[n])
    if n == 21:
        # K_4 on {0..3} (6 edges) + non-circulant 4-regular 17-vertex bowtie-block graph H_17 (34 edges)
        # where every non-edge shares at most 1 common neighbor => m = 40, |E(G_21)| = 170.
        h17_offset4 = [
            (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 12), (5, 15), (6, 9), (6, 14),
            (7, 8), (7, 10), (7, 13), (8, 11), (8, 18), (9, 13), (9, 14), (9, 17),
            (10, 14), (10, 15), (10, 20), (11, 15), (11, 17), (11, 18), (12, 16),
            (12, 19), (12, 20), (13, 17), (13, 19), (14, 18), (15, 17), (16, 18),
            (16, 19), (16, 20), (19, 20),
        ]
        return sorted(_clique_disjoint_union_edges((4,)) + h17_offset4)
    # n == 22: 4 disjoint K_5 blocks on {0..19} (40 edges) + K_2={20,21} joined to 1 hub per K_5 (9 edges) -> 49 edges
    edges_22 = _clique_disjoint_union_edges((5, 5, 5, 5))
    edges_22.append((20, 21))
    for hub in (0, 5, 10, 15):
        edges_22.append((hub, 20))
        edges_22.append((hub, 21))
    return sorted(edges_22)


def build_alt_n22_v4_3333_complement() -> List[Tuple[int, int]]:
    """Alternative non-isomorphic 22-vertex, 49-edge witness from V4=(3,3,3,3) + 10 degree-5 vertices."""
    return [
        (0, 1), (0, 2), (0, 14), (0, 15), (1, 2), (1, 14), (1, 15), (2, 14), (2, 15),
        (3, 4), (3, 5), (3, 16), (3, 17), (4, 5), (4, 16), (4, 17), (5, 16), (5, 17),
        (6, 7), (6, 8), (6, 18), (6, 19), (7, 8), (7, 18), (7, 19), (8, 18), (8, 19),
        (9, 10), (9, 11), (9, 20), (9, 21), (10, 11), (10, 20), (10, 21), (11, 20), (11, 21),
        (12, 13), (12, 15), (12, 17), (12, 19), (12, 20),
        (13, 14), (13, 16), (13, 18), (13, 21),
        (14, 15), (16, 17), (18, 19), (20, 21),
    ]


def verify_witness_graph_g(n: int, r: int, h_edges: Sequence[Tuple[int, int]]) -> Dict[str, int]:
    """Directly builds G = complement(H) on Fin n and verifies 1 <= t_G(uv) <= r - 1 for all edges uv of G."""
    if n < 3 or r < 2:
        raise ValueError(f"Invalid parameters n={n}, r={r}.")
    h_set = set()
    for u, v in h_edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"Invalid complement edge ({u}, {v}) for n={n}.")
        pair = (u, v) if u < v else (v, u)
        if pair in h_set:
            raise ValueError(f"Duplicate complement edge {pair}.")
        h_set.add(pair)

    full_mask = (1 << n) - 1
    g_adj = [full_mask ^ (1 << u) for u in range(n)]
    for u, v in h_set:
        g_adj[u] ^= (1 << v)
        g_adj[v] ^= (1 << u)

    g_edge_count = 0
    min_tri = n
    max_tri = 0
    for u in range(n):
        au = g_adj[u]
        for v in range(u + 1, n):
            if (au >> v) & 1:
                g_edge_count += 1
                tri = (au & g_adj[v]).bit_count()
                if tri < 1 or tri > r - 1:
                    raise ValueError(
                        f"Edge ({u}, {v}) in G_{n} lies in {tri} triangles (expected 1..{r - 1})."
                    )
                if tri < min_tri:
                    min_tri = tri
                if tri > max_tri:
                    max_tri = tri

    expected_g_edges = comb(n, 2) - len(h_set)
    if g_edge_count != expected_g_edges:
        raise ValueError(f"Edge count mismatch: got {g_edge_count}, expected {expected_g_edges}.")

    return {
        "n": n,
        "h_edges": len(h_set),
        "g_edges": g_edge_count,
        "implied_e_lower_bound": g_edge_count + 1,
        "min_triangles_per_edge": min_tri if g_edge_count > 0 else 0,
        "max_triangles_per_edge": max_tri,
    }


def ore_complement_min_edges(n: int, s: int) -> int:
    """Exact minimum edge count forced by deg_H(u) + deg_H(v) >= s on all non-edges uv of H."""
    if s <= 0:
        return 0
    half_ceil = (s + 1) // 2
    best = ceil((n * half_ceil) / 2)
    for d0 in range(0, min(half_ceil, n)):
        deg_sum_lb = (d0 + 1) * d0 + (n - 1 - d0) * (s - d0)
        cand = ceil(deg_sum_lb / 2)
        if cand < best:
            best = cand
    return best


def prove_n22_r13_m_ge_49_stdlib() -> Dict[str, int]:
    """Proves m*(22, 13) >= 49 (hence e(22, 13) <= 183) using only Python stdlib."""
    max_m = 48
    for d0 in range(0, 4):
        if ((d0 + 1) * d0 + (21 - d0) * (8 - d0) + 1) // 2 <= max_m:
            raise ValueError(f"Unexpected delta={d0} feasibility.")
    if (22 * 5 + 1) // 2 <= max_m:
        raise ValueError("Unexpected delta>=5 feasibility.")

    checked_partitions = 0
    row_nodes = 0

    for k in range(1, 5):
        for parts in combinations_with_replacement((1, 2, 3, 4, 5), k):
            n4 = sum(parts)
            if n4 < 14 or n4 > 22:
                continue
            n5 = 22 - n4
            if sum(5 - c for c in parts) > n5:
                continue
            e_touch_v4 = sum(c * (9 - c) // 2 for c in parts)
            e_v4_v5 = sum(c * (5 - c) for c in parts)
            min_e_v5 = max(0, (5 * n5 - e_v4_v5 + 1) // 2)
            max_e_v5 = max_m - e_touch_v4
            if min_e_v5 > max_e_v5 or min_e_v5 > n5 * (n5 - 1) // 2:
                continue
            checked_partitions += 1

            active_cliques = [i for i, c in enumerate(parts) if c < 5]
            choices = [-1] + active_cliques
            has_k5 = 5 in parts

            def gen_groups(idx: int, min_choice: int, cur_g: List[int]) -> bool:
                nonlocal row_nodes
                if idx == n5:
                    for i in active_cliques:
                        if cur_g.count(i) < 5 - parts[i]:
                            return False
                    block_opts = []
                    for i in active_cliques:
                        c_i = parts[i]
                        s_i = [x for x in range(n5) if cur_g[x] == i]
                        q_i = len(s_i)
                        req = 5 - c_i
                        if q_i == req:
                            fmask = 0
                            for x in s_i:
                                fmask |= (1 << x)
                            block_opts.append([([fmask] * c_i, {x: c_i for x in s_i})])
                        else:
                            sub_masks = []
                            for comb_s in combinations(s_i, req):
                                msk = 0
                                for x in comb_s:
                                    msk |= (1 << x)
                                sub_masks.append(msk)
                            full_s_mask = 0
                            for x in s_i:
                                full_s_mask |= (1 << x)
                            opts = []
                            for tup in combinations_with_replacement(sub_masks, c_i):
                                um = 0
                                for msk in tup:
                                    um |= msk
                                if um != full_s_mask:
                                    continue
                                dmap = {x: sum(1 for msk in tup if (msk >> x) & 1) for x in s_i}
                                if any(dmap[s_i[j]] > dmap[s_i[j + 1]] for j in range(q_i - 1)):
                                    continue
                                opts.append((list(tup), dmap))
                            block_opts.append(opts)

                    def search_bip(
                        b_idx: int,
                        u_v5_masks: List[Tuple[int, List[int]]],
                        deg_v4: Dict[int, int],
                    ) -> bool:
                        nonlocal row_nodes
                        if b_idx == len(active_cliques):
                            valid_row_masks: List[List[int]] = []
                            min_dv5: List[int] = []
                            for x in range(n5):
                                req_d = max(0, 5 - deg_v4[x])
                                valid_mx: List[int] = []
                                other_bits = [y for y in range(n5) if y != x]
                                for r_sz in range(req_d, n5):
                                    if has_k5 and not (8 <= 4 + deg_v4[x] + r_sz <= 19):
                                        continue
                                    for comb_y in combinations(other_bits, r_sz):
                                        mx = 0
                                        for y in comb_y:
                                            mx |= (1 << y)
                                        ok = True
                                        for i_clq, u_ms in u_v5_masks:
                                            extra = 0 if cur_g[x] == i_clq else deg_v4[x]
                                            for um in u_ms:
                                                if not ((um >> x) & 1):
                                                    usz = 4 + extra + r_sz - (mx & um).bit_count()
                                                    if not (8 <= usz <= 19):
                                                        ok = False
                                                        break
                                            if not ok:
                                                break
                                        if ok:
                                            valid_mx.append(mx)
                                if not valid_mx:
                                    return False
                                valid_row_masks.append(valid_mx)
                                min_dv5.append(min(m.bit_count() for m in valid_mx))

                            if (sum(min_dv5) + 1) // 2 > max_e_v5:
                                return False

                            chosen = [0] * n5

                            def bt_rows(x: int, sum_deg_so_far: int) -> bool:
                                nonlocal row_nodes
                                row_nodes += 1
                                if x == n5:
                                    e_v5 = sum_deg_so_far // 2
                                    return min_e_v5 <= e_v5 <= max_e_v5
                                rem_min = sum(min_dv5[x + 1 :])
                                if sum_deg_so_far + rem_min > 2 * max_e_v5:
                                    return False
                                prefix_mask = (1 << x) - 1
                                req_prefix = 0
                                for y in range(x):
                                    if (chosen[y] >> x) & 1:
                                        req_prefix |= (1 << y)
                                for mx in valid_row_masks[x]:
                                    if (mx & prefix_mask) != req_prefix:
                                        continue
                                    d_x = mx.bit_count()
                                    if sum_deg_so_far + d_x + rem_min > 2 * max_e_v5:
                                        continue
                                    ok_pair = True
                                    for y in range(x):
                                        if not ((mx >> y) & 1):
                                            v5_u = (chosen[y] | mx).bit_count()
                                            if cur_g[y] != cur_g[x] or cur_g[y] == -1:
                                                v4_u = deg_v4[y] + deg_v4[x]
                                            else:
                                                i_same = cur_g[y]
                                                _, u_ms = next(
                                                    it for it in u_v5_masks if it[0] == i_same
                                                )
                                                yx_m = (1 << y) | (1 << x)
                                                v4_u = sum(1 for um in u_ms if (um & yx_m))
                                            usz = v4_u + v5_u
                                            if not (8 <= usz <= 19):
                                                ok_pair = False
                                                break
                                    if not ok_pair:
                                        continue
                                    chosen[x] = mx
                                    if bt_rows(x + 1, sum_deg_so_far + d_x):
                                        return True
                                return False

                            return bt_rows(0, 0)

                        i_clq = active_cliques[b_idx]
                        for u_masks, dmap in block_opts[b_idx]:
                            nd = dict(deg_v4)
                            nd.update(dmap)
                            if search_bip(b_idx + 1, u_v5_masks + [(i_clq, u_masks)], nd):
                                return True
                        return False

                    return search_bip(0, [], {x: 0 for x in range(n5)})

                for ch in choices:
                    if ch < min_choice:
                        continue
                    if gen_groups(idx + 1, ch, cur_g + [ch]):
                        return True
                return False

            if gen_groups(0, -1, []):
                raise ValueError(f"Counterexample found in partition {parts} with m <= 48.")

    return {
        "max_m_tested": max_m,
        "checked_partitions": checked_partitions,
        "row_nodes": row_nodes,
        "proved_m_lower_bound": 49,
        "proved_e_22_13_upper_bound": comb(22, 2) - 49 + 1,
    }


def brute_force_exact_e_small_n(n: int, r: int) -> int:
    """Exhaustive 2^C(n,2) verification of Erdos600Prop directly from definition for small n <= 6."""
    if n < 0 or n > 6:
        raise ValueError("Brute-force check is intended for 0 <= n <= 6.")
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    m_total = len(pairs)
    max_avoiding_edges = 0
    for mask in range(1 << m_total):
        edge_count = mask.bit_count()
        if edge_count <= max_avoiding_edges:
            continue
        adj = [0] * n
        for idx, (u, v) in enumerate(pairs):
            if (mask >> idx) & 1:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
        valid = True
        for idx, (u, v) in enumerate(pairs):
            if (mask >> idx) & 1:
                tri = (adj[u] & adj[v]).bit_count()
                if tri < 1 or tri >= r:
                    valid = False
                    break
        if valid:
            max_avoiding_edges = edge_count
    return max_avoiding_edges + 1


def compute_exact_e_n_13_table(max_n: int = 24) -> List[Dict[str, int]]:
    """Computes and certifies exact e(n, 13) values for n = 3..max_n (up to 24)."""
    if max_n < 3 or max_n > 24:
        raise ValueError(f"Expected 3 <= max_n <= 24, got {max_n}.")
    rows: List[Dict[str, int]] = []
    n22_cert: Optional[Dict[str, int]] = None
    for n in range(3, max_n + 1):
        h_edges = build_extremal_complement_r13(n)
        wit = verify_witness_graph_g(n, R_TARGET, h_edges)
        lb_e = wit["implied_e_lower_bound"]

        if n <= 14:
            m_lb = 0
        elif n == 22:
            n22_cert = prove_n22_r13_m_ge_49_stdlib()
            m_lb = n22_cert["proved_m_lower_bound"]
        else:
            s = (n - 2) - (R_TARGET - 1)
            m_lb = ore_complement_min_edges(n, s)

        ub_e = comb(n, 2) - m_lb + 1
        if lb_e != ub_e:
            raise ValueError(f"Gap at n={n}: lower={lb_e}, upper={ub_e}.")

        row = {
            "n": n,
            "s": max(0, n - 14),
            "m_star": m_lb,
            "M_n_13": lb_e - 1,
            "e_n_13": lb_e,
            "min_tri": wit["min_triangles_per_edge"],
            "max_tri": wit["max_triangles_per_edge"],
        }
        if n == 22 and n22_cert is not None:
            alt_wit = verify_witness_graph_g(22, R_TARGET, build_alt_n22_v4_3333_complement())
            if alt_wit["implied_e_lower_bound"] != 183:
                raise ValueError("Alternative n=22 V4=(3,3,3,3) witness failed.")
            row["v4_checked_partitions"] = n22_cert["checked_partitions"]
            row["v4_row_nodes"] = n22_cert["row_nodes"]
        rows.append(row)
    return rows


def full_sequence_live_oeis_json_check(
    terms: Sequence[int],
    *,
    timeout_s: float = 10.0,
    fetcher: Optional[Callable[[str, float], Tuple[int, str, str]]] = None,
) -> Dict[str, object]:
    """Fail-closed OEIS JSON API check querying the full sequence (avoiding 12-term A000124 truncation)."""
    norm = [int(x) for x in terms]
    if len(norm) < 4:
        raise ValueError("At least 4 integer terms are required for OEIS JSON API lookup.")
    q_str = ",".join(str(x) for x in norm)
    url = f"{OEIS_JSON_API_URL}?q={urllib.parse.quote(q_str, safe=',')}&fmt=json"

    def _default_get(u: str, t: float) -> Tuple[int, str, str]:
        req = urllib.request.Request(
            u,
            headers={"User-Agent": OEIS_USER_AGENT, "Accept": "application/json"},
        )
        try:
            with urllib.request.urlopen(req, timeout=t) as resp:
                status = int(getattr(resp, "status", 200))
                ctype = str(resp.headers.get("Content-Type", ""))
                body = resp.read().decode("utf-8", errors="replace")
                return status, ctype, body
        except urllib.error.HTTPError as exc:
            ctype = str(exc.headers.get("Content-Type", "")) if exc.headers else ""
            return int(exc.code), ctype, ""

    get_fn = fetcher or _default_get
    try:
        status, ctype, body = get_fn(url, float(timeout_s))
    except Exception as exc:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "http_status": None,
            "sorgu_url": url,
            "neden": f"CANLI_OEIS_ERISIM_HATASI:{type(exc).__name__}",
        }

    if int(status) != 200:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_HTTP_HATASI",
        }
    if "json" not in ctype.lower():
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_CONTENT_TYPE_HATASI",
        }
    try:
        parsed = json.loads(body)
    except Exception:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_JSON_HATASI",
        }

    if parsed is None:
        records: List[Mapping[str, object]] = []
    elif isinstance(parsed, list):
        records = parsed
    elif isinstance(parsed, dict) and "results" in parsed:
        res = parsed["results"]
        if res is None:
            records = []
        elif isinstance(res, list):
            records = res
        else:
            return {
                "dogrulandi": False,
                "temiz": False,
                "eslesme_sayisi": None,
                "http_status": int(status),
                "sorgu_url": url,
                "neden": "CANLI_OEIS_SEMA_HATASI",
            }
    else:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_SEMA_HATASI",
        }

    return {
        "dogrulandi": True,
        "temiz": len(records) == 0,
        "eslesme_sayisi": len(records),
        "http_status": int(status),
        "sorgu_url": url,
        "neden": "CANLI_OEIS_TEMIZ" if len(records) == 0 else "CANLI_OEIS_ESLESME_VAR",
    }


def run_full_audit() -> Dict[str, object]:
    t0 = time.perf_counter()
    rows = compute_exact_e_n_13_table(max_n=24)
    computed_n3_21 = tuple(r["e_n_13"] for r in rows[:19])
    computed_n3_24 = tuple(r["e_n_13"] for r in rows)

    if computed_n3_21 != CLAIMED_TERMS_N3_21:
        raise ValueError(f"OEIS-21705-EB66F1-1 mismatch: {computed_n3_21} != {CLAIMED_TERMS_N3_21}")
    if computed_n3_24 != EXTENDED_TERMS_N3_24:
        raise ValueError(f"Extended n=3..24 mismatch: {computed_n3_24} != {EXTENDED_TERMS_N3_24}")

    for small_n in range(3, 7):
        bf = brute_force_exact_e_small_n(small_n, R_TARGET)
        if bf != rows[small_n - 3]["e_n_13"]:
            raise ValueError(f"Brute-force mismatch at n={small_n}: {bf}")

    elapsed_s = round(time.perf_counter() - t0, 4)
    with open(__file__, "rb") as fh:
        self_sha256 = hashlib.sha256(fh.read()).hexdigest()

    return {
        "aday_id": ADAY_ID,
        "offset": OFFSET,
        "r": R_TARGET,
        "verified_n3_21": list(computed_n3_21),
        "verified_n3_21_sha256": canonical_terms_sha256(computed_n3_21),
        "extended_n3_24": list(computed_n3_24),
        "extended_n3_24_sha256": canonical_terms_sha256(computed_n3_24),
        "script_sha256": self_sha256,
        "elapsed_seconds": elapsed_s,
        "table": rows,
    }


if __name__ == "__main__":
    print(json.dumps(run_full_audit(), indent=2))
