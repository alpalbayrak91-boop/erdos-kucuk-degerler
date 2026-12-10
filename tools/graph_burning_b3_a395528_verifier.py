# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN | STRAT-A93240B57C | IS-BLG-B13F29A5.

Independent dual-engine verifier and n=5..45 Multi-Bouquet Polya extension for
OEIS-50929-6A78E1-1..4 (unlabeled tree burning-number census and OEIS A395528
cross-reference remediation).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib
import shutil
import subprocess
import tempfile
import urllib.request
from typing import Dict, List, Sequence, Tuple

# A000055(1..23): total unlabeled trees on n vertices.
A000055_1_TO_23: Tuple[int, ...] = (
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
    3159, 7741, 19320, 48629, 123867, 317955, 823065, 2144505,
    5623756, 14828074,
)

# Exact T(n, 3) for n = 5..45 (41 terms: n=5..21 candidate OEIS-50929-6A78E1-1,
# n=22..23 matching Sean A. Irvine b395528.txt, n=24..45 new exact terms).
VERIFIED_B3_N5_TO_N45: Tuple[int, ...] = (
    1, 4, 9, 21, 45, 102, 220, 459, 884, 1607, 2758, 4544, 7210,
    11119, 16718, 24625, 35614, 50721, 71243, 98875, 135743, 184564,
    248743, 332575, 441407, 581914, 762375, 993018, 1286465, 1658203,
    2127229, 2716711, 3454926, 4376152, 5522028, 6942789, 8699148,
    10864035, 13525211, 16787644, 20777122,
)

# OEIS A395528 T(n, k) rows for n = 1..23 (k = 1..ceil(sqrt(n))).
A395528_ROWS_1_TO_23: Tuple[Tuple[int, ...], ...] = (
    (1,),
    (0, 1),
    (0, 1),
    (0, 2),
    (0, 2, 1),
    (0, 2, 4),
    (0, 2, 9),
    (0, 2, 21),
    (0, 2, 45),
    (0, 2, 102, 2),
    (0, 2, 220, 13),
    (0, 2, 459, 90),
    (0, 2, 884, 415),
    (0, 2, 1607, 1550),
    (0, 2, 2758, 4981),
    (0, 2, 4544, 14774),
    (0, 2, 7210, 41415, 2),
    (0, 2, 11119, 112726, 20),
    (0, 2, 16718, 300998, 237),
    (0, 2, 24625, 795849, 2589),
    (0, 2, 35614, 2085755, 23134),
    (0, 2, 50721, 5409468, 163565),
    (0, 2, 71243, 13814287, 942542),
)


def burning_number_tree_edges(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    """Exact burning number b(T) of an n-vertex tree via closed-ball bitmasks."""
    if n <= 1:
        return n
    n1 = [1 << i for i in range(n)]
    for u, v in edges:
        n1[u] |= 1 << v
        n1[v] |= 1 << u
    full = (1 << n) - 1
    # Test b <= 2: exists u1 such that |V \ B_1(u1)| <= 1
    for u1 in range(n):
        if (full & ~n1[u1]).bit_count() <= 1:
            return 2
    # Compute closed radius-2 and radius-3 balls
    n2 = [0] * n
    for v in range(n):
        m = n1[v]
        acc = m
        while m:
            lsb = m & -m
            acc |= n1[lsb.bit_length() - 1]
            m ^= lsb
        n2[v] = acc
    # Test b <= 3: exists u1, u2 such that |V \ (B_2(u1) U B_1(u2))| <= 1
    for u1 in range(n):
        rem1 = full & ~n2[u1]
        if rem1.bit_count() <= 2:
            return 3
        lsb1 = rem1 & -rem1
        a = lsb1.bit_length() - 1
        rem_wo_a = rem1 ^ lsb1
        b = (rem_wo_a & -rem_wo_a).bit_length() - 1
        cand = n1[a] | n1[b]
        while cand:
            lsb = cand & -cand
            u2 = lsb.bit_length() - 1
            cand ^= lsb
            if (rem1 & ~n1[u2]).bit_count() <= 1:
                return 3
    # Test b <= 4 (sufficient for all trees up to n = 16)
    n3 = [0] * n
    for v in range(n):
        m = n1[v]
        acc = n2[v]
        while m:
            lsb = m & -m
            acc |= n2[lsb.bit_length() - 1]
            m ^= lsb
        n3[v] = acc
    for u1 in range(n):
        rem1 = full & ~n3[u1]
        if rem1.bit_count() <= 3:
            return 4
        for u2 in range(n):
            rem2 = rem1 & ~n2[u2]
            if rem2.bit_count() <= 2:
                return 4
            lsb1 = rem2 & -rem2
            a = lsb1.bit_length() - 1
            b = ((rem2 ^ lsb1) & -(rem2 ^ lsb1)).bit_length() - 1
            cand = n1[a] | n1[b]
            while cand:
                lsb = cand & -cand
                u3 = lsb.bit_length() - 1
                cand ^= lsb
                if (rem2 & ~n1[u3]).bit_count() <= 1:
                    return 4
    return 5


def enumerate_unlabeled_trees_jordan(max_n: int) -> Dict[int, List[List[Tuple[int, int]]]]:
    """Independent pure-Python Jordan-centroid unlabeled tree generator (n = 1..max_n)."""
    # Generate rooted trees by size s in 1..max_n; each rooted tree is (size, edges, canon_id)
    rooted_by_sz: List[List[Tuple[int, List[Tuple[int, int]]]]] = [[] for _ in range(max_n + 1)]
    rooted_by_sz[1].append((0, []))
    next_id = 1

    for sz in range(2, max_n + 1):
        rem = sz - 1
        # Partition rem into child sizes <= rem, non-increasing (sz_c, id_c)
        cands: List[Tuple[int, int, List[Tuple[int, int]]]] = []
        for csz in range(rem, 0, -1):
            for cid, cedges in reversed(rooted_by_sz[csz]):
                cands.append((csz, cid, cedges))

        def dfs_root(start: int, left: int, chosen: List[Tuple[int, List[Tuple[int, int]]]]) -> None:
            nonlocal next_id
            if left == 0:
                edges: List[Tuple[int, int]] = []
                off = 1
                for csz, cedges in chosen:
                    edges.append((0, off))
                    for u, v in cedges:
                        edges.append((off + u, off + v))
                    off += csz
                rooted_by_sz[sz].append((next_id, edges))
                next_id += 1
                return
            for idx in range(start, len(cands)):
                csz, _, cedges = cands[idx]
                if csz > left:
                    continue
                chosen.append((csz, cedges))
                dfs_root(idx, left - csz, chosen)
                chosen.pop()

        dfs_root(0, rem, [])

    unrooted: Dict[int, List[List[Tuple[int, int]]]] = {1: [[]]}
    for n in range(2, max_n + 1):
        trees_n: List[List[Tuple[int, int]]] = []
        # 1) Unique centroid: every child component has size <= (n - 1) // 2
        max_comp = (n - 1) // 2
        if max_comp >= 1:
            cands_u: List[Tuple[int, int, List[Tuple[int, int]]]] = []
            for csz in range(max_comp, 0, -1):
                for cid, cedges in reversed(rooted_by_sz[csz]):
                    cands_u.append((csz, cid, cedges))

            def dfs_cent(start: int, left: int, chosen: List[Tuple[int, List[Tuple[int, int]]]]) -> None:
                if left == 0:
                    edges: List[Tuple[int, int]] = []
                    off = 1
                    for csz, cedges in chosen:
                        edges.append((0, off))
                        for u, v in cedges:
                            edges.append((off + u, off + v))
                        off += csz
                    trees_n.append(edges)
                    return
                for idx in range(start, len(cands_u)):
                    csz, _, cedges = cands_u[idx]
                    if csz > left:
                        continue
                    chosen.append((csz, cedges))
                    dfs_cent(idx, left - csz, chosen)
                    chosen.pop()

            dfs_cent(0, n - 1, [])
        # 2) Bicentroid (even n): unordered pair of rooted trees of size n // 2
        if n % 2 == 0:
            half = n // 2
            rlist = rooted_by_sz[half]
            for i in range(len(rlist)):
                _, e1 = rlist[i]
                for j in range(i, len(rlist)):
                    _, e2 = rlist[j]
                    edges = list(e1) + [(0, half)] + [(half + u, half + v) for u, v in e2]
                    trees_n.append(edges)
        unrooted[n] = trees_n
    return unrooted


def pure_python_census(max_n: int = 14) -> Dict[int, Tuple[int, ...]]:
    """Compute A395528 rows T(n, 1..ceil(sqrt(n))) in pure Python for n = 1..max_n."""
    trees_by_n = enumerate_unlabeled_trees_jordan(max_n)
    rows: Dict[int, Tuple[int, ...]] = {}
    for n in range(1, max_n + 1):
        kmax = math.isqrt(n - 1) + 1
        counts = [0] * kmax
        for edges in trees_by_n[n]:
            b = burning_number_tree_edges(n, edges)
            counts[b - 1] += 1
        rows[n] = tuple(counts)
    return rows


def verify_bouquet_invariance_small_trees(max_core_n: int = 7) -> int:
    """Verify b(G_cap) == b(G_min(cap,2)) across all core trees up to max_core_n."""
    checked = 0
    trees_by_n = enumerate_unlabeled_trees_jordan(max_core_n)
    profiles = ((0, 3), (2, 4), (3, 3), (1, 4))
    for n_core in range(2, max_core_n + 1):
        for base_edges in trees_by_n[n_core]:
            for l0, l1 in profiles:
                # Build full decorated tree with l0 leaves at vertex 0 and l1 leaves at vertex 1
                e_full = list(base_edges)
                nxt = n_core
                for _ in range(l0):
                    e_full.append((0, nxt))
                    nxt += 1
                for _ in range(l1):
                    e_full.append((1, nxt))
                    nxt += 1
                b_full = burning_number_tree_edges(nxt, e_full)

                e_min = list(base_edges)
                nxt_m = n_core
                for _ in range(min(l0, 2)):
                    e_min.append((0, nxt_m))
                    nxt_m += 1
                for _ in range(min(l1, 2)):
                    e_min.append((1, nxt_m))
                    nxt_m += 1
                b_min = burning_number_tree_edges(nxt_m, e_min)
                if b_full != b_min:
                    raise AssertionError(
                        f"Bouquet invariance violated at n_core={n_core}: {b_full} != {b_min}"
                    )
                checked += 1
    return checked


def berlekamp_massey_euler_quotient_order(terms_from_5: Sequence[int] = VERIFIED_B3_N5_TO_N45) -> int:
    """Return Berlekamp-Massey linear recurrence order of f(x) * prod_{k>=1}(1 - x^k)."""
    max_n = 4 + len(terms_from_5)
    f = [0] * (max_n + 1)
    for idx, val in enumerate(terms_from_5):
        f[5 + idx] = val
    euler = [0] * (max_n + 1)
    euler[0] = 1
    for k in range(1, max_n + 1):
        for i in range(max_n, k - 1, -1):
            euler[i] -= euler[i - k]
    g = [0] * (max_n + 1)
    for i in range(max_n + 1):
        for j in range(max_n + 1 - i):
            g[i + j] += f[i] * euler[j]

    c_poly = [Fraction(1)]
    b_poly = [Fraction(1)]
    order_l = 0
    shift_m = 1
    last_b = Fraction(1)
    for n_idx, val in enumerate(g):
        disc = Fraction(val)
        for i in range(1, order_l + 1):
            disc += c_poly[i] * g[n_idx - i]
        if disc == 0:
            shift_m += 1
        elif 2 * order_l <= n_idx:
            saved = c_poly[:]
            coef = disc / last_b
            if len(c_poly) < len(b_poly) + shift_m:
                c_poly.extend([Fraction(0)] * (len(b_poly) + shift_m - len(c_poly)))
            for i, b_val in enumerate(b_poly):
                c_poly[i + shift_m] -= coef * b_val
            order_l = n_idx + 1 - order_l
            b_poly = saved
            last_b = disc
            shift_m = 1
        else:
            coef = disc / last_b
            if len(c_poly) < len(b_poly) + shift_m:
                c_poly.extend([Fraction(0)] * (len(b_poly) + shift_m - len(c_poly)))
            for i, b_val in enumerate(b_poly):
                c_poly[i + shift_m] -= coef * b_val
            shift_m += 1
    return order_l


def run_cpp_bouquet_solver(max_n: int = 28) -> Dict[str, object]:
    """Compile and execute graph_burning_b3_bouquet_n45_solver.cpp in a temp dir."""
    cpp_src = pathlib.Path(__file__).resolve().parent / "graph_burning_b3_bouquet_n45_solver.cpp"
    compiler = shutil.which("g++")
    if compiler is None:
        raise RuntimeError("g++ compiler is required to run C++17 bouquet solver")
    with tempfile.TemporaryDirectory() as tmpd:
        bin_path = pathlib.Path(tmpd) / "burn3_bouquet_solver"
        cmd_compile = [compiler, "-O3", "-std=c++17", "-fopenmp", str(cpp_src), "-o", str(bin_path)]
        res_c = subprocess.run(cmd_compile, capture_output=True, text=True, check=False)
        if res_c.returncode != 0:
            cmd_compile = [compiler, "-O3", "-std=c++17", str(cpp_src), "-o", str(bin_path)]
            subprocess.run(cmd_compile, capture_output=True, text=True, check=True)
        res_r = subprocess.run(
            [str(bin_path), "--max-n", str(max_n), "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        return json.loads(res_r.stdout)


def check_live_oeis_zero_match(terms: Sequence[int]) -> Tuple[int, int]:
    """Query live OEIS JSON API (fail-closed on non-200 or non-JSON)."""
    q = ",".join(str(x) for x in terms)
    url = f"https://oeis.org/search?q={q}&fmt=json"
    req = urllib.request.Request(
        url,
        headers={"Accept": "application/json", "User-Agent": "AlpLab-OEIS-Verifier/1.0"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        status = resp.status
        ctype = resp.headers.get("Content-Type", "")
        if status != 200 or "json" not in ctype.lower():
            raise RuntimeError(f"Unexpected OEIS response: HTTP {status}, Content-Type={ctype}")
        payload = json.loads(resp.read().decode("utf-8"))
    if payload is None:
        return status, 0
    if isinstance(payload, list):
        return status, len(payload)
    if isinstance(payload, dict):
        results = payload.get("results")
        return status, (len(results) if isinstance(results, list) else 0)
    raise RuntimeError("Unrecognized OEIS JSON schema")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--py-max-n", type=int, default=14)
    parser.add_argument("--cpp-max-n", type=int, default=28)
    parser.add_argument("--live-oeis", action="store_true")
    args = parser.parse_args()

    py_rows = pure_python_census(args.py_max_n)
    for n, row in py_rows.items():
        assert sum(row) == A000055_1_TO_23[n - 1], f"A000055 mismatch at n={n}"
        assert row == A395528_ROWS_1_TO_23[n - 1], f"A395528 mismatch at n={n}"

    bouquet_cases = verify_bouquet_invariance_small_trees(7)
    cpp_out = run_cpp_bouquet_solver(args.cpp_max_n)
    b3_cpp = tuple(int(x) for x in cpp_out["b3_from_5"])
    expected_prefix = VERIFIED_B3_N5_TO_N45[: args.cpp_max_n - 4]
    assert b3_cpp == expected_prefix, f"C++ b3 mismatch: {b3_cpp} != {expected_prefix}"

    bm_order = berlekamp_massey_euler_quotient_order()
    report: Dict[str, object] = {
        "py_verified_n": args.py_max_n,
        "bouquet_invariance_cases": bouquet_cases,
        "cpp_verified_n": args.cpp_max_n,
        "cpp_template_count": cpp_out["template_count"],
        "bm_euler_quotient_order_n45": bm_order,
        "verified_b3_n5_to_n45": list(VERIFIED_B3_N5_TO_N45),
    }
    if args.live_oeis:
        st, cnt = check_live_oeis_zero_match(VERIFIED_B3_N5_TO_N45[:14])
        report["live_oeis_http"] = st
        report["live_oeis_matches"] = cnt
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
