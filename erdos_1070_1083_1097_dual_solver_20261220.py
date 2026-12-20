#!/usr/bin/env python3
"""Fast Dual-Engine Small-Value Solver for `IS-GUNDEM-01` (`Erdos #1070, #1083, #1097`, 2026-12-20 UTC)."""
from __future__ import annotations

import fractions
import itertools
import json
import math


def _independence_number(n_verts: int, adj_masks: list[int]) -> int:
    best = 0

    def bt(v: int, forbidden_mask: int, size: int) -> None:
        nonlocal best
        if size > best:
            best = size
        if v == n_verts or size + (n_verts - v) <= best:
            return
        if not (forbidden_mask & (1 << v)):
            bt(v + 1, forbidden_mask | adj_masks[v], size + 1)
        bt(v + 1, forbidden_mask, size)

    bt(0, 0, 0)
    return best


def build_moser_spindle_coordinates() -> list[tuple[float, float]]:
    s3 = math.sqrt(3.0)
    pts_local = [(0.0, 0.0), (0.5 * s3, 0.5), (0.5 * s3, -0.5), (s3, 0.0)]
    cos_t = 5.0 / 6.0
    sin_t = math.sqrt(11.0) / 6.0

    def rot(x: float, y: float) -> tuple[float, float]:
        return (x * cos_t - y * sin_t, x * sin_t + y * cos_t)

    return [pts_local[0], pts_local[1], pts_local[2], pts_local[3], rot(*pts_local[1]), rot(*pts_local[2]), rot(*pts_local[3])]


def unit_distance_graph_from_points(pts: list[tuple[float, float]], tol: float = 1e-9) -> tuple[list[int], int]:
    n = len(pts)
    masks = [0] * n
    edges = 0
    for i in range(n):
        xi, yi = pts[i]
        for j in range(i + 1, n):
            if abs(math.hypot(xi - pts[j][0], yi - pts[j][1]) - 1.0) <= tol:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
                edges += 1
    return masks, edges


def _enumerate_n8_alpha_le_2_k4_k23_free() -> list[list[int]]:
    quads = list(itertools.combinations(range(8), 4))
    valid_g: list[list[int]] = []
    for d0 in (2, 3):
        h_masks = [0] * 8
        for nb in range(1, d0 + 1):
            h_masks[0] |= 1 << nb
            h_masks[nb] |= 1

        def bt_v(v: int) -> None:
            if v == 8:
                if any(h_masks[u].bit_count() < 2 for u in range(8)):
                    return
                for a, b, c, d in quads:
                    m4 = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                    if ((h_masks[a] | h_masks[b] | h_masks[c]) & m4) == 0:
                        return
                full = (1 << 8) - 1
                gm = [(full ^ (1 << u)) ^ h_masks[u] for u in range(8)]
                for u in range(8):
                    for w in range(u + 1, 8):
                        if (gm[u] & gm[w]).bit_count() >= 3:
                            return
                valid_g.append(gm)
                return
            rem_after = 7 - v
            for u in range(1, v):
                if h_masks[u].bit_count() + (8 - v) < 2:
                    return
            cur_d = h_masks[v].bit_count()
            elig = [u for u in range(1, v) if h_masks[u].bit_count() < 3 and (h_masks[u] & h_masks[v]) == 0]
            for r in range(max(0, 2 - cur_d - rem_after), min(3 - cur_d, len(elig)) + 1):
                for comb in itertools.combinations(elig, r):
                    cmask = 0
                    ok = True
                    for u in comb:
                        if h_masks[u] & cmask:
                            ok = False
                            break
                        cmask |= 1 << u
                    if not ok:
                        continue
                    for u in comb:
                        h_masks[v] |= 1 << u
                        h_masks[u] |= 1 << v
                    bt_v(v + 1)
                    for u in comb:
                        h_masks[v] ^= 1 << u
                        h_masks[u] ^= 1 << v

        bt_v(1)
    return valid_g


def _prove_m8_complement_non_unit_distance(g_masks: list[int]) -> bool:
    v1 = next(v for v in range(1, 8) if (g_masks[0] >> v) & 1)
    placed: dict[int, complex] = {0: 0.0 + 0.0j, v1: 1.0 + 0.0j}

    def circle_intersections(c1: complex, c2: complex) -> list[complex]:
        diff = c2 - c1
        d = abs(diff)
        if d < 1e-8 or d > 2.0 + 1e-8:
            return []
        mid = 0.5 * (c1 + c2)
        h = math.sqrt(max(0.0, 1.0 - 0.25 * d * d))
        perp = complex(-diff.imag / d, diff.real / d)
        return [mid] if h < 1e-9 else [mid + h * perp, mid - h * perp]

    def embed_bt() -> bool:
        if len(placed) == 8:
            return True
        best_u = -1
        best_nbs: list[int] = []
        for u in range(8):
            if u not in placed:
                p_nbs = [w for w in placed if (g_masks[u] >> w) & 1]
                if len(p_nbs) > len(best_nbs):
                    best_nbs = p_nbs
                    best_u = u
        if len(best_nbs) < 2:
            raise RuntimeError("Candidate graph not 2-rigid")
        for pt in circle_intersections(placed[best_nbs[0]], placed[best_nbs[1]]):
            ok = True
            for w, pw in placed.items():
                dist = abs(pt - pw)
                if dist < 1e-6 or (((g_masks[best_u] >> w) & 1) and abs(dist - 1.0) > 1e-6):
                    ok = False
                    break
            if ok:
                placed[best_u] = pt
                if embed_bt():
                    return True
                del placed[best_u]
        return False

    return not embed_bt()


def solve_erdos_1070_small_values() -> dict:
    s3_half = 0.5 * math.sqrt(3.0)
    tri = [(0.0, 0.0), (1.0, 0.0), (0.5, s3_half)]
    pent_r = 1.0 / (2.0 * math.sin(math.pi / 5.0))
    pent = [(pent_r * math.cos(2.0 * math.pi * k / 5.0), pent_r * math.sin(2.0 * math.pi * k / 5.0)) for k in range(5)]
    moser7 = build_moser_spindle_coordinates()

    witness_coords: dict[int, list[tuple[float, float]]] = {
        1: [(0.0, 0.0)],
        2: [(0.0, 0.0), (1.0, 0.0)],
        3: tri,
        4: tri + [(5.0, 0.0)],
        5: pent,
        6: tri + [(5.0 + x, y) for x, y in tri],
        7: moser7,
        8: moser7 + [(10.0, 0.0)],
        9: moser7 + [(10.0, 0.0), (11.0, 0.0)],
        10: moser7 + [(10.0 + x, y) for x, y in tri],
    }
    upper_alphas = []
    moser_edges = 0
    for n in range(1, 11):
        masks, m_edges = unit_distance_graph_from_points(witness_coords[n])
        if n == 7:
            moser_edges = m_edges
        upper_alphas.append(_independence_number(n, masks))

    n8_candidates = _enumerate_n8_alpha_le_2_k4_k23_free()
    all_n8_refuted = all(_prove_m8_complement_non_unit_distance(gm) for gm in n8_candidates)
    if not all_n8_refuted or len(n8_candidates) == 0:
        raise RuntimeError("Unexpected n=8 unit-distance survival")

    expected = [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]
    if upper_alphas != expected:
        raise RuntimeError(f"Erdos #1070 mismatch: {upper_alphas}")
    return {
        "problem": 1070,
        "n_range": list(range(1, 11)),
        "values": upper_alphas,
        "moser_spindle_n7_edges": moser_edges,
        "n8_ramsey_k4_k23_free_labeled_candidates": len(n8_candidates),
        "n8_all_candidates_collision_refuted": all_n8_refuted,
    }


def _distinct_distances_r3(pts: list[tuple[float, float, float]], tol: float = 1e-8) -> int:
    dists: list[float] = []
    n = len(pts)
    for i in range(n):
        xi, yi, zi = pts[i]
        for j in range(i + 1, n):
            d = math.sqrt((xi - pts[j][0]) ** 2 + (yi - pts[j][1]) ** 2 + (zi - pts[j][2]) ** 2)
            if d <= tol:
                raise ValueError("Duplicate 3D points")
            if not any(abs(d - old) <= 1e-6 for old in dists):
                dists.append(d)
    return len(dists)


def _poly_trim(p: list[int]) -> list[int]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _poly_add(a: list[int], b: list[int], sign: int = 1) -> list[int]:
    m = max(len(a), len(b))
    out = [0] * m
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += sign * b[i]
    return _poly_trim(out)


def _poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return _poly_trim(out)


_PERMS4 = [
    ((0, 1, 2, 3), 1), ((0, 1, 3, 2), -1), ((0, 2, 1, 3), -1), ((0, 2, 3, 1), 1),
    ((0, 3, 1, 2), 1), ((0, 3, 2, 1), -1), ((1, 0, 2, 3), -1), ((1, 0, 3, 2), 1),
    ((1, 2, 0, 3), 1), ((1, 2, 3, 0), -1), ((1, 3, 0, 2), -1), ((1, 3, 2, 0), 1),
    ((2, 0, 1, 3), 1), ((2, 0, 3, 1), -1), ((2, 1, 0, 3), -1), ((2, 1, 3, 0), 1),
    ((2, 3, 0, 1), 1), ((2, 3, 1, 0), -1), ((3, 0, 1, 2), -1), ((3, 0, 2, 1), 1),
    ((3, 1, 0, 2), 1), ((3, 1, 2, 0), -1), ((3, 2, 0, 1), -1), ((3, 2, 1, 0), 1),
]


def _cayley_menger_det5_poly(d2_mat5: list[list[int]]) -> list[int]:
    def d_poly(i: int, j: int) -> list[int]:
        return [0] if i == j else ([1] if d2_mat5[i][j] == 1 else [0, 1])

    g4 = [
        [
            _poly_add(_poly_add(d_poly(0, u + 1), d_poly(0, v + 1), 1), d_poly(u + 1, v + 1), -1)
            for v in range(4)
        ]
        for u in range(4)
    ]
    det_p = [0]
    for p, sgn in _PERMS4:
        term = _poly_mul(_poly_mul(g4[0][p[0]], g4[1][p[1]]), _poly_mul(g4[2][p[2]], g4[3][p[3]]))
        det_p = _poly_add(det_p, term, sgn)
    return det_p


def _real_roots_pos_ne_1(poly_int: list[int]) -> list[float]:
    coeffs = [float(c) for c in poly_int]
    while len(coeffs) > 1 and abs(coeffs[-1]) < 1e-12:
        coeffs.pop()
    while len(coeffs) > 1 and abs(sum(coeffs)) < 1e-9:
        new_c = [0.0] * (len(coeffs) - 1)
        acc = coeffs[-1]
        new_c[-1] = acc
        for k in range(len(coeffs) - 2, 0, -1):
            acc = coeffs[k] + acc
            new_c[k - 1] = acc
        coeffs = new_c
    if len(coeffs) <= 1:
        return []
    if len(coeffs) == 2:
        r = -coeffs[0] / coeffs[1]
        return [r] if r > 1e-7 and abs(r - 1.0) > 1e-6 else []
    if len(coeffs) == 3:
        c0, c1, c2 = coeffs
        disc = c1 * c1 - 4.0 * c2 * c0
        if disc < -1e-11:
            return []
        sd = math.sqrt(max(0.0, disc))
        return [r for r in ((-c1 - sd) / (2.0 * c2), (-c1 + sd) / (2.0 * c2)) if r > 1e-7 and abs(r - 1.0) > 1e-6]

    def eval_p(x: float) -> float:
        s = 0.0
        for c in reversed(coeffs):
            s = s * x + c
        return s

    roots_found: list[float] = []
    prev_x = 1e-5
    prev_y = eval_p(prev_x)
    for step in range(1, 801):
        gx = step * 0.02
        gy = eval_p(gx)
        if abs(gy) < 1e-11 or prev_y * gy <= 0.0:
            lo, hi = prev_x, gx
            py = prev_y
            for _ in range(45):
                mid = 0.5 * (lo + hi)
                ym = eval_p(mid)
                if py * ym <= 0.0:
                    hi = mid
                else:
                    lo = mid
                    py = ym
            rt = 0.5 * (lo + hi)
            if rt > 1e-6 and abs(rt - 1.0) > 1e-5 and not any(abs(rt - old) < 1e-4 for old in roots_found):
                roots_found.append(rt)
        prev_x, prev_y = gx, gy
    return roots_found


def _is_psd_rank_le_3(d2_mat: list[list[int]], r_val: float) -> bool:
    m = len(d2_mat) - 1
    a = [[0.0] * m for _ in range(m)]
    for i in range(m):
        d0i = 1.0 if d2_mat[0][i + 1] == 1 else r_val
        for j in range(m):
            d0j = 1.0 if d2_mat[0][j + 1] == 1 else r_val
            dij = 0.0 if i == j else (1.0 if d2_mat[i + 1][j + 1] == 1 else r_val)
            a[i][j] = 0.5 * (d0i + d0j - dij)

    used = [False] * m
    rank = 0
    for _ in range(m):
        best_i = -1
        best_d = -1e30
        for i in range(m):
            if not used[i]:
                if a[i][i] < -1e-6:
                    return False
                if a[i][i] > best_d:
                    best_d = a[i][i]
                    best_i = i
        if best_i < 0:
            break
        if best_d <= 1e-6:
            for i in range(m):
                if not used[i]:
                    for j in range(m):
                        if not used[j] and abs(a[i][j]) > 1e-5:
                            return False
            break
        rank += 1
        if rank > 3:
            return False
        used[best_i] = True
        for i in range(m):
            if not used[i]:
                factor = a[i][best_i] / best_d
                for j in range(m):
                    if not used[j]:
                        a[i][j] -= factor * a[best_i][j]
    return True


def prove_no_7point_2distance_set_in_r3() -> dict:
    seen5: set[int] = set()
    valid5: list[tuple[list[list[int]], float]] = []
    perms5 = list(itertools.permutations(range(5)))
    pair_list5 = [(a, b) for a in range(5) for b in range(a + 1, 5)]

    for mask in range(1 << 10):
        adj_bits = [[0] * 5 for _ in range(5)]
        for bit, (i, j) in enumerate(pair_list5):
            c = 2 if ((mask >> bit) & 1) else 1
            adj_bits[i][j] = adj_bits[j][i] = c
        canon = min(
            sum((1 if adj_bits[p[i]][p[j]] == 2 else 0) << idx for idx, (i, j) in enumerate(pair_list5))
            for p in perms5
        )
        if canon in seen5:
            continue
        seen5.add(canon)
        poly = _cayley_menger_det5_poly(adj_bits)
        for rt in _real_roots_pos_ne_1(poly):
            if _is_psd_rank_le_3(adj_bits, rt):
                valid5.append((adj_bits, rt))

    valid6_count = 0
    valid7_count = 0
    for mat5, rt in valid5:
        ext_vecs: list[tuple[int, ...]] = []
        for v6 in itertools.product((1, 2), repeat=5):
            mat6 = [row[:] + [v6[i]] for i, row in enumerate(mat5)] + [list(v6) + [0]]
            if _is_psd_rank_le_3(mat6, rt):
                valid6_count += 1
                ext_vecs.append(v6)
        k_ext = len(ext_vecs)
        for a_idx in range(k_ext):
            v6 = ext_vecs[a_idx]
            for b_idx in range(a_idx, k_ext):
                v7 = ext_vecs[b_idx]
                for d67 in (1, 2):
                    mat7 = [row[:] + [v6[i], v7[i]] for i, row in enumerate(mat5)] + [
                        list(v6) + [0, d67],
                        list(v7) + [d67, 0],
                    ]
                    if _is_psd_rank_le_3(mat7, rt):
                        valid7_count += 1
    return {
        "nonisomorphic_5pt_graphs": len(seen5),
        "realizable_5pt_pairs": len(valid5),
        "realizable_6pt_extensions": valid6_count,
        "realizable_7pt_extensions": valid7_count,
    }


def solve_erdos_1083_small_values() -> dict:
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    tet4 = [(1.0, 1.0, 1.0), (1.0, -1.0, -1.0), (-1.0, 1.0, -1.0), (-1.0, -1.0, 1.0)]
    bipyramid5 = [
        (0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (0.5, 0.5 * math.sqrt(3.0), 0.0),
        (0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)),
        (0.5, math.sqrt(3.0) / 6.0, -math.sqrt(2.0 / 3.0)),
    ]
    octa6 = [(1.0, 0.0, 0.0), (-1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, -1.0, 0.0), (0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
    icosa12 = [
        (0.0, 1.0, phi), (0.0, 1.0, -phi), (0.0, -1.0, phi), (0.0, -1.0, -phi),
        (1.0, phi, 0.0), (1.0, -phi, 0.0), (-1.0, phi, 0.0), (-1.0, -phi, 0.0),
        (phi, 0.0, 1.0), (phi, 0.0, -1.0), (-phi, 0.0, 1.0), (-phi, 0.0, -1.0),
    ]
    witnesses_3d: dict[int, list[tuple[float, float, float]]] = {
        1: [(0.0, 0.0, 0.0)],
        2: tet4[:2],
        3: tet4[:3],
        4: tet4,
        5: bipyramid5,
        6: octa6,
        **{n: icosa12[:n] for n in range(7, 13)},
        13: [(0.0, 0.0, 0.0)] + icosa12,
    }
    upper_dists = [0] + [_distinct_distances_r3(witnesses_3d[n]) for n in range(2, 14)]
    cm_proof = prove_no_7point_2distance_set_in_r3()
    if cm_proof["realizable_7pt_extensions"] != 0 or cm_proof["realizable_6pt_extensions"] == 0:
        raise RuntimeError(f"Unexpected R^3 2-distance extension: {cm_proof}")
    expected = [0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4]
    if upper_dists != expected:
        raise RuntimeError(f"Erdos #1083 mismatch: {upper_dists}")
    return {
        "problem": 1083,
        "n_range": list(range(1, 14)),
        "values": upper_dists,
        "einhorn_schoenberg_cayley_menger_proof": cm_proof,
    }


def count_distinct_pos_3ap_diffs(arr: list[int]) -> int:
    s = set(arr)
    if len(s) != len(arr):
        raise ValueError("Duplicate elements")
    ordered = sorted(s)
    diffs: set[int] = set()
    n = len(ordered)
    for i in range(n):
        for j in range(i + 1, n):
            d = ordered[j] - ordered[i]
            if (ordered[j] + d) in s:
                diffs.add(d)
    return len(diffs)


def _exact_rational_3ap_max_diffs(n: int) -> int:
    if n <= 2:
        return 0
    mid_cap = [min(j, n - 1 - j) for j in range(n)]
    init_rows = [
        (0, 1, tuple([1 if c == 0 else 0 for c in range(n)] + [0])),
        (n - 1, 1, tuple([1 if c == n - 1 else 0 for c in range(n)] + [1])),
    ]
    primes = (2, 3, 5, 7, 11, 13, 17)

    def reduce_vec(v: list[int]) -> tuple[int, tuple[int, ...]]:
        g = 0
        for x in v:
            if x:
                g = math.gcd(g, abs(x))
                if g == 1:
                    break
        if g > 1:
            v = [x // g for x in v]
        return g, tuple(v)

    def add_eq(rows: list[tuple[int, int, tuple[int, ...]]], i: int, j: int, k: int):
        cur = [0] * (n + 1)
        cur[i], cur[j], cur[k] = 1, -2, 1
        for piv, den, r in rows:
            fv = cur[piv]
            if fv != 0:
                for c in range(n + 1):
                    cur[c] = den * cur[c] - fv * r[c]
                _, cur_t = reduce_vec(cur)
                cur = list(cur_t)
        piv_new = -1
        for c in range(n):
            if cur[c] != 0:
                piv_new = c
                break
        if piv_new == -1:
            return (rows, False) if cur[n] == 0 else (None, False)
        if cur[piv_new] < 0:
            cur = [-x for x in cur]
        _, cur_t = reduce_vec(cur)
        den_new = cur_t[piv_new]
        new_rows = []
        for piv, den, r in rows:
            fv = r[piv_new]
            if fv != 0:
                nr = [den_new * r[c] - fv * cur_t[c] for c in range(n + 1)]
                if nr[piv] < 0:
                    nr = [-x for x in nr]
                _, nr_t = reduce_vec(nr)
                new_rows.append((piv, nr_t[piv], nr_t))
            else:
                new_rows.append((piv, den, r))
        new_rows.append((piv_new, den_new, cur_t))
        new_rows.sort(key=lambda item: item[0])
        return new_rows, True

    def quick_order_ok(rows: list[tuple[int, int, tuple[int, ...]]]) -> bool:
        piv_map = {piv: (den, r) for piv, den, r in rows}
        free_cols = [c for c in range(n) if c not in piv_map]
        if not free_cols:
            return all(piv_map[c][1][n] * piv_map[c + 1][0] < piv_map[c + 1][1][n] * piv_map[c][0] for c in range(n - 1))
        for c in range(n - 1):
            d0, r0 = piv_map.get(c, (1, None))
            d1, r1 = piv_map.get(c + 1, (1, None))
            same_free = True
            for fc in free_cols:
                num0 = d0 if c == fc else (-r0[fc] if r0 is not None else 0)
                num1 = d1 if c + 1 == fc else (-r1[fc] if r1 is not None else 0)
                if num0 * d1 != num1 * d0:
                    same_free = False
                    break
            if same_free:
                b0 = r0[n] if r0 is not None else 0
                b1 = r1[n] if r1 is not None else 0
                if b1 * d0 <= b0 * d1:
                    return False
        for c in range(1, n - 1):
            if c in piv_map:
                den, r = piv_map[c]
                if all(r[fc] == 0 for fc in free_cols):
                    if r[n] <= 0 or r[n] >= den:
                        return False
        return True

    def witness_q(rows: list[tuple[int, int, tuple[int, ...]]]) -> list[fractions.Fraction] | None:
        f0, f1 = fractions.Fraction(0), fractions.Fraction(1)
        piv_map = {piv: (den, r) for piv, den, r in rows}
        if len(piv_map) == n:
            vals = [fractions.Fraction(piv_map[c][1][n], piv_map[c][0]) for c in range(n)]
            return vals if all(vals[c] < vals[c + 1] for c in range(n - 1)) else None
        free_cols = [c for c in range(n) if c not in piv_map]
        mf = len(free_cols)
        ec = [f0] * n
        em = [[f0] * mf for _ in range(n)]
        for idx_f, fc in enumerate(free_cols):
            em[fc][idx_f] = f1
        for piv, (den, r) in piv_map.items():
            ec[piv] = fractions.Fraction(r[n], den)
            for idx_f, fc in enumerate(free_cols):
                em[piv][idx_f] = fractions.Fraction(-r[fc], den)
        ineqs = []
        for c in range(n - 1):
            dc = [em[c + 1][t] - em[c][t] for t in range(mf)]
            db = ec[c + 1] - ec[c]
            if all(v == 0 for v in dc):
                if db <= 0:
                    return None
            else:
                ineqs.append((dc, db))
        history = [ineqs]
        cur = ineqs
        for vi in range(mf - 1, -1, -1):
            pos, neg, nxt = [], [], []
            for cfs, bv in cur:
                av = cfs[vi]
                rem = cfs[:vi]
                if av > 0:
                    inv = f1 / av
                    pos.append(([(-c) * inv for c in rem], (-bv) * inv))
                elif av < 0:
                    inv = f1 / (-av)
                    neg.append(([c * inv for c in rem], bv * inv))
                else:
                    if all(v == 0 for v in rem):
                        if bv <= 0:
                            return None
                    else:
                        nxt.append((rem, bv))
            for lc, lb in pos:
                for uc, ub in neg:
                    nc = [uc[t] - lc[t] for t in range(vi)]
                    nb = ub - lb
                    if all(v == 0 for v in nc):
                        if nb <= 0:
                            return None
                    else:
                        nxt.append((nc, nb))
            cur = nxt
            history.append(cur)
        ug: list[fractions.Fraction] = []
        for vi in range(mf):
            lo_b, hi_b = None, None
            for cfs, bv in history[mf - 1 - vi]:
                av = cfs[vi]
                if av == 0:
                    continue
                rv = sum(cfs[t] * ug[t] for t in range(vi)) + bv
                if av > 0:
                    bd = -rv / av
                    if lo_b is None or bd > lo_b:
                        lo_b = bd
                else:
                    bd = rv / (-av)
                    if hi_b is None or bd < hi_b:
                        hi_b = bd
            pw = primes[vi % len(primes)]
            if lo_b is not None and hi_b is not None:
                if lo_b >= hi_b:
                    return None
                ug.append(lo_b + fractions.Fraction(1, pw + 1) * (hi_b - lo_b))
            elif lo_b is not None:
                ug.append(lo_b + fractions.Fraction(1, pw))
            elif hi_b is not None:
                ug.append(hi_b - fractions.Fraction(1, pw))
            else:
                ug.append(fractions.Fraction(1, pw))
        xs = [ec[c] + sum(em[c][t] * ug[t] for t in range(mf)) for c in range(n)]
        return xs if all(xs[c] < xs[c + 1] for c in range(n - 1)) else None

    def count_diffs_q(wit: list[fractions.Fraction]) -> int:
        sw = set(wit)
        return len({wit[b] - wit[a] for a in range(n) for b in range(a + 1, n) if (2 * wit[b] - wit[a]) in sw})

    mid_matchings: dict[int, list[list[tuple[int, int, int]]]] = {}
    for j in range(1, n - 1):
        lefts = list(range(j))
        rights = list(range(j + 1, n))
        m_list: list[list[tuple[int, int, int]]] = [[]]
        for r in range(1, min(len(lefts), len(rights)) + 1):
            for lc in itertools.combinations(lefts, r):
                for rc in itertools.combinations(rights, r):
                    m_list.append([(lc[idx], j, rc[r - 1 - idx]) for idx in range(r)])
        mid_matchings[j] = m_list

    rem_max = [0] * (n + 1)
    for j in range(n - 2, 0, -1):
        rem_max[j] = rem_max[j + 1] + mid_cap[j]

    best = 0

    def bt_mid(j: int, rows: list[tuple[int, int, tuple[int, ...]]], chosen_so_far: int, m1_len: int) -> None:
        nonlocal best
        if chosen_so_far + rem_max[j] <= best:
            return
        if j == n - 1 or len(rows) == n:
            wit = witness_q(rows)
            if wit is not None:
                dc = count_diffs_q(wit)
                if dc > best:
                    best = dc
            return
        for matching in reversed(mid_matchings[j]):
            mlen = len(matching)
            if n >= 4 and j == n - 2 and mlen > m1_len:
                continue
            if chosen_so_far + mlen + rem_max[j + 1] <= best:
                continue
            cur_rows = rows
            grew_any = False
            ok = True
            for i, _, k in matching:
                nr, grew = add_eq(cur_rows, i, j, k)
                if nr is None:
                    ok = False
                    break
                cur_rows = nr
                if grew:
                    grew_any = True
            if not ok:
                continue
            if grew_any:
                if not quick_order_ok(cur_rows):
                    continue
                if n - len(cur_rows) <= 2 and witness_q(cur_rows) is None:
                    continue
            bt_mid(j + 1, cur_rows, chosen_so_far + mlen, mlen if j == 1 else m1_len)

    bt_mid(1, init_rows, 0, 1)
    return best


def solve_erdos_1097_small_values() -> dict:
    witnesses: dict[int, list[int]] = {
        1: [0],
        2: [0, 1],
        3: [0, 1, 2],
        4: [0, 1, 2, 4],
        5: [0, 1, 2, 4, 8],
        6: [0, 2, 3, 4, 6, 12],
        7: [0, 4, 5, 6, 8, 11, 16],
        8: [0, 6, 10, 11, 12, 14, 17, 22],
        9: [0, 6, 10, 11, 12, 14, 17, 22, 34],
    }
    witness_pos = [count_distinct_pos_3ap_diffs(witnesses[n]) for n in range(1, 9)]
    exact_q_bounds = [_exact_rational_3ap_max_diffs(n) for n in range(1, 9)]
    if witness_pos != exact_q_bounds:
        raise RuntimeError(f"Erdos #1097 mismatch: witness={witness_pos} vs exact_Q={exact_q_bounds}")
    n9_lb = count_distinct_pos_3ap_diffs(witnesses[9])
    return {
        "problem": 1097,
        "n_range": list(range(1, 9)),
        "g_pos_values": witness_pos,
        "g_lean_nonzero_values": [2 * v for v in witness_pos],
        "n9_lower_bound_g_pos": n9_lb,
        "n9_lower_bound_g_lean": 2 * n9_lb,
        "witnesses": {str(k): v for k, v in witnesses.items()},
    }


def run_all_gundem01_solvers() -> dict:
    return {
        "erdos_1070": solve_erdos_1070_small_values(),
        "erdos_1083": solve_erdos_1083_small_values(),
        "erdos_1097": solve_erdos_1097_small_values(),
    }


if __name__ == "__main__":
    print(json.dumps(run_all_gundem01_solvers(), indent=2))
