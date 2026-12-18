"""
Independent COI=0 Multi-Engine Verifier for V165-BM-2039 / AGY-CMD-9585DEC7F2
Rota's Basis Conjecture in Dimension and Characteristic p (Ercan 2026, arXiv:2612.11136v1)

Clean-room independent verification covering:
1. Dual-engine GF(p) determinants (LU pivot vs O(n * 2^n) bitmask subset-DP) over GF(2), GF(3), GF(5), GF(7).
2. Exact 4-placement characteristic-3 polynomial identity and universal prescribed Theorem A in GF(2)^2 and GF(3)^3.
3. Sharpness counterexample in dim=3 over GF(7) (dim != char) where all 4 prescribed placements have singular normals.
4. Ercan Theorem A independent hyperplane normals and universal last-basis completion in GF(5)^5 and GF(7)^7.
5. Quadratic field extension completion F_3^3 -> F_9^3 (GF(9) = GF(3)[u] / (u^2 + 1)) across 100 random F_9^3 bases.
6. Complete-graph K_4 and K_6 signed 1-factorization counts, mod-p nonvanishing (mod 3 and mod 5), S_{2r} sign invariance, and GCD.
7. Bipartite r-regular signed 1-factorization GCD law for r=2 cycles (GCD=1) and r=3 cubic bipartite graphs (exceptional 4 | GCD, GCD=4).
8. Strict hygiene self-audit: zero chr(36) and zero ast.Assert under python3, python3 -O, and offline stdin sandbox.
"""

import ast
import dis
import hashlib
import itertools
import json
import math
import os
import random
import sys
import types
import unittest


def gf_inv(a: int, p: int) -> int:
    x = a % p
    if x == 0:
        raise ZeroDivisionError("Zero has no multiplicative inverse in GF(p)")
    return pow(x, p - 2, p)


def det_lu_gf(matrix, p: int) -> int:
    """Row-reduction determinant over GF(p)."""
    n = len(matrix)
    if n == 0:
        return 1 % p
    work = [[val % p for val in row] for row in matrix]
    sign_and_prod = 1
    for k in range(n):
        piv = -1
        for r in range(k, n):
            if work[r][k] != 0:
                piv = r
                break
        if piv < 0:
            return 0
        if piv != k:
            work[k], work[piv] = work[piv], work[k]
            sign_and_prod = (p - sign_and_prod) % p
        diag = work[k][k]
        sign_and_prod = (sign_and_prod * diag) % p
        inv_diag = gf_inv(diag, p)
        for r in range(k + 1, n):
            entry = work[r][k]
            if entry != 0:
                mult = (entry * inv_diag) % p
                for c in range(k, n):
                    work[r][c] = (work[r][c] - mult * work[k][c]) % p
    return sign_and_prod % p


def det_bitmask_dp_gf(matrix, p: int) -> int:
    """Independent O(n^2 * 2^n) bitmask dynamic-programming Leibniz determinant over GF(p)."""
    n = len(matrix)
    if n == 0:
        return 1 % p
    dp = {0: 1 % p}
    for r in range(n):
        nxt = {}
        for mask, coeff in dp.items():
            if coeff == 0:
                continue
            for c in range(n):
                bit = 1 << c
                if (mask & bit) == 0:
                    val = matrix[r][c] % p
                    if val == 0:
                        continue
                    higher_bits = (mask >> (c + 1)).bit_count()
                    term = (coeff * val) % p
                    if higher_bits & 1:
                        term = (p - term) % p
                    new_mask = mask | bit
                    nxt[new_mask] = (nxt.get(new_mask, 0) + term) % p
        dp = nxt
    return dp.get((1 << n) - 1, 0) % p


def rref_null_vector_gf(rows, p: int):
    """Given (n - 1) vectors in GF(p)^n, return a unique normalized hyperplane normal or None if rank < n - 1."""
    m = len(rows)
    n = len(rows[0])
    if m != n - 1:
        raise AssertionError("Expected exactly n - 1 rows for hyperplane normal computation")
    work = [[val % p for val in row] for row in rows]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if work[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        work[r], work[piv] = work[piv], work[r]
        inv_p = gf_inv(work[r][c], p)
        for j in range(c, n):
            work[r][j] = (work[r][j] * inv_p) % p
        for i in range(m):
            if i != r and work[i][c] != 0:
                fac = work[i][c]
                for j in range(c, n):
                    work[i][j] = (work[i][j] - fac * work[r][j]) % p
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    if len(piv_cols) != n - 1:
        return None
    piv_set = set(piv_cols)
    free_col = -1
    for c in range(n):
        if c not in piv_set:
            free_col = c
            break
    normal = [0] * n
    normal[free_col] = 1
    for idx, pc in enumerate(piv_cols):
        normal[pc] = (p - work[idx][free_col]) % p
    return normal


def row_rank_gf(rows, p: int) -> int:
    if not rows:
        return 0
    m = len(rows)
    n = len(rows[0])
    work = [[val % p for val in row] for row in rows]
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if work[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        work[r], work[piv] = work[piv], work[r]
        inv_p = gf_inv(work[r][c], p)
        for j in range(c, n):
            work[r][j] = (work[r][j] * inv_p) % p
        for i in range(r + 1, m):
            if i != r and work[i][c] != 0:
                fac = work[i][c]
                for j in range(c, n):
                    work[i][j] = (work[i][j] - fac * work[r][j]) % p
        r += 1
        if r == m:
            break
    return r


def random_nonsingular_basis(n: int, p: int, rng: random.Random):
    while True:
        cand = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        if det_lu_gf(cand, p) != 0:
            return cand


def hopcroft_kuhn_like_matching(nonzeros_adj, n: int):
    """Find a perfect matching sigma[col] = vec_idx where nonzeros_adj[col] lists valid vec_idx."""
    matched_col_for_vec = [-1] * n

    def augment(col: int, visited) -> bool:
        for vec_idx in nonzeros_adj[col]:
            if not visited[vec_idx]:
                visited[vec_idx] = True
                prev = matched_col_for_vec[vec_idx]
                if prev < 0 or augment(prev, visited):
                    matched_col_for_vec[vec_idx] = col
                    return True
        return False

    for col in range(n):
        vis = [False] * n
        if not augment(col, vis):
            return None
    tau = [-1] * n
    for vec_idx, col in enumerate(matched_col_for_vec):
        tau[col] = vec_idx
    return tau


def solve_theorem_a_prefix_clean(prefix_bases, p: int, marks=None):
    n = len(prefix_bases[0])
    if len(prefix_bases) != n - 1:
        raise AssertionError("prefix_bases must contain exactly n - 1 bases")
    marks = dict(marks or {})
    col_stacks = [[] for _ in range(n)]
    perms_acc = []

    def row_candidates(r: int):
        if r in marks:
            v_i, c_i = marks[r]
            rem = [x for x in range(n) if x != v_i]
            for sub in itertools.permutations(rem):
                lst = list(sub)
                lst.insert(c_i, v_i)
                yield tuple(lst)
        elif r == 0 and not marks:
            yield tuple(range(n))
        else:
            yield from itertools.permutations(range(n))

    def search(r: int):
        if r == n - 1:
            normals = []
            for j in range(n):
                nm = rref_null_vector_gf(col_stacks[j], p)
                if nm is None:
                    return None
                normals.append(nm)
            if det_lu_gf(normals, p) != 0:
                return list(perms_acc), normals
            return None
        for pm in row_candidates(r):
            valid = True
            for j in range(n):
                col_stacks[j].append(prefix_bases[r][pm[j]])
                if row_rank_gf(col_stacks[j], p) < r + 1:
                    valid = False
                    for jj in range(j + 1):
                        col_stacks[jj].pop()
                    break
            if not valid:
                continue
            perms_acc.append(pm)
            ans = search(r + 1)
            if ans is not None:
                return ans
            perms_acc.pop()
            for j in range(n):
                col_stacks[j].pop()
        return None

    return search(0)


def complete_against_normals_gf(normals, final_basis, p: int):
    n = len(normals)
    pair_mat = [
        [sum(normals[j][t] * final_basis[k][t] for t in range(n)) % p for k in range(n)]
        for j in range(n)
    ]
    d_val = det_lu_gf(pair_mat, p)
    adj = [[k for k in range(n) if pair_mat[j][k] != 0] for j in range(n)]
    tau = hopcroft_kuhn_like_matching(adj, n)
    return tau, d_val


def gf9_add(x, y):
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)


def gf9_sub(x, y):
    return ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)


def gf9_mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)


def gf9_inv(x):
    norm = (x[0] * x[0] + x[1] * x[1]) % 3
    if norm == 0:
        raise ZeroDivisionError("Zero in GF(9)")
    inv_n = gf_inv(norm, 3)
    return ((x[0] * inv_n) % 3, ((-x[1]) * inv_n) % 3)


def gf9_det3(m):
    t0 = gf9_mul(m[0][0], gf9_sub(gf9_mul(m[1][1], m[2][2]), gf9_mul(m[1][2], m[2][1])))
    t1 = gf9_mul(m[0][1], gf9_sub(gf9_mul(m[1][0], m[2][2]), gf9_mul(m[1][2], m[2][0])))
    t2 = gf9_mul(m[0][2], gf9_sub(gf9_mul(m[1][0], m[2][1]), gf9_mul(m[1][1], m[2][0])))
    return gf9_add(gf9_sub(t0, t1), t2)


def gf9_dot(u_vec, v_vec):
    acc = (0, 0)
    for x, y in zip(u_vec, v_vec):
        acc = gf9_add(acc, gf9_mul(x, y))
    return acc


def random_gf9_basis3(rng: random.Random):
    while True:
        cand = [[(rng.randrange(3), rng.randrange(3)) for _ in range(3)] for _ in range(3)]
        if gf9_det3(cand) != (0, 0):
            return cand


def word_inversion_sign(seq) -> int:
    inv = 0
    L = len(seq)
    for i in range(L):
        si = seq[i]
        for j in range(i + 1, L):
            if si > seq[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def enumerate_k2r_signed_1factorizations(r: int):
    two_r = 2 * r
    verts = list(range(two_r))
    one_factors = []

    def build_matchings(rem, cur):
        if not rem:
            one_factors.append(tuple(cur))
            return
        u = rem[0]
        for idx in range(1, len(rem)):
            v = rem[idx]
            build_matchings(rem[1:idx] + rem[idx + 1 :], cur + [(u, v)])

    build_matchings(verts, [])
    edge_index = {}
    cnt = 0
    for i in range(two_r):
        for j in range(i + 1, two_r):
            edge_index[(i, j)] = cnt
            cnt += 1
    full_mask = (1 << cnt) - 1
    by_partner0 = {v: [] for v in range(1, two_r)}
    for mf in one_factors:
        mask = 0
        flat = []
        for u, v in mf:
            mask |= 1 << edge_index[(u, v)]
            flat.append(u)
            flat.append(v)
        sgn = word_inversion_sign(flat)
        by_partner0[mf[0][1]].append((mask, sgn))

    totals = [0, 0]

    def dfs(partner_v: int, used_edges: int, prod_sgn: int):
        if partner_v == two_r:
            if used_edges == full_mask:
                totals[0] += 1
                totals[1] += prod_sgn
            return
        for mk, sg in by_partner0[partner_v]:
            if (used_edges & mk) == 0:
                dfs(partner_v + 1, used_edges | mk, prod_sgn * sg)

    dfs(1, 0, 1)
    ord_factor = math.factorial(two_r - 1)
    return {
        "num_1_factors": len(one_factors),
        "unordered_count": totals[0],
        "unordered_signed_sum": totals[1],
        "ordered_count": totals[0] * ord_factor,
        "ordered_signed_sum": totals[1] * ord_factor,
    }


def enumerate_bipartite_signed_1factorizations(adj):
    m = len(adj)
    r = sum(adj[0])
    full_mask = 0
    for i in range(m):
        for j in range(m):
            if adj[i][j]:
                full_mask |= 1 << (i * m + j)

    matchings_by_c0 = {c: [] for c in range(m) if adj[0][c]}
    used_c = [False] * m
    cur_p = [0] * m

    def gen_pm(row: int):
        if row == m:
            mk = 0
            for i in range(m):
                mk |= 1 << (i * m + cur_p[i])
            matchings_by_c0[cur_p[0]].append((mk, word_inversion_sign(cur_p)))
            return
        for col in range(m):
            if adj[row][col] and not used_c[col]:
                used_c[col] = True
                cur_p[row] = col
                gen_pm(row + 1)
                used_c[col] = False

    gen_pm(0)
    r_cols = sorted(matchings_by_c0.keys())
    totals = [0, 0]

    def dfs(idx: int, used_mask: int, prod_sgn: int):
        if idx == r:
            if used_mask == full_mask:
                totals[0] += 1
                totals[1] += prod_sgn
            return
        for mk, sg in matchings_by_c0[r_cols[idx]]:
            if (used_mask & mk) == 0:
                dfs(idx + 1, used_mask | mk, prod_sgn * sg)

    dfs(0, 0, 1)
    rfact = math.factorial(r)
    return {
        "unordered_count": totals[0],
        "unordered_signed_sum": totals[1],
        "ordered_count": totals[0] * rfact,
        "ordered_signed_sum": totals[1] * rfact,
    }


def make_circulant_bip(m: int, shifts):
    return [[1 if ((c - r) % m) in shifts else 0 for c in range(m)] for r in range(m)]


def cross3_mod_p(x, y, p: int):
    return [
        (x[1] * y[2] - x[2] * y[1]) % p,
        (x[2] * y[0] - x[0] * y[2]) % p,
        (x[0] * y[1] - x[1] * y[0]) % p,
    ]


def _scan_code_object(code_obj: types.CodeType):
    """Recursively verify zero LOAD_ASSERTION_ERROR bytecode and zero chr(36) in constants."""
    bad_op = 0
    bad_chr36 = 0
    for instr in dis.get_instructions(code_obj):
        if instr.opname == "LOAD_ASSERTION_ERROR":
            bad_op += 1
    for const in code_obj.co_consts:
        if isinstance(const, str):
            bad_chr36 += const.encode("utf-8").count(bytes([36]))
        elif isinstance(const, (bytes, bytearray)):
            bad_chr36 += bytes(const).count(bytes([36]))
        elif isinstance(const, types.CodeType):
            sub_op, sub_c36 = _scan_code_object(const)
            bad_op += sub_op
            bad_chr36 += sub_c36
    return bad_op, bad_chr36


class TestRotaCharPCOI0(unittest.TestCase):
    def test_01_dual_determinant_gf2_gf3_gf5_gf7(self):
        rng = random.Random(2026121701)
        for p in (2, 3, 5, 7):
            for n in (2, 3, 4, 5):
                for _ in range(12):
                    mat = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
                    d1 = det_lu_gf(mat, p)
                    d2 = det_bitmask_dp_gf(mat, p)
                    self.assertEqual(d1, d2)

    def test_02_char_two_prescribed_theorem_a_and_completions(self):
        rng = random.Random(2026121702)
        for _ in range(50):
            b0 = random_nonsingular_basis(2, 2, rng)
            mark = {0: (rng.randrange(2), rng.randrange(2))}
            res = solve_theorem_a_prefix_clean([b0], 2, marks=mark)
            self.assertIsNotNone(res)
            perms, normals = res
            v0, c0 = mark[0]
            self.assertEqual(perms[0][c0], v0)
            self.assertNotEqual(det_lu_gf(normals, 2), 0)
            for _ in range(5):
                w = random_nonsingular_basis(2, 2, rng)
                tau, det_pair = complete_against_normals_gf(normals, w, 2)
                self.assertNotEqual(det_pair, 0)
                self.assertIsNotNone(tau)
                for j in range(2):
                    col_mat = [b0[perms[0][j]], w[tau[j]]]
                    self.assertNotEqual(det_lu_gf(col_mat, 2), 0)

    def test_03_char_three_four_placement_algebraic_identity_and_prescribed_100(self):
        rng = random.Random(2026121703)
        s0_list = [(0, 1, 2), (0, 2, 1)]
        s1_list = [(1, 0, 2), (2, 0, 1)]
        for _ in range(100):
            a = random_nonsingular_basis(3, 3, rng)
            b = random_nonsingular_basis(3, 3, rng)
            dets = []
            for s0 in s0_list:
                for s1 in s1_list:
                    nm_mat = [cross3_mod_p(a[s0[j]], b[s1[j]], 3) for j in range(3)]
                    dets.append(det_lu_gf(nm_mat, 3))
            alt_sum = (dets[0] - dets[1] - dets[2] + dets[3]) % 3
            expected = (-det_lu_gf(a, 3) * det_lu_gf(b, 3)) % 3
            self.assertEqual(alt_sum, expected)
            self.assertNotEqual(alt_sum, 0)

            c0, c1 = rng.sample([0, 1, 2], 2)
            marks = {0: (rng.randrange(3), c0), 1: (rng.randrange(3), c1)}
            res = solve_theorem_a_prefix_clean([a, b], 3, marks=marks)
            self.assertIsNotNone(res)
            perms, normals = res
            self.assertEqual(perms[0][c0], marks[0][0])
            self.assertEqual(perms[1][c1], marks[1][0])
            self.assertNotEqual(det_lu_gf(normals, 3), 0)
            for _ in range(5):
                w = random_nonsingular_basis(3, 3, rng)
                tau, det_pair = complete_against_normals_gf(normals, w, 3)
                self.assertNotEqual(det_pair, 0)
                self.assertIsNotNone(tau)
                for j in range(3):
                    col_mat = [a[perms[0][j]], b[perms[1][j]], w[tau[j]]]
                    self.assertNotEqual(det_bitmask_dp_gf(col_mat, 3), 0)

    def test_04_f3_to_f9_quadratic_extension_universal_completion_100(self):
        rng = random.Random(2026121704)
        for _ in range(20):
            b0 = random_nonsingular_basis(3, 3, rng)
            b1 = random_nonsingular_basis(3, 3, rng)
            c0, c1 = rng.sample([0, 1, 2], 2)
            marks = {0: (rng.randrange(3), c0), 1: (rng.randrange(3), c1)}
            res = solve_theorem_a_prefix_clean([b0, b1], 3, marks=marks)
            self.assertIsNotNone(res)
            perms, normals = res
            normals_gf9 = [[(x, 0) for x in row] for row in normals]
            self.assertNotEqual(gf9_det3(normals_gf9), (0, 0))
            for _ in range(5):
                w9 = random_gf9_basis3(rng)
                pair_m = [
                    [gf9_dot(normals_gf9[j], w9[k]) for k in range(3)]
                    for j in range(3)
                ]
                self.assertNotEqual(gf9_det3(pair_m), (0, 0))
                adj = [[k for k in range(3) if pair_m[j][k] != (0, 0)] for j in range(3)]
                tau = hopcroft_kuhn_like_matching(adj, 3)
                self.assertIsNotNone(tau)
                for j in range(3):
                    col9 = [
                        [(x, 0) for x in b0[perms[0][j]]],
                        [(x, 0) for x in b1[perms[1][j]]],
                        w9[tau[j]],
                    ]
                    self.assertNotEqual(gf9_det3(col9), (0, 0))

    def test_05_dim3_char7_sharpness_counterexample(self):
        a7 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        b7 = [[1, 4, 1], [2, 2, 1], [4, 1, 1]]
        self.assertEqual(det_lu_gf(a7, 7), 1)
        self.assertEqual(det_lu_gf(b7, 7), 3)
        for s0 in [(0, 1, 2), (0, 2, 1)]:
            for s1 in [(1, 0, 2), (2, 0, 1)]:
                nm_mat = [cross3_mod_p(a7[s0[j]], b7[s1[j]], 7) for j in range(3)]
                self.assertEqual(det_lu_gf(nm_mat, 7), 0)
        res = solve_theorem_a_prefix_clean([a7, b7], 7, marks={0: (0, 0), 1: (0, 1)})
        self.assertIsNone(res)

    def test_06_gf5_dim5_independent_normals_and_completions(self):
        rng = random.Random(2026121705)
        for _ in range(10):
            pref = [random_nonsingular_basis(5, 5, rng) for _ in range(4)]
            res = solve_theorem_a_prefix_clean(pref, 5)
            self.assertIsNotNone(res)
            perms, normals = res
            self.assertNotEqual(det_lu_gf(normals, 5), 0)
            self.assertEqual(det_lu_gf(normals, 5), det_bitmask_dp_gf(normals, 5))
            for _ in range(5):
                w = random_nonsingular_basis(5, 5, rng)
                tau, det_pair = complete_against_normals_gf(normals, w, 5)
                self.assertNotEqual(det_pair, 0)
                self.assertIsNotNone(tau)
                for j in range(5):
                    col_mat = [pref[r][perms[r][j]] for r in range(4)] + [w[tau[j]]]
                    self.assertNotEqual(det_lu_gf(col_mat, 5), 0)

    def test_07_gf7_dim7_vandermonde_shifted_normals_and_completions(self):
        rng = random.Random(2026121707)
        p = 7
        vand = [[pow(i, t, p) for t in range(p)] for i in range(p)]
        pref = [
            [[(vand[i][(t + r) % p] * pow(r + 1, t, p)) % p for t in range(p)] for i in range(p)]
            for r in range(p - 1)
        ]
        for b in pref:
            self.assertNotEqual(det_lu_gf(b, p), 0)
        found_normals = None
        found_perm5 = None
        for pm5 in itertools.permutations(range(p)):
            perms = [tuple(range(p))] * 5 + [pm5]
            nms = []
            ok = True
            for j in range(p):
                col_vecs = [pref[r][perms[r][j]] for r in range(6)]
                nm = rref_null_vector_gf(col_vecs, p)
                if nm is None:
                    ok = False
                    break
                nms.append(nm)
            if ok and det_lu_gf(nms, p) != 0:
                found_normals = nms
                found_perm5 = pm5
                break
        self.assertIsNotNone(found_normals)
        self.assertEqual(det_lu_gf(found_normals, p), det_bitmask_dp_gf(found_normals, p))
        perms_all = [tuple(range(p))] * 5 + [found_perm5]
        for _ in range(10):
            w = random_nonsingular_basis(p, p, rng)
            tau, det_pair = complete_against_normals_gf(found_normals, w, p)
            self.assertNotEqual(det_pair, 0)
            self.assertIsNotNone(tau)
            for j in range(p):
                col_mat = [pref[r][perms_all[r][j]] for r in range(6)] + [w[tau[j]]]
                self.assertNotEqual(det_lu_gf(col_mat, p), 0)

    def test_08_complete_graph_k4_k6_signed_1factorizations_and_mod_p(self):
        k4 = enumerate_k2r_signed_1factorizations(2)
        k6 = enumerate_k2r_signed_1factorizations(3)
        self.assertEqual(k4["num_1_factors"], 3)
        self.assertEqual(k4["unordered_count"], 1)
        self.assertEqual(k4["unordered_signed_sum"], -1)
        self.assertEqual(k4["ordered_signed_sum"], -6)
        self.assertNotEqual(k4["unordered_signed_sum"] % 3, 0)

        self.assertEqual(k6["num_1_factors"], 15)
        self.assertEqual(k6["unordered_count"], 6)
        self.assertEqual(k6["unordered_signed_sum"], 6)
        self.assertEqual(k6["ordered_signed_sum"], 720)
        self.assertEqual(k6["unordered_signed_sum"] % 5, 1)
        self.assertEqual(math.gcd(abs(k4["unordered_signed_sum"]), abs(k6["unordered_signed_sum"])), 1)
        self.assertEqual(math.gcd(abs(k4["ordered_signed_sum"]), abs(k6["ordered_signed_sum"])), 6)

    def test_09_bipartite_r2_and_r3_exceptional_gcd_law(self):
        r2_sums = [
            enumerate_bipartite_signed_1factorizations(make_circulant_bip(m, {0, 1}))["unordered_signed_sum"]
            for m in (2, 3, 4, 5)
        ]
        self.assertEqual(r2_sums, [-1, 1, -1, 1])
        self.assertEqual(math.gcd(*[abs(x) for x in r2_sums]), 1)

        r3_specs = [
            (3, {0, 1, 2}, 2, 0),
            (4, {0, 1, 2}, 4, -4),
            (5, {0, 1, 2}, 6, -4),
            (6, {0, 1, 2}, 12, -12),
            (6, {0, 1, 3}, 8, 8),
        ]
        r3_unord = []
        r3_ord = []
        for m, sh, exp_cnt, exp_sum in r3_specs:
            info = enumerate_bipartite_signed_1factorizations(make_circulant_bip(m, sh))
            self.assertEqual(info["unordered_count"], exp_cnt)
            self.assertEqual(info["unordered_signed_sum"], exp_sum)
            self.assertEqual(info["unordered_signed_sum"] % 4, 0)
            r3_unord.append(abs(info["unordered_signed_sum"]))
            r3_ord.append(abs(info["ordered_signed_sum"]))
        self.assertEqual(math.gcd(*r3_unord), 4)
        self.assertEqual(math.gcd(*r3_ord), 24)

    def test_10_self_hygiene_zero_chr36_and_zero_ast_assert(self):
        fpath = globals().get("__file__", "")
        if fpath and os.path.isfile(fpath):
            raw = open(os.path.abspath(fpath), "rb").read()
            self.assertEqual(raw.count(bytes([36])), 0)
            tree = ast.parse(raw.decode("utf-8"))
            assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            self.assertEqual(assert_nodes, 0)
        doc_str = globals().get("__doc__") or ""
        self.assertEqual(doc_str.encode("utf-8").count(bytes([36])), 0)
        total_op = 0
        total_c36 = 0
        for obj in list(globals().values()):
            if isinstance(obj, types.FunctionType) and hasattr(obj, "__code__"):
                op_c, c36_c = _scan_code_object(obj.__code__)
                total_op += op_c
                total_c36 += c36_c
            elif isinstance(obj, type) and issubclass(obj, unittest.TestCase):
                for val in obj.__dict__.values():
                    if isinstance(val, types.FunctionType) and hasattr(val, "__code__"):
                        op_c, c36_c = _scan_code_object(val.__code__)
                        total_op += op_c
                        total_c36 += c36_c
        self.assertEqual(total_op, 0)
        self.assertEqual(total_c36, 0)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestRotaCharPCOI0)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    fpath = globals().get("__file__", "")
    self_bytes = open(os.path.abspath(fpath), "rb").read() if (fpath and os.path.isfile(fpath)) else b""
    summary = {
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "k4": enumerate_k2r_signed_1factorizations(2),
        "k6": enumerate_k2r_signed_1factorizations(3),
        "sha256_self": hashlib.sha256(self_bytes).hexdigest() if self_bytes else "stdin_sandbox",
        "bytes_self": len(self_bytes),
    }
    print("COI0_VERIFIER_SUMMARY=" + json.dumps(summary, sort_keys=True))
