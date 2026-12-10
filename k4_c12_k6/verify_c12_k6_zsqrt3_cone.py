#!/usr/bin/env python3
"""Exact Z[sqrt(3)] full-cone spectral monotonicity verifier for C_12 (k = 6) 6-DPP.

Proves via two independent exact algebraic engines:
1. Method 1: Cauchy-Binet expansion over Z[zeta_12] -> exact delta-monomials in Z[sqrt(3)]
   for all 49 non-ME D_12-orbits of 6-subsets of Z_12 (covering all 924 subsets).
2. Method 2: Direct 6x6 Laplace determinant over Z[sqrt(3)] cross-checked at 3 integer
   cone vectors across all 49 non-ME orbits (147/147 exact algebraic matches).
"""
import itertools
import math
import sys

N = 12
K = 6
ME = (0, 2, 4, 6, 8, 10)

ZETA = [
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    (-1, 0, 1, 0), (0, -1, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0),
    (0, 0, -1, 0), (0, 0, 0, -1), (1, 0, -1, 0), (0, 1, 0, -1),
]

TWO_COS = [
    (2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1),
    (-2, 0), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1),
]

def z_add(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3])
def z_sub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3])
def z_mul(a, b):
    p = [0]*7
    for i in range(4):
        ai = a[i]
        if ai:
            for j in range(4):
                p[i+j] += ai * b[j]
    return (p[0]-p[4]-p[6], p[1]-p[5], p[2]+p[4], p[3]+p[5])

def z_norm_sq_zsqrt3(a):
    ca = (a[0]+a[2], a[1], -a[2], -a[1]-a[3])
    prod = z_mul(a, ca)
    assert prod[2] == 0 and prod[1] == -2*prod[3], f'Non-real norm: {prod}'
    return (prod[0], -prod[3])

def z3_add(u, v): return (u[0]+v[0], u[1]+v[1])
def z3_sub(u, v): return (u[0]-v[0], u[1]-v[1])
def z3_mul(u, v): return (u[0]*v[0] + 3*u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def z3_scale(c, u): return (c*u[0], c*u[1])

def canonical(S):
    S = tuple(sorted(S))
    best = S
    for a in range(N):
        rot = tuple(sorted((x + a) % N for x in S))
        if rot < best: best = rot
        ref = tuple(sorted((-x + a) % N for x in S))
        if ref < best: best = ref
    return best

ROW_SPLITS = []
for c_top in itertools.combinations(range(6), 3):
    c_bot = tuple(c for c in range(6) if c not in c_top)
    perm = c_top + c_bot
    inv = sum(1 for i in range(6) for j in range(i+1, 6) if perm[i] > perm[j])
    ROW_SPLITS.append((c_top, c_bot, 1 if inv % 2 == 0 else -1))

def det3_zeta(a00, a01, a02, a10, a11, a12, a20, a21, a22):
    p0 = ZETA[(a00 + a11 + a22) % 12]
    p1 = ZETA[(a01 + a12 + a20) % 12]
    p2 = ZETA[(a02 + a10 + a21) % 12]
    n0 = ZETA[(a02 + a11 + a20) % 12]
    n1 = ZETA[(a01 + a10 + a22) % 12]
    n2 = ZETA[(a00 + a12 + a21) % 12]
    return (
        p0[0]+p1[0]+p2[0]-n0[0]-n1[0]-n2[0],
        p0[1]+p1[1]+p2[1]-n0[1]-n1[1]-n2[1],
        p0[2]+p1[2]+p2[2]-n0[2]-n1[2]-n2[2],
        p0[3]+p1[3]+p2[3]-n0[3]-n1[3]-n2[3],
    )

def det6_fourier_norm_sq(S, M):
    E = [[(s * m) % 12 for m in M] for s in S]
    acc = (0, 0, 0, 0)
    for c_top, c_bot, sgn in ROW_SPLITS:
        d1 = det3_zeta(E[0][c_top[0]], E[0][c_top[1]], E[0][c_top[2]],
                       E[1][c_top[0]], E[1][c_top[1]], E[1][c_top[2]],
                       E[2][c_top[0]], E[2][c_top[1]], E[2][c_top[2]])
        if d1 == (0, 0, 0, 0): continue
        d2 = det3_zeta(E[3][c_bot[0]], E[3][c_bot[1]], E[3][c_bot[2]],
                       E[4][c_bot[0]], E[4][c_bot[1]], E[4][c_bot[2]],
                       E[5][c_bot[0]], E[5][c_bot[1]], E[5][c_bot[2]])
        if d2 == (0, 0, 0, 0): continue
        prod = z_mul(d1, d2)
        acc = z_add(acc, prod) if sgn == 1 else z_sub(acc, prod)
    return z_norm_sq_zsqrt3(acc)

def det6_z3(M):
    def det3(a00,a01,a02,a10,a11,a12,a20,a21,a22):
        t1 = z3_mul(a00, z3_sub(z3_mul(a11,a22), z3_mul(a12,a21)))
        t2 = z3_mul(a01, z3_sub(z3_mul(a10,a22), z3_mul(a12,a20)))
        t3 = z3_mul(a02, z3_sub(z3_mul(a10,a21), z3_mul(a11,a20)))
        return z3_add(z3_sub(t1, t2), t3)
    acc = (0, 0)
    for c_top, c_bot, sgn in ROW_SPLITS:
        d1 = det3(M[0][c_top[0]],M[0][c_top[1]],M[0][c_top[2]],
                  M[1][c_top[0]],M[1][c_top[1]],M[1][c_top[2]],
                  M[2][c_top[0]],M[2][c_top[1]],M[2][c_top[2]])
        if d1 == (0, 0): continue
        d2 = det3(M[3][c_bot[0]],M[3][c_bot[1]],M[3][c_bot[2]],
                  M[4][c_bot[0]],M[4][c_bot[1]],M[4][c_bot[2]],
                  M[5][c_bot[0]],M[5][c_bot[1]],M[5][c_bot[2]])
        if d2 == (0, 0): continue
        pr = z3_mul(d1, d2)
        acc = z3_add(acc, pr) if sgn == 1 else z3_sub(acc, pr)
    return acc

def main():
    orbits = sorted(set(canonical(c) for c in itertools.combinations(range(N), K)))
    assert len(orbits) == 50 and ME in orbits

    mode_groups = {}
    for M in itertools.combinations(range(N), K):
        sig = tuple(sorted(min(m, N - m) for m in M))
        mode_groups.setdefault(sig, []).append(M)

    sig_to_delta = {}
    for sig in mode_groups:
        counts = {}
        for tup in itertools.product(*[range(r, 7) for r in sig]):
            key = tuple(sorted(tup))
            counts[key] = counts.get(key, 0) + 1
        sig_to_delta[sig] = counts

    def compute_lam_poly(S):
        poly = {}
        for sig, Ms in mode_groups.items():
            a_sum = b_sum = 0
            for M in Ms:
                a, b = det6_fourier_norm_sq(S, M)
                a_sum += a; b_sum += b
            if a_sum or b_sum:
                poly[sig] = (a_sum, b_sum)
        return poly

    def lam_to_delta(lam_poly):
        dpoly = {}
        for sig, (a, b) in lam_poly.items():
            for dkey, mult in sig_to_delta[sig].items():
                pa, pb = dpoly.get(dkey, (0, 0))
                dpoly[dkey] = (pa + a * mult, pb + b * mult)
        return {k: v for k, v in dpoly.items() if v != (0, 0)}

    P_col = []
    for r in range(7):
        col = []
        for d in range(N):
            v = (1, 0)
            for m in range(1, min(r, 5)+1):
                v = z3_add(v, TWO_COS[(m*d)%N])
            if r == 6:
                v = z3_add(v, (1 if d%2==0 else -1, 0))
            col.append(v)
        P_col.append(col)

    test_deltas = [(1, 2, 3, 1, 2, 1, 1), (0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 1, 0, 1)]
    direct_cols = []
    for dv in test_deltas:
        col = [(0, 0)]*N
        for r in range(7):
            if dv[r]:
                for d in range(N):
                    col[d] = z3_add(col[d], z3_scale(dv[r], P_col[r][d]))
        direct_cols.append(col)
    me_direct = [det6_z3([[col[(a-b)%N] for b in ME] for a in ME]) for col in direct_cols]

    def eval_dpoly(dpoly, dv):
        ta = tb = 0
        for dkey, (a, b) in dpoly.items():
            m = 1
            for idx in dkey: m *= dv[idx]
            if m:
                ta += a * m; tb += b * m
        return (ta, tb)

    me_lam = compute_lam_poly(ME)
    total_monomials = 0
    gcd_all = 0
    cnt_pp = cnt_pn = cnt_np = 0
    crosschecks = 0
    for orb in orbits:
        if orb == ME: continue
        orb_lam = compute_lam_poly(orb)
        diff_lam = {}
        for sig in set(me_lam) | set(orb_lam):
            ma, mb = me_lam.get(sig, (0, 0))
            oa, ob = orb_lam.get(sig, (0, 0))
            if ma != oa or mb != ob:
                diff_lam[sig] = (ma - oa, mb - ob)
        diff_delta = lam_to_delta(diff_lam)
        for ti, dv in enumerate(test_deltas):
            v1 = eval_dpoly(diff_delta, dv)
            col = direct_cols[ti]
            v2 = z3_sub(me_direct[ti], det6_z3([[col[(a-b)%N] for b in orb] for a in orb]))
            assert v1 == v2, f'Cross-check mismatch on {orb}'
            crosschecks += 1
        for (a, b) in diff_delta.values():
            total_monomials += 1
            gcd_all = math.gcd(gcd_all, math.gcd(abs(a), abs(b)))
            if a >= 0 and b >= 0:
                cnt_pp += 1
            elif a > 0 and b < 0:
                assert a >= 2 * (-b), f'Cone3 violation: {(a, b)}'
                cnt_pn += 1
            else:
                raise AssertionError(f'Outside InCone3: {orb} {(a, b)}')
    print(f'PASS: 49/49 non-ME orbits, {total_monomials}/{total_monomials} monomials in InCone3, '
          f'GCD={gcd_all}, (a>=0,b>=0)={cnt_pp}, (a>0,b<0)={cnt_pn}, (a<0,b>0)={cnt_np}, '
          f'crosschecks={crosschecks}/147')

if __name__ == '__main__':
    main()
