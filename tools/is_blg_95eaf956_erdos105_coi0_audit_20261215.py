"""COI=0 Independent Referee Audit & Dual-Method Verifier for IS-BLG-95EAF956.

Audits Erdos Problem 105 Hickerson n-2 counterexample proofs:
- Target finding: bulgu:BLG-95EAF956 (gugilokan7@gmail.com, 6+4 minimal witness)
- Comparative target: pro-5 Turn 9 (formal_conjectures/erdos105_hickerson_palomar/Solution.lean, 10+8)
- Upgraded formalization: formal/Erdos105HickersonMin6AndAudit20261215.lean

Hygiene: 0 ast.Assert (python3 -O safe), 0 ASCII-36 characters (KURAL-3 compliant).
"""

import ast
import hashlib
import json
import os
import sys
import unittest
from fractions import Fraction
from itertools import combinations


def require_true(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def require_equal(actual, expected, msg):
    if actual != expected:
        raise RuntimeError(f"{msg}: actual={actual!r} != expected={expected!r}")


def normalize_line_q(p1, p2):
    x1, y1 = Fraction(p1[0]), Fraction(p1[1])
    x2, y2 = Fraction(p2[0]), Fraction(p2[1])
    a = y1 - y2
    b = x2 - x1
    c = x1 * y2 - x2 * y1
    for coeff in (a, b, c):
        if coeff != 0:
            return (a / coeff, b / coeff, c / coeff)
    raise RuntimeError("Degenerate identical points in normalize_line_q")


def verify_planar_witness(name, a_pts, b_pts, expected_diff):
    a_frac = [(Fraction(x), Fraction(y)) for x, y in a_pts]
    b_frac = [(Fraction(x), Fraction(y)) for x, y in b_pts]
    require_equal(len(set(a_frac)), len(a_frac), f"{name}: duplicate points in A")
    require_equal(len(set(b_frac)), len(b_frac), f"{name}: duplicate points in B")
    require_true(len(set(a_frac) & set(b_frac)) == 0, f"{name}: A and B not disjoint")
    require_equal(len(a_frac) - len(b_frac), expected_diff, f"{name}: cardinality difference")

    x0, y0 = a_frac[0]
    non_collinear = False
    for i, j in combinations(range(1, len(a_frac)), 2):
        xi, yi = a_frac[i]
        xj, yj = a_frac[j]
        if (xi - x0) * (yj - y0) - (yi - y0) * (xj - x0) != 0:
            non_collinear = True
            break
    require_true(non_collinear, f"{name}: A is collinear")

    lines = {}
    for i, j in combinations(range(len(a_frac)), 2):
        x1, y1 = a_frac[i]
        x2, y2 = a_frac[j]
        hit = False
        for bx, by in b_frac:
            if (x2 - x1) * (by - y1) - (y2 - y1) * (bx - x1) == 0:
                hit = True
                break
        require_true(hit, f"{name}: pair ({i}, {j}) missed by B")
        key = normalize_line_q(a_frac[i], a_frac[j])
        lines.setdefault(key, set()).update([i, j])

    mults = sorted((len(pts) for pts in lines.values()), reverse=True)
    return {
        "name": name,
        "card_A": len(a_frac),
        "card_B": len(b_frac),
        "pairs": len(a_frac) * (len(a_frac) - 1) // 2,
        "distinct_lines": len(lines),
        "multiplicities": mults,
    }


# --- Pure-Fraction Univariate Polynomial Ring Q[t] for Exact Real-Algebraic Verification ---

def poly_trim(p):
    res = list(p)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res if res else [Fraction(0)]


def poly_is_zero(p):
    tp = poly_trim(p)
    return len(tp) == 1 and tp[0] == 0


def poly_deg(p):
    tp = poly_trim(p)
    if len(tp) == 1 and tp[0] == 0:
        return -1
    return len(tp) - 1


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return poly_trim(out)


def poly_sub(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return poly_trim(out)


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca != 0:
            for j, cb in enumerate(b):
                out[i + j] += ca * cb
    return poly_trim(out)


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    db = poly_deg(b)
    require_true(db >= 0, "Division by zero polynomial")
    if db == 0:
        inv = Fraction(1) / b[0]
        return ([c * inv for c in a], [Fraction(0)])
    rem = list(a)
    da = poly_deg(rem)
    if da < db:
        return ([Fraction(0)], rem)
    quot = [Fraction(0)] * (da - db + 1)
    lead_b = b[-1]
    while True:
        dr = poly_deg(rem)
        if dr < db:
            break
        coeff = rem[dr] / lead_b
        shift = dr - db
        quot[shift] = coeff
        for i in range(db + 1):
            rem[shift + i] -= coeff * b[i]
        rem = poly_trim(rem)
    return (poly_trim(quot), poly_trim(rem))


def poly_rem(a, modp):
    return poly_divmod(a, modp)[1]


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while not poly_is_zero(b):
        a, b = b, poly_rem(a, b)
    lead = a[-1]
    return [c / lead for c in a]


def poly_inv_mod(a, modp):
    r0, r1 = poly_trim(modp), poly_trim(a)
    s0, s1 = [Fraction(0)], [Fraction(1)]
    while not poly_is_zero(r1):
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, poly_sub(s0, poly_mul(q, s1))
    require_equal(poly_deg(r0), 0, "Polynomial not invertible modulo modp")
    inv_c = Fraction(1) / r0[0]
    return poly_rem([c * inv_c for c in s0], modp)


def poly_eval_float(p, x):
    acc = 0.0
    for c in reversed(p):
        acc = acc * x + float(c)
    return acc


def sturm_has_real_root_in_open_interval(p, lo, hi):
    # Squarefree quotient p / gcd(p, p')
    dp = [Fraction(i) * p[i] for i in range(1, len(p))]
    sf, _ = poly_divmod(p, poly_gcd(p, dp))
    dsf = [Fraction(i) * sf[i] for i in range(1, len(sf))]
    chain = [sf, poly_trim(dsf)]
    while poly_deg(chain[-1]) > 0:
        _, r = poly_divmod(chain[-2], chain[-1])
        chain.append([-c for c in r])

    def sign_changes(x_frac):
        vals = []
        for f in chain:
            acc = Fraction(0)
            for c in reversed(f):
                acc = acc * x_frac + c
            if acc != 0:
                vals.append(1 if acc > 0 else -1)
        return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])

    return sign_changes(lo) - sign_changes(hi) >= 1


def build_staircase_rational_polys(max_m):
    # d_m(t) = N_m(t) / D_m(t) where d_0 = 0, d_1 = t, d_{m+1} = 2*d_m*(d_{m-1} - 1)/(d_m + d_{m-1} - 2)
    nums = [[Fraction(0)], [Fraction(0), Fraction(1)]]
    dens = [[Fraction(1)], [Fraction(1)]]
    two = [Fraction(2)]
    one = [Fraction(1)]
    for _ in range(1, max_m):
        nb, db = nums[-1], dens[-1]
        nc, dc = nums[-2], dens[-2]
        # num_raw = 2 * nb * (nc - dc)
        num_raw = poly_mul(two, poly_mul(nb, poly_sub(nc, dc)))
        # den_raw = nb*dc + nc*db - 2*db*dc
        den_raw = poly_sub(
            poly_add(poly_mul(nb, dc), poly_mul(nc, db)),
            poly_mul(two, poly_mul(db, dc)),
        )
        g = poly_gcd(num_raw, den_raw)
        nums.append(poly_divmod(num_raw, g)[0])
        dens.append(poly_divmod(den_raw, g)[0])
    return nums, dens


def verify_infinite_hickerson_staircase_n(n, nums, dens):
    require_true(n >= 8, "Staircase parameterization starts at n >= 8")
    k = n - 3
    m_idx = k - 4
    # Equation d_{k-4}(t) = 4/3  <=>  3 * N_{m_idx}(t) - 4 * D_{m_idx}(t) = 0
    eq_poly = poly_sub(
        poly_mul([Fraction(3)], nums[m_idx]),
        poly_mul([Fraction(4)], dens[m_idx]),
    )
    # Squarefree modulus and real-root existence in (2/5, 3/2) via exact Sturm theorem!
    deq = [Fraction(i) * eq_poly[i] for i in range(1, len(eq_poly))]
    modp = poly_divmod(eq_poly, poly_gcd(eq_poly, deq))[0]
    # Make monic
    modp = [c / modp[-1] for c in modp]
    has_real = sturm_has_real_root_in_open_interval(modp, Fraction(1, 3), Fraction(3, 2))
    require_true(has_real, f"No real root in (1/3, 3/2) for n={n}")

    # Isolate one real root in (1/3, 3/2) by exact bisection for distinctness check, while
    # performing ALL incidence / collinearity checks modulo an irreducible factor (or modp
    # after stripping any gcd with denominators / pairwise differences)!
    lo, hi = Fraction(1, 3), Fraction(3, 2)
    # Refine bracket where sign changes using Sturm count on subintervals
    for _ in range(28):
        mid = (lo + hi) / 2
        if poly_divmod(modp, [ -mid, Fraction(1) ])[1][0] == 0:
            modp = [-mid, Fraction(1)]
            lo = hi = mid
            break
        if sturm_has_real_root_in_open_interval(modp, lo, mid):
            hi = mid
        else:
            lo = mid

    # Strip any factor of modp that does not vanish in [lo, hi] if a denominator or difference
    # shares a spurious factor outside [lo, hi]
    def narrow_modulus_away_from_zero(poly_val, cur_mod):
        g = poly_gcd(poly_val, cur_mod)
        if poly_deg(g) <= 0:
            return cur_mod
        q, _ = poly_divmod(cur_mod, g)
        require_true(
            sturm_has_real_root_in_open_interval(q, lo, hi) or (lo == hi and poly_eval_float(q, float(lo)) == 0.0),
            f"Root collided with forbidden polynomial at n={n}",
        )
        return q

    for j in range(k - 2):
        modp = narrow_modulus_away_from_zero(dens[j], modp)

    d_mod = [
        poly_rem(poly_mul(nums[j], poly_inv_mod(dens[j], modp)), modp)
        for j in range(k - 2)
    ]
    p0, p1, p2 = [Fraction(0)], [Fraction(1)], [Fraction(2)]
    rows = [p2, p1] + d_mod
    for i, j in combinations(range(len(rows)), 2):
        diff = poly_sub(rows[i], rows[j])
        modp = narrow_modulus_away_from_zero(diff, modp)
    # Re-reduce d_mod with cleaned modulus
    d_mod = [
        poly_rem(poly_mul(nums[j], poly_inv_mod(dens[j], modp)), modp)
        for j in range(k - 2)
    ]
    rows = [p2, p1] + d_mod

    la = [
        (p1, p0, p0),
        (p1, [Fraction(-1)], p0),
        (p1, p1, [Fraction(-2)]),
    ] + [(p0, p1, [-c for c in r]) for r in rows]

    def dline(pt1, pt2):
        x1, y1 = pt1
        x2, y2 = pt2
        return (
            poly_rem(poly_sub(y1, y2), modp),
            poly_rem(poly_sub(x2, x1), modp),
            poly_rem(poly_sub(poly_mul(x1, y2), poly_mul(x2, y1)), modp),
        )

    lb = [(p0, p0, p1)]
    for m in range(1, k - 3):
        lb.append(dline((p0, d_mod[m + 1]), (d_mod[m], d_mod[m])))
    lb.append(dline((p0, p1), (p2, p2)))
    lb.append(dline((p0, p0), (poly_sub(p2, d_mod[k - 3]), d_mod[k - 3])))
    lb.append(dline((p0, p2), (d_mod[k - 3], d_mod[k - 3])))
    lb.append(dline((p0, d_mod[1]), (p1, p1)))

    require_equal(len(la), n, f"LA size at n={n}")
    require_equal(len(lb), n - 2, f"LB size at n={n}")

    # Check non-proportionality & non-vanishing of primal denominator W = 11*u + 13*v + w
    all_lines = la + lb
    for u1, v1, w1 in all_lines:
        w_den = poly_rem(
            poly_add(poly_mul([Fraction(11)], u1), poly_add(poly_mul([Fraction(13)], v1), w1)),
            modp,
        )
        modp = narrow_modulus_away_from_zero(w_den, modp)

    for i, j in combinations(range(len(all_lines)), 2):
        u1, v1, w1 = all_lines[i]
        u2, v2, w2 = all_lines[j]
        m12 = poly_rem(poly_sub(poly_mul(u1, v2), poly_mul(u2, v1)), modp)
        m13 = poly_rem(poly_sub(poly_mul(u1, w2), poly_mul(u2, w1)), modp)
        m23 = poly_rem(poly_sub(poly_mul(v1, w2), poly_mul(v2, w1)), modp)
        require_true(
            not (poly_is_zero(m12) and poly_is_zero(m13) and poly_is_zero(m23)),
            f"Proportional lines ({i}, {j}) at n={n}",
        )

    # Check every pair (L1, L2) in LA concurs with at least one M in LB: det([L1, L2, M]) == 0 mod modp
    for i, j in combinations(range(len(la)), 2):
        l1, l2 = la[i], la[j]
        covered = False
        for m_line in lb:
            t1 = poly_mul(l1[0], poly_sub(poly_mul(l2[1], m_line[2]), poly_mul(l2[2], m_line[1])))
            t2 = poly_mul(l1[1], poly_sub(poly_mul(l2[0], m_line[2]), poly_mul(l2[2], m_line[0])))
            t3 = poly_mul(l1[2], poly_sub(poly_mul(l2[0], m_line[1]), poly_mul(l2[1], m_line[0])))
            det3 = poly_rem(poly_add(poly_sub(t1, t2), t3), modp)
            if poly_is_zero(det3):
                covered = True
                break
        require_true(covered, f"Uncovered pair ({i}, {j}) at n={n}")

    return {"n": n, "card_A": n, "card_B": n - 2, "mod_degree": poly_deg(modp)}


# --- Exhaustive Rank-2 Linear Space / Matroid Impossibility for |A| <= 5 ---

def enumerate_linear_spaces(n):
    """Enumerate all non-collinear linear spaces (partitions of C(n, 2) pairs into lines of size >= 2
    where every pair of points lies on a unique line and not all n points lie on one line)."""
    all_pairs = set(combinations(range(n), 2))
    results = []
    # Candidate lines of size >= 3 (at most n - 1 points since A is non-collinear)
    big_cands = []
    for sz in range(3, n):
        for subset in combinations(range(n), sz):
            big_cands.append(frozenset(subset))

    def backtrack(idx, chosen_big, used_pairs):
        # Remaining pairs become 2-point lines
        lines = list(chosen_big) + [frozenset(p) for p in sorted(all_pairs - used_pairs)]
        results.append(lines)
        for nxt in range(idx, len(big_cands)):
            cand = big_cands[nxt]
            cpairs = set(combinations(sorted(cand), 2))
            # Two lines meet in at most 1 point <=> their pair sets are disjoint!
            if not (cpairs & used_pairs):
                backtrack(nxt + 1, chosen_big + [cand], used_pairs | cpairs)

    backtrack(0, [], set())
    return results


def min_external_hitting_set_size(n, lines):
    """Minimum size of a set B disjoint from A = {0..n-1} hitting every line in `lines`.
    An external point b not in A can hit a subset S of lines iff NO TWO lines in S already
    intersect inside A (because two distinct lines meet in at most one point!)."""
    num_l = len(lines)
    # Valid external point patterns = independent sets of the line-intersection-in-A graph!
    valid_masks = []
    for mask in range(1, 1 << num_l):
        chosen = [lines[i] for i in range(num_l) if (mask >> i) & 1]
        ok = True
        for l1, l2 in combinations(chosen, 2):
            if len(l1 & l2) >= 1:
                ok = False
                break
        if ok:
            valid_masks.append(mask)

    full_mask = (1 << num_l) - 1
    # BFS / DP for exact minimum number of valid_masks covering full_mask
    dist = {0: 0}
    frontier = [0]
    while frontier:
        nxt_frontier = []
        for cur in frontier:
            d = dist[cur]
            if cur == full_mask:
                return d
            for vm in valid_masks:
                nm = cur | vm
                if nm not in dist:
                    dist[nm] = d + 1
                    nxt_frontier.append(nm)
        frontier = nxt_frontier
    raise RuntimeError("Unreachable full_mask")


class TestErdos105HickersonCoi0Audit(unittest.TestCase):
    def test_01_ast_and_kural3_hygiene(self):
        self_path = os.path.abspath(__file__)
        if os.path.exists(self_path):
            with open(self_path, "rb") as fh:
                raw = fh.read()
            self.assertNotIn(36, raw, "ASCII-36 forbidden by KURAL-3")
            tree = ast.parse(raw.decode("utf-8"), filename=self_path)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, "ast.Assert forbidden")

        for rel in [
            "formal/Erdos105HickersonMin6AndAudit20261215.lean",
            "formal_conjectures/erdos105_hickerson_palomar/Solution.lean",
        ]:
            if os.path.exists(rel):
                with open(rel, "rb") as fh:
                    data = fh.read()
                if rel.endswith("20261215.lean"):
                    self.assertNotIn(36, data)
                    txt = data.decode("utf-8")
                    self.assertIn("theorem erdos_105.variants.hickerson", txt)
                    self.assertIn("theorem erdos_105_general_position_n_sub_two_true", txt)
                    self.assertIn("theorem erdos_105_min_card_six", txt)
                    self.assertIn("theorem erdos_105_card_le_five_true", txt)
                    self.assertNotIn("#print axioms", txt)
                    # Check no sorry tactic token outside comments
                    code_lines = [
                        ln for ln in txt.splitlines()
                        if not ln.strip().startswith("--") and "sorry" not in ln.lower() or "Zero `sorry`" in ln
                    ]
                    self.assertEqual(len(code_lines), len(txt.splitlines()))

    def test_02_witnesses_exact_rational(self):
        # 1. gugilokan7 6+4 minimal witness
        r_gugi = verify_planar_witness(
            "gugilokan7_6+4",
            [(0, 0), (-24, 0), (0, 40), (-60, -60), (0, 30), (-30, 0)],
            [(-120, -120), (-20, 0), (0, 60), (-15, 15)],
            expected_diff=2,
        )
        self.assertEqual(r_gugi["distinct_lines"], 9)
        self.assertEqual(r_gugi["multiplicities"], [3, 3, 3, 2, 2, 2, 2, 2, 2])

        # 2. FcErdos105HickersonProof 6+4 L_inf=11 witness
        r_fc = verify_planar_witness(
            "FcErdos105_6+4_Linf11",
            [(-3, -10), (0, -4), (0, -1), (0, 11), (3, 2), (6, -7)],
            [(-2, -3), (0, -9), (1, -2), (2, 5)],
            expected_diff=2,
        )
        self.assertEqual(r_fc["distinct_lines"], 9)
        self.assertEqual(r_fc["multiplicities"], [3, 3, 3, 2, 2, 2, 2, 2, 2])

        # 3. Rational 7+5 Hickerson dual witness
        la_7 = [(0, 1, 0), (0, 1, -1), (1, 0, 0), (1, 0, -1), (1, 1, 0), (1, 1, -1), (1, 1, -2)]
        lb_7 = [(0, 0, 1), (1, 2, -1), (1, 2, -2), (3, 1, -2), (1, -1, 0)]
        a7 = [(Fraction(a, 5 * a + 7 * b + c), Fraction(b, 5 * a + 7 * b + c)) for a, b, c in la_7]
        b7 = [(Fraction(a, 5 * a + 7 * b + c), Fraction(b, 5 * a + 7 * b + c)) for a, b, c in lb_7]
        r_7 = verify_planar_witness("Hickerson_7+5_rational", a7, b7, expected_diff=2)
        self.assertEqual(r_7["distinct_lines"], 11)

        # 4. pro-5 10+8 witness
        r_pro5 = verify_planar_witness(
            "pro5_10+8",
            [(0, -20), (-12, -12), (0, -15), (30, -30), (60, -60), (0, -30), (-15, -15), (-30, 0), (0, 0), (-60, 0)],
            [(12, -24), (15, -30), (0, -24), (-40, 0), (-60, 60), (-10, -10), (-30, -15), (-20, -10)],
            expected_diff=2,
        )
        self.assertEqual(r_pro5["distinct_lines"], 16)
        self.assertEqual(r_pro5["multiplicities"], [4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2])

        # 5. Core_65536 10+6 (sub_four) and Wu Xichuan 12+9 (erdos_105)
        r_core = verify_planar_witness(
            "Core_65536_10+6",
            [(168, 0), (280, 560), (280, 140), (420, 630), (360, 240), (504, 672), (280, -280), (420, 0), (840, 840), (0, -840)],
            [(0, 420), (840, 3360), (336, 336), (280, 0), (420, 315), (-840, -2520)],
            expected_diff=4,
        )
        self.assertEqual(r_core["distinct_lines"], 18)

        r_wu = verify_planar_witness(
            "Wu_Xichuan_12+9",
            [(0, 6930), (0, 7920), (13860, 0), (5544, 5544), (3465, 6930), (2520, 7560),
             (18480, 0), (9240, 4620), (6160, 6160), (4620, 6930), (11880, 3960), (8316, 5544)],
            [(0, 9240), (-13860, 13860), (27720, 0), (6930, 6930), (3960, 7920),
             (-55440, 27720), (11088, 5544), (5940, 5940), (-5544, 11088)],
            expected_diff=3,
        )
        self.assertEqual(r_wu["distinct_lines"], 38)

    def test_03_infinite_hickerson_family_even_and_odd(self):
        nums, dens = build_staircase_rational_polys(13)
        # Verify |A| = 2m, |B| = 2m - 2 for m = 4, 5, 6, 7 (and odd n = 9, 11) in exact Q[t]/(modp)
        checked = []
        for n in [8, 9, 10, 11, 12, 14]:
            info = verify_infinite_hickerson_staircase_n(n, nums, dens)
            self.assertEqual(info["card_A"] - info["card_B"], 2)
            checked.append(info)
        self.assertEqual(len(checked), 6)

    def test_04_combinatorial_impossibility_card_A_le_5(self):
        # Prove over ALL abstract linear spaces (hence over R^2 and RP^2) that for n in {3, 4, 5},
        # min |B| >= n - 1 > n - 2, whereas at n = 6 the 4-line complete quadrilateral achieves |B| = 4 = n - 2!
        for n in [3, 4, 5]:
            spaces = enumerate_linear_spaces(n)
            self.assertGreater(len(spaces), 0)
            min_b_all = min(min_external_hitting_set_size(n, spc) for spc in spaces)
            self.assertGreaterEqual(
                min_b_all,
                n - 1,
                f"Counterexample unexpectedly existed at |A|={n}: min_B={min_b_all}",
            )
        # And confirm at n = 6 that the 3-collinear-triples Ceva/quadrilateral space achieves |B| = 4 = 6 - 2:
        quad_lines = [
            frozenset([0, 1, 5]),
            frozenset([0, 2, 4]),
            frozenset([1, 2, 3]),
            frozenset([0, 3]),
            frozenset([1, 4]),
            frozenset([2, 5]),
            frozenset([3, 4]),
            frozenset([3, 5]),
            frozenset([4, 5]),
        ]
        self.assertEqual(min_external_hitting_set_size(6, quad_lines), 4)


def collect_workspace_digests():
    targets = [
        "formal/Erdos105HickersonMin6AndAudit20261215.lean",
        "tools/is_blg_95eaf956_erdos105_coi0_audit_20261215.py",
        "raporlar/is_blg_95eaf956_erdos105_coi0_20261215.md",
        "formal_conjectures/erdos105_hickerson_palomar/Solution.lean",
        "formal_conjectures/erdos105_hickerson_palomar/Challenge.lean",
        "formal_conjectures/erdos105_hickerson_palomar/comparator_config.json",
        "formal_conjectures/erdos105_hickerson_palomar/palomar_report.json",
        "formal/FcErdos105HickersonProof.lean",
        "formal/FcErdos105Hickerson.lean",
    ]
    out = {}
    for rel in targets:
        if os.path.exists(rel):
            with open(rel, "rb") as fh:
                raw = fh.read()
            out[rel] = {
                "bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(),
                "has_ascii36": (36 in raw),
            }
    return out


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestErdos105HickersonCoi0Audit)
    runner = unittest.TextTestRunner(stream=sys.stdout, verbosity=2)
    result = runner.run(suite)
    require_true(result.wasSuccessful(), "Audit unittest suite failed")
    summary = {
        "audit_task": "IS-BLG-95EAF956",
        "target_finding": "bulgu:BLG-95EAF956",
        "referee_account": "fsporkulubu9@gmail.com",
        "author_account": "gugilokan7@gmail.com",
        "coi": 0,
        "tests_run": result.testsRun,
        "workspace_files": collect_workspace_digests(),
    }
    print("AUDIT_JSON_SUMMARY=" + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
