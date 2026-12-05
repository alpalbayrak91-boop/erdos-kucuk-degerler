"""Independent Python PBT, edge-case, and statement-fidelity audit for:
1. FormalConjectures/Mathoverflow/10799.lean :: Mathoverflow10799.discrete_isoperimetric_inequality
2. FormalConjectures/Mathoverflow/339137.lean :: Mathoverflow339137.mathoverflow_339137_probabilistic
   coupled with FormalConjectures/GreensOpenProblems/28.lean :: Green28.green_28
"""

from __future__ import annotations

from fractions import Fraction
import math
import random
from typing import Dict, Iterable, List, Set, Tuple

import pytest


# ============================================================================
# Part 1: MO-10799 (discrete_isoperimetric_inequality)
# ============================================================================

def mu_subset(n: int, p: float, mask: int) -> float:
    k = mask.bit_count()
    return (p ** k) * ((1.0 - p) ** (n - k))


def mu_family(n: int, p: float, family_masks: Iterable[int]) -> float:
    return math.fsum(mu_subset(n, p, s) for s in family_masks)


def boundary_count(n: int, family_set: Set[int], s: int) -> int:
    in_f = s in family_set
    cnt = 0
    for i in range(n):
        if ((s ^ (1 << i)) in family_set) != in_f:
            cnt += 1
    return cnt


def edge_boundary(n: int, p: float, family_set: Set[int]) -> float:
    return math.fsum(
        mu_subset(n, p, s) * bc
        for s in range(1 << n)
        if (bc := boundary_count(n, family_set, s))
    )


def lean_logb(base: float, x: float) -> float:
    """Matches Mathlib Real.logb: Real.log x / Real.log base, with Real.log 0 = 0."""
    if x == 0.0:
        return 0.0
    return math.log(x) / math.log(base)


def isoperimetric_rhs(p: float, m: float) -> float:
    return m * lean_logb(p, m) / p


def enumerate_monotone_families(n: int) -> List[Set[int]]:
    """Enumerate all upper sets (monotone increasing families) in 2^[n].
    Uses exact antichain generation of minimal elements; counts must equal
    Dedekind numbers M(0)=2, M(1)=3, M(2)=6, M(3)=20, M(4)=168.
    """
    all_masks = list(range(1 << n))
    upsets = {
        s: frozenset(t for t in all_masks if (t & s) == s)
        for s in all_masks
    }
    ordered = sorted(all_masks, key=lambda x: (x.bit_count(), x))
    families: List[Set[int]] = []

    def backtrack(idx: int, antichain: List[int], current_union: Set[int]) -> None:
        if idx == len(ordered):
            families.append(set(current_union))
            return
        backtrack(idx + 1, antichain, current_union)
        cand = ordered[idx]
        for a in antichain:
            if (cand & a) == a or (cand & a) == cand:
                return
        antichain.append(cand)
        added = upsets[cand] - current_union
        current_union.update(added)
        backtrack(idx + 1, antichain, current_union)
        current_union.difference_update(added)
        antichain.pop()

    backtrack(0, [], set())
    return families


EXPECTED_DEDEKIND = {0: 2, 1: 3, 2: 6, 3: 20, 4: 168}
P_GRID = [0.01, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99]


@pytest.mark.parametrize("n", [0, 1, 2, 3, 4])
def test_mo10799_exhaustive_monotone_families(n: int) -> None:
    families = enumerate_monotone_families(n)
    assert len(families) == EXPECTED_DEDEKIND[n]

    seen = set()
    for fam in families:
        key = frozenset(fam)
        assert key not in seen
        seen.add(key)
        for s in fam:
            for i in range(n):
                assert (s | (1 << i)) in fam

    min_slack = float("inf")
    checks = 0
    for p in P_GRID:
        mu_table = [mu_subset(n, p, s) for s in range(1 << n)]
        for fam in families:
            m = math.fsum(mu_table[s] for s in fam)
            lhs = math.fsum(
                mu_table[s] * bc
                for s in range(1 << n)
                if (bc := boundary_count(n, fam, s))
            )
            rhs = isoperimetric_rhs(p, m)
            slack = lhs - rhs
            if slack < min_slack:
                min_slack = slack
            assert lhs >= rhs - 1e-12, (
                f"Violation at n={n}, p={p}, |F|={len(fam)}, m={m}, lhs={lhs}, rhs={rhs}"
            )
            checks += 1

    assert checks == EXPECTED_DEDEKIND[n] * len(P_GRID)
    assert min_slack >= -1e-12


def test_mo10799_exact_equality_cases() -> None:
    """Verify exact equality for empty, full, dictators, and AND-subcubes."""
    for n in range(0, 6):
        all_masks = set(range(1 << n))
        for p in P_GRID:
            assert edge_boundary(n, p, set()) == 0.0
            assert isoperimetric_rhs(p, mu_family(n, p, set())) == 0.0

            m_full = mu_family(n, p, all_masks)
            assert math.isclose(m_full, 1.0, abs_tol=1e-12)
            assert edge_boundary(n, p, all_masks) == 0.0
            assert math.isclose(isoperimetric_rhs(p, m_full), 0.0, abs_tol=1e-12)

            for i in range(n):
                dictator = {s for s in all_masks if (s >> i) & 1}
                m = mu_family(n, p, dictator)
                lhs = edge_boundary(n, p, dictator)
                rhs = isoperimetric_rhs(p, m)
                assert math.isclose(m, p, rel_tol=1e-12, abs_tol=1e-12)
                assert math.isclose(lhs, 1.0, rel_tol=1e-12, abs_tol=1e-12)
                assert math.isclose(rhs, 1.0, rel_tol=1e-12, abs_tol=1e-12)
                assert math.isclose(lhs, rhs, rel_tol=1e-12, abs_tol=1e-12)

            for k_mask in range(1 << n):
                subcube = {s for s in all_masks if (s & k_mask) == k_mask}
                k = k_mask.bit_count()
                m = mu_family(n, p, subcube)
                lhs = edge_boundary(n, p, subcube)
                rhs = isoperimetric_rhs(p, m)
                expected = 0.0 if k == 0 else k * (p ** (k - 1))
                assert math.isclose(lhs, expected, rel_tol=1e-11, abs_tol=1e-12)
                assert math.isclose(rhs, expected, rel_tol=1e-11, abs_tol=1e-12)
                assert math.isclose(lhs, rhs, rel_tol=1e-11, abs_tol=1e-12)


def xlogx(x: float) -> float:
    return 0.0 if x == 0.0 else x * math.log(x)


def scalar_gap(p: float, a: float, b: float) -> float:
    """h(p, a, b) = p*(-ln p)*(a - b) - [p*a*ln(a) + (1-p)*b*ln(b) - m*ln(m)]."""
    m = p * a + (1.0 - p) * b
    lhs = p * (-math.log(p)) * (a - b)
    rhs = p * xlogx(a) + (1.0 - p) * xlogx(b) - xlogx(m)
    return lhs - rhs


def test_mo10799_scalar_two_variable_inequality() -> None:
    p_vals = [0.001, 0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95, 0.99, 0.999]
    steps = 100
    grid = [i / steps for i in range(steps + 1)]

    count = 0
    min_gap = float("inf")
    for p in p_vals:
        for a in grid:
            gap0 = scalar_gap(p, a, 0.0)
            assert abs(gap0) <= 1e-13, f"b=0 identity failed: p={p}, a={a}, gap={gap0}"

        for ia, a in enumerate(grid):
            for ib in range(ia + 1):
                b = grid[ib]
                gap = scalar_gap(p, a, b)
                if gap < min_gap:
                    min_gap = gap
                assert gap >= -1e-13, f"Scalar violation: p={p}, a={a}, b={b}, gap={gap}"
                count += 1

    assert count == len(p_vals) * (steps + 1) * (steps + 2) // 2
    assert min_gap >= -1e-13


def test_mo10799_monotonicity_is_necessary() -> None:
    n = 1
    anti_monotone = {0}
    p = 0.9
    m = mu_family(n, p, anti_monotone)
    lhs = edge_boundary(n, p, anti_monotone)
    rhs = isoperimetric_rhs(p, m)
    assert math.isclose(m, 0.1, abs_tol=1e-15)
    assert math.isclose(lhs, 1.0, abs_tol=1e-15)
    assert rhs > 2.42
    assert lhs < rhs

    for p_test in [0.51, 0.6, 0.75, 0.9, 0.99]:
        lhs_t = edge_boundary(1, p_test, anti_monotone)
        rhs_t = isoperimetric_rhs(p_test, mu_family(1, p_test, anti_monotone))
        assert lhs_t < rhs_t

    parity_n2 = {0, 3}
    m_par = mu_family(2, 0.9, parity_n2)
    lhs_par = edge_boundary(2, 0.9, parity_n2)
    rhs_par = isoperimetric_rhs(0.9, m_par)
    assert math.isclose(lhs_par, 2.0, abs_tol=1e-14)
    assert lhs_par >= rhs_par

    singleton_empty_n2 = {0}
    m_s2 = mu_family(2, 0.9, singleton_empty_n2)
    lhs_s2 = edge_boundary(2, 0.9, singleton_empty_n2)
    rhs_s2 = isoperimetric_rhs(0.9, m_s2)
    assert lhs_s2 < rhs_s2


# ============================================================================
# Part 2: MO-339137 (mathoverflow_339137_probabilistic) & Green28.green_28
# ============================================================================

PMF = Dict[int, Fraction]
Poly = List[Fraction]


def make_pmf(weights: Dict[int, Fraction]) -> PMF:
    filtered = {z: Fraction(w) for z, w in weights.items() if Fraction(w) != 0}
    assert filtered
    assert all(w > 0 for w in filtered.values())
    total = sum(filtered.values())
    return {z: w / total for z, w in filtered.items()}


def indep_sum(X: PMF, Y: PMF) -> PMF:
    out: PMF = {}
    for x, px in X.items():
        for y, py in Y.items():
            z = x + y
            out[z] = out.get(z, Fraction(0)) + px * py
    return {z: p for z, p in out.items() if p != 0}


def is_uniform_on_support(X: PMF) -> bool:
    vals = list(X.values())
    assert vals and sum(vals) == 1
    target = Fraction(1, len(vals))
    return all(v == target for v in vals)


def pmf_to_monic_pgf(X: PMF) -> Tuple[Poly, int, Fraction]:
    m_x = min(X.keys())
    M_x = max(X.keys())
    deg = M_x - m_x
    lead = X[M_x]
    coeffs = [Fraction(0)] * (deg + 1)
    for z, p in X.items():
        coeffs[z - m_x] = p / lead
    return coeffs, m_x, lead


def poly_mul(P: Poly, Q: Poly) -> Poly:
    res = [Fraction(0)] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        if a == 0:
            continue
        for j, b in enumerate(Q):
            if b != 0:
                res[i + j] += a * b
    return res


def is_monic(P: Poly) -> bool:
    return len(P) >= 1 and P[-1] == Fraction(1)


def is_nonneg_poly(P: Poly) -> bool:
    return all(c >= 0 for c in P)


def is_zero_one_poly(P: Poly) -> bool:
    return all(c == 0 or c == 1 for c in P)


def poly_to_pmf(P: Poly, shift: int = 0) -> PMF:
    assert is_monic(P) and is_nonneg_poly(P)
    total = sum(P)
    assert total > 0
    return {k + shift: c / total for k, c in enumerate(P) if c > 0}


def build_pmf_test_pairs() -> List[Tuple[str, PMF, PMF]]:
    pairs: List[Tuple[str, PMF, PMF]] = []
    pairs.append(("dirac_zero_x_dirac_zero", make_pmf({0: Fraction(1)}), make_pmf({0: Fraction(1)})))
    pairs.append(("dirac_neg_x_dirac_pos", make_pmf({-7: Fraction(1)}), make_pmf({5: Fraction(1)})))
    pairs.append(("dirac_x_uniform_neg", make_pmf({-3: Fraction(1)}), make_pmf({-10: Fraction(1), -4: Fraction(1), 2: Fraction(1)})))
    pairs.append(("dirac_x_nonuniform_thirds", make_pmf({0: Fraction(1)}), make_pmf({-2: Fraction(1, 3), 1: Fraction(2, 3)})))
    pairs.append(("thirds_x_thirds", make_pmf({0: Fraction(1, 3), 1: Fraction(2, 3)}), make_pmf({0: Fraction(1, 3), 1: Fraction(2, 3)})))
    pairs.append(("neg_thirds_x_neg_fifths", make_pmf({-5: Fraction(1, 3), -2: Fraction(2, 3)}), make_pmf({-9: Fraction(2, 5), -1: Fraction(3, 5)})))
    pairs.append(("binary_split_4", make_pmf({0: Fraction(1), 1: Fraction(1)}), make_pmf({0: Fraction(1), 2: Fraction(1)})))
    pairs.append(("neg_binary_split_4", make_pmf({-5: Fraction(1), -4: Fraction(1)}), make_pmf({-10: Fraction(1), -8: Fraction(1)})))
    pairs.append(("base3_split_9", make_pmf({0: Fraction(1), 1: Fraction(1), 2: Fraction(1)}), make_pmf({0: Fraction(1), 3: Fraction(1), 6: Fraction(1)})))
    pairs.append(("gapped_uniform_sum", make_pmf({0: Fraction(1), 1: Fraction(1)}), make_pmf({0: Fraction(1), 5: Fraction(1), 10: Fraction(1)})))
    pairs.append(("neg_gapped_uniform_sum", make_pmf({-12: Fraction(1), -7: Fraction(1)}), make_pmf({-3: Fraction(1), 0: Fraction(1), 8: Fraction(1)})))
    pairs.append(("uniform_collision", make_pmf({0: Fraction(1), 1: Fraction(1)}), make_pmf({0: Fraction(1), 1: Fraction(1)})))
    pairs.append(("neg_uniform_collision", make_pmf({-2: Fraction(1), 0: Fraction(1), 2: Fraction(1)}), make_pmf({-1: Fraction(1), 1: Fraction(1)})))
    pairs.append(("nonunif_x_unif", make_pmf({-4: Fraction(1, 7), 0: Fraction(2, 7), 3: Fraction(4, 7)}), make_pmf({-1: Fraction(1), 5: Fraction(1)})))

    rng = random.Random(20261205)
    for idx in range(50):
        mode = idx % 5
        if mode == 0:
            s1 = rng.randint(1, 4)
            s2 = rng.randint(1, 4)
            o1 = rng.randint(-15, 5)
            o2 = rng.randint(-15, 5)
            step2 = s1 + rng.randint(0, 3)
            X = make_pmf({o1 + i: Fraction(1) for i in range(s1)})
            Y = make_pmf({o2 + j * step2: Fraction(1) for j in range(s2)})
        elif mode == 1:
            supp_x = sorted(rng.sample(range(-12, 13), rng.randint(1, 5)))
            supp_y = sorted(rng.sample(range(-12, 13), rng.randint(1, 5)))
            X = make_pmf({z: Fraction(1) for z in supp_x})
            Y = make_pmf({z: Fraction(1) for z in supp_y})
        elif mode == 2:
            supp_x = sorted(rng.sample(range(-10, 11), rng.randint(2, 5)))
            supp_y = sorted(rng.sample(range(-10, 11), rng.randint(2, 5)))
            X = make_pmf({z: Fraction(rng.randint(1, 9), rng.randint(1, 7)) for z in supp_x})
            Y = make_pmf({z: Fraction(rng.randint(1, 9), rng.randint(1, 7)) for z in supp_y})
        elif mode == 3:
            supp_y = sorted(rng.sample(range(-20, 21), rng.randint(1, 6)))
            X = make_pmf({rng.randint(-20, 20): Fraction(1)})
            Y = make_pmf({z: Fraction(rng.randint(1, 5), 3) for z in supp_y})
        else:
            supp_x = sorted(rng.sample(range(-30, -1), rng.randint(2, 4)))
            supp_y = sorted(rng.sample(range(-30, -1), rng.randint(2, 4)))
            X = make_pmf({z: Fraction(1 if idx % 2 == 0 else rng.randint(1, 4)) for z in supp_x})
            Y = make_pmf({z: Fraction(rng.randint(1, 6), rng.randint(2, 5)) for z in supp_y})
        pairs.append((f"rand_pair_{idx:02d}_mode{mode}", X, Y))
    return pairs


PMF_PAIRS = build_pmf_test_pairs()


def test_mo339137_pgf_bijection_64_pairs() -> None:
    assert len(PMF_PAIRS) == 64
    uniform_sum_count = 0
    non_uniform_sum_count = 0
    neg_shift_count = 0
    for label, X, Y in PMF_PAIRS:
        S = indep_sum(X, Y)
        P, m_x, lead_x = pmf_to_monic_pgf(X)
        Q, m_y, lead_y = pmf_to_monic_pgf(Y)
        R_from_sum, m_s, lead_s = pmf_to_monic_pgf(S)
        PQ = poly_mul(P, Q)
        assert is_monic(P) and is_nonneg_poly(P), label
        assert is_monic(Q) and is_nonneg_poly(Q), label
        assert P[0] > 0 and Q[0] > 0, label
        assert m_s == m_x + m_y, label
        assert lead_s == lead_x * lead_y, label
        assert PQ == R_from_sum, f"PGF convolution mismatch on {label}"
        assert poly_to_pmf(P, shift=m_x) == X, label
        assert poly_to_pmf(Q, shift=m_y) == Y, label
        assert poly_to_pmf(PQ, shift=m_s) == S, label
        assert is_uniform_on_support(X) == is_zero_one_poly(P), label
        assert is_uniform_on_support(Y) == is_zero_one_poly(Q), label
        assert is_uniform_on_support(S) == is_zero_one_poly(PQ), label
        if is_uniform_on_support(S):
            uniform_sum_count += 1
            assert is_uniform_on_support(X) and is_uniform_on_support(Y), label
            assert is_zero_one_poly(P) and is_zero_one_poly(Q), label
        else:
            non_uniform_sum_count += 1
        if m_x < 0 or m_y < 0:
            neg_shift_count += 1
    assert uniform_sum_count >= 15
    assert non_uniform_sum_count >= 30
    assert neg_shift_count >= 25


def test_mo339137_polynomial_edge_cases() -> None:
    P_one = [Fraction(1)]
    X_dirac = poly_to_pmf(P_one, shift=0)
    assert X_dirac == {0: Fraction(1)}
    assert is_zero_one_poly(P_one) is True
    assert is_uniform_on_support(X_dirac) is True

    P_zero_const = [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(1)]
    X_zc = poly_to_pmf(P_zero_const, shift=0)
    assert X_zc == {3: Fraction(1, 2), 5: Fraction(1, 2)}
    assert is_zero_one_poly(P_zero_const) is True
    assert is_uniform_on_support(X_zc) is True

    P_nonint = [Fraction(1, 2), Fraction(1)]
    X_nonint = poly_to_pmf(P_nonint, shift=-4)
    assert X_nonint == {-4: Fraction(1, 3), -3: Fraction(2, 3)}
    assert is_zero_one_poly(P_nonint) is False
    assert is_uniform_on_support(X_nonint) is False

    Q_shifted = [Fraction(0), Fraction(1), Fraction(1)]
    R_prod = poly_mul(P_zero_const, Q_shifted)
    Y_sh = poly_to_pmf(Q_shifted, shift=0)
    S_xy = indep_sum(X_zc, Y_sh)
    assert poly_to_pmf(R_prod, shift=0) == S_xy
    assert is_zero_one_poly(R_prod) == is_uniform_on_support(S_xy)
