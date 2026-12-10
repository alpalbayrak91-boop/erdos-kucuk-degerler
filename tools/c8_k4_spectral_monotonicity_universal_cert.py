#!/usr/bin/env python3
"""
Exact symbolic verifier & Pure-Init Lean 4.36.0 staged-reflection generator for C_8 (k = 4)
Universal Spectral Monotonicity -> Clough-Douthett ME Square {0,2,4,6} MAP 4-DPP Optimality.

Independently verifies:
  1. All C(8,4) = 70 4-subsets of C_8 partition into 8 D_8-orbits (1 ME + 7 non-ME).
  2. Exact det(8 * K_ME) = 512 * l2 * (l1 + l3)^2 * (l0 + l4).
  3. For all 7 non-ME orbits, det(8 * K_ME) - det(8 * K_S) expanded in spectral gaps
     (d0, d1, d2, d3, d4) has 0 negative coefficients in Z[sqrt(2)]: every nonzero
     coefficient u + v*sqrt(2) satisfies u >= 0 and (v >= 0 or 2*v^2 <= u^2).
  4. Optionally emits formal/C8K4QSqrt2UniversalPureInit.lean (Pure-Init Lean 4.36.0,
     0 Mathlib imports, 0 sorryAx, 0 native_decide, staged canonical Poly reflection).
"""
import argparse
import hashlib
import itertools
import math
import sympy as sp


ORBITS = [
    ("orb0123", (0, 1, 2, 3)),
    ("orb0124", (0, 1, 2, 4)),
    ("orb0125", (0, 1, 2, 5)),
    ("orb0134", (0, 1, 3, 4)),
    ("orb0135", (0, 1, 3, 5)),
    ("orb0136", (0, 1, 3, 6)),
    ("orb0145", (0, 1, 4, 5)),
]


def d8_orbit(S):
    orb = set()
    for r in range(8):
        orb.add(tuple(sorted((x + r) % 8 for x in S)))
        orb.add(tuple(sorted((r - x) % 8 for x in S)))
    return orb


def verify_d8_partition():
    all_subs = set(itertools.combinations(range(8), 4))
    assert len(all_subs) == 70
    reps = [(0, 2, 4, 6)] + [S for _, S in ORBITS]
    seen = set()
    sizes = {}
    for S in reps:
        orb = d8_orbit(S)
        assert seen.isdisjoint(orb), f"Orbit overlap at {S}"
        seen |= orb
        sizes[S] = len(orb)
    assert seen == all_subs, f"Missing subsets: {len(all_subs - seen)}"
    return sizes


def compute_exact_certificates():
    d0, d1, d2, d3, d4 = sp.symbols("d0 d1 d2 d3 d4", integer=True)
    s2 = sp.sqrt(2)
    l4 = d4
    l3 = d3 + d4
    l2 = d2 + d3 + d4
    l1 = d1 + d2 + d3 + d4
    l0 = d0 + d1 + d2 + d3 + d4

    a0 = l0 + 2 * l1 + 2 * l2 + 2 * l3 + l4
    a1 = l0 + s2 * l1 - s2 * l3 - l4
    a2 = l0 - 2 * l2 + l4
    a3 = l0 - s2 * l1 + s2 * l3 - l4
    a4 = l0 - 2 * l1 + 2 * l2 - 2 * l3 + l4
    table = [a0, a1, a2, a3, a4]

    def entry(i, j):
        dist = min((i - j) % 8, (j - i) % 8)
        return table[dist]

    def det_sub(S):
        M = sp.Matrix(4, 4, lambda r, c: entry(S[r], S[c]))
        return sp.expand(M.det(method="berkowitz"))

    det_ME = det_sub((0, 2, 4, 6))
    factored = sp.expand(512 * l2 * (l1 + l3) ** 2 * (l0 + l4))
    assert sp.expand(det_ME - factored) == 0, "det_ME factored identity mismatch"

    certs = {}
    for name, S in ORBITS:
        diff = sp.expand(det_ME - det_sub(S))
        poly = sp.Poly(diff, d0, d1, d2, d3, d4)
        terms = []
        min_val = None
        for exps, coeff in poly.terms():
            coeff = sp.expand(coeff)
            v = int(coeff.coeff(s2))
            u = int(sp.simplify(coeff - v * s2))
            assert u >= 0, f"Negative u at {name} {exps}: {u}"
            if v < 0:
                assert 2 * v * v <= u * u, f"Failed 2*v^2 <= u^2 at {name} {exps}: {u}, {v}"
            val = u + v * math.sqrt(2.0)
            assert val > 0.0
            if min_val is None or val < min_val:
                min_val = val
            terms.append((exps, u, v))
        certs[name] = (S, terms, min_val)
    return certs


# --- Canonical Z[sqrt(2)][d0,d1,d2,d3,d4] Poly engine mirroring Lean ---

def _mon_key(m):
    return m[0] + 16 * (m[1] + 16 * (m[2] + 16 * (m[3] + 16 * m[4])))


def _mon_mul(m1, m2):
    return (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2], m1[3] + m2[3], m1[4] + m2[4])


def _z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _z_neg(x):
    return (-x[0], -x[1])


def _z_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _poly_canon(acc):
    items = [(m, c) for m, c in acc.items() if c != (0, 0)]
    items.sort(key=lambda kv: _mon_key(kv[0]))
    return items


def _poly_add(p, q):
    acc = dict(p)
    for m, c in q:
        acc[m] = _z_add(acc.get(m, (0, 0)), c)
    return _poly_canon(acc)


def _poly_sub(p, q):
    return _poly_add(p, [(m, _z_neg(c)) for m, c in q])


def _poly_mul(p, q):
    acc = {}
    for m1, c1 in p:
        for m2, c2 in q:
            m = _mon_mul(m1, m2)
            acc[m] = _z_add(acc.get(m, (0, 0)), _z_mul(c1, c2))
    return _poly_canon(acc)


def _fmt_poly(p):
    if not p:
        return "[]"
    parts = []
    for m, c in p:
        parts.append(f"(⟨{m[0]},{m[1]},{m[2]},{m[3]},{m[4]}⟩, ⟨{c[0]},{c[1]}⟩)")
    return "[" + ", ".join(parts) + "]"


def _entry_poly(i, j):
    a0P = [((1,0,0,0,0),(1,0)), ((0,1,0,0,0),(3,0)), ((0,0,1,0,0),(5,0)), ((0,0,0,1,0),(7,0)), ((0,0,0,0,1),(8,0))]
    a1P = [((1,0,0,0,0),(1,0)), ((0,1,0,0,0),(1,1)), ((0,0,1,0,0),(1,1)), ((0,0,0,1,0),(1,0))]
    a2P = [((1,0,0,0,0),(1,0)), ((0,1,0,0,0),(1,0)), ((0,0,1,0,0),(-1,0)), ((0,0,0,1,0),(-1,0))]
    a3P = [((1,0,0,0,0),(1,0)), ((0,1,0,0,0),(1,-1)), ((0,0,1,0,0),(1,-1)), ((0,0,0,1,0),(1,0))]
    a4P = [((1,0,0,0,0),(1,0)), ((0,1,0,0,0),(-1,0)), ((0,0,1,0,0),(1,0)), ((0,0,0,1,0),(-1,0))]
    d = min((i + 8 - j) % 8, (j + 8 - i) % 8)
    return [a0P, a1P, a2P, a3P, a4P][d]


def _det4_staged(S):
    e = lambda r, c: _entry_poly(S[r], S[c])
    x00, x01, x02, x03 = e(0, 0), e(0, 1), e(0, 2), e(0, 3)
    x11, x12, x13 = e(1, 1), e(1, 2), e(1, 3)
    x22, x23, x33 = e(2, 2), e(2, 3), e(3, 3)
    m0 = _poly_sub(_poly_mul(x22, x33), _poly_mul(x23, x23))
    m1 = _poly_sub(_poly_mul(x12, x33), _poly_mul(x23, x13))
    m2 = _poly_sub(_poly_mul(x12, x23), _poly_mul(x22, x13))
    m3 = _poly_sub(_poly_mul(x02, x33), _poly_mul(x23, x03))
    m4 = _poly_sub(_poly_mul(x02, x23), _poly_mul(x22, x03))
    m5 = _poly_sub(_poly_mul(x02, x13), _poly_mul(x12, x03))
    c0 = _poly_add(_poly_sub(_poly_mul(x11, m0), _poly_mul(x12, m1)), _poly_mul(x13, m2))
    c1 = _poly_add(_poly_sub(_poly_mul(x01, m0), _poly_mul(x12, m3)), _poly_mul(x13, m4))
    c2 = _poly_add(_poly_sub(_poly_mul(x01, m1), _poly_mul(x11, m3)), _poly_mul(x13, m5))
    c3 = _poly_add(_poly_sub(_poly_mul(x01, m2), _poly_mul(x11, m4)), _poly_mul(x12, m5))
    d = _poly_sub(_poly_add(_poly_sub(_poly_mul(x00, c0), _poly_mul(x01, c1)), _poly_mul(x02, c2)), _poly_mul(x03, c3))
    return (m0, m1, m2, m3, m4, m5), (c0, c1, c2, c3), d


def emit_pure_init_lean(certs, out_path):
    header = """/-
  C8K4QSqrt2UniversalPureInit.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Target: Pure-Init Lean 4.36.0 (0 Mathlib imports, 0 sorryAx, 0 native_decide)

  Universal Spectral Monotonicity Law for C_8 (k = 4) Circulant MAP 4-DPP:
  Over the exact ordered ring Z[sqrt(2)] (and hence over all Q^5 by degree-4 homogeneity),
  for every symmetric circulant kernel K on C_8 with Fourier eigenvalues
    l0 >= l1 >= l2 >= l3 >= l4 >= 0  (d_i = l_i - l_{i+1} >= 0, d_4 = l_4 >= 0),
  the Clough-Douthett Maximally Even (ME) square M = {0, 2, 4, 6} achieves the global
  maximum 4x4 principal minor across all 7 non-ME D_8-orbit representatives S
  (hence all C(8,4) = 70 4-subsets of C_8):
    det(8 * K_M) - det(8 * K_S) >= 0 in Z[sqrt(2)].

  Proof architecture: staged canonical polynomial reflection in Z[sqrt(2)][d0,d1,d2,d3,d4].
  Each 4x4 determinant is reduced in 3 non-duplicating stages (2x2 minors -> 3x3 cofactors
  -> 4x4 determinant) via kernel rfl, then det(8*K_M) - det(8*K_S) is verified universally
  nonnegative in the exact positive cone (u >= 0 and (v >= 0 or 2*v^2 <= u^2)).
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace C8K4QSqrt2Universal

/-- Exact element `a + b * sqrt(2)` of the ring `Z[sqrt(2)]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

def ZSqrt2.zero : ZSqrt2 := ⟨0, 0⟩
def ZSqrt2.one : ZSqrt2 := ⟨1, 0⟩
def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt2.neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def ZSqrt2.sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Add ZSqrt2 := ⟨ZSqrt2.add⟩
instance : Neg ZSqrt2 := ⟨ZSqrt2.neg⟩
instance : Sub ZSqrt2 := ⟨ZSqrt2.sub⟩
instance : Mul ZSqrt2 := ⟨ZSqrt2.mul⟩

@[simp] private theorem z_add_def (x y : ZSqrt2) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
@[simp] private theorem z_neg_def (x : ZSqrt2) : -x = ⟨-x.a, -x.b⟩ := rfl
@[simp] private theorem z_sub_def (x y : ZSqrt2) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
@[simp] private theorem z_mul_def (x y : ZSqrt2) : x * y = ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl
@[simp] private theorem z_zero_def : ZSqrt2.zero = ⟨0, 0⟩ := rfl

private theorem z_add_comm (x y : ZSqrt2) : x + y = y + x := by
  cases x; cases y; simp; congr 1 <;> omega

private theorem z_add_assoc (x y z : ZSqrt2) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z; simp; congr 1 <;> omega

private theorem z_zero_add (x : ZSqrt2) : ZSqrt2.zero + x = x := by
  cases x; simp

private theorem z_add_zero (x : ZSqrt2) : x + ZSqrt2.zero = x := by
  cases x; simp

private theorem z_sub_eq_add_neg (x y : ZSqrt2) : x - y = x + (-y) := by
  cases x; cases y; simp; congr 1 <;> omega

private theorem z_neg_zero : -ZSqrt2.zero = ZSqrt2.zero := rfl

private theorem z_neg_add (x y : ZSqrt2) : -(x + y) = (-x) + (-y) := by
  cases x; cases y; simp; congr 1 <;> omega

private theorem z_mul_zero (x : ZSqrt2) : x * ZSqrt2.zero = ZSqrt2.zero := by
  cases x; simp

private theorem z_zero_mul (x : ZSqrt2) : ZSqrt2.zero * x = ZSqrt2.zero := by
  cases x; simp

private theorem z_mul_add (x y z : ZSqrt2) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z; simp; congr 1 <;> grind

private theorem z_add_mul (x y z : ZSqrt2) : (x + y) * z = x * z + y * z := by
  cases x; cases y; cases z; simp; congr 1 <;> grind

private theorem z_mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by
  cases x; cases y; cases z; simp; congr 1 <;> grind

private theorem z_mul_comm (x y : ZSqrt2) : x * y = y * x := by
  cases x; cases y; simp; congr 1 <;> grind

/-- Exact positivity cone in `Z[sqrt(2)]` with `a >= 0`. -/
def ZSqrt2.NonnegPosA (x : ZSqrt2) : Prop :=
  0 ≤ x.a ∧ (0 ≤ x.b ∨ 2 * x.b * x.b ≤ x.a * x.a)

private theorem int_sq_le_of_abs_le {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * x ≤ y * y := by
  have hy : 0 ≤ y := by omega
  have h1 : x * x ≤ x * y := Int.mul_le_mul_of_nonneg_left hxy hx
  have h2 : x * y ≤ y * y := Int.mul_le_mul_of_nonneg_right hxy hy
  omega

private theorem two_mul_le_of_sq_bounds {a1 a2 b1 b2 : Int}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : b1 < 0) (hb2 : b2 < 0)
    (h1 : 2 * b1 * b1 ≤ a1 * a1) (h2 : 2 * b2 * b2 ≤ a2 * a2) :
    2 * (b1 * b2) ≤ a1 * a2 := by
  if hgt : a1 * a2 < 2 * (b1 * b2) then
    exfalso
    have ha12 : 0 ≤ a1 * a2 := Int.mul_nonneg ha1 ha2
    have hb12 : 0 ≤ b1 * b2 := by
      have := Int.mul_nonneg (show 0 ≤ -b1 by omega) (show 0 ≤ -b2 by omega)
      grind
    have hsq_lt : (a1 * a2) * (a1 * a2) < (2 * (b1 * b2)) * (2 * (b1 * b2)) := by
      have hstep1 := Int.mul_le_mul_of_nonneg_left (show a1 * a2 ≤ 2 * (b1 * b2) by omega) ha12
      have hstep2 := Int.mul_lt_mul_of_pos_right hgt (show 0 < 2 * (b1 * b2) by omega)
      omega
    have hprod : (2 * b1 * b1) * (2 * b2 * b2) ≤ (a1 * a1) * (a2 * a2) := by
      have h2b1_nn : 0 ≤ 2 * b1 * b1 := by
        have := Int.mul_nonneg (show 0 ≤ -b1 by omega) (show 0 ≤ -b1 by omega)
        grind
      have hstep1 := Int.mul_le_mul_of_nonneg_left h2 h2b1_nn
      have hstep2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg ha2 ha2)
      omega
    have hid1 : (2 * (b1 * b2)) * (2 * (b1 * b2)) = (2 * b1 * b1) * (2 * b2 * b2) := by grind
    have hid2 : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by grind
    omega
  else
    omega

theorem ZSqrt2.nonnegPosA_zero : ZSqrt2.zero.NonnegPosA :=
  ⟨by dsimp [ZSqrt2.zero]; omega, Or.inl (by dsimp [ZSqrt2.zero]; omega)⟩

theorem ZSqrt2.nonnegPosA_add {x y : ZSqrt2}
    (hx : x.NonnegPosA) (hy : y.NonnegPosA) : (x + y).NonnegPosA := by
  have hxa : 0 ≤ x.a := hx.1
  have hya : 0 ≤ y.a := hy.1
  refine ⟨by change 0 ≤ x.a + y.a; omega, ?_⟩
  change 0 ≤ x.b + y.b ∨ 2 * (x.b + y.b) * (x.b + y.b) ≤ (x.a + y.a) * (x.a + y.a)
  if hsum : 0 ≤ x.b + y.b then
    exact Or.inl hsum
  else
    right
    if hxb : 0 ≤ x.b then
      have hy2 : 2 * y.b * y.b ≤ y.a * y.a := by cases hy.2 with | inl h => omega | inr h => exact h
      have hsub1 := int_sq_le_of_abs_le (show 0 ≤ -(x.b + y.b) by omega) (show -(x.b + y.b) ≤ -y.b by omega)
      have hsub2 := int_sq_le_of_abs_le hya (show y.a ≤ x.a + y.a by omega)
      have heq1 : (x.b + y.b) * (x.b + y.b) = (-(x.b + y.b)) * (-(x.b + y.b)) := by grind
      have heq2 : y.b * y.b = (-y.b) * (-y.b) := by grind
      have h2eq : 2 * (x.b + y.b) * (x.b + y.b) ≤ 2 * y.b * y.b := by grind
      omega
    else
      if hyb : 0 ≤ y.b then
        have hx2 : 2 * x.b * x.b ≤ x.a * x.a := by cases hx.2 with | inl h => omega | inr h => exact h
        have hsub1 := int_sq_le_of_abs_le (show 0 ≤ -(x.b + y.b) by omega) (show -(x.b + y.b) ≤ -x.b by omega)
        have hsub2 := int_sq_le_of_abs_le hxa (show x.a ≤ x.a + y.a by omega)
        have heq1 : (x.b + y.b) * (x.b + y.b) = (-(x.b + y.b)) * (-(x.b + y.b)) := by grind
        have heq2 : x.b * x.b = (-x.b) * (-x.b) := by grind
        have h2eq : 2 * (x.b + y.b) * (x.b + y.b) ≤ 2 * x.b * x.b := by grind
        omega
      else
        have hx2 : 2 * x.b * x.b ≤ x.a * x.a := by cases hx.2 with | inl h => omega | inr h => exact h
        have hy2 : 2 * y.b * y.b ≤ y.a * y.a := by cases hy.2 with | inl h => omega | inr h => exact h
        have hcross := two_mul_le_of_sq_bounds hxa hya (by omega) (by omega) hx2 hy2
        have hexp1 : 2 * (x.b + y.b) * (x.b + y.b) = 2 * x.b * x.b + 2 * y.b * y.b + 2 * (2 * (x.b * y.b)) := by grind
        have hexp2 : (x.a + y.a) * (x.a + y.a) = x.a * x.a + y.a * y.a + 2 * (x.a * y.a) := by grind
        omega

theorem ZSqrt2.nonnegPosA_mul_ofInt {c : ZSqrt2} {m : Int}
    (hc : c.NonnegPosA) (hm : 0 ≤ m) : (c * ⟨m, 0⟩).NonnegPosA := by
  have hmul : c * ⟨m, 0⟩ = ⟨c.a * m, c.b * m⟩ := by
    cases c; change ZSqrt2.mk _ _ = ZSqrt2.mk _ _; congr 1 <;> grind
  rw [hmul]
  refine ⟨Int.mul_nonneg hc.1 hm, ?_⟩
  cases hc.2 with
  | inl hb => exact Or.inl (Int.mul_nonneg hb hm)
  | inr hsq =>
    right
    dsimp only
    have hm2 : 0 ≤ m * m := Int.mul_nonneg hm hm
    have hle := Int.mul_le_mul_of_nonneg_right hsq hm2
    have hid1 : 2 * (c.b * m) * (c.b * m) = (2 * c.b * c.b) * (m * m) := by grind
    have hid2 : (c.a * m) * (c.a * m) = (c.a * c.a) * (m * m) := by grind
    omega

/-! ### Verified Polynomial Reflection Kernel over `Z[sqrt(2)][d0,d1,d2,d3,d4]` -/

structure Mon where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
deriving DecidableEq, Repr

def Mon.one : Mon := ⟨0, 0, 0, 0, 0⟩
def Mon.mul (m1 m2 : Mon) : Mon :=
  ⟨m1.e0 + m2.e0, m1.e1 + m2.e1, m1.e2 + m2.e2, m1.e3 + m2.e3, m1.e4 + m2.e4⟩

def Mon.key (m : Mon) : Nat :=
  m.e0 + 16 * (m.e1 + 16 * (m.e2 + 16 * (m.e3 + 16 * m.e4)))

def Mon.eval (m : Mon) (d0 d1 d2 d3 d4 : Int) : Int :=
  d0 ^ m.e0 * d1 ^ m.e1 * d2 ^ m.e2 * d3 ^ m.e3 * d4 ^ m.e4

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx

private theorem Mon.eval_nonneg (m : Mon) {d0 d1 d2 d3 d4 : Int}
    (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4) :
    0 ≤ m.eval d0 d1 d2 d3 d4 := by
  dsimp [Mon.eval]
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
    (int_pow_nonneg h0 m.e0) (int_pow_nonneg h1 m.e1)) (int_pow_nonneg h2 m.e2))
    (int_pow_nonneg h3 m.e3)) (int_pow_nonneg h4 m.e4)

private theorem Mon.eval_mul (m1 m2 : Mon) (d0 d1 d2 d3 d4 : Int) :
    (Mon.mul m1 m2).eval d0 d1 d2 d3 d4 = m1.eval d0 d1 d2 d3 d4 * m2.eval d0 d1 d2 d3 d4 := by
  dsimp [Mon.mul, Mon.eval]
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
  grind

abbrev Poly := List (Mon × ZSqrt2)

def evalPoly (p : Poly) (d0 d1 d2 d3 d4 : Int) : ZSqrt2 :=
  match p with
  | [] => ZSqrt2.zero
  | (m, c) :: rest => c * ⟨m.eval d0 d1 d2 d3 d4, 0⟩ + evalPoly rest d0 d1 d2 d3 d4

def addPolyAux (m1 : Mon) (c1 : ZSqrt2) (r1 : Poly) (addR1 : Poly → Poly) : Poly → Poly
  | [] => (m1, c1) :: r1
  | (m2, c2) :: r2 =>
    if m1.key < m2.key then (m1, c1) :: addR1 ((m2, c2) :: r2)
    else if m2.key < m1.key then (m2, c2) :: addPolyAux m1 c1 r1 addR1 r2
    else if m1 == m2 then
      let s := c1 + c2
      if s == ZSqrt2.zero then addR1 r2 else (m1, s) :: addR1 r2
    else (m1, c1) :: addR1 ((m2, c2) :: r2)

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (m1, c1) :: r1, q => addPolyAux m1 c1 r1 (addPoly r1) q

def negPoly (p : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: rest => (m, -c) :: negPoly rest

def subPoly (p q : Poly) : Poly := addPoly p (negPoly q)

def mulTermPoly (m : Mon) (c : ZSqrt2) (q : Poly) : Poly :=
  match q with
  | [] => []
  | (m', c') :: rest =>
    let prod := c * c'
    if prod == ZSqrt2.zero then mulTermPoly m c rest
    else (Mon.mul m m', prod) :: mulTermPoly m c rest

def mulPoly (p q : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: rest => addPoly (mulTermPoly m c q) (mulPoly rest q)

private theorem evalPoly_addPolyAux (m1 : Mon) (c1 : ZSqrt2) (r1 : Poly) (addR1 : Poly → Poly)
    (d0 d1 d2 d3 d4 : Int)
    (hR1 : ∀ q, evalPoly (addR1 q) d0 d1 d2 d3 d4 = evalPoly r1 d0 d1 d2 d3 d4 + evalPoly q d0 d1 d2 d3 d4)
    (q : Poly) :
    evalPoly (addPolyAux m1 c1 r1 addR1 q) d0 d1 d2 d3 d4 =
      (c1 * ⟨m1.eval d0 d1 d2 d3 d4, 0⟩ + evalPoly r1 d0 d1 d2 d3 d4) + evalPoly q d0 d1 d2 d3 d4 := by
  induction q with
  | nil => simp [addPolyAux, evalPoly]
  | cons hd2 r2 ihq =>
    rcases hd2 with ⟨m2, c2⟩
    unfold addPolyAux
    if h1 : m1.key < m2.key then
      simp only [h1, ↓reduceIte, evalPoly]
      rw [hR1, z_add_assoc]; rfl
    else
      simp only [h1, ↓reduceIte]
      if h2 : m2.key < m1.key then
        simp only [h2, ↓reduceIte, evalPoly]
        rw [ihq, ← z_add_assoc, z_add_comm (c2 * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩) (c1 * ⟨m1.eval d0 d1 d2 d3 d4, 0⟩ + evalPoly r1 d0 d1 d2 d3 d4), z_add_assoc]
      else
        simp only [h2, ↓reduceIte]
        cases hm : (m1 == m2) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPoly]
          rw [hR1, z_add_assoc]; rfl
        | true =>
          have hmeq : m1 = m2 := eq_of_beq hm
          simp only [↓reduceIte]
          cases hs : (c1 + c2 == ZSqrt2.zero) with
          | true =>
            have hseq : c1 + c2 = ZSqrt2.zero := eq_of_beq hs
            simp only [↓reduceIte, evalPoly, hmeq]
            rw [hR1]
            have hmid : (c1 * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩ + evalPoly r1 d0 d1 d2 d3 d4) +
                (c2 * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩ + evalPoly r2 d0 d1 d2 d3 d4) =
                (c1 + c2) * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩ + (evalPoly r1 d0 d1 d2 d3 d4 + evalPoly r2 d0 d1 d2 d3 d4) := by
              rw [z_add_mul, z_add_assoc, ← z_add_assoc (evalPoly r1 d0 d1 d2 d3 d4), z_add_comm (evalPoly r1 d0 d1 d2 d3 d4) (c2 * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩), z_add_assoc, ← z_add_assoc]
            rw [hmid, hseq, z_zero_mul, z_zero_add]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalPoly, hmeq]
            rw [hR1, z_add_mul, z_add_assoc, ← z_add_assoc (c2 * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩), z_add_comm (c2 * ⟨m2.eval d0 d1 d2 d3 d4, 0⟩) (evalPoly r1 d0 d1 d2 d3 d4), z_add_assoc, ← z_add_assoc]

private theorem evalPoly_addPoly (p q : Poly) (d0 d1 d2 d3 d4 : Int) :
    evalPoly (addPoly p q) d0 d1 d2 d3 d4 =
      evalPoly p d0 d1 d2 d3 d4 + evalPoly q d0 d1 d2 d3 d4 := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly]
  | cons hd1 r1 ih =>
    rcases hd1 with ⟨m1, c1⟩
    simp only [addPoly, evalPoly]
    exact evalPoly_addPolyAux m1 c1 r1 (addPoly r1) d0 d1 d2 d3 d4 ih q

private theorem evalPoly_negPoly (p : Poly) (d0 d1 d2 d3 d4 : Int) :
    evalPoly (negPoly p) d0 d1 d2 d3 d4 = -(evalPoly p d0 d1 d2 d3 d4) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, ih, z_neg_add]
    congr 1
    cases c; simp; congr 1 <;> grind

private theorem evalPoly_subPoly (p q : Poly) (d0 d1 d2 d3 d4 : Int) :
    evalPoly (subPoly p q) d0 d1 d2 d3 d4 =
      evalPoly p d0 d1 d2 d3 d4 - evalPoly q d0 d1 d2 d3 d4 := by
  rw [subPoly, evalPoly_addPoly, evalPoly_negPoly, z_sub_eq_add_neg]

private theorem evalPoly_mulTermPoly (m : Mon) (c : ZSqrt2) (q : Poly) (d0 d1 d2 d3 d4 : Int) :
    evalPoly (mulTermPoly m c q) d0 d1 d2 d3 d4 =
      (c * ⟨m.eval d0 d1 d2 d3 d4, 0⟩) * evalPoly q d0 d1 d2 d3 d4 := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    unfold mulTermPoly
    dsimp only
    have hterm : (c * c') * ⟨(Mon.mul m m').eval d0 d1 d2 d3 d4, 0⟩ =
        (c * ⟨m.eval d0 d1 d2 d3 d4, 0⟩) * (c' * ⟨m'.eval d0 d1 d2 d3 d4, 0⟩) := by
      rw [Mon.eval_mul]
      have hm : (⟨m.eval d0 d1 d2 d3 d4 * m'.eval d0 d1 d2 d3 d4, 0⟩ : ZSqrt2) =
          ⟨m.eval d0 d1 d2 d3 d4, 0⟩ * ⟨m'.eval d0 d1 d2 d3 d4, 0⟩ := by simp
      rw [hm, z_mul_assoc, z_mul_assoc]
      congr 1
      rw [← z_mul_assoc, z_mul_comm c' ⟨m.eval d0 d1 d2 d3 d4, 0⟩, z_mul_assoc]
    cases hp : (c * c' == ZSqrt2.zero) with
    | true =>
      have hpeq : c * c' = ZSqrt2.zero := eq_of_beq hp
      simp only [evalPoly, ↓reduceIte]
      rw [ih, z_mul_add, ← hterm, hpeq, z_zero_mul, z_zero_add]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalPoly]
      rw [ih, z_mul_add, hterm]

private theorem evalPoly_mulPoly (p q : Poly) (d0 d1 d2 d3 d4 : Int) :
    evalPoly (mulPoly p q) d0 d1 d2 d3 d4 =
      evalPoly p d0 d1 d2 d3 d4 * evalPoly q d0 d1 d2 d3 d4 := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, z_add_mul]

def checkCoeffPos (c : ZSqrt2) : Bool :=
  decide (0 ≤ c.a) && (decide (0 ≤ c.b) || decide (2 * c.b * c.b ≤ c.a * c.a))

def checkPolyNonneg (p : Poly) : Bool :=
  match p with
  | [] => true
  | (_, c) :: rest => checkCoeffPos c && checkPolyNonneg rest

private theorem nonneg_of_checkCoeffPos {c : ZSqrt2} (h : checkCoeffPos c = true) :
    c.NonnegPosA := by
  unfold checkCoeffPos at h
  cases ha : decide (0 ≤ c.a) with
  | false => rw [ha] at h; cases h
  | true =>
    rw [ha] at h
    refine ⟨of_decide_eq_true ha, ?_⟩
    cases hb : decide (0 ≤ c.b) with
    | true => exact Or.inl (of_decide_eq_true hb)
    | false =>
      rw [hb] at h
      simp only [Bool.true_and, Bool.false_or] at h
      exact Or.inr (of_decide_eq_true h)

theorem evalPoly_nonneg_of_check (p : Poly) {d0 d1 d2 d3 d4 : Int}
    (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4)
    (hc : checkPolyNonneg p = true) :
    (evalPoly p d0 d1 d2 d3 d4).NonnegPosA := by
  induction p with
  | nil => exact ZSqrt2.nonnegPosA_zero
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    unfold checkPolyNonneg at hc
    cases h1c : checkCoeffPos c with
    | false => rw [h1c] at hc; cases hc
    | true =>
      rw [h1c] at hc
      simp only [Bool.true_and] at hc
      exact ZSqrt2.nonnegPosA_add
        (ZSqrt2.nonnegPosA_mul_ofInt (nonneg_of_checkCoeffPos h1c) (Mon.eval_nonneg m h0 h1 h2 h3 h4))
        (ih hc)

/-! ### Exact C_8 (k = 4) Circulant Kernel & Staged 4x4 Principal Minors -/

def det4 (x00 x01 x02 x03 x11 x12 x13 x22 x23 x33 : ZSqrt2) : ZSqrt2 :=
  let m0 := x22 * x33 - x23 * x23
  let m1 := x12 * x33 - x23 * x13
  let m2 := x12 * x23 - x22 * x13
  let m3 := x02 * x33 - x23 * x03
  let m4 := x02 * x23 - x22 * x03
  let m5 := x02 * x13 - x12 * x03
  let c0 := x11 * m0 - x12 * m1 + x13 * m2
  let c1 := x01 * m0 - x12 * m3 + x13 * m4
  let c2 := x01 * m1 - x11 * m3 + x13 * m5
  let c3 := x01 * m2 - x11 * m4 + x12 * m5
  x00 * c0 - x01 * c1 + x02 * c2 - x03 * c3

private theorem evalPoly_det4_staged
    {x00 x01 x02 x03 x11 x12 x13 x22 x23 x33 m0 m1 m2 m3 m4 m5 c0 c1 c2 c3 d : Poly}
    (hm0 : subPoly (mulPoly x22 x33) (mulPoly x23 x23) = m0)
    (hm1 : subPoly (mulPoly x12 x33) (mulPoly x23 x13) = m1)
    (hm2 : subPoly (mulPoly x12 x23) (mulPoly x22 x13) = m2)
    (hm3 : subPoly (mulPoly x02 x33) (mulPoly x23 x03) = m3)
    (hm4 : subPoly (mulPoly x02 x23) (mulPoly x22 x03) = m4)
    (hm5 : subPoly (mulPoly x02 x13) (mulPoly x12 x03) = m5)
    (hc0 : addPoly (subPoly (mulPoly x11 m0) (mulPoly x12 m1)) (mulPoly x13 m2) = c0)
    (hc1 : addPoly (subPoly (mulPoly x01 m0) (mulPoly x12 m3)) (mulPoly x13 m4) = c1)
    (hc2 : addPoly (subPoly (mulPoly x01 m1) (mulPoly x11 m3)) (mulPoly x13 m5) = c2)
    (hc3 : addPoly (subPoly (mulPoly x01 m2) (mulPoly x11 m4)) (mulPoly x12 m5) = c3)
    (hd : subPoly (addPoly (subPoly (mulPoly x00 c0) (mulPoly x01 c1)) (mulPoly x02 c2)) (mulPoly x03 c3) = d)
    (d0 d1 d2 d3 d4 : Int) :
    det4 (evalPoly x00 d0 d1 d2 d3 d4) (evalPoly x01 d0 d1 d2 d3 d4)
         (evalPoly x02 d0 d1 d2 d3 d4) (evalPoly x03 d0 d1 d2 d3 d4)
         (evalPoly x11 d0 d1 d2 d3 d4) (evalPoly x12 d0 d1 d2 d3 d4)
         (evalPoly x13 d0 d1 d2 d3 d4) (evalPoly x22 d0 d1 d2 d3 d4)
         (evalPoly x23 d0 d1 d2 d3 d4) (evalPoly x33 d0 d1 d2 d3 d4) =
      evalPoly d d0 d1 d2 d3 d4 := by
  unfold det4
  rw [← hd, ← hc0, ← hc1, ← hc2, ← hc3, ← hm0, ← hm1, ← hm2, ← hm3, ← hm4, ← hm5]
  simp only [evalPoly_subPoly, evalPoly_addPoly, evalPoly_mulPoly]

def a0 (l0 l1 l2 l3 l4 : Int) : ZSqrt2 := ⟨l0 + 2 * l1 + 2 * l2 + 2 * l3 + l4, 0⟩
def a1 (l0 l1 _l2 l3 l4 : Int) : ZSqrt2 := ⟨l0 - l4, l1 - l3⟩
def a2 (l0 _l1 l2 _l3 l4 : Int) : ZSqrt2 := ⟨l0 - 2 * l2 + l4, 0⟩
def a3 (l0 l1 _l2 l3 l4 : Int) : ZSqrt2 := ⟨l0 - l4, l3 - l1⟩
def a4 (l0 l1 l2 l3 l4 : Int) : ZSqrt2 := ⟨l0 - 2 * l1 + 2 * l2 - 2 * l3 + l4, 0⟩

def entry (l0 l1 l2 l3 l4 : Int) (i j : Nat) : ZSqrt2 :=
  let d := min ((i + 8 - j) % 8) ((j + 8 - i) % 8)
  match d with
  | 0 => a0 l0 l1 l2 l3 l4
  | 1 => a1 l0 l1 l2 l3 l4
  | 2 => a2 l0 l1 l2 l3 l4
  | 3 => a3 l0 l1 l2 l3 l4
  | _ => a4 l0 l1 l2 l3 l4

def detSubset (l0 l1 l2 l3 l4 : Int) (i0 i1 i2 i3 : Nat) : ZSqrt2 :=
  let e := entry l0 l1 l2 l3 l4
  det4 (e i0 i0) (e i0 i1) (e i0 i2) (e i0 i3) (e i1 i1) (e i1 i2) (e i1 i3) (e i2 i2) (e i2 i3) (e i3 i3)

def pD0 : Mon := ⟨1, 0, 0, 0, 0⟩
def pD1 : Mon := ⟨0, 1, 0, 0, 0⟩
def pD2 : Mon := ⟨0, 0, 1, 0, 0⟩
def pD3 : Mon := ⟨0, 0, 0, 1, 0⟩
def pD4 : Mon := ⟨0, 0, 0, 0, 1⟩

def a0P : Poly := [(pD0, ⟨1, 0⟩), (pD1, ⟨3, 0⟩), (pD2, ⟨5, 0⟩), (pD3, ⟨7, 0⟩), (pD4, ⟨8, 0⟩)]
def a1P : Poly := [(pD0, ⟨1, 0⟩), (pD1, ⟨1, 1⟩), (pD2, ⟨1, 1⟩), (pD3, ⟨1, 0⟩)]
def a2P : Poly := [(pD0, ⟨1, 0⟩), (pD1, ⟨1, 0⟩), (pD2, ⟨-1, 0⟩), (pD3, ⟨-1, 0⟩)]
def a3P : Poly := [(pD0, ⟨1, 0⟩), (pD1, ⟨1, -1⟩), (pD2, ⟨1, -1⟩), (pD3, ⟨1, 0⟩)]
def a4P : Poly := [(pD0, ⟨1, 0⟩), (pD1, ⟨-1, 0⟩), (pD2, ⟨1, 0⟩), (pD3, ⟨-1, 0⟩)]

def entryP (i j : Nat) : Poly :=
  let d := min ((i + 8 - j) % 8) ((j + 8 - i) % 8)
  match d with
  | 0 => a0P
  | 1 => a1P
  | 2 => a2P
  | 3 => a3P
  | _ => a4P

private theorem eval_entryP (l0 l1 l2 l3 l4 : Int) (i j : Nat) :
    evalPoly (entryP i j) (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 = entry l0 l1 l2 l3 l4 i j := by
  unfold entryP entry
  generalize min ((i + 8 - j) % 8) ((j + 8 - i) % 8) = d
  match d with
  | 0 =>
    simp only [a0P, a0, evalPoly, Mon.eval, pD0, pD1, pD2, pD3, pD4, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]
    congr 1 <;> grind
  | 1 =>
    simp only [a1P, a1, evalPoly, Mon.eval, pD0, pD1, pD2, pD3, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]
    congr 1 <;> grind
  | 2 =>
    simp only [a2P, a2, evalPoly, Mon.eval, pD0, pD1, pD2, pD3, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]
    congr 1 <;> grind
  | 3 =>
    simp only [a3P, a3, evalPoly, Mon.eval, pD0, pD1, pD2, pD3, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]
    congr 1 <;> grind
  | _ + 4 =>
    simp only [a4P, a4, evalPoly, Mon.eval, pD0, pD1, pD2, pD3, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]
    congr 1 <;> grind
"""
    lines = [header]

    def emit_staged_det(tag, S):
        ms, cs, d = _det4_staged(S)
        i0, i1, i2, i3 = S
        block = [f"/-! ### Staged Canonical Polynomial for {tag} = {S} -/"]
        for idx, m in enumerate(ms):
            block.append(f"private def m{idx}_{tag} : Poly := {_fmt_poly(m)}")
        for idx, c in enumerate(cs):
            block.append(f"private def c{idx}_{tag} : Poly := {_fmt_poly(c)}")
        block.append(f"private def d_{tag} : Poly := {_fmt_poly(d)}")
        block.append(
            f"private theorem det_{tag}_eq (l0 l1 l2 l3 l4 : Int) :\n"
            f"    detSubset l0 l1 l2 l3 l4 {i0} {i1} {i2} {i3} =\n"
            f"      evalPoly d_{tag} (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by\n"
            f"  unfold detSubset; dsimp only\n"
            f"  rw [← eval_entryP l0 l1 l2 l3 l4 {i0} {i0}, ← eval_entryP l0 l1 l2 l3 l4 {i0} {i1},\n"
            f"      ← eval_entryP l0 l1 l2 l3 l4 {i0} {i2}, ← eval_entryP l0 l1 l2 l3 l4 {i0} {i3},\n"
            f"      ← eval_entryP l0 l1 l2 l3 l4 {i1} {i1}, ← eval_entryP l0 l1 l2 l3 l4 {i1} {i2},\n"
            f"      ← eval_entryP l0 l1 l2 l3 l4 {i1} {i3}, ← eval_entryP l0 l1 l2 l3 l4 {i2} {i2},\n"
            f"      ← eval_entryP l0 l1 l2 l3 l4 {i2} {i3}, ← eval_entryP l0 l1 l2 l3 l4 {i3} {i3}]\n"
            f"  exact evalPoly_det4_staged (m0 := m0_{tag}) (m1 := m1_{tag}) (m2 := m2_{tag})\n"
            f"    (m3 := m3_{tag}) (m4 := m4_{tag}) (m5 := m5_{tag})\n"
            f"    (c0 := c0_{tag}) (c1 := c1_{tag}) (c2 := c2_{tag}) (c3 := c3_{tag}) (d := d_{tag})\n"
            f"    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4"
        )
        return "\n".join(block), d

    me_block, d_ME = emit_staged_det("ME", (0, 2, 4, 6))
    lines.append(me_block)

    # Staged factored identity for det_ME_factored
    f_l2 = [((0,0,1,0,0),(512,0)), ((0,0,0,1,0),(512,0)), ((0,0,0,0,1),(512,0))]
    f_l13 = [((0,1,0,0,0),(1,0)), ((0,0,1,0,0),(1,0)), ((0,0,0,1,0),(2,0)), ((0,0,0,0,1),(2,0))]
    f_l04 = [((1,0,0,0,0),(1,0)), ((0,1,0,0,0),(1,0)), ((0,0,1,0,0),(1,0)), ((0,0,0,1,0),(1,0)), ((0,0,0,0,1),(2,0))]
    f_sq = _poly_mul(f_l13, f_l13)
    f_left = _poly_mul(f_l2, f_l04)
    assert _poly_mul(f_left, f_sq) == d_ME
    lines.append(f"""
private def f_l2 : Poly := {_fmt_poly(f_l2)}
private def f_l13 : Poly := {_fmt_poly(f_l13)}
private def f_l04 : Poly := {_fmt_poly(f_l04)}
private def f_sq : Poly := {_fmt_poly(f_sq)}
private def f_left : Poly := {_fmt_poly(f_left)}

theorem det_ME_factored (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 2 4 6 = ⟨512 * l2 * (l1 + l3) * (l1 + l3) * (l0 + l4), 0⟩ := by
  rw [det_ME_eq]
  have h1 : mulPoly f_l13 f_l13 = f_sq := rfl
  have h2 : mulPoly f_l2 f_l04 = f_left := rfl
  have h3 : mulPoly f_left f_sq = d_ME := rfl
  rw [← h3, evalPoly_mulPoly, ← h2, ← h1, evalPoly_mulPoly, evalPoly_mulPoly]
  have e1 : evalPoly f_l2 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 = ⟨512 * l2, 0⟩ := by
    simp only [f_l2, evalPoly, Mon.eval, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]; congr 1 <;> grind
  have e2 : evalPoly f_l13 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 = ⟨l1 + l3, 0⟩ := by
    simp only [f_l13, evalPoly, Mon.eval, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]; congr 1 <;> grind
  have e3 : evalPoly f_l04 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 = ⟨l0 + l4, 0⟩ := by
    simp only [f_l04, evalPoly, Mon.eval, ZSqrt2.zero, HAdd.hAdd, HMul.hMul, Add.add, Mul.mul, ZSqrt2.add, ZSqrt2.mul]; congr 1 <;> grind
  rw [e1, e2, e3]
  dsimp only [HMul.hMul, Mul.mul, ZSqrt2.mul]
  congr 1 <;> grind
""")

    for name, S in ORBITS:
        orb_block, d_S = emit_staged_det(name, S)
        diff_S = _poly_sub(d_ME, d_S)
        lines.append(orb_block)
        lines.append(f"""
private def diff_{name} : Poly := {_fmt_poly(diff_S)}

theorem det_ME_ge_{name} (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 {S[0]} {S[1]} {S[2]} {S[3]}).NonnegPosA := by
  rw [det_ME_eq, det_{name}_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_{name} = diff_{name} := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_{name} (by omega) (by omega) (by omega) (by omega) h4 rfl
""")

    footer = """
/-- Master Universal Theorem: Under Fourier spectral monotonicity `l0 >= l1 >= l2 >= l3 >= l4 >= 0`,
the Clough-Douthett ME square `{0, 2, 4, 6}` dominates all 7 non-ME `D_8`-orbit representatives
(hence all `C(8, 4) = 70` 4-subsets of `C_8`) in the exact ordered ring `Z[sqrt(2)]`. -/
theorem c8_k4_spectral_monotonicity_master (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 2 3).NonnegPosA ∧
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 2 4).NonnegPosA ∧
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 2 5).NonnegPosA ∧
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 3 4).NonnegPosA ∧
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 3 5).NonnegPosA ∧
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 3 6).NonnegPosA ∧
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 4 5).NonnegPosA :=
  ⟨det_ME_ge_orb0123 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4,
   det_ME_ge_orb0124 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4,
   det_ME_ge_orb0125 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4,
   det_ME_ge_orb0134 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4,
   det_ME_ge_orb0135 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4,
   det_ME_ge_orb0136 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4,
   det_ME_ge_orb0145 l0 l1 l2 l3 l4 h01 h12 h23 h34 h4⟩

#print axioms det_ME_factored
#print axioms det_ME_ge_orb0123
#print axioms det_ME_ge_orb0124
#print axioms det_ME_ge_orb0125
#print axioms det_ME_ge_orb0134
#print axioms det_ME_ge_orb0135
#print axioms det_ME_ge_orb0136
#print axioms det_ME_ge_orb0145
#print axioms c8_k4_spectral_monotonicity_master

end C8K4QSqrt2Universal
"""
    lines.append(footer)
    content = "\n".join(lines)
    assert chr(36) not in content
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(content)
    return len(content), hashlib.sha256(content.encode("utf-8")).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-lean", default="")
    args = ap.parse_args()
    sizes = verify_d8_partition()
    certs = compute_exact_certificates()
    print(f"D8_PARTITION_OK total_subsets=70 orbits={len(sizes)} sizes={sizes}")
    for name, (S, terms, min_val) in certs.items():
        print(f"ORBIT {name} S={S} nonzero_terms={len(terms)} neg_terms=0 min_coeff={min_val:.4f}")
    if args.emit_lean:
        nbytes, sha = emit_pure_init_lean(certs, args.emit_lean)
        print(f"EMITTED_LEAN path={args.emit_lean} bytes={nbytes} sha256={sha}")


if __name__ == "__main__":
    main()
