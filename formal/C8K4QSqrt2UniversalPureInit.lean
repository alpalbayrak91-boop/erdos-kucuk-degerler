/-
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

/-! ### Staged Canonical Polynomial for ME = (0, 2, 4, 6) -/
private def m0_ME : Poly := [(⟨1,1,0,0,0⟩, ⟨4,0⟩), (⟨0,2,0,0,0⟩, ⟨8,0⟩), (⟨1,0,1,0,0⟩, ⟨12,0⟩), (⟨0,1,1,0,0⟩, ⟨32,0⟩), (⟨0,0,2,0,0⟩, ⟨24,0⟩), (⟨1,0,0,1,0⟩, ⟨16,0⟩), (⟨0,1,0,1,0⟩, ⟨44,0⟩), (⟨0,0,1,1,0⟩, ⟨68,0⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_ME : Poly := [(⟨1,1,0,0,0⟩, ⟨4,0⟩), (⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨4,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨4,0⟩), (⟨0,0,1,1,0⟩, ⟨-12,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m2_ME : Poly := [(⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨-8,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨8,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m3_ME : Poly := [(⟨0,2,0,0,0⟩, ⟨-4,0⟩), (⟨1,0,1,0,0⟩, ⟨8,0⟩), (⟨0,0,2,0,0⟩, ⟨4,0⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨-8,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,0⟩), (⟨0,0,1,0,1⟩, ⟨8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m4_ME : Poly := [(⟨1,1,0,0,0⟩, ⟨-4,0⟩), (⟨0,2,0,0,0⟩, ⟨-4,0⟩), (⟨1,0,1,0,0⟩, ⟨-4,0⟩), (⟨0,0,2,0,0⟩, ⟨4,0⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-4,0⟩), (⟨0,0,1,1,0⟩, ⟨12,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,0⟩), (⟨0,0,1,0,1⟩, ⟨8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m5_ME : Poly := [(⟨1,1,0,0,0⟩, ⟨-4,0⟩), (⟨1,0,1,0,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨4,0⟩), (⟨0,0,1,1,0⟩, ⟨-4,0⟩)]
private def c0_ME : Poly := [(⟨1,2,0,0,0⟩, ⟨16,0⟩), (⟨0,3,0,0,0⟩, ⟨16,0⟩), (⟨1,1,1,0,0⟩, ⟨96,0⟩), (⟨0,2,1,0,0⟩, ⟨144,0⟩), (⟨1,0,2,0,0⟩, ⟨80,0⟩), (⟨0,1,2,0,0⟩, ⟨240,0⟩), (⟨0,0,3,0,0⟩, ⟨112,0⟩), (⟨1,1,0,1,0⟩, ⟨128,0⟩), (⟨0,2,0,1,0⟩, ⟨176,0⟩), (⟨1,0,1,1,0⟩, ⟨256,0⟩), (⟨0,1,1,1,0⟩, ⟨672,0⟩), (⟨0,0,2,1,0⟩, ⟨496,0⟩), (⟨1,0,0,2,0⟩, ⟨192,0⟩), (⟨0,1,0,2,0⟩, ⟨448,0⟩), (⟨0,0,1,2,0⟩, ⟨704,0⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨128,0⟩), (⟨0,2,0,0,1⟩, ⟨192,0⟩), (⟨1,0,1,0,1⟩, ⟨256,0⟩), (⟨0,1,1,0,1⟩, ⟨768,0⟩), (⟨0,0,2,0,1⟩, ⟨576,0⟩), (⟨1,0,0,1,1⟩, ⟨384,0⟩), (⟨0,1,0,1,1⟩, ⟨1024,0⟩), (⟨0,0,1,1,1⟩, ⟨1664,0⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_ME : Poly := [(⟨1,2,0,0,0⟩, ⟨16,0⟩), (⟨0,3,0,0,0⟩, ⟨16,0⟩), (⟨1,1,1,0,0⟩, ⟨32,0⟩), (⟨0,2,1,0,0⟩, ⟨16,0⟩), (⟨1,0,2,0,0⟩, ⟨16,0⟩), (⟨0,1,2,0,0⟩, ⟨-16,0⟩), (⟨0,0,3,0,0⟩, ⟨-16,0⟩), (⟨1,1,0,1,0⟩, ⟨64,0⟩), (⟨0,2,0,1,0⟩, ⟨48,0⟩), (⟨1,0,1,1,0⟩, ⟨64,0⟩), (⟨0,1,1,1,0⟩, ⟨-32,0⟩), (⟨0,0,2,1,0⟩, ⟨-80,0⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,0,1,2,0⟩, ⟨-128,0⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨1,1,0,0,1⟩, ⟨64,0⟩), (⟨0,2,0,0,1⟩, ⟨64,0⟩), (⟨1,0,1,0,1⟩, ⟨64,0⟩), (⟨0,0,2,0,1⟩, ⟨-64,0⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨64,0⟩), (⟨0,0,1,1,1⟩, ⟨-192,0⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,0⟩), (⟨0,0,1,0,2⟩, ⟨-64,0⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def c2_ME : Poly := [(⟨1,2,0,0,0⟩, ⟨16,0⟩), (⟨0,3,0,0,0⟩, ⟨16,0⟩), (⟨1,1,1,0,0⟩, ⟨-32,0⟩), (⟨0,2,1,0,0⟩, ⟨16,0⟩), (⟨1,0,2,0,0⟩, ⟨-48,0⟩), (⟨0,1,2,0,0⟩, ⟨-16,0⟩), (⟨0,0,3,0,0⟩, ⟨-16,0⟩), (⟨0,2,0,1,0⟩, ⟨48,0⟩), (⟨1,0,1,1,0⟩, ⟨-128,0⟩), (⟨0,1,1,1,0⟩, ⟨32,0⟩), (⟨0,0,2,1,0⟩, ⟨-16,0⟩), (⟨1,0,0,2,0⟩, ⟨-64,0⟩), (⟨0,1,0,2,0⟩, ⟨64,0⟩), (⟨0,0,1,2,0⟩, ⟨64,0⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨0,2,0,0,1⟩, ⟨64,0⟩), (⟨1,0,1,0,1⟩, ⟨-128,0⟩), (⟨0,0,2,0,1⟩, ⟨-64,0⟩), (⟨1,0,0,1,1⟩, ⟨-128,0⟩), (⟨0,1,0,1,1⟩, ⟨128,0⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,0⟩), (⟨0,0,1,0,2⟩, ⟨-64,0⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c3_ME : Poly := [(⟨1,2,0,0,0⟩, ⟨16,0⟩), (⟨0,3,0,0,0⟩, ⟨16,0⟩), (⟨1,1,1,0,0⟩, ⟨32,0⟩), (⟨0,2,1,0,0⟩, ⟨16,0⟩), (⟨1,0,2,0,0⟩, ⟨16,0⟩), (⟨0,1,2,0,0⟩, ⟨-16,0⟩), (⟨0,0,3,0,0⟩, ⟨-16,0⟩), (⟨1,1,0,1,0⟩, ⟨64,0⟩), (⟨0,2,0,1,0⟩, ⟨48,0⟩), (⟨1,0,1,1,0⟩, ⟨64,0⟩), (⟨0,1,1,1,0⟩, ⟨-32,0⟩), (⟨0,0,2,1,0⟩, ⟨-80,0⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,0,1,2,0⟩, ⟨-128,0⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨1,1,0,0,1⟩, ⟨64,0⟩), (⟨0,2,0,0,1⟩, ⟨64,0⟩), (⟨1,0,1,0,1⟩, ⟨64,0⟩), (⟨0,0,2,0,1⟩, ⟨-64,0⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨64,0⟩), (⟨0,0,1,1,1⟩, ⟨-192,0⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,0⟩), (⟨0,0,1,0,2⟩, ⟨-64,0⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def d_ME : Poly := [(⟨1,2,1,0,0⟩, ⟨512,0⟩), (⟨0,3,1,0,0⟩, ⟨512,0⟩), (⟨1,1,2,0,0⟩, ⟨1024,0⟩), (⟨0,2,2,0,0⟩, ⟨1536,0⟩), (⟨1,0,3,0,0⟩, ⟨512,0⟩), (⟨0,1,3,0,0⟩, ⟨1536,0⟩), (⟨0,0,4,0,0⟩, ⟨512,0⟩), (⟨1,2,0,1,0⟩, ⟨512,0⟩), (⟨0,3,0,1,0⟩, ⟨512,0⟩), (⟨1,1,1,1,0⟩, ⟨3072,0⟩), (⟨0,2,1,1,0⟩, ⟨4096,0⟩), (⟨1,0,2,1,0⟩, ⟨2560,0⟩), (⟨0,1,2,1,0⟩, ⟨6656,0⟩), (⟨0,0,3,1,0⟩, ⟨3072,0⟩), (⟨1,1,0,2,0⟩, ⟨2048,0⟩), (⟨0,2,0,2,0⟩, ⟨2560,0⟩), (⟨1,0,1,2,0⟩, ⟨4096,0⟩), (⟨0,1,1,2,0⟩, ⟨9216,0⟩), (⟨0,0,2,2,0⟩, ⟨6656,0⟩), (⟨1,0,0,3,0⟩, ⟨2048,0⟩), (⟨0,1,0,3,0⟩, ⟨4096,0⟩), (⟨0,0,1,3,0⟩, ⟨6144,0⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨512,0⟩), (⟨0,3,0,0,1⟩, ⟨512,0⟩), (⟨1,1,1,0,1⟩, ⟨3072,0⟩), (⟨0,2,1,0,1⟩, ⟨4608,0⟩), (⟨1,0,2,0,1⟩, ⟨2560,0⟩), (⟨0,1,2,0,1⟩, ⟨7680,0⟩), (⟨0,0,3,0,1⟩, ⟨3584,0⟩), (⟨1,1,0,1,1⟩, ⟨4096,0⟩), (⟨0,2,0,1,1⟩, ⟨5632,0⟩), (⟨1,0,1,1,1⟩, ⟨8192,0⟩), (⟨0,1,1,1,1⟩, ⟨21504,0⟩), (⟨0,0,2,1,1⟩, ⟨15872,0⟩), (⟨1,0,0,2,1⟩, ⟨6144,0⟩), (⟨0,1,0,2,1⟩, ⟨14336,0⟩), (⟨0,0,1,2,1⟩, ⟨22528,0⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨2048,0⟩), (⟨0,2,0,0,2⟩, ⟨3072,0⟩), (⟨1,0,1,0,2⟩, ⟨4096,0⟩), (⟨0,1,1,0,2⟩, ⟨12288,0⟩), (⟨0,0,2,0,2⟩, ⟨9216,0⟩), (⟨1,0,0,1,2⟩, ⟨6144,0⟩), (⟨0,1,0,1,2⟩, ⟨16384,0⟩), (⟨0,0,1,1,2⟩, ⟨26624,0⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_ME_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 2 4 6 =
      evalPoly d_ME (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 2,
      ← eval_entryP l0 l1 l2 l3 l4 0 4, ← eval_entryP l0 l1 l2 l3 l4 0 6,
      ← eval_entryP l0 l1 l2 l3 l4 2 2, ← eval_entryP l0 l1 l2 l3 l4 2 4,
      ← eval_entryP l0 l1 l2 l3 l4 2 6, ← eval_entryP l0 l1 l2 l3 l4 4 4,
      ← eval_entryP l0 l1 l2 l3 l4 4 6, ← eval_entryP l0 l1 l2 l3 l4 6 6]
  exact evalPoly_det4_staged (m0 := m0_ME) (m1 := m1_ME) (m2 := m2_ME)
    (m3 := m3_ME) (m4 := m4_ME) (m5 := m5_ME)
    (c0 := c0_ME) (c1 := c1_ME) (c2 := c2_ME) (c3 := c3_ME) (d := d_ME)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def f_l2 : Poly := [(⟨0,0,1,0,0⟩, ⟨512,0⟩), (⟨0,0,0,1,0⟩, ⟨512,0⟩), (⟨0,0,0,0,1⟩, ⟨512,0⟩)]
private def f_l13 : Poly := [(⟨0,1,0,0,0⟩, ⟨1,0⟩), (⟨0,0,1,0,0⟩, ⟨1,0⟩), (⟨0,0,0,1,0⟩, ⟨2,0⟩), (⟨0,0,0,0,1⟩, ⟨2,0⟩)]
private def f_l04 : Poly := [(⟨1,0,0,0,0⟩, ⟨1,0⟩), (⟨0,1,0,0,0⟩, ⟨1,0⟩), (⟨0,0,1,0,0⟩, ⟨1,0⟩), (⟨0,0,0,1,0⟩, ⟨1,0⟩), (⟨0,0,0,0,1⟩, ⟨2,0⟩)]
private def f_sq : Poly := [(⟨0,2,0,0,0⟩, ⟨1,0⟩), (⟨0,1,1,0,0⟩, ⟨2,0⟩), (⟨0,0,2,0,0⟩, ⟨1,0⟩), (⟨0,1,0,1,0⟩, ⟨4,0⟩), (⟨0,0,1,1,0⟩, ⟨4,0⟩), (⟨0,0,0,2,0⟩, ⟨4,0⟩), (⟨0,1,0,0,1⟩, ⟨4,0⟩), (⟨0,0,1,0,1⟩, ⟨4,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩), (⟨0,0,0,0,2⟩, ⟨4,0⟩)]
private def f_left : Poly := [(⟨1,0,1,0,0⟩, ⟨512,0⟩), (⟨0,1,1,0,0⟩, ⟨512,0⟩), (⟨0,0,2,0,0⟩, ⟨512,0⟩), (⟨1,0,0,1,0⟩, ⟨512,0⟩), (⟨0,1,0,1,0⟩, ⟨512,0⟩), (⟨0,0,1,1,0⟩, ⟨1024,0⟩), (⟨0,0,0,2,0⟩, ⟨512,0⟩), (⟨1,0,0,0,1⟩, ⟨512,0⟩), (⟨0,1,0,0,1⟩, ⟨512,0⟩), (⟨0,0,1,0,1⟩, ⟨1536,0⟩), (⟨0,0,0,1,1⟩, ⟨1536,0⟩), (⟨0,0,0,0,2⟩, ⟨1024,0⟩)]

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

/-! ### Staged Canonical Polynomial for orb0123 = (0, 1, 2, 3) -/
private def m0_orb0123 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,-2⟩), (⟨0,2,0,0,0⟩, ⟨6,-2⟩), (⟨1,0,1,0,0⟩, ⟨8,-2⟩), (⟨0,1,1,0,0⟩, ⟨24,-4⟩), (⟨0,0,2,0,0⟩, ⟨22,-2⟩), (⟨1,0,0,1,0⟩, ⟨12,0⟩), (⟨0,1,0,1,0⟩, ⟨40,-2⟩), (⟨0,0,1,1,0⟩, ⟨68,-2⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0123 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,0⟩), (⟨0,2,0,0,0⟩, ⟨2,2⟩), (⟨1,0,1,0,0⟩, ⟨6,0⟩), (⟨0,1,1,0,0⟩, ⟨8,8⟩), (⟨0,0,2,0,0⟩, ⟨6,6⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨10,8⟩), (⟨0,0,1,1,0⟩, ⟨14,8⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,8⟩), (⟨0,0,1,0,1⟩, ⟨8,8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m2_orb0123 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,2⟩), (⟨0,2,0,0,0⟩, ⟨0,2⟩), (⟨1,0,1,0,0⟩, ⟨-2,2⟩), (⟨0,1,1,0,0⟩, ⟨4,4⟩), (⟨0,0,2,0,0⟩, ⟨8,2⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨-2,2⟩), (⟨0,0,1,1,0⟩, ⟨14,2⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,0⟩), (⟨0,0,1,0,1⟩, ⟨8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m3_orb0123 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,0⟩), (⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨2,0⟩), (⟨0,1,1,0,0⟩, ⟨4,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨2,0⟩), (⟨0,0,1,1,0⟩, ⟨-14,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m4_orb0123 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,2⟩), (⟨0,2,0,0,0⟩, ⟨-2,4⟩), (⟨1,0,1,0,0⟩, ⟨-6,2⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-6,4⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-10,6⟩), (⟨0,0,1,1,0⟩, ⟨-14,6⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m5_orb0123 : Poly := [(⟨0,2,0,0,0⟩, ⟨2,0⟩), (⟨1,0,1,0,0⟩, ⟨-4,0⟩), (⟨0,0,2,0,0⟩, ⟨2,0⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨-4,0⟩)]
private def c0_orb0123 : Poly := [(⟨1,2,0,0,0⟩, ⟨12,-8⟩), (⟨0,3,0,0,0⟩, ⟨12,-8⟩), (⟨1,1,1,0,0⟩, ⟨56,-32⟩), (⟨0,2,1,0,0⟩, ⟨76,-40⟩), (⟨1,0,2,0,0⟩, ⟨60,-24⟩), (⟨0,1,2,0,0⟩, ⟨148,-56⟩), (⟨0,0,3,0,0⟩, ⟨84,-24⟩), (⟨1,1,0,1,0⟩, ⟨80,-32⟩), (⟨0,2,0,1,0⟩, ⟨132,-40⟩), (⟨1,0,1,1,0⟩, ⟨176,-32⟩), (⟨0,1,1,1,0⟩, ⟨520,-96⟩), (⟨0,0,2,1,0⟩, ⟨436,-56⟩), (⟨1,0,0,2,0⟩, ⟨128,0⟩), (⟨0,1,0,2,0⟩, ⟨416,-32⟩), (⟨0,0,1,2,0⟩, ⟨672,-32⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨96,-32⟩), (⟨0,2,0,0,1⟩, ⟨160,-32⟩), (⟨1,0,1,0,1⟩, ⟨224,-32⟩), (⟨0,1,1,0,1⟩, ⟨640,-64⟩), (⟨0,0,2,0,1⟩, ⟨544,-32⟩), (⟨1,0,0,1,1⟩, ⟨320,0⟩), (⟨0,1,0,1,1⟩, ⟨992,-32⟩), (⟨0,0,1,1,1⟩, ⟨1632,-32⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0123 : Poly := [(⟨1,2,0,0,0⟩, ⟨-4,4⟩), (⟨0,3,0,0,0⟩, ⟨-4,4⟩), (⟨1,1,1,0,0⟩, ⟨8,8⟩), (⟨0,2,1,0,0⟩, ⟨4,20⟩), (⟨1,0,2,0,0⟩, ⟨28,4⟩), (⟨0,1,2,0,0⟩, ⟨36,36⟩), (⟨0,0,3,0,0⟩, ⟨28,20⟩), (⟨1,1,0,1,0⟩, ⟨32,8⟩), (⟨0,2,0,1,0⟩, ⟨28,36⟩), (⟨1,0,1,1,0⟩, ⟨96,8⟩), (⟨0,1,1,1,0⟩, ⟨136,104⟩), (⟨0,0,2,1,0⟩, ⟨124,68⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨96,48⟩), (⟨0,0,1,2,0⟩, ⟨160,48⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨32,16⟩), (⟨0,2,0,0,1⟩, ⟨32,48⟩), (⟨1,0,1,0,1⟩, ⟨96,16⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨96,80⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨160,112⟩), (⟨0,0,1,1,1⟩, ⟨224,112⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0123 : Poly := [(⟨1,2,0,0,0⟩, ⟨-4,4⟩), (⟨0,3,0,0,0⟩, ⟨-4,4⟩), (⟨1,1,1,0,0⟩, ⟨-8,16⟩), (⟨0,2,1,0,0⟩, ⟨-4,20⟩), (⟨1,0,2,0,0⟩, ⟨12,12⟩), (⟨0,1,2,0,0⟩, ⟨36,28⟩), (⟨0,0,3,0,0⟩, ⟨36,12⟩), (⟨1,1,0,1,0⟩, ⟨-16,16⟩), (⟨0,2,0,1,0⟩, ⟨-12,20⟩), (⟨1,0,1,1,0⟩, ⟨16,16⟩), (⟨0,1,1,1,0⟩, ⟨72,48⟩), (⟨0,0,2,1,0⟩, ⟨132,28⟩), (⟨0,1,0,2,0⟩, ⟨32,16⟩), (⟨0,0,1,2,0⟩, ⟨160,16⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨-32,16⟩), (⟨0,2,0,0,1⟩, ⟨-32,16⟩), (⟨1,0,1,0,1⟩, ⟨-32,16⟩), (⟨0,1,1,0,1⟩, ⟨0,32⟩), (⟨0,0,2,0,1⟩, ⟨96,16⟩), (⟨1,0,0,1,1⟩, ⟨-64,0⟩), (⟨0,1,0,1,1⟩, ⟨-32,16⟩), (⟨0,0,1,1,1⟩, ⟨224,16⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,0⟩), (⟨0,0,1,0,2⟩, ⟨64,0⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c3_orb0123 : Poly := [(⟨1,2,0,0,0⟩, ⟨12,-8⟩), (⟨0,3,0,0,0⟩, ⟨12,-8⟩), (⟨1,1,1,0,0⟩, ⟨40,-24⟩), (⟨0,2,1,0,0⟩, ⟨52,-32⟩), (⟨1,0,2,0,0⟩, ⟨44,-16⟩), (⟨0,1,2,0,0⟩, ⟨84,-32⟩), (⟨0,0,3,0,0⟩, ⟨44,-8⟩), (⟨1,1,0,1,0⟩, ⟨32,-24⟩), (⟨0,2,0,1,0⟩, ⟨44,-48⟩), (⟨1,0,1,1,0⟩, ⟨96,-24⟩), (⟨0,1,1,1,0⟩, ⟨168,-88⟩), (⟨0,0,2,1,0⟩, ⟨140,-40⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨96,-32⟩), (⟨0,0,1,2,0⟩, ⟨160,-32⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨32,-32⟩), (⟨0,2,0,0,1⟩, ⟨32,-64⟩), (⟨1,0,1,0,1⟩, ⟨96,-32⟩), (⟨0,1,1,0,1⟩, ⟨128,-128⟩), (⟨0,0,2,0,1⟩, ⟨96,-64⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨160,-96⟩), (⟨0,0,1,1,1⟩, ⟨224,-96⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,-64⟩), (⟨0,0,1,0,2⟩, ⟨64,-64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def d_orb0123 : Poly := [(⟨1,2,1,0,0⟩, ⟨96,-64⟩), (⟨0,3,1,0,0⟩, ⟨96,-64⟩), (⟨1,1,2,0,0⟩, ⟨320,-192⟩), (⟨0,2,2,0,0⟩, ⟨448,-256⟩), (⟨1,0,3,0,0⟩, ⟨224,-128⟩), (⟨0,1,3,0,0⟩, ⟨608,-320⟩), (⟨0,0,4,0,0⟩, ⟨256,-128⟩), (⟨1,2,0,1,0⟩, ⟨224,-128⟩), (⟨0,3,0,1,0⟩, ⟨224,-128⟩), (⟨1,1,1,1,0⟩, ⟨1216,-512⟩), (⟨0,2,1,1,0⟩, ⟨1856,-704⟩), (⟨1,0,2,1,0⟩, ⟨1248,-384⟩), (⟨0,1,2,1,0⟩, ⟨3680,-1088⟩), (⟨0,0,3,1,0⟩, ⟨2048,-512⟩), (⟨1,1,0,2,0⟩, ⟨1024,-256⟩), (⟨0,2,0,2,0⟩, ⟨1792,-384⟩), (⟨1,0,1,2,0⟩, ⟨2048,-256⟩), (⟨0,1,1,2,0⟩, ⟨6656,-1024⟩), (⟨0,0,2,2,0⟩, ⟨5376,-640⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨3584,-256⟩), (⟨0,0,1,3,0⟩, ⟨5632,-256⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨256,-128⟩), (⟨0,3,0,0,1⟩, ⟨256,-128⟩), (⟨1,1,1,0,1⟩, ⟨1536,-512⟩), (⟨0,2,1,0,1⟩, ⟨2304,-640⟩), (⟨1,0,2,0,1⟩, ⟨1792,-384⟩), (⟨0,1,2,0,1⟩, ⟨4864,-896⟩), (⟨0,0,3,0,1⟩, ⟨2816,-384⟩), (⟨1,1,0,1,1⟩, ⟨2560,-512⟩), (⟨0,2,0,1,1⟩, ⟨4352,-640⟩), (⟨1,0,1,1,1⟩, ⟨5632,-512⟩), (⟨0,1,1,1,1⟩, ⟨16896,-1536⟩), (⟨0,0,2,1,1⟩, ⟨14080,-896⟩), (⟨1,0,0,2,1⟩, ⟨4096,0⟩), (⟨0,1,0,2,1⟩, ⟨13312,-512⟩), (⟨0,0,1,2,1⟩, ⟨21504,-512⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨1536,-256⟩), (⟨0,2,0,0,2⟩, ⟨2560,-256⟩), (⟨1,0,1,0,2⟩, ⟨3584,-256⟩), (⟨0,1,1,0,2⟩, ⟨10240,-512⟩), (⟨0,0,2,0,2⟩, ⟨8704,-256⟩), (⟨1,0,0,1,2⟩, ⟨5120,0⟩), (⟨0,1,0,1,2⟩, ⟨15872,-256⟩), (⟨0,0,1,1,2⟩, ⟨26112,-256⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0123_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 2 3 =
      evalPoly d_orb0123 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 2, ← eval_entryP l0 l1 l2 l3 l4 0 3,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 2,
      ← eval_entryP l0 l1 l2 l3 l4 1 3, ← eval_entryP l0 l1 l2 l3 l4 2 2,
      ← eval_entryP l0 l1 l2 l3 l4 2 3, ← eval_entryP l0 l1 l2 l3 l4 3 3]
  exact evalPoly_det4_staged (m0 := m0_orb0123) (m1 := m1_orb0123) (m2 := m2_orb0123)
    (m3 := m3_orb0123) (m4 := m4_orb0123) (m5 := m5_orb0123)
    (c0 := c0_orb0123) (c1 := c1_orb0123) (c2 := c2_orb0123) (c3 := c3_orb0123) (d := d_orb0123)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0123 : Poly := [(⟨1,2,1,0,0⟩, ⟨416,64⟩), (⟨0,3,1,0,0⟩, ⟨416,64⟩), (⟨1,1,2,0,0⟩, ⟨704,192⟩), (⟨0,2,2,0,0⟩, ⟨1088,256⟩), (⟨1,0,3,0,0⟩, ⟨288,128⟩), (⟨0,1,3,0,0⟩, ⟨928,320⟩), (⟨0,0,4,0,0⟩, ⟨256,128⟩), (⟨1,2,0,1,0⟩, ⟨288,128⟩), (⟨0,3,0,1,0⟩, ⟨288,128⟩), (⟨1,1,1,1,0⟩, ⟨1856,512⟩), (⟨0,2,1,1,0⟩, ⟨2240,704⟩), (⟨1,0,2,1,0⟩, ⟨1312,384⟩), (⟨0,1,2,1,0⟩, ⟨2976,1088⟩), (⟨0,0,3,1,0⟩, ⟨1024,512⟩), (⟨1,1,0,2,0⟩, ⟨1024,256⟩), (⟨0,2,0,2,0⟩, ⟨768,384⟩), (⟨1,0,1,2,0⟩, ⟨2048,256⟩), (⟨0,1,1,2,0⟩, ⟨2560,1024⟩), (⟨0,0,2,2,0⟩, ⟨1280,640⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨512,256⟩), (⟨0,0,1,3,0⟩, ⟨512,256⟩), (⟨1,2,0,0,1⟩, ⟨256,128⟩), (⟨0,3,0,0,1⟩, ⟨256,128⟩), (⟨1,1,1,0,1⟩, ⟨1536,512⟩), (⟨0,2,1,0,1⟩, ⟨2304,640⟩), (⟨1,0,2,0,1⟩, ⟨768,384⟩), (⟨0,1,2,0,1⟩, ⟨2816,896⟩), (⟨0,0,3,0,1⟩, ⟨768,384⟩), (⟨1,1,0,1,1⟩, ⟨1536,512⟩), (⟨0,2,0,1,1⟩, ⟨1280,640⟩), (⟨1,0,1,1,1⟩, ⟨2560,512⟩), (⟨0,1,1,1,1⟩, ⟨4608,1536⟩), (⟨0,0,2,1,1⟩, ⟨1792,896⟩), (⟨1,0,0,2,1⟩, ⟨2048,0⟩), (⟨0,1,0,2,1⟩, ⟨1024,512⟩), (⟨0,0,1,2,1⟩, ⟨1024,512⟩), (⟨1,1,0,0,2⟩, ⟨512,256⟩), (⟨0,2,0,0,2⟩, ⟨512,256⟩), (⟨1,0,1,0,2⟩, ⟨512,256⟩), (⟨0,1,1,0,2⟩, ⟨2048,512⟩), (⟨0,0,2,0,2⟩, ⟨512,256⟩), (⟨1,0,0,1,2⟩, ⟨1024,0⟩), (⟨0,1,0,1,2⟩, ⟨512,256⟩), (⟨0,0,1,1,2⟩, ⟨512,256⟩)]

theorem det_ME_ge_orb0123 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 2 3).NonnegPosA := by
  rw [det_ME_eq, det_orb0123_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0123 = diff_orb0123 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0123 (by omega) (by omega) (by omega) (by omega) h4 rfl

/-! ### Staged Canonical Polynomial for orb0124 = (0, 1, 2, 4) -/
private def m0_orb0124 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,0⟩), (⟨0,2,0,0,0⟩, ⟨8,0⟩), (⟨1,0,1,0,0⟩, ⟨12,0⟩), (⟨0,1,1,0,0⟩, ⟨32,0⟩), (⟨0,0,2,0,0⟩, ⟨24,0⟩), (⟨1,0,0,1,0⟩, ⟨16,0⟩), (⟨0,1,0,1,0⟩, ⟨44,0⟩), (⟨0,0,1,1,0⟩, ⟨68,0⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0124 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,2⟩), (⟨0,2,0,0,0⟩, ⟨2,4⟩), (⟨1,0,1,0,0⟩, ⟨6,2⟩), (⟨0,1,1,0,0⟩, ⟨8,8⟩), (⟨0,0,2,0,0⟩, ⟨6,4⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨10,6⟩), (⟨0,0,1,1,0⟩, ⟨14,6⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,8⟩), (⟨0,0,1,0,1⟩, ⟨8,8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m2_orb0124 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,2⟩), (⟨0,2,0,0,0⟩, ⟨-2,4⟩), (⟨1,0,1,0,0⟩, ⟨-6,2⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-6,4⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-10,6⟩), (⟨0,0,1,1,0⟩, ⟨-14,6⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m3_orb0124 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,0⟩), (⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨4,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨4,0⟩), (⟨0,0,1,1,0⟩, ⟨-12,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m4_orb0124 : Poly := [(⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨-8,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨8,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m5_orb0124 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,-2⟩), (⟨0,2,0,0,0⟩, ⟨2,0⟩), (⟨1,0,1,0,0⟩, ⟨-2,-2⟩), (⟨0,0,2,0,0⟩, ⟨-2,0⟩), (⟨0,1,0,1,0⟩, ⟨2,2⟩), (⟨0,0,1,1,0⟩, ⟨-2,2⟩)]
private def c0_orb0124 : Poly := [(⟨1,2,0,0,0⟩, ⟨4,0⟩), (⟨0,3,0,0,0⟩, ⟨4,0⟩), (⟨1,1,1,0,0⟩, ⟨40,0⟩), (⟨0,2,1,0,0⟩, ⟨68,0⟩), (⟨1,0,2,0,0⟩, ⟨52,0⟩), (⟨0,1,2,0,0⟩, ⟨156,0⟩), (⟨0,0,3,0,0⟩, ⟨92,0⟩), (⟨1,1,0,1,0⟩, ⟨80,0⟩), (⟨0,2,0,1,0⟩, ⟨140,0⟩), (⟨1,0,1,1,0⟩, ⟨176,0⟩), (⟨0,1,1,1,0⟩, ⟨536,0⟩), (⟨0,0,2,1,0⟩, ⟨444,0⟩), (⟨1,0,0,2,0⟩, ⟨128,0⟩), (⟨0,1,0,2,0⟩, ⟨416,0⟩), (⟨0,0,1,2,0⟩, ⟨672,0⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨96,0⟩), (⟨0,2,0,0,1⟩, ⟨160,0⟩), (⟨1,0,1,0,1⟩, ⟨224,0⟩), (⟨0,1,1,0,1⟩, ⟨640,0⟩), (⟨0,0,2,0,1⟩, ⟨544,0⟩), (⟨1,0,0,1,1⟩, ⟨320,0⟩), (⟨0,1,0,1,1⟩, ⟨992,0⟩), (⟨0,0,1,1,1⟩, ⟨1632,0⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0124 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨32,16⟩), (⟨0,2,1,0,0⟩, ⟨40,32⟩), (⟨1,0,2,0,0⟩, ⟨24,16⟩), (⟨0,1,2,0,0⟩, ⟨56,64⟩), (⟨0,0,3,0,0⟩, ⟨24,32⟩), (⟨1,1,0,1,0⟩, ⟨48,16⟩), (⟨0,2,0,1,0⟩, ⟨56,32⟩), (⟨1,0,1,1,0⟩, ⟨80,16⟩), (⟨0,1,1,1,0⟩, ⟨160,112⟩), (⟨0,0,2,1,0⟩, ⟨104,80⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨112,48⟩), (⟨0,0,1,2,0⟩, ⟨144,48⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨48,16⟩), (⟨0,2,0,0,1⟩, ⟨48,32⟩), (⟨1,0,1,0,1⟩, ⟨80,16⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨80,96⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨176,112⟩), (⟨0,0,1,1,1⟩, ⟨208,112⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0124 : Poly := [(⟨1,2,0,0,0⟩, ⟨0,4⟩), (⟨0,3,0,0,0⟩, ⟨0,4⟩), (⟨1,1,1,0,0⟩, ⟨0,16⟩), (⟨0,2,1,0,0⟩, ⟨16,20⟩), (⟨1,0,2,0,0⟩, ⟨0,12⟩), (⟨0,1,2,0,0⟩, ⟨48,28⟩), (⟨0,0,3,0,0⟩, ⟨32,12⟩), (⟨1,1,0,1,0⟩, ⟨-32,16⟩), (⟨0,2,0,1,0⟩, ⟨-16,20⟩), (⟨1,0,1,1,0⟩, ⟨-32,16⟩), (⟨0,1,1,1,0⟩, ⟨64,48⟩), (⟨0,0,2,1,0⟩, ⟨112,28⟩), (⟨1,0,0,2,0⟩, ⟨-32,0⟩), (⟨0,1,0,2,0⟩, ⟨16,16⟩), (⟨0,0,1,2,0⟩, ⟨144,16⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨-48,16⟩), (⟨0,2,0,0,1⟩, ⟨-32,16⟩), (⟨1,0,1,0,1⟩, ⟨-48,16⟩), (⟨0,1,1,0,1⟩, ⟨32,32⟩), (⟨0,0,2,0,1⟩, ⟨96,16⟩), (⟨1,0,0,1,1⟩, ⟨-96,0⟩), (⟨0,1,0,1,1⟩, ⟨-48,16⟩), (⟨0,0,1,1,1⟩, ⟨208,16⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,0⟩), (⟨0,0,1,0,2⟩, ⟨64,0⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c3_orb0124 : Poly := [(⟨1,2,0,0,0⟩, ⟨-4,4⟩), (⟨0,3,0,0,0⟩, ⟨-4,4⟩), (⟨1,1,1,0,0⟩, ⟨8,0⟩), (⟨0,2,1,0,0⟩, ⟨-4,4⟩), (⟨1,0,2,0,0⟩, ⟨28,-4⟩), (⟨0,1,2,0,0⟩, ⟨20,-4⟩), (⟨0,0,3,0,0⟩, ⟨20,-4⟩), (⟨0,2,0,1,0⟩, ⟨-44,4⟩), (⟨1,0,1,1,0⟩, ⟨64,0⟩), (⟨0,1,1,1,0⟩, ⟨-40,0⟩), (⟨0,0,2,1,0⟩, ⟨20,-4⟩), (⟨1,0,0,2,0⟩, ⟨32,0⟩), (⟨0,1,0,2,0⟩, ⟨-96,0⟩), (⟨0,0,1,2,0⟩, ⟨-64,0⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨0,2,0,0,1⟩, ⟨-48,0⟩), (⟨1,0,1,0,1⟩, ⟨96,0⟩), (⟨0,0,2,0,1⟩, ⟨80,0⟩), (⟨1,0,0,1,1⟩, ⟨96,0⟩), (⟨0,1,0,1,1⟩, ⟨-160,0⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,0⟩), (⟨0,0,1,0,2⟩, ⟨64,0⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def d_orb0124 : Poly := [(⟨1,2,1,0,0⟩, ⟨128,-64⟩), (⟨0,3,1,0,0⟩, ⟨128,-64⟩), (⟨1,1,2,0,0⟩, ⟨384,-128⟩), (⟨0,2,2,0,0⟩, ⟨576,-192⟩), (⟨1,0,3,0,0⟩, ⟨256,-64⟩), (⟨0,1,3,0,0⟩, ⟨768,-192⟩), (⟨0,0,4,0,0⟩, ⟨320,-64⟩), (⟨1,2,0,1,0⟩, ⟨256,-64⟩), (⟨0,3,0,1,0⟩, ⟨256,-64⟩), (⟨1,1,1,1,0⟩, ⟨1536,-256⟩), (⟨0,2,1,1,0⟩, ⟨2304,-384⟩), (⟨1,0,2,1,0⟩, ⟨1536,-192⟩), (⟨0,1,2,1,0⟩, ⟨4480,-576⟩), (⟨0,0,3,1,0⟩, ⟨2432,-256⟩), (⟨1,1,0,2,0⟩, ⟨1280,-128⟩), (⟨0,2,0,2,0⟩, ⟨1856,-192⟩), (⟨1,0,1,2,0⟩, ⟨2560,-128⟩), (⟨0,1,1,2,0⟩, ⟨7296,-512⟩), (⟨0,0,2,2,0⟩, ⟨5952,-320⟩), (⟨1,0,0,3,0⟩, ⟨1280,0⟩), (⟨0,1,0,3,0⟩, ⟨3584,-128⟩), (⟨0,0,1,3,0⟩, ⟨5888,-128⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨320,-64⟩), (⟨0,3,0,0,1⟩, ⟨320,-64⟩), (⟨1,1,1,0,1⟩, ⟨1920,-256⟩), (⟨0,2,1,0,1⟩, ⟨2880,-320⟩), (⟨1,0,2,0,1⟩, ⟨1856,-192⟩), (⟨0,1,2,0,1⟩, ⟨5568,-448⟩), (⟨0,0,3,0,1⟩, ⟨3008,-192⟩), (⟨1,1,0,1,1⟩, ⟨3072,-256⟩), (⟨0,2,0,1,1⟩, ⟨4544,-320⟩), (⟨1,0,1,1,1⟩, ⟨6144,-256⟩), (⟨0,1,1,1,1⟩, ⟨18048,-768⟩), (⟨0,0,2,1,1⟩, ⟨14784,-448⟩), (⟨1,0,0,2,1⟩, ⟨4608,0⟩), (⟨0,1,0,2,1⟩, ⟨13312,-256⟩), (⟨0,0,1,2,1⟩, ⟨22016,-256⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨1792,-128⟩), (⟨0,2,0,0,2⟩, ⟨2688,-128⟩), (⟨1,0,1,0,2⟩, ⟨3584,-128⟩), (⟨0,1,1,0,2⟩, ⟨10752,-256⟩), (⟨0,0,2,0,2⟩, ⟨8832,-128⟩), (⟨1,0,0,1,2⟩, ⟨5376,0⟩), (⟨0,1,0,1,2⟩, ⟨15872,-128⟩), (⟨0,0,1,1,2⟩, ⟨26368,-128⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0124_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 2 4 =
      evalPoly d_orb0124 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 2, ← eval_entryP l0 l1 l2 l3 l4 0 4,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 2,
      ← eval_entryP l0 l1 l2 l3 l4 1 4, ← eval_entryP l0 l1 l2 l3 l4 2 2,
      ← eval_entryP l0 l1 l2 l3 l4 2 4, ← eval_entryP l0 l1 l2 l3 l4 4 4]
  exact evalPoly_det4_staged (m0 := m0_orb0124) (m1 := m1_orb0124) (m2 := m2_orb0124)
    (m3 := m3_orb0124) (m4 := m4_orb0124) (m5 := m5_orb0124)
    (c0 := c0_orb0124) (c1 := c1_orb0124) (c2 := c2_orb0124) (c3 := c3_orb0124) (d := d_orb0124)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0124 : Poly := [(⟨1,2,1,0,0⟩, ⟨384,64⟩), (⟨0,3,1,0,0⟩, ⟨384,64⟩), (⟨1,1,2,0,0⟩, ⟨640,128⟩), (⟨0,2,2,0,0⟩, ⟨960,192⟩), (⟨1,0,3,0,0⟩, ⟨256,64⟩), (⟨0,1,3,0,0⟩, ⟨768,192⟩), (⟨0,0,4,0,0⟩, ⟨192,64⟩), (⟨1,2,0,1,0⟩, ⟨256,64⟩), (⟨0,3,0,1,0⟩, ⟨256,64⟩), (⟨1,1,1,1,0⟩, ⟨1536,256⟩), (⟨0,2,1,1,0⟩, ⟨1792,384⟩), (⟨1,0,2,1,0⟩, ⟨1024,192⟩), (⟨0,1,2,1,0⟩, ⟨2176,576⟩), (⟨0,0,3,1,0⟩, ⟨640,256⟩), (⟨1,1,0,2,0⟩, ⟨768,128⟩), (⟨0,2,0,2,0⟩, ⟨704,192⟩), (⟨1,0,1,2,0⟩, ⟨1536,128⟩), (⟨0,1,1,2,0⟩, ⟨1920,512⟩), (⟨0,0,2,2,0⟩, ⟨704,320⟩), (⟨1,0,0,3,0⟩, ⟨768,0⟩), (⟨0,1,0,3,0⟩, ⟨512,128⟩), (⟨0,0,1,3,0⟩, ⟨256,128⟩), (⟨1,2,0,0,1⟩, ⟨192,64⟩), (⟨0,3,0,0,1⟩, ⟨192,64⟩), (⟨1,1,1,0,1⟩, ⟨1152,256⟩), (⟨0,2,1,0,1⟩, ⟨1728,320⟩), (⟨1,0,2,0,1⟩, ⟨704,192⟩), (⟨0,1,2,0,1⟩, ⟨2112,448⟩), (⟨0,0,3,0,1⟩, ⟨576,192⟩), (⟨1,1,0,1,1⟩, ⟨1024,256⟩), (⟨0,2,0,1,1⟩, ⟨1088,320⟩), (⟨1,0,1,1,1⟩, ⟨2048,256⟩), (⟨0,1,1,1,1⟩, ⟨3456,768⟩), (⟨0,0,2,1,1⟩, ⟨1088,448⟩), (⟨1,0,0,2,1⟩, ⟨1536,0⟩), (⟨0,1,0,2,1⟩, ⟨1024,256⟩), (⟨0,0,1,2,1⟩, ⟨512,256⟩), (⟨1,1,0,0,2⟩, ⟨256,128⟩), (⟨0,2,0,0,2⟩, ⟨384,128⟩), (⟨1,0,1,0,2⟩, ⟨512,128⟩), (⟨0,1,1,0,2⟩, ⟨1536,256⟩), (⟨0,0,2,0,2⟩, ⟨384,128⟩), (⟨1,0,0,1,2⟩, ⟨768,0⟩), (⟨0,1,0,1,2⟩, ⟨512,128⟩), (⟨0,0,1,1,2⟩, ⟨256,128⟩)]

theorem det_ME_ge_orb0124 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 2 4).NonnegPosA := by
  rw [det_ME_eq, det_orb0124_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0124 = diff_orb0124 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0124 (by omega) (by omega) (by omega) (by omega) h4 rfl

/-! ### Staged Canonical Polynomial for orb0125 = (0, 1, 2, 5) -/
private def m0_orb0125 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,2⟩), (⟨0,2,0,0,0⟩, ⟨6,2⟩), (⟨1,0,1,0,0⟩, ⟨8,2⟩), (⟨0,1,1,0,0⟩, ⟨24,4⟩), (⟨0,0,2,0,0⟩, ⟨22,2⟩), (⟨1,0,0,1,0⟩, ⟨12,0⟩), (⟨0,1,0,1,0⟩, ⟨40,2⟩), (⟨0,0,1,1,0⟩, ⟨68,2⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0125 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,2⟩), (⟨0,2,0,0,0⟩, ⟨4,2⟩), (⟨1,0,1,0,0⟩, ⟨4,2⟩), (⟨0,1,1,0,0⟩, ⟨8,8⟩), (⟨0,0,2,0,0⟩, ⟨4,6⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨12,6⟩), (⟨0,0,1,1,0⟩, ⟨12,6⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,8⟩), (⟨0,0,1,0,1⟩, ⟨8,8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m2_orb0125 : Poly := [(⟨0,2,0,0,0⟩, ⟨2,0⟩), (⟨1,0,1,0,0⟩, ⟨-4,0⟩), (⟨0,0,2,0,0⟩, ⟨-6,0⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨12,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m3_orb0125 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,2⟩), (⟨0,2,0,0,0⟩, ⟨0,2⟩), (⟨1,0,1,0,0⟩, ⟨2,2⟩), (⟨0,1,1,0,0⟩, ⟨-4,4⟩), (⟨0,0,2,0,0⟩, ⟨-8,2⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨2,2⟩), (⟨0,0,1,1,0⟩, ⟨-14,2⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m4_orb0125 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,0⟩), (⟨0,2,0,0,0⟩, ⟨-2,2⟩), (⟨1,0,1,0,0⟩, ⟨-6,0⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-6,6⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-10,8⟩), (⟨0,0,1,1,0⟩, ⟨-14,8⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m5_orb0125 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,0⟩), (⟨1,0,1,0,0⟩, ⟨-2,0⟩), (⟨0,1,1,0,0⟩, ⟨4,0⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨-2,0⟩), (⟨0,0,1,1,0⟩, ⟨-2,0⟩)]
private def c0_orb0125 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨48,0⟩), (⟨0,2,1,0,0⟩, ⟨72,0⟩), (⟨1,0,2,0,0⟩, ⟨40,0⟩), (⟨0,1,2,0,0⟩, ⟨152,0⟩), (⟨0,0,3,0,0⟩, ⟨88,0⟩), (⟨1,1,0,1,0⟩, ⟨96,0⟩), (⟨0,2,0,1,0⟩, ⟨120,0⟩), (⟨1,0,1,1,0⟩, ⟨160,0⟩), (⟨0,1,1,1,0⟩, ⟨528,0⟩), (⟨0,0,2,1,0⟩, ⟨472,0⟩), (⟨1,0,0,2,0⟩, ⟨128,0⟩), (⟨0,1,0,2,0⟩, ⟨384,0⟩), (⟨0,0,1,2,0⟩, ⟨704,0⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨128,0⟩), (⟨0,2,0,0,1⟩, ⟨160,0⟩), (⟨1,0,1,0,1⟩, ⟨192,0⟩), (⟨0,1,1,0,1⟩, ⟨640,0⟩), (⟨0,0,2,0,1⟩, ⟨544,0⟩), (⟨1,0,0,1,1⟩, ⟨320,0⟩), (⟨0,1,0,1,1⟩, ⟨960,0⟩), (⟨0,0,1,1,1⟩, ⟨1664,0⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0125 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,4⟩), (⟨0,3,0,0,0⟩, ⟨8,4⟩), (⟨1,1,1,0,0⟩, ⟨32,16⟩), (⟨0,2,1,0,0⟩, ⟨40,28⟩), (⟨1,0,2,0,0⟩, ⟨24,12⟩), (⟨0,1,2,0,0⟩, ⟨56,60⟩), (⟨0,0,3,0,0⟩, ⟨24,36⟩), (⟨1,1,0,1,0⟩, ⟨48,16⟩), (⟨0,2,0,1,0⟩, ⟨56,28⟩), (⟨1,0,1,1,0⟩, ⟨80,16⟩), (⟨0,1,1,1,0⟩, ⟨160,112⟩), (⟨0,0,2,1,0⟩, ⟨104,84⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨112,48⟩), (⟨0,0,1,2,0⟩, ⟨144,48⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨48,16⟩), (⟨0,2,0,0,1⟩, ⟨48,32⟩), (⟨1,0,1,0,1⟩, ⟨80,16⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨80,96⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨176,112⟩), (⟨0,0,1,1,1⟩, ⟨208,112⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0125 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨16,0⟩), (⟨0,2,1,0,0⟩, ⟨40,0⟩), (⟨1,0,2,0,0⟩, ⟨8,0⟩), (⟨0,1,2,0,0⟩, ⟨88,0⟩), (⟨0,0,3,0,0⟩, ⟨56,0⟩), (⟨0,2,0,1,0⟩, ⟨24,0⟩), (⟨0,1,1,1,0⟩, ⟨112,0⟩), (⟨0,0,2,1,0⟩, ⟨152,0⟩), (⟨0,1,0,2,0⟩, ⟨32,0⟩), (⟨0,0,1,2,0⟩, ⟨160,0⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨-32,0⟩), (⟨1,0,1,0,1⟩, ⟨-32,0⟩), (⟨0,1,1,0,1⟩, ⟨64,0⟩), (⟨0,0,2,0,1⟩, ⟨128,0⟩), (⟨1,0,0,1,1⟩, ⟨-64,0⟩), (⟨0,1,0,1,1⟩, ⟨-32,0⟩), (⟨0,0,1,1,1⟩, ⟨224,0⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,0⟩), (⟨0,0,1,0,2⟩, ⟨64,0⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c3_orb0125 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,-4⟩), (⟨0,3,0,0,0⟩, ⟨8,-4⟩), (⟨1,1,1,0,0⟩, ⟨32,-16⟩), (⟨0,2,1,0,0⟩, ⟨40,-28⟩), (⟨1,0,2,0,0⟩, ⟨24,-12⟩), (⟨0,1,2,0,0⟩, ⟨56,-60⟩), (⟨0,0,3,0,0⟩, ⟨24,-36⟩), (⟨1,1,0,1,0⟩, ⟨48,-16⟩), (⟨0,2,0,1,0⟩, ⟨56,-28⟩), (⟨1,0,1,1,0⟩, ⟨80,-16⟩), (⟨0,1,1,1,0⟩, ⟨160,-112⟩), (⟨0,0,2,1,0⟩, ⟨104,-84⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨112,-48⟩), (⟨0,0,1,2,0⟩, ⟨144,-48⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨48,-16⟩), (⟨0,2,0,0,1⟩, ⟨48,-32⟩), (⟨1,0,1,0,1⟩, ⟨80,-16⟩), (⟨0,1,1,0,1⟩, ⟨128,-128⟩), (⟨0,0,2,0,1⟩, ⟨80,-96⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨176,-112⟩), (⟨0,0,1,1,1⟩, ⟨208,-112⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,-64⟩), (⟨0,0,1,0,2⟩, ⟨64,-64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def d_orb0125 : Poly := [(⟨1,2,1,0,0⟩, ⟨64,0⟩), (⟨0,3,1,0,0⟩, ⟨64,0⟩), (⟨1,1,2,0,0⟩, ⟨256,0⟩), (⟨0,2,2,0,0⟩, ⟨320,0⟩), (⟨1,0,3,0,0⟩, ⟨192,0⟩), (⟨0,1,3,0,0⟩, ⟨448,0⟩), (⟨0,0,4,0,0⟩, ⟨192,0⟩), (⟨1,2,0,1,0⟩, ⟨192,0⟩), (⟨0,3,0,1,0⟩, ⟨192,0⟩), (⟨1,1,1,1,0⟩, ⟨1152,0⟩), (⟨0,2,1,1,0⟩, ⟨1664,0⟩), (⟨1,0,2,1,0⟩, ⟨1216,0⟩), (⟨0,1,2,1,0⟩, ⟨3648,0⟩), (⟨0,0,3,1,0⟩, ⟨2176,0⟩), (⟨1,1,0,2,0⟩, ⟨1024,0⟩), (⟨0,2,0,2,0⟩, ⟨1472,0⟩), (⟨1,0,1,2,0⟩, ⟨2048,0⟩), (⟨0,1,1,2,0⟩, ⟨6528,0⟩), (⟨0,0,2,2,0⟩, ⟨5824,0⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨3328,0⟩), (⟨0,0,1,3,0⟩, ⟨5888,0⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨320,0⟩), (⟨0,3,0,0,1⟩, ⟨320,0⟩), (⟨1,1,1,0,1⟩, ⟨1664,0⟩), (⟨0,2,1,0,1⟩, ⟨2368,0⟩), (⟨1,0,2,0,1⟩, ⟨1600,0⟩), (⟨0,1,2,0,1⟩, ⟨4800,0⟩), (⟨0,0,3,0,1⟩, ⟨2752,0⟩), (⟨1,1,0,1,1⟩, ⟨2816,0⟩), (⟨0,2,0,1,1⟩, ⟨4032,0⟩), (⟨1,0,1,1,1⟩, ⟨5376,0⟩), (⟨0,1,1,1,1⟩, ⟨16768,0⟩), (⟨0,0,2,1,1⟩, ⟨14528,0⟩), (⟨1,0,0,2,1⟩, ⟨4096,0⟩), (⟨0,1,0,2,1⟩, ⟨12800,0⟩), (⟨0,0,1,2,1⟩, ⟨22016,0⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨1792,0⟩), (⟨0,2,0,0,2⟩, ⟨2560,0⟩), (⟨1,0,1,0,2⟩, ⟨3328,0⟩), (⟨0,1,1,0,2⟩, ⟨10240,0⟩), (⟨0,0,2,0,2⟩, ⟨8704,0⟩), (⟨1,0,0,1,2⟩, ⟨5120,0⟩), (⟨0,1,0,1,2⟩, ⟨15616,0⟩), (⟨0,0,1,1,2⟩, ⟨26368,0⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0125_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 2 5 =
      evalPoly d_orb0125 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 2, ← eval_entryP l0 l1 l2 l3 l4 0 5,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 2,
      ← eval_entryP l0 l1 l2 l3 l4 1 5, ← eval_entryP l0 l1 l2 l3 l4 2 2,
      ← eval_entryP l0 l1 l2 l3 l4 2 5, ← eval_entryP l0 l1 l2 l3 l4 5 5]
  exact evalPoly_det4_staged (m0 := m0_orb0125) (m1 := m1_orb0125) (m2 := m2_orb0125)
    (m3 := m3_orb0125) (m4 := m4_orb0125) (m5 := m5_orb0125)
    (c0 := c0_orb0125) (c1 := c1_orb0125) (c2 := c2_orb0125) (c3 := c3_orb0125) (d := d_orb0125)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0125 : Poly := [(⟨1,2,1,0,0⟩, ⟨448,0⟩), (⟨0,3,1,0,0⟩, ⟨448,0⟩), (⟨1,1,2,0,0⟩, ⟨768,0⟩), (⟨0,2,2,0,0⟩, ⟨1216,0⟩), (⟨1,0,3,0,0⟩, ⟨320,0⟩), (⟨0,1,3,0,0⟩, ⟨1088,0⟩), (⟨0,0,4,0,0⟩, ⟨320,0⟩), (⟨1,2,0,1,0⟩, ⟨320,0⟩), (⟨0,3,0,1,0⟩, ⟨320,0⟩), (⟨1,1,1,1,0⟩, ⟨1920,0⟩), (⟨0,2,1,1,0⟩, ⟨2432,0⟩), (⟨1,0,2,1,0⟩, ⟨1344,0⟩), (⟨0,1,2,1,0⟩, ⟨3008,0⟩), (⟨0,0,3,1,0⟩, ⟨896,0⟩), (⟨1,1,0,2,0⟩, ⟨1024,0⟩), (⟨0,2,0,2,0⟩, ⟨1088,0⟩), (⟨1,0,1,2,0⟩, ⟨2048,0⟩), (⟨0,1,1,2,0⟩, ⟨2688,0⟩), (⟨0,0,2,2,0⟩, ⟨832,0⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨768,0⟩), (⟨0,0,1,3,0⟩, ⟨256,0⟩), (⟨1,2,0,0,1⟩, ⟨192,0⟩), (⟨0,3,0,0,1⟩, ⟨192,0⟩), (⟨1,1,1,0,1⟩, ⟨1408,0⟩), (⟨0,2,1,0,1⟩, ⟨2240,0⟩), (⟨1,0,2,0,1⟩, ⟨960,0⟩), (⟨0,1,2,0,1⟩, ⟨2880,0⟩), (⟨0,0,3,0,1⟩, ⟨832,0⟩), (⟨1,1,0,1,1⟩, ⟨1280,0⟩), (⟨0,2,0,1,1⟩, ⟨1600,0⟩), (⟨1,0,1,1,1⟩, ⟨2816,0⟩), (⟨0,1,1,1,1⟩, ⟨4736,0⟩), (⟨0,0,2,1,1⟩, ⟨1344,0⟩), (⟨1,0,0,2,1⟩, ⟨2048,0⟩), (⟨0,1,0,2,1⟩, ⟨1536,0⟩), (⟨0,0,1,2,1⟩, ⟨512,0⟩), (⟨1,1,0,0,2⟩, ⟨256,0⟩), (⟨0,2,0,0,2⟩, ⟨512,0⟩), (⟨1,0,1,0,2⟩, ⟨768,0⟩), (⟨0,1,1,0,2⟩, ⟨2048,0⟩), (⟨0,0,2,0,2⟩, ⟨512,0⟩), (⟨1,0,0,1,2⟩, ⟨1024,0⟩), (⟨0,1,0,1,2⟩, ⟨768,0⟩), (⟨0,0,1,1,2⟩, ⟨256,0⟩)]

theorem det_ME_ge_orb0125 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 2 5).NonnegPosA := by
  rw [det_ME_eq, det_orb0125_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0125 = diff_orb0125 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0125 (by omega) (by omega) (by omega) (by omega) h4 rfl

/-! ### Staged Canonical Polynomial for orb0134 = (0, 1, 3, 4) -/
private def m0_orb0134 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,-2⟩), (⟨0,2,0,0,0⟩, ⟨6,-2⟩), (⟨1,0,1,0,0⟩, ⟨8,-2⟩), (⟨0,1,1,0,0⟩, ⟨24,-4⟩), (⟨0,0,2,0,0⟩, ⟨22,-2⟩), (⟨1,0,0,1,0⟩, ⟨12,0⟩), (⟨0,1,0,1,0⟩, ⟨40,-2⟩), (⟨0,0,1,1,0⟩, ⟨68,-2⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0134 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,0⟩), (⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨2,0⟩), (⟨0,1,1,0,0⟩, ⟨4,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨2,0⟩), (⟨0,0,1,1,0⟩, ⟨-14,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m2_orb0134 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,2⟩), (⟨0,2,0,0,0⟩, ⟨-2,4⟩), (⟨1,0,1,0,0⟩, ⟨-6,2⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-6,4⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-10,6⟩), (⟨0,0,1,1,0⟩, ⟨-14,6⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m3_orb0134 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,-2⟩), (⟨0,2,0,0,0⟩, ⟨4,-2⟩), (⟨1,0,1,0,0⟩, ⟨4,-2⟩), (⟨0,1,1,0,0⟩, ⟨8,-8⟩), (⟨0,0,2,0,0⟩, ⟨4,-6⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨12,-6⟩), (⟨0,0,1,1,0⟩, ⟨12,-6⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,-8⟩), (⟨0,0,1,0,1⟩, ⟨8,-8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m4_orb0134 : Poly := [(⟨0,2,0,0,0⟩, ⟨2,0⟩), (⟨1,0,1,0,0⟩, ⟨-4,0⟩), (⟨0,0,2,0,0⟩, ⟨-6,0⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨12,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m5_orb0134 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,-2⟩), (⟨0,2,0,0,0⟩, ⟨4,-2⟩), (⟨1,0,1,0,0⟩, ⟨2,-2⟩), (⟨0,1,1,0,0⟩, ⟨4,-4⟩), (⟨0,0,2,0,0⟩, ⟨4,-2⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨2,-2⟩), (⟨0,0,1,1,0⟩, ⟨2,-2⟩)]
private def c0_orb0134 : Poly := [(⟨1,2,0,0,0⟩, ⟨4,0⟩), (⟨0,3,0,0,0⟩, ⟨4,0⟩), (⟨1,1,1,0,0⟩, ⟨40,0⟩), (⟨0,2,1,0,0⟩, ⟨68,0⟩), (⟨1,0,2,0,0⟩, ⟨52,0⟩), (⟨0,1,2,0,0⟩, ⟨156,0⟩), (⟨0,0,3,0,0⟩, ⟨92,0⟩), (⟨1,1,0,1,0⟩, ⟨80,0⟩), (⟨0,2,0,1,0⟩, ⟨140,0⟩), (⟨1,0,1,1,0⟩, ⟨176,0⟩), (⟨0,1,1,1,0⟩, ⟨536,0⟩), (⟨0,0,2,1,0⟩, ⟨444,0⟩), (⟨1,0,0,2,0⟩, ⟨128,0⟩), (⟨0,1,0,2,0⟩, ⟨416,0⟩), (⟨0,0,1,2,0⟩, ⟨672,0⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨96,0⟩), (⟨0,2,0,0,1⟩, ⟨160,0⟩), (⟨1,0,1,0,1⟩, ⟨224,0⟩), (⟨0,1,1,0,1⟩, ⟨640,0⟩), (⟨0,0,2,0,1⟩, ⟨544,0⟩), (⟨1,0,0,1,1⟩, ⟨320,0⟩), (⟨0,1,0,1,1⟩, ⟨992,0⟩), (⟨0,0,1,1,1⟩, ⟨1632,0⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0134 : Poly := [(⟨1,2,0,0,0⟩, ⟨0,4⟩), (⟨0,3,0,0,0⟩, ⟨0,4⟩), (⟨1,1,1,0,0⟩, ⟨16,16⟩), (⟨0,2,1,0,0⟩, ⟨16,28⟩), (⟨1,0,2,0,0⟩, ⟨16,12⟩), (⟨0,1,2,0,0⟩, ⟨32,44⟩), (⟨0,0,3,0,0⟩, ⟨16,20⟩), (⟨1,1,0,1,0⟩, ⟨48,16⟩), (⟨0,2,0,1,0⟩, ⟨48,28⟩), (⟨1,0,1,1,0⟩, ⟨80,16⟩), (⟨0,1,1,1,0⟩, ⟨144,80⟩), (⟨0,0,2,1,0⟩, ⟨96,52⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨112,32⟩), (⟨0,0,1,2,0⟩, ⟨144,32⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨48,32⟩), (⟨0,2,0,0,1⟩, ⟨48,48⟩), (⟨1,0,1,0,1⟩, ⟨80,32⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨80,80⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨176,96⟩), (⟨0,0,1,1,1⟩, ⟨208,96⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0134 : Poly := [(⟨1,2,0,0,0⟩, ⟨0,4⟩), (⟨0,3,0,0,0⟩, ⟨0,4⟩), (⟨1,1,1,0,0⟩, ⟨-16,16⟩), (⟨0,2,1,0,0⟩, ⟨-16,28⟩), (⟨1,0,2,0,0⟩, ⟨-16,12⟩), (⟨0,1,2,0,0⟩, ⟨-32,44⟩), (⟨0,0,3,0,0⟩, ⟨-16,20⟩), (⟨1,1,0,1,0⟩, ⟨-48,16⟩), (⟨0,2,0,1,0⟩, ⟨-48,28⟩), (⟨1,0,1,1,0⟩, ⟨-80,16⟩), (⟨0,1,1,1,0⟩, ⟨-144,80⟩), (⟨0,0,2,1,0⟩, ⟨-96,52⟩), (⟨1,0,0,2,0⟩, ⟨-64,0⟩), (⟨0,1,0,2,0⟩, ⟨-112,32⟩), (⟨0,0,1,2,0⟩, ⟨-144,32⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨1,1,0,0,1⟩, ⟨-48,32⟩), (⟨0,2,0,0,1⟩, ⟨-48,48⟩), (⟨1,0,1,0,1⟩, ⟨-80,32⟩), (⟨0,1,1,0,1⟩, ⟨-128,128⟩), (⟨0,0,2,0,1⟩, ⟨-80,80⟩), (⟨1,0,0,1,1⟩, ⟨-128,0⟩), (⟨0,1,0,1,1⟩, ⟨-176,96⟩), (⟨0,0,1,1,1⟩, ⟨-208,96⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,64⟩), (⟨0,0,1,0,2⟩, ⟨-64,64⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def c3_orb0134 : Poly := [(⟨1,2,0,0,0⟩, ⟨4,0⟩), (⟨0,3,0,0,0⟩, ⟨4,0⟩), (⟨1,1,1,0,0⟩, ⟨8,0⟩), (⟨0,2,1,0,0⟩, ⟨4,0⟩), (⟨1,0,2,0,0⟩, ⟨20,0⟩), (⟨0,1,2,0,0⟩, ⟨28,0⟩), (⟨0,0,3,0,0⟩, ⟨28,0⟩), (⟨1,1,0,1,0⟩, ⟨-16,0⟩), (⟨0,2,0,1,0⟩, ⟨-52,0⟩), (⟨1,0,1,1,0⟩, ⟨16,0⟩), (⟨0,1,1,1,0⟩, ⟨-72,0⟩), (⟨0,0,2,1,0⟩, ⟨28,0⟩), (⟨0,1,0,2,0⟩, ⟨-128,0⟩), (⟨0,0,1,2,0⟩, ⟨-64,0⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨0,2,0,0,1⟩, ⟨-32,0⟩), (⟨1,0,1,0,1⟩, ⟨64,0⟩), (⟨0,0,2,0,1⟩, ⟨96,0⟩), (⟨1,0,0,1,1⟩, ⟨64,0⟩), (⟨0,1,0,1,1⟩, ⟨-192,0⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,0⟩), (⟨0,0,1,0,2⟩, ⟨64,0⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def d_orb0134 : Poly := [(⟨1,2,1,0,0⟩, ⟨64,0⟩), (⟨0,3,1,0,0⟩, ⟨64,0⟩), (⟨1,1,2,0,0⟩, ⟨256,0⟩), (⟨0,2,2,0,0⟩, ⟨448,0⟩), (⟨1,0,3,0,0⟩, ⟨192,0⟩), (⟨0,1,3,0,0⟩, ⟨704,0⟩), (⟨0,0,4,0,0⟩, ⟨320,0⟩), (⟨1,2,0,1,0⟩, ⟨192,0⟩), (⟨0,3,0,1,0⟩, ⟨192,0⟩), (⟨1,1,1,1,0⟩, ⟨1152,0⟩), (⟨0,2,1,1,0⟩, ⟨1920,0⟩), (⟨1,0,2,1,0⟩, ⟨1216,0⟩), (⟨0,1,2,1,0⟩, ⟨4160,0⟩), (⟨0,0,3,1,0⟩, ⟨2432,0⟩), (⟨1,1,0,2,0⟩, ⟨1024,0⟩), (⟨0,2,0,2,0⟩, ⟨1600,0⟩), (⟨1,0,1,2,0⟩, ⟨2048,0⟩), (⟨0,1,1,2,0⟩, ⟨6784,0⟩), (⟨0,0,2,2,0⟩, ⟨5952,0⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨3328,0⟩), (⟨0,0,1,3,0⟩, ⟨5888,0⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨192,0⟩), (⟨0,3,0,0,1⟩, ⟨192,0⟩), (⟨1,1,1,0,1⟩, ⟨1408,0⟩), (⟨0,2,1,0,1⟩, ⟨2240,0⟩), (⟨1,0,2,0,1⟩, ⟨1472,0⟩), (⟨0,1,2,0,1⟩, ⟨4928,0⟩), (⟨0,0,3,0,1⟩, ⟨2880,0⟩), (⟨1,1,0,1,1⟩, ⟨2816,0⟩), (⟨0,2,0,1,1⟩, ⟨4160,0⟩), (⟨1,0,1,1,1⟩, ⟨5376,0⟩), (⟨0,1,1,1,1⟩, ⟨17024,0⟩), (⟨0,0,2,1,1⟩, ⟨14656,0⟩), (⟨1,0,0,2,1⟩, ⟨4096,0⟩), (⟨0,1,0,2,1⟩, ⟨12800,0⟩), (⟨0,0,1,2,1⟩, ⟨22016,0⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨1792,0⟩), (⟨0,2,0,0,2⟩, ⟨2560,0⟩), (⟨1,0,1,0,2⟩, ⟨3328,0⟩), (⟨0,1,1,0,2⟩, ⟨10240,0⟩), (⟨0,0,2,0,2⟩, ⟨8704,0⟩), (⟨1,0,0,1,2⟩, ⟨5120,0⟩), (⟨0,1,0,1,2⟩, ⟨15616,0⟩), (⟨0,0,1,1,2⟩, ⟨26368,0⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0134_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 3 4 =
      evalPoly d_orb0134 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 3, ← eval_entryP l0 l1 l2 l3 l4 0 4,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 3,
      ← eval_entryP l0 l1 l2 l3 l4 1 4, ← eval_entryP l0 l1 l2 l3 l4 3 3,
      ← eval_entryP l0 l1 l2 l3 l4 3 4, ← eval_entryP l0 l1 l2 l3 l4 4 4]
  exact evalPoly_det4_staged (m0 := m0_orb0134) (m1 := m1_orb0134) (m2 := m2_orb0134)
    (m3 := m3_orb0134) (m4 := m4_orb0134) (m5 := m5_orb0134)
    (c0 := c0_orb0134) (c1 := c1_orb0134) (c2 := c2_orb0134) (c3 := c3_orb0134) (d := d_orb0134)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0134 : Poly := [(⟨1,2,1,0,0⟩, ⟨448,0⟩), (⟨0,3,1,0,0⟩, ⟨448,0⟩), (⟨1,1,2,0,0⟩, ⟨768,0⟩), (⟨0,2,2,0,0⟩, ⟨1088,0⟩), (⟨1,0,3,0,0⟩, ⟨320,0⟩), (⟨0,1,3,0,0⟩, ⟨832,0⟩), (⟨0,0,4,0,0⟩, ⟨192,0⟩), (⟨1,2,0,1,0⟩, ⟨320,0⟩), (⟨0,3,0,1,0⟩, ⟨320,0⟩), (⟨1,1,1,1,0⟩, ⟨1920,0⟩), (⟨0,2,1,1,0⟩, ⟨2176,0⟩), (⟨1,0,2,1,0⟩, ⟨1344,0⟩), (⟨0,1,2,1,0⟩, ⟨2496,0⟩), (⟨0,0,3,1,0⟩, ⟨640,0⟩), (⟨1,1,0,2,0⟩, ⟨1024,0⟩), (⟨0,2,0,2,0⟩, ⟨960,0⟩), (⟨1,0,1,2,0⟩, ⟨2048,0⟩), (⟨0,1,1,2,0⟩, ⟨2432,0⟩), (⟨0,0,2,2,0⟩, ⟨704,0⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨768,0⟩), (⟨0,0,1,3,0⟩, ⟨256,0⟩), (⟨1,2,0,0,1⟩, ⟨320,0⟩), (⟨0,3,0,0,1⟩, ⟨320,0⟩), (⟨1,1,1,0,1⟩, ⟨1664,0⟩), (⟨0,2,1,0,1⟩, ⟨2368,0⟩), (⟨1,0,2,0,1⟩, ⟨1088,0⟩), (⟨0,1,2,0,1⟩, ⟨2752,0⟩), (⟨0,0,3,0,1⟩, ⟨704,0⟩), (⟨1,1,0,1,1⟩, ⟨1280,0⟩), (⟨0,2,0,1,1⟩, ⟨1472,0⟩), (⟨1,0,1,1,1⟩, ⟨2816,0⟩), (⟨0,1,1,1,1⟩, ⟨4480,0⟩), (⟨0,0,2,1,1⟩, ⟨1216,0⟩), (⟨1,0,0,2,1⟩, ⟨2048,0⟩), (⟨0,1,0,2,1⟩, ⟨1536,0⟩), (⟨0,0,1,2,1⟩, ⟨512,0⟩), (⟨1,1,0,0,2⟩, ⟨256,0⟩), (⟨0,2,0,0,2⟩, ⟨512,0⟩), (⟨1,0,1,0,2⟩, ⟨768,0⟩), (⟨0,1,1,0,2⟩, ⟨2048,0⟩), (⟨0,0,2,0,2⟩, ⟨512,0⟩), (⟨1,0,0,1,2⟩, ⟨1024,0⟩), (⟨0,1,0,1,2⟩, ⟨768,0⟩), (⟨0,0,1,1,2⟩, ⟨256,0⟩)]

theorem det_ME_ge_orb0134 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 3 4).NonnegPosA := by
  rw [det_ME_eq, det_orb0134_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0134 = diff_orb0134 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0134 (by omega) (by omega) (by omega) (by omega) h4 rfl

/-! ### Staged Canonical Polynomial for orb0135 = (0, 1, 3, 5) -/
private def m0_orb0135 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,0⟩), (⟨0,2,0,0,0⟩, ⟨8,0⟩), (⟨1,0,1,0,0⟩, ⟨12,0⟩), (⟨0,1,1,0,0⟩, ⟨32,0⟩), (⟨0,0,2,0,0⟩, ⟨24,0⟩), (⟨1,0,0,1,0⟩, ⟨16,0⟩), (⟨0,1,0,1,0⟩, ⟨44,0⟩), (⟨0,0,1,1,0⟩, ⟨68,0⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0135 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,0⟩), (⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨4,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨4,0⟩), (⟨0,0,1,1,0⟩, ⟨-12,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m2_orb0135 : Poly := [(⟨0,2,0,0,0⟩, ⟨4,0⟩), (⟨1,0,1,0,0⟩, ⟨-8,0⟩), (⟨0,0,2,0,0⟩, ⟨-4,0⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨8,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m3_orb0135 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,0⟩), (⟨0,2,0,0,0⟩, ⟨2,-2⟩), (⟨1,0,1,0,0⟩, ⟨6,0⟩), (⟨0,1,1,0,0⟩, ⟨8,-8⟩), (⟨0,0,2,0,0⟩, ⟨6,-6⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨10,-8⟩), (⟨0,0,1,1,0⟩, ⟨14,-8⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,-8⟩), (⟨0,0,1,0,1⟩, ⟨8,-8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m4_orb0135 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,0⟩), (⟨0,2,0,0,0⟩, ⟨-2,2⟩), (⟨1,0,1,0,0⟩, ⟨-6,0⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-6,6⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-10,8⟩), (⟨0,0,1,1,0⟩, ⟨-14,8⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m5_orb0135 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,0⟩), (⟨0,2,0,0,0⟩, ⟨-2,2⟩), (⟨1,0,1,0,0⟩, ⟨2,0⟩), (⟨0,0,2,0,0⟩, ⟨2,-2⟩), (⟨0,1,0,1,0⟩, ⟨-2,0⟩), (⟨0,0,1,1,0⟩, ⟨2,0⟩)]
private def c0_orb0135 : Poly := [(⟨1,2,0,0,0⟩, ⟨16,0⟩), (⟨0,3,0,0,0⟩, ⟨16,0⟩), (⟨1,1,1,0,0⟩, ⟨96,0⟩), (⟨0,2,1,0,0⟩, ⟨144,0⟩), (⟨1,0,2,0,0⟩, ⟨80,0⟩), (⟨0,1,2,0,0⟩, ⟨240,0⟩), (⟨0,0,3,0,0⟩, ⟨112,0⟩), (⟨1,1,0,1,0⟩, ⟨128,0⟩), (⟨0,2,0,1,0⟩, ⟨176,0⟩), (⟨1,0,1,1,0⟩, ⟨256,0⟩), (⟨0,1,1,1,0⟩, ⟨672,0⟩), (⟨0,0,2,1,0⟩, ⟨496,0⟩), (⟨1,0,0,2,0⟩, ⟨192,0⟩), (⟨0,1,0,2,0⟩, ⟨448,0⟩), (⟨0,0,1,2,0⟩, ⟨704,0⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨128,0⟩), (⟨0,2,0,0,1⟩, ⟨192,0⟩), (⟨1,0,1,0,1⟩, ⟨256,0⟩), (⟨0,1,1,0,1⟩, ⟨768,0⟩), (⟨0,0,2,0,1⟩, ⟨576,0⟩), (⟨1,0,0,1,1⟩, ⟨384,0⟩), (⟨0,1,0,1,1⟩, ⟨1024,0⟩), (⟨0,0,1,1,1⟩, ⟨1664,0⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0135 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,8⟩), (⟨0,3,0,0,0⟩, ⟨8,8⟩), (⟨1,1,1,0,0⟩, ⟨32,32⟩), (⟨0,2,1,0,0⟩, ⟨40,40⟩), (⟨1,0,2,0,0⟩, ⟨24,24⟩), (⟨0,1,2,0,0⟩, ⟨56,56⟩), (⟨0,0,3,0,0⟩, ⟨24,24⟩), (⟨1,1,0,1,0⟩, ⟨48,32⟩), (⟨0,2,0,1,0⟩, ⟨56,40⟩), (⟨1,0,1,1,0⟩, ⟨80,32⟩), (⟨0,1,1,1,0⟩, ⟨160,96⟩), (⟨0,0,2,1,0⟩, ⟨104,56⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨112,32⟩), (⟨0,0,1,2,0⟩, ⟨144,32⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨48,32⟩), (⟨0,2,0,0,1⟩, ⟨48,48⟩), (⟨1,0,1,0,1⟩, ⟨80,32⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨80,80⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨176,96⟩), (⟨0,0,1,1,1⟩, ⟨208,96⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0135 : Poly := [(⟨1,2,0,0,0⟩, ⟨0,8⟩), (⟨0,3,0,0,0⟩, ⟨0,8⟩), (⟨1,1,1,0,0⟩, ⟨-32,16⟩), (⟨0,2,1,0,0⟩, ⟨-32,40⟩), (⟨1,0,2,0,0⟩, ⟨-32,8⟩), (⟨0,1,2,0,0⟩, ⟨-64,56⟩), (⟨0,0,3,0,0⟩, ⟨-32,24⟩), (⟨1,1,0,1,0⟩, ⟨-32,16⟩), (⟨0,2,0,1,0⟩, ⟨-32,40⟩), (⟨1,0,1,1,0⟩, ⟨-96,16⟩), (⟨0,1,1,1,0⟩, ⟨-160,112⟩), (⟨0,0,2,1,0⟩, ⟨-128,72⟩), (⟨1,0,0,2,0⟩, ⟨-64,0⟩), (⟨0,1,0,2,0⟩, ⟨-96,48⟩), (⟨0,0,1,2,0⟩, ⟨-160,48⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨1,1,0,0,1⟩, ⟨-32,16⟩), (⟨0,2,0,0,1⟩, ⟨-32,48⟩), (⟨1,0,1,0,1⟩, ⟨-96,16⟩), (⟨0,1,1,0,1⟩, ⟨-128,128⟩), (⟨0,0,2,0,1⟩, ⟨-96,80⟩), (⟨1,0,0,1,1⟩, ⟨-128,0⟩), (⟨0,1,0,1,1⟩, ⟨-160,112⟩), (⟨0,0,1,1,1⟩, ⟨-224,112⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,64⟩), (⟨0,0,1,0,2⟩, ⟨-64,64⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def c3_orb0135 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨32,-16⟩), (⟨0,2,1,0,0⟩, ⟨40,-32⟩), (⟨1,0,2,0,0⟩, ⟨24,-16⟩), (⟨0,1,2,0,0⟩, ⟨56,-64⟩), (⟨0,0,3,0,0⟩, ⟨24,-32⟩), (⟨1,1,0,1,0⟩, ⟨48,-16⟩), (⟨0,2,0,1,0⟩, ⟨56,-32⟩), (⟨1,0,1,1,0⟩, ⟨80,-16⟩), (⟨0,1,1,1,0⟩, ⟨160,-112⟩), (⟨0,0,2,1,0⟩, ⟨104,-80⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨112,-48⟩), (⟨0,0,1,2,0⟩, ⟨144,-48⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨48,-16⟩), (⟨0,2,0,0,1⟩, ⟨48,-32⟩), (⟨1,0,1,0,1⟩, ⟨80,-16⟩), (⟨0,1,1,0,1⟩, ⟨128,-128⟩), (⟨0,0,2,0,1⟩, ⟨80,-96⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨176,-112⟩), (⟨0,0,1,1,1⟩, ⟨208,-112⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,-64⟩), (⟨0,0,1,0,2⟩, ⟨64,-64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def d_orb0135 : Poly := [(⟨1,2,1,0,0⟩, ⟨128,64⟩), (⟨0,3,1,0,0⟩, ⟨128,64⟩), (⟨1,1,2,0,0⟩, ⟨384,128⟩), (⟨0,2,2,0,0⟩, ⟨576,192⟩), (⟨1,0,3,0,0⟩, ⟨256,64⟩), (⟨0,1,3,0,0⟩, ⟨768,192⟩), (⟨0,0,4,0,0⟩, ⟨320,64⟩), (⟨1,2,0,1,0⟩, ⟨256,64⟩), (⟨0,3,0,1,0⟩, ⟨256,64⟩), (⟨1,1,1,1,0⟩, ⟨1536,256⟩), (⟨0,2,1,1,0⟩, ⟨2304,384⟩), (⟨1,0,2,1,0⟩, ⟨1536,192⟩), (⟨0,1,2,1,0⟩, ⟨4480,576⟩), (⟨0,0,3,1,0⟩, ⟨2432,256⟩), (⟨1,1,0,2,0⟩, ⟨1280,128⟩), (⟨0,2,0,2,0⟩, ⟨1856,192⟩), (⟨1,0,1,2,0⟩, ⟨2560,128⟩), (⟨0,1,1,2,0⟩, ⟨7296,512⟩), (⟨0,0,2,2,0⟩, ⟨5952,320⟩), (⟨1,0,0,3,0⟩, ⟨1280,0⟩), (⟨0,1,0,3,0⟩, ⟨3584,128⟩), (⟨0,0,1,3,0⟩, ⟨5888,128⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨320,64⟩), (⟨0,3,0,0,1⟩, ⟨320,64⟩), (⟨1,1,1,0,1⟩, ⟨1920,256⟩), (⟨0,2,1,0,1⟩, ⟨2880,320⟩), (⟨1,0,2,0,1⟩, ⟨1856,192⟩), (⟨0,1,2,0,1⟩, ⟨5568,448⟩), (⟨0,0,3,0,1⟩, ⟨3008,192⟩), (⟨1,1,0,1,1⟩, ⟨3072,256⟩), (⟨0,2,0,1,1⟩, ⟨4544,320⟩), (⟨1,0,1,1,1⟩, ⟨6144,256⟩), (⟨0,1,1,1,1⟩, ⟨18048,768⟩), (⟨0,0,2,1,1⟩, ⟨14784,448⟩), (⟨1,0,0,2,1⟩, ⟨4608,0⟩), (⟨0,1,0,2,1⟩, ⟨13312,256⟩), (⟨0,0,1,2,1⟩, ⟨22016,256⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨1792,128⟩), (⟨0,2,0,0,2⟩, ⟨2688,128⟩), (⟨1,0,1,0,2⟩, ⟨3584,128⟩), (⟨0,1,1,0,2⟩, ⟨10752,256⟩), (⟨0,0,2,0,2⟩, ⟨8832,128⟩), (⟨1,0,0,1,2⟩, ⟨5376,0⟩), (⟨0,1,0,1,2⟩, ⟨15872,128⟩), (⟨0,0,1,1,2⟩, ⟨26368,128⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0135_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 3 5 =
      evalPoly d_orb0135 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 3, ← eval_entryP l0 l1 l2 l3 l4 0 5,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 3,
      ← eval_entryP l0 l1 l2 l3 l4 1 5, ← eval_entryP l0 l1 l2 l3 l4 3 3,
      ← eval_entryP l0 l1 l2 l3 l4 3 5, ← eval_entryP l0 l1 l2 l3 l4 5 5]
  exact evalPoly_det4_staged (m0 := m0_orb0135) (m1 := m1_orb0135) (m2 := m2_orb0135)
    (m3 := m3_orb0135) (m4 := m4_orb0135) (m5 := m5_orb0135)
    (c0 := c0_orb0135) (c1 := c1_orb0135) (c2 := c2_orb0135) (c3 := c3_orb0135) (d := d_orb0135)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0135 : Poly := [(⟨1,2,1,0,0⟩, ⟨384,-64⟩), (⟨0,3,1,0,0⟩, ⟨384,-64⟩), (⟨1,1,2,0,0⟩, ⟨640,-128⟩), (⟨0,2,2,0,0⟩, ⟨960,-192⟩), (⟨1,0,3,0,0⟩, ⟨256,-64⟩), (⟨0,1,3,0,0⟩, ⟨768,-192⟩), (⟨0,0,4,0,0⟩, ⟨192,-64⟩), (⟨1,2,0,1,0⟩, ⟨256,-64⟩), (⟨0,3,0,1,0⟩, ⟨256,-64⟩), (⟨1,1,1,1,0⟩, ⟨1536,-256⟩), (⟨0,2,1,1,0⟩, ⟨1792,-384⟩), (⟨1,0,2,1,0⟩, ⟨1024,-192⟩), (⟨0,1,2,1,0⟩, ⟨2176,-576⟩), (⟨0,0,3,1,0⟩, ⟨640,-256⟩), (⟨1,1,0,2,0⟩, ⟨768,-128⟩), (⟨0,2,0,2,0⟩, ⟨704,-192⟩), (⟨1,0,1,2,0⟩, ⟨1536,-128⟩), (⟨0,1,1,2,0⟩, ⟨1920,-512⟩), (⟨0,0,2,2,0⟩, ⟨704,-320⟩), (⟨1,0,0,3,0⟩, ⟨768,0⟩), (⟨0,1,0,3,0⟩, ⟨512,-128⟩), (⟨0,0,1,3,0⟩, ⟨256,-128⟩), (⟨1,2,0,0,1⟩, ⟨192,-64⟩), (⟨0,3,0,0,1⟩, ⟨192,-64⟩), (⟨1,1,1,0,1⟩, ⟨1152,-256⟩), (⟨0,2,1,0,1⟩, ⟨1728,-320⟩), (⟨1,0,2,0,1⟩, ⟨704,-192⟩), (⟨0,1,2,0,1⟩, ⟨2112,-448⟩), (⟨0,0,3,0,1⟩, ⟨576,-192⟩), (⟨1,1,0,1,1⟩, ⟨1024,-256⟩), (⟨0,2,0,1,1⟩, ⟨1088,-320⟩), (⟨1,0,1,1,1⟩, ⟨2048,-256⟩), (⟨0,1,1,1,1⟩, ⟨3456,-768⟩), (⟨0,0,2,1,1⟩, ⟨1088,-448⟩), (⟨1,0,0,2,1⟩, ⟨1536,0⟩), (⟨0,1,0,2,1⟩, ⟨1024,-256⟩), (⟨0,0,1,2,1⟩, ⟨512,-256⟩), (⟨1,1,0,0,2⟩, ⟨256,-128⟩), (⟨0,2,0,0,2⟩, ⟨384,-128⟩), (⟨1,0,1,0,2⟩, ⟨512,-128⟩), (⟨0,1,1,0,2⟩, ⟨1536,-256⟩), (⟨0,0,2,0,2⟩, ⟨384,-128⟩), (⟨1,0,0,1,2⟩, ⟨768,0⟩), (⟨0,1,0,1,2⟩, ⟨512,-128⟩), (⟨0,0,1,1,2⟩, ⟨256,-128⟩)]

theorem det_ME_ge_orb0135 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 3 5).NonnegPosA := by
  rw [det_ME_eq, det_orb0135_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0135 = diff_orb0135 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0135 (by omega) (by omega) (by omega) (by omega) h4 rfl

/-! ### Staged Canonical Polynomial for orb0136 = (0, 1, 3, 6) -/
private def m0_orb0136 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,2⟩), (⟨0,2,0,0,0⟩, ⟨6,2⟩), (⟨1,0,1,0,0⟩, ⟨8,2⟩), (⟨0,1,1,0,0⟩, ⟨24,4⟩), (⟨0,0,2,0,0⟩, ⟨22,2⟩), (⟨1,0,0,1,0⟩, ⟨12,0⟩), (⟨0,1,0,1,0⟩, ⟨40,2⟩), (⟨0,0,1,1,0⟩, ⟨68,2⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0136 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,2⟩), (⟨0,2,0,0,0⟩, ⟨0,2⟩), (⟨1,0,1,0,0⟩, ⟨2,2⟩), (⟨0,1,1,0,0⟩, ⟨-4,4⟩), (⟨0,0,2,0,0⟩, ⟨-8,2⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨2,2⟩), (⟨0,0,1,1,0⟩, ⟨-14,2⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m2_orb0136 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,0⟩), (⟨0,2,0,0,0⟩, ⟨-2,2⟩), (⟨1,0,1,0,0⟩, ⟨-6,0⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-6,6⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-10,8⟩), (⟨0,0,1,1,0⟩, ⟨-14,8⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m3_orb0136 : Poly := [(⟨1,1,0,0,0⟩, ⟨2,0⟩), (⟨0,2,0,0,0⟩, ⟨2,-2⟩), (⟨1,0,1,0,0⟩, ⟨6,0⟩), (⟨0,1,1,0,0⟩, ⟨8,-8⟩), (⟨0,0,2,0,0⟩, ⟨6,-6⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨10,-8⟩), (⟨0,0,1,1,0⟩, ⟨14,-8⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,-8⟩), (⟨0,0,1,0,1⟩, ⟨8,-8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m4_orb0136 : Poly := [(⟨1,1,0,0,0⟩, ⟨-2,-2⟩), (⟨0,2,0,0,0⟩, ⟨0,-2⟩), (⟨1,0,1,0,0⟩, ⟨-2,-2⟩), (⟨0,1,1,0,0⟩, ⟨4,-4⟩), (⟨0,0,2,0,0⟩, ⟨8,-2⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨-2,-2⟩), (⟨0,0,1,1,0⟩, ⟨14,-2⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,0⟩), (⟨0,0,1,0,1⟩, ⟨8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m5_orb0136 : Poly := [(⟨1,1,0,0,0⟩, ⟨0,-2⟩), (⟨0,2,0,0,0⟩, ⟨2,-2⟩), (⟨1,0,1,0,0⟩, ⟨4,-2⟩), (⟨0,1,1,0,0⟩, ⟨8,-4⟩), (⟨0,0,2,0,0⟩, ⟨2,-2⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨4,-2⟩), (⟨0,0,1,1,0⟩, ⟨0,-2⟩)]
private def c0_orb0136 : Poly := [(⟨1,2,0,0,0⟩, ⟨12,8⟩), (⟨0,3,0,0,0⟩, ⟨12,8⟩), (⟨1,1,1,0,0⟩, ⟨56,32⟩), (⟨0,2,1,0,0⟩, ⟨76,40⟩), (⟨1,0,2,0,0⟩, ⟨60,24⟩), (⟨0,1,2,0,0⟩, ⟨148,56⟩), (⟨0,0,3,0,0⟩, ⟨84,24⟩), (⟨1,1,0,1,0⟩, ⟨80,32⟩), (⟨0,2,0,1,0⟩, ⟨132,40⟩), (⟨1,0,1,1,0⟩, ⟨176,32⟩), (⟨0,1,1,1,0⟩, ⟨520,96⟩), (⟨0,0,2,1,0⟩, ⟨436,56⟩), (⟨1,0,0,2,0⟩, ⟨128,0⟩), (⟨0,1,0,2,0⟩, ⟨416,32⟩), (⟨0,0,1,2,0⟩, ⟨672,32⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨96,32⟩), (⟨0,2,0,0,1⟩, ⟨160,32⟩), (⟨1,0,1,0,1⟩, ⟨224,32⟩), (⟨0,1,1,0,1⟩, ⟨640,64⟩), (⟨0,0,2,0,1⟩, ⟨544,32⟩), (⟨1,0,0,1,1⟩, ⟨320,0⟩), (⟨0,1,0,1,1⟩, ⟨992,32⟩), (⟨0,0,1,1,1⟩, ⟨1632,32⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0136 : Poly := [(⟨1,2,0,0,0⟩, ⟨12,8⟩), (⟨0,3,0,0,0⟩, ⟨12,8⟩), (⟨1,1,1,0,0⟩, ⟨40,24⟩), (⟨0,2,1,0,0⟩, ⟨52,32⟩), (⟨1,0,2,0,0⟩, ⟨44,16⟩), (⟨0,1,2,0,0⟩, ⟨84,32⟩), (⟨0,0,3,0,0⟩, ⟨44,8⟩), (⟨1,1,0,1,0⟩, ⟨32,24⟩), (⟨0,2,0,1,0⟩, ⟨44,48⟩), (⟨1,0,1,1,0⟩, ⟨96,24⟩), (⟨0,1,1,1,0⟩, ⟨168,88⟩), (⟨0,0,2,1,0⟩, ⟨140,40⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨96,32⟩), (⟨0,0,1,2,0⟩, ⟨160,32⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨32,32⟩), (⟨0,2,0,0,1⟩, ⟨32,64⟩), (⟨1,0,1,0,1⟩, ⟨96,32⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨96,64⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨160,96⟩), (⟨0,0,1,1,1⟩, ⟨224,96⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0136 : Poly := [(⟨1,2,0,0,0⟩, ⟨4,4⟩), (⟨0,3,0,0,0⟩, ⟨4,4⟩), (⟨1,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,2,1,0,0⟩, ⟨-4,20⟩), (⟨1,0,2,0,0⟩, ⟨-28,4⟩), (⟨0,1,2,0,0⟩, ⟨-36,36⟩), (⟨0,0,3,0,0⟩, ⟨-28,20⟩), (⟨1,1,0,1,0⟩, ⟨-32,8⟩), (⟨0,2,0,1,0⟩, ⟨-28,36⟩), (⟨1,0,1,1,0⟩, ⟨-96,8⟩), (⟨0,1,1,1,0⟩, ⟨-136,104⟩), (⟨0,0,2,1,0⟩, ⟨-124,68⟩), (⟨1,0,0,2,0⟩, ⟨-64,0⟩), (⟨0,1,0,2,0⟩, ⟨-96,48⟩), (⟨0,0,1,2,0⟩, ⟨-160,48⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨1,1,0,0,1⟩, ⟨-32,16⟩), (⟨0,2,0,0,1⟩, ⟨-32,48⟩), (⟨1,0,1,0,1⟩, ⟨-96,16⟩), (⟨0,1,1,0,1⟩, ⟨-128,128⟩), (⟨0,0,2,0,1⟩, ⟨-96,80⟩), (⟨1,0,0,1,1⟩, ⟨-128,0⟩), (⟨0,1,0,1,1⟩, ⟨-160,112⟩), (⟨0,0,1,1,1⟩, ⟨-224,112⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨-64,64⟩), (⟨0,0,1,0,2⟩, ⟨-64,64⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def c3_orb0136 : Poly := [(⟨1,2,0,0,0⟩, ⟨4,4⟩), (⟨0,3,0,0,0⟩, ⟨4,4⟩), (⟨1,1,1,0,0⟩, ⟨8,16⟩), (⟨0,2,1,0,0⟩, ⟨4,20⟩), (⟨1,0,2,0,0⟩, ⟨-12,12⟩), (⟨0,1,2,0,0⟩, ⟨-36,28⟩), (⟨0,0,3,0,0⟩, ⟨-36,12⟩), (⟨1,1,0,1,0⟩, ⟨16,16⟩), (⟨0,2,0,1,0⟩, ⟨12,20⟩), (⟨1,0,1,1,0⟩, ⟨-16,16⟩), (⟨0,1,1,1,0⟩, ⟨-72,48⟩), (⟨0,0,2,1,0⟩, ⟨-132,28⟩), (⟨0,1,0,2,0⟩, ⟨-32,16⟩), (⟨0,0,1,2,0⟩, ⟨-160,16⟩), (⟨0,0,0,3,0⟩, ⟨-64,0⟩), (⟨1,1,0,0,1⟩, ⟨32,16⟩), (⟨0,2,0,0,1⟩, ⟨32,16⟩), (⟨1,0,1,0,1⟩, ⟨32,16⟩), (⟨0,1,1,0,1⟩, ⟨0,32⟩), (⟨0,0,2,0,1⟩, ⟨-96,16⟩), (⟨1,0,0,1,1⟩, ⟨64,0⟩), (⟨0,1,0,1,1⟩, ⟨32,16⟩), (⟨0,0,1,1,1⟩, ⟨-224,16⟩), (⟨0,0,0,2,1⟩, ⟨-128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,0⟩), (⟨0,0,1,0,2⟩, ⟨-64,0⟩), (⟨0,0,0,1,2⟩, ⟨-64,0⟩)]
private def d_orb0136 : Poly := [(⟨1,2,1,0,0⟩, ⟨96,64⟩), (⟨0,3,1,0,0⟩, ⟨96,64⟩), (⟨1,1,2,0,0⟩, ⟨320,192⟩), (⟨0,2,2,0,0⟩, ⟨448,256⟩), (⟨1,0,3,0,0⟩, ⟨224,128⟩), (⟨0,1,3,0,0⟩, ⟨608,320⟩), (⟨0,0,4,0,0⟩, ⟨256,128⟩), (⟨1,2,0,1,0⟩, ⟨224,128⟩), (⟨0,3,0,1,0⟩, ⟨224,128⟩), (⟨1,1,1,1,0⟩, ⟨1216,512⟩), (⟨0,2,1,1,0⟩, ⟨1856,704⟩), (⟨1,0,2,1,0⟩, ⟨1248,384⟩), (⟨0,1,2,1,0⟩, ⟨3680,1088⟩), (⟨0,0,3,1,0⟩, ⟨2048,512⟩), (⟨1,1,0,2,0⟩, ⟨1024,256⟩), (⟨0,2,0,2,0⟩, ⟨1792,384⟩), (⟨1,0,1,2,0⟩, ⟨2048,256⟩), (⟨0,1,1,2,0⟩, ⟨6656,1024⟩), (⟨0,0,2,2,0⟩, ⟨5376,640⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨3584,256⟩), (⟨0,0,1,3,0⟩, ⟨5632,256⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨256,128⟩), (⟨0,3,0,0,1⟩, ⟨256,128⟩), (⟨1,1,1,0,1⟩, ⟨1536,512⟩), (⟨0,2,1,0,1⟩, ⟨2304,640⟩), (⟨1,0,2,0,1⟩, ⟨1792,384⟩), (⟨0,1,2,0,1⟩, ⟨4864,896⟩), (⟨0,0,3,0,1⟩, ⟨2816,384⟩), (⟨1,1,0,1,1⟩, ⟨2560,512⟩), (⟨0,2,0,1,1⟩, ⟨4352,640⟩), (⟨1,0,1,1,1⟩, ⟨5632,512⟩), (⟨0,1,1,1,1⟩, ⟨16896,1536⟩), (⟨0,0,2,1,1⟩, ⟨14080,896⟩), (⟨1,0,0,2,1⟩, ⟨4096,0⟩), (⟨0,1,0,2,1⟩, ⟨13312,512⟩), (⟨0,0,1,2,1⟩, ⟨21504,512⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨1536,256⟩), (⟨0,2,0,0,2⟩, ⟨2560,256⟩), (⟨1,0,1,0,2⟩, ⟨3584,256⟩), (⟨0,1,1,0,2⟩, ⟨10240,512⟩), (⟨0,0,2,0,2⟩, ⟨8704,256⟩), (⟨1,0,0,1,2⟩, ⟨5120,0⟩), (⟨0,1,0,1,2⟩, ⟨15872,256⟩), (⟨0,0,1,1,2⟩, ⟨26112,256⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0136_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 3 6 =
      evalPoly d_orb0136 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 3, ← eval_entryP l0 l1 l2 l3 l4 0 6,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 3,
      ← eval_entryP l0 l1 l2 l3 l4 1 6, ← eval_entryP l0 l1 l2 l3 l4 3 3,
      ← eval_entryP l0 l1 l2 l3 l4 3 6, ← eval_entryP l0 l1 l2 l3 l4 6 6]
  exact evalPoly_det4_staged (m0 := m0_orb0136) (m1 := m1_orb0136) (m2 := m2_orb0136)
    (m3 := m3_orb0136) (m4 := m4_orb0136) (m5 := m5_orb0136)
    (c0 := c0_orb0136) (c1 := c1_orb0136) (c2 := c2_orb0136) (c3 := c3_orb0136) (d := d_orb0136)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0136 : Poly := [(⟨1,2,1,0,0⟩, ⟨416,-64⟩), (⟨0,3,1,0,0⟩, ⟨416,-64⟩), (⟨1,1,2,0,0⟩, ⟨704,-192⟩), (⟨0,2,2,0,0⟩, ⟨1088,-256⟩), (⟨1,0,3,0,0⟩, ⟨288,-128⟩), (⟨0,1,3,0,0⟩, ⟨928,-320⟩), (⟨0,0,4,0,0⟩, ⟨256,-128⟩), (⟨1,2,0,1,0⟩, ⟨288,-128⟩), (⟨0,3,0,1,0⟩, ⟨288,-128⟩), (⟨1,1,1,1,0⟩, ⟨1856,-512⟩), (⟨0,2,1,1,0⟩, ⟨2240,-704⟩), (⟨1,0,2,1,0⟩, ⟨1312,-384⟩), (⟨0,1,2,1,0⟩, ⟨2976,-1088⟩), (⟨0,0,3,1,0⟩, ⟨1024,-512⟩), (⟨1,1,0,2,0⟩, ⟨1024,-256⟩), (⟨0,2,0,2,0⟩, ⟨768,-384⟩), (⟨1,0,1,2,0⟩, ⟨2048,-256⟩), (⟨0,1,1,2,0⟩, ⟨2560,-1024⟩), (⟨0,0,2,2,0⟩, ⟨1280,-640⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨512,-256⟩), (⟨0,0,1,3,0⟩, ⟨512,-256⟩), (⟨1,2,0,0,1⟩, ⟨256,-128⟩), (⟨0,3,0,0,1⟩, ⟨256,-128⟩), (⟨1,1,1,0,1⟩, ⟨1536,-512⟩), (⟨0,2,1,0,1⟩, ⟨2304,-640⟩), (⟨1,0,2,0,1⟩, ⟨768,-384⟩), (⟨0,1,2,0,1⟩, ⟨2816,-896⟩), (⟨0,0,3,0,1⟩, ⟨768,-384⟩), (⟨1,1,0,1,1⟩, ⟨1536,-512⟩), (⟨0,2,0,1,1⟩, ⟨1280,-640⟩), (⟨1,0,1,1,1⟩, ⟨2560,-512⟩), (⟨0,1,1,1,1⟩, ⟨4608,-1536⟩), (⟨0,0,2,1,1⟩, ⟨1792,-896⟩), (⟨1,0,0,2,1⟩, ⟨2048,0⟩), (⟨0,1,0,2,1⟩, ⟨1024,-512⟩), (⟨0,0,1,2,1⟩, ⟨1024,-512⟩), (⟨1,1,0,0,2⟩, ⟨512,-256⟩), (⟨0,2,0,0,2⟩, ⟨512,-256⟩), (⟨1,0,1,0,2⟩, ⟨512,-256⟩), (⟨0,1,1,0,2⟩, ⟨2048,-512⟩), (⟨0,0,2,0,2⟩, ⟨512,-256⟩), (⟨1,0,0,1,2⟩, ⟨1024,0⟩), (⟨0,1,0,1,2⟩, ⟨512,-256⟩), (⟨0,0,1,1,2⟩, ⟨512,-256⟩)]

theorem det_ME_ge_orb0136 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 3 6).NonnegPosA := by
  rw [det_ME_eq, det_orb0136_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0136 = diff_orb0136 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0136 (by omega) (by omega) (by omega) (by omega) h4 rfl

/-! ### Staged Canonical Polynomial for orb0145 = (0, 1, 4, 5) -/
private def m0_orb0145 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,-2⟩), (⟨0,2,0,0,0⟩, ⟨6,-2⟩), (⟨1,0,1,0,0⟩, ⟨8,-2⟩), (⟨0,1,1,0,0⟩, ⟨24,-4⟩), (⟨0,0,2,0,0⟩, ⟨22,-2⟩), (⟨1,0,0,1,0⟩, ⟨12,0⟩), (⟨0,1,0,1,0⟩, ⟨40,-2⟩), (⟨0,0,1,1,0⟩, ⟨68,-2⟩), (⟨0,0,0,2,0⟩, ⟨48,0⟩), (⟨1,0,0,0,1⟩, ⟨16,0⟩), (⟨0,1,0,0,1⟩, ⟨48,0⟩), (⟨0,0,1,0,1⟩, ⟨80,0⟩), (⟨0,0,0,1,1⟩, ⟨112,0⟩), (⟨0,0,0,0,2⟩, ⟨64,0⟩)]
private def m1_orb0145 : Poly := [(⟨1,1,0,0,0⟩, ⟨4,-2⟩), (⟨0,2,0,0,0⟩, ⟨4,-2⟩), (⟨1,0,1,0,0⟩, ⟨4,-2⟩), (⟨0,1,1,0,0⟩, ⟨8,-8⟩), (⟨0,0,2,0,0⟩, ⟨4,-6⟩), (⟨1,0,0,1,0⟩, ⟨8,0⟩), (⟨0,1,0,1,0⟩, ⟨12,-6⟩), (⟨0,0,1,1,0⟩, ⟨12,-6⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,-8⟩), (⟨0,0,1,0,1⟩, ⟨8,-8⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m2_orb0145 : Poly := [(⟨0,2,0,0,0⟩, ⟨2,0⟩), (⟨1,0,1,0,0⟩, ⟨-4,0⟩), (⟨0,0,2,0,0⟩, ⟨-6,0⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨12,0⟩), (⟨0,0,0,2,0⟩, ⟨8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨8,0⟩), (⟨0,0,1,0,1⟩, ⟨-8,0⟩), (⟨0,0,0,1,1⟩, ⟨8,0⟩)]
private def m3_orb0145 : Poly := [(⟨0,2,0,0,0⟩, ⟨-2,0⟩), (⟨1,0,1,0,0⟩, ⟨4,0⟩), (⟨0,0,2,0,0⟩, ⟨6,0⟩), (⟨1,0,0,1,0⟩, ⟨4,0⟩), (⟨0,1,0,1,0⟩, ⟨-12,0⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,0⟩), (⟨0,0,1,0,1⟩, ⟨8,0⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m4_orb0145 : Poly := [(⟨1,1,0,0,0⟩, ⟨-4,2⟩), (⟨0,2,0,0,0⟩, ⟨-4,2⟩), (⟨1,0,1,0,0⟩, ⟨-4,2⟩), (⟨0,1,1,0,0⟩, ⟨-8,8⟩), (⟨0,0,2,0,0⟩, ⟨-4,6⟩), (⟨1,0,0,1,0⟩, ⟨-8,0⟩), (⟨0,1,0,1,0⟩, ⟨-12,6⟩), (⟨0,0,1,1,0⟩, ⟨-12,6⟩), (⟨0,0,0,2,0⟩, ⟨-8,0⟩), (⟨1,0,0,0,1⟩, ⟨-8,0⟩), (⟨0,1,0,0,1⟩, ⟨-8,8⟩), (⟨0,0,1,0,1⟩, ⟨-8,8⟩), (⟨0,0,0,1,1⟩, ⟨-8,0⟩)]
private def m5_orb0145 : Poly := [(⟨1,1,0,0,0⟩, ⟨-4,2⟩), (⟨0,2,0,0,0⟩, ⟨-2,2⟩), (⟨1,0,1,0,0⟩, ⟨0,2⟩), (⟨0,1,1,0,0⟩, ⟨-8,4⟩), (⟨0,0,2,0,0⟩, ⟨-2,2⟩), (⟨1,0,0,1,0⟩, ⟨-4,0⟩), (⟨0,1,0,1,0⟩, ⟨0,2⟩), (⟨0,0,1,1,0⟩, ⟨-4,2⟩)]
private def c0_orb0145 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨48,0⟩), (⟨0,2,1,0,0⟩, ⟨72,0⟩), (⟨1,0,2,0,0⟩, ⟨40,0⟩), (⟨0,1,2,0,0⟩, ⟨152,0⟩), (⟨0,0,3,0,0⟩, ⟨88,0⟩), (⟨1,1,0,1,0⟩, ⟨96,0⟩), (⟨0,2,0,1,0⟩, ⟨120,0⟩), (⟨1,0,1,1,0⟩, ⟨160,0⟩), (⟨0,1,1,1,0⟩, ⟨528,0⟩), (⟨0,0,2,1,0⟩, ⟨472,0⟩), (⟨1,0,0,2,0⟩, ⟨128,0⟩), (⟨0,1,0,2,0⟩, ⟨384,0⟩), (⟨0,0,1,2,0⟩, ⟨704,0⟩), (⟨0,0,0,3,0⟩, ⟨320,0⟩), (⟨1,1,0,0,1⟩, ⟨128,0⟩), (⟨0,2,0,0,1⟩, ⟨160,0⟩), (⟨1,0,1,0,1⟩, ⟨192,0⟩), (⟨0,1,1,0,1⟩, ⟨640,0⟩), (⟨0,0,2,0,1⟩, ⟨544,0⟩), (⟨1,0,0,1,1⟩, ⟨320,0⟩), (⟨0,1,0,1,1⟩, ⟨960,0⟩), (⟨0,0,1,1,1⟩, ⟨1664,0⟩), (⟨0,0,0,2,1⟩, ⟨1152,0⟩), (⟨1,0,0,0,2⟩, ⟨192,0⟩), (⟨0,1,0,0,2⟩, ⟨576,0⟩), (⟨0,0,1,0,2⟩, ⟨960,0⟩), (⟨0,0,0,1,2⟩, ⟨1344,0⟩), (⟨0,0,0,0,3⟩, ⟨512,0⟩)]
private def c1_orb0145 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨16,16⟩), (⟨0,2,1,0,0⟩, ⟨24,16⟩), (⟨1,0,2,0,0⟩, ⟨8,16⟩), (⟨0,1,2,0,0⟩, ⟨24,48⟩), (⟨0,0,3,0,0⟩, ⟨8,32⟩), (⟨1,1,0,1,0⟩, ⟨64,16⟩), (⟨0,2,0,1,0⟩, ⟨72,16⟩), (⟨1,0,1,1,0⟩, ⟨64,16⟩), (⟨0,1,1,1,0⟩, ⟨144,80⟩), (⟨0,0,2,1,0⟩, ⟨72,64⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨128,32⟩), (⟨0,0,1,2,0⟩, ⟨128,32⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨64,32⟩), (⟨0,2,0,0,1⟩, ⟨64,32⟩), (⟨1,0,1,0,1⟩, ⟨64,32⟩), (⟨0,1,1,0,1⟩, ⟨128,128⟩), (⟨0,0,2,0,1⟩, ⟨64,96⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨192,96⟩), (⟨0,0,1,1,1⟩, ⟨192,96⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,64⟩), (⟨0,0,1,0,2⟩, ⟨64,64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c2_orb0145 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨-16,0⟩), (⟨0,2,1,0,0⟩, ⟨8,0⟩), (⟨1,0,2,0,0⟩, ⟨-24,0⟩), (⟨0,1,2,0,0⟩, ⟨-40,0⟩), (⟨0,0,3,0,0⟩, ⟨-40,0⟩), (⟨1,1,0,1,0⟩, ⟨32,0⟩), (⟨0,2,0,1,0⟩, ⟨56,0⟩), (⟨1,0,1,1,0⟩, ⟨-32,0⟩), (⟨0,1,1,1,0⟩, ⟨80,0⟩), (⟨0,0,2,1,0⟩, ⟨-40,0⟩), (⟨0,1,0,2,0⟩, ⟨128,0⟩), (⟨0,0,1,2,0⟩, ⟨64,0⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨0,2,0,0,1⟩, ⟨32,0⟩), (⟨1,0,1,0,1⟩, ⟨-64,0⟩), (⟨0,0,2,0,1⟩, ⟨-96,0⟩), (⟨1,0,0,1,1⟩, ⟨-64,0⟩), (⟨0,1,0,1,1⟩, ⟨192,0⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨-64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,0⟩), (⟨0,0,1,0,2⟩, ⟨-64,0⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def c3_orb0145 : Poly := [(⟨1,2,0,0,0⟩, ⟨8,0⟩), (⟨0,3,0,0,0⟩, ⟨8,0⟩), (⟨1,1,1,0,0⟩, ⟨16,-16⟩), (⟨0,2,1,0,0⟩, ⟨24,-16⟩), (⟨1,0,2,0,0⟩, ⟨8,-16⟩), (⟨0,1,2,0,0⟩, ⟨24,-48⟩), (⟨0,0,3,0,0⟩, ⟨8,-32⟩), (⟨1,1,0,1,0⟩, ⟨64,-16⟩), (⟨0,2,0,1,0⟩, ⟨72,-16⟩), (⟨1,0,1,1,0⟩, ⟨64,-16⟩), (⟨0,1,1,1,0⟩, ⟨144,-80⟩), (⟨0,0,2,1,0⟩, ⟨72,-64⟩), (⟨1,0,0,2,0⟩, ⟨64,0⟩), (⟨0,1,0,2,0⟩, ⟨128,-32⟩), (⟨0,0,1,2,0⟩, ⟨128,-32⟩), (⟨0,0,0,3,0⟩, ⟨64,0⟩), (⟨1,1,0,0,1⟩, ⟨64,-32⟩), (⟨0,2,0,0,1⟩, ⟨64,-32⟩), (⟨1,0,1,0,1⟩, ⟨64,-32⟩), (⟨0,1,1,0,1⟩, ⟨128,-128⟩), (⟨0,0,2,0,1⟩, ⟨64,-96⟩), (⟨1,0,0,1,1⟩, ⟨128,0⟩), (⟨0,1,0,1,1⟩, ⟨192,-96⟩), (⟨0,0,1,1,1⟩, ⟨192,-96⟩), (⟨0,0,0,2,1⟩, ⟨128,0⟩), (⟨1,0,0,0,2⟩, ⟨64,0⟩), (⟨0,1,0,0,2⟩, ⟨64,-64⟩), (⟨0,0,1,0,2⟩, ⟨64,-64⟩), (⟨0,0,0,1,2⟩, ⟨64,0⟩)]
private def d_orb0145 : Poly := [(⟨1,2,1,0,0⟩, ⟨128,0⟩), (⟨0,3,1,0,0⟩, ⟨128,0⟩), (⟨1,1,2,0,0⟩, ⟨256,0⟩), (⟨0,2,2,0,0⟩, ⟨512,0⟩), (⟨1,0,3,0,0⟩, ⟨128,0⟩), (⟨0,1,3,0,0⟩, ⟨640,0⟩), (⟨0,0,4,0,0⟩, ⟨256,0⟩), (⟨1,2,0,1,0⟩, ⟨128,0⟩), (⟨0,3,0,1,0⟩, ⟨128,0⟩), (⟨1,1,1,1,0⟩, ⟨1280,0⟩), (⟨0,2,1,1,0⟩, ⟨1792,0⟩), (⟨1,0,2,1,0⟩, ⟨1152,0⟩), (⟨0,1,2,1,0⟩, ⟨4224,0⟩), (⟨0,0,3,1,0⟩, ⟨2560,0⟩), (⟨1,1,0,2,0⟩, ⟨1024,0⟩), (⟨0,2,0,2,0⟩, ⟨1280,0⟩), (⟨1,0,1,2,0⟩, ⟨2048,0⟩), (⟨0,1,1,2,0⟩, ⟨6656,0⟩), (⟨0,0,2,2,0⟩, ⟨6400,0⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨3072,0⟩), (⟨0,0,1,3,0⟩, ⟨6144,0⟩), (⟨0,0,0,4,0⟩, ⟨2048,0⟩), (⟨1,2,0,0,1⟩, ⟨256,0⟩), (⟨0,3,0,0,1⟩, ⟨256,0⟩), (⟨1,1,1,0,1⟩, ⟨1536,0⟩), (⟨0,2,1,0,1⟩, ⟨2304,0⟩), (⟨1,0,2,0,1⟩, ⟨1280,0⟩), (⟨0,1,2,0,1⟩, ⟨4864,0⟩), (⟨0,0,3,0,1⟩, ⟨2816,0⟩), (⟨1,1,0,1,1⟩, ⟨3072,0⟩), (⟨0,2,0,1,1⟩, ⟨3840,0⟩), (⟨1,0,1,1,1⟩, ⟨5120,0⟩), (⟨0,1,1,1,1⟩, ⟨16896,0⟩), (⟨0,0,2,1,1⟩, ⟨15104,0⟩), (⟨1,0,0,2,1⟩, ⟨4096,0⟩), (⟨0,1,0,2,1⟩, ⟨12288,0⟩), (⟨0,0,1,2,1⟩, ⟨22528,0⟩), (⟨0,0,0,3,1⟩, ⟨10240,0⟩), (⟨1,1,0,0,2⟩, ⟨2048,0⟩), (⟨0,2,0,0,2⟩, ⟨2560,0⟩), (⟨1,0,1,0,2⟩, ⟨3072,0⟩), (⟨0,1,1,0,2⟩, ⟨10240,0⟩), (⟨0,0,2,0,2⟩, ⟨8704,0⟩), (⟨1,0,0,1,2⟩, ⟨5120,0⟩), (⟨0,1,0,1,2⟩, ⟨15360,0⟩), (⟨0,0,1,1,2⟩, ⟨26624,0⟩), (⟨0,0,0,2,2⟩, ⟨18432,0⟩), (⟨1,0,0,0,3⟩, ⟨2048,0⟩), (⟨0,1,0,0,3⟩, ⟨6144,0⟩), (⟨0,0,1,0,3⟩, ⟨10240,0⟩), (⟨0,0,0,1,3⟩, ⟨14336,0⟩), (⟨0,0,0,0,4⟩, ⟨4096,0⟩)]
private theorem det_orb0145_eq (l0 l1 l2 l3 l4 : Int) :
    detSubset l0 l1 l2 l3 l4 0 1 4 5 =
      evalPoly d_orb0145 (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4 := by
  unfold detSubset; dsimp only
  rw [← eval_entryP l0 l1 l2 l3 l4 0 0, ← eval_entryP l0 l1 l2 l3 l4 0 1,
      ← eval_entryP l0 l1 l2 l3 l4 0 4, ← eval_entryP l0 l1 l2 l3 l4 0 5,
      ← eval_entryP l0 l1 l2 l3 l4 1 1, ← eval_entryP l0 l1 l2 l3 l4 1 4,
      ← eval_entryP l0 l1 l2 l3 l4 1 5, ← eval_entryP l0 l1 l2 l3 l4 4 4,
      ← eval_entryP l0 l1 l2 l3 l4 4 5, ← eval_entryP l0 l1 l2 l3 l4 5 5]
  exact evalPoly_det4_staged (m0 := m0_orb0145) (m1 := m1_orb0145) (m2 := m2_orb0145)
    (m3 := m3_orb0145) (m4 := m4_orb0145) (m5 := m5_orb0145)
    (c0 := c0_orb0145) (c1 := c1_orb0145) (c2 := c2_orb0145) (c3 := c3_orb0145) (d := d_orb0145)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (l0 - l1) (l1 - l2) (l2 - l3) (l3 - l4) l4

private def diff_orb0145 : Poly := [(⟨1,2,1,0,0⟩, ⟨384,0⟩), (⟨0,3,1,0,0⟩, ⟨384,0⟩), (⟨1,1,2,0,0⟩, ⟨768,0⟩), (⟨0,2,2,0,0⟩, ⟨1024,0⟩), (⟨1,0,3,0,0⟩, ⟨384,0⟩), (⟨0,1,3,0,0⟩, ⟨896,0⟩), (⟨0,0,4,0,0⟩, ⟨256,0⟩), (⟨1,2,0,1,0⟩, ⟨384,0⟩), (⟨0,3,0,1,0⟩, ⟨384,0⟩), (⟨1,1,1,1,0⟩, ⟨1792,0⟩), (⟨0,2,1,1,0⟩, ⟨2304,0⟩), (⟨1,0,2,1,0⟩, ⟨1408,0⟩), (⟨0,1,2,1,0⟩, ⟨2432,0⟩), (⟨0,0,3,1,0⟩, ⟨512,0⟩), (⟨1,1,0,2,0⟩, ⟨1024,0⟩), (⟨0,2,0,2,0⟩, ⟨1280,0⟩), (⟨1,0,1,2,0⟩, ⟨2048,0⟩), (⟨0,1,1,2,0⟩, ⟨2560,0⟩), (⟨0,0,2,2,0⟩, ⟨256,0⟩), (⟨1,0,0,3,0⟩, ⟨1024,0⟩), (⟨0,1,0,3,0⟩, ⟨1024,0⟩), (⟨1,2,0,0,1⟩, ⟨256,0⟩), (⟨0,3,0,0,1⟩, ⟨256,0⟩), (⟨1,1,1,0,1⟩, ⟨1536,0⟩), (⟨0,2,1,0,1⟩, ⟨2304,0⟩), (⟨1,0,2,0,1⟩, ⟨1280,0⟩), (⟨0,1,2,0,1⟩, ⟨2816,0⟩), (⟨0,0,3,0,1⟩, ⟨768,0⟩), (⟨1,1,0,1,1⟩, ⟨1024,0⟩), (⟨0,2,0,1,1⟩, ⟨1792,0⟩), (⟨1,0,1,1,1⟩, ⟨3072,0⟩), (⟨0,1,1,1,1⟩, ⟨4608,0⟩), (⟨0,0,2,1,1⟩, ⟨768,0⟩), (⟨1,0,0,2,1⟩, ⟨2048,0⟩), (⟨0,1,0,2,1⟩, ⟨2048,0⟩), (⟨0,2,0,0,2⟩, ⟨512,0⟩), (⟨1,0,1,0,2⟩, ⟨1024,0⟩), (⟨0,1,1,0,2⟩, ⟨2048,0⟩), (⟨0,0,2,0,2⟩, ⟨512,0⟩), (⟨1,0,0,1,2⟩, ⟨1024,0⟩), (⟨0,1,0,1,2⟩, ⟨1024,0⟩)]

theorem det_ME_ge_orb0145 (l0 l1 l2 l3 l4 : Int)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h34 : l4 ≤ l3) (h4 : 0 ≤ l4) :
    (detSubset l0 l1 l2 l3 l4 0 2 4 6 - detSubset l0 l1 l2 l3 l4 0 1 4 5).NonnegPosA := by
  rw [det_ME_eq, det_orb0145_eq, ← evalPoly_subPoly]
  have hdiff : subPoly d_ME d_orb0145 = diff_orb0145 := rfl
  rw [hdiff]
  exact evalPoly_nonneg_of_check diff_orb0145 (by omega) (by omega) (by omega) (by omega) h4 rfl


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
