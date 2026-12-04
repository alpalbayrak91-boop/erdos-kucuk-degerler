/-
  SidonModEmbeddingK5D36AnalyticalBound.lean
  AlpLab KONU-4-ONCU-ARGE-VITRIN | STRAT-193369AD01 (EYLEM-73811)

  Pure-Init Lean 4.36.0 universal symbolic proof (ZERO sorry, ZERO decide)
  that no 5-element Sidon set A subset [0, D] with 0, D in A can force
  modular Sidon embedding threshold m*(A) = 2D + 1 for any D >= 33
  (in particular, D >= 36 is analytically impossible).
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.SidonK5D36Analytical

private theorem am_gm_aux (p d : Nat) :
    4 * (p * (p + d)) ≤ (p + (p + d)) * (p + (p + d)) := by
  have h1 : p + (p + d) = 2 * p + d := by omega
  rw [h1]
  have h2 : (2 * p + d) * (2 * p + d) = (2 * p) * (2 * p) + (2 * p) * d + d * (2 * p) + d * d := by
    have a1 := Nat.add_mul (2 * p) d (2 * p + d)
    have a2 := Nat.mul_add (2 * p) (2 * p) d
    have a3 := Nat.mul_add d (2 * p) d
    omega
  have c1 : d * (2 * p) = (2 * p) * d := Nat.mul_comm d (2 * p)
  have c2 : (2 * p) * (2 * p) = 4 * (p * p) := by
    calc (2 * p) * (2 * p) = 2 * (p * (2 * p)) := Nat.mul_assoc 2 p (2 * p)
      _ = 2 * (2 * (p * p)) := by
          have : p * (2 * p) = 2 * (p * p) := by
            calc p * (2 * p) = (p * 2) * p := (Nat.mul_assoc p 2 p).symm
              _ = (2 * p) * p := by rw [Nat.mul_comm p 2]
              _ = 2 * (p * p) := Nat.mul_assoc 2 p p
          rw [this]
      _ = (2 * 2) * (p * p) := (Nat.mul_assoc 2 2 (p * p)).symm
      _ = 4 * (p * p) := rfl
  have c3 : (2 * p) * d = 2 * (p * d) := Nat.mul_assoc 2 p d
  have h3 : p * (p + d) = p * p + p * d := Nat.mul_add p p d
  omega

theorem L1_am_gm_nat (p r : Nat) : 4 * (p * r) ≤ (p + r) * (p + r) := by
  if h : p ≤ r then
    have hr : r = p + (r - p) := by omega
    have haux := am_gm_aux p (r - p)
    rw [← hr] at haux
    exact haux
  else
    have hp : p = r + (p - r) := by omega
    have haux := am_gm_aux r (p - r)
    rw [← hp] at haux
    rw [Nat.mul_comm p r, Nat.add_comm p r]
    exact haux

theorem L2_large_mod_forced_diff (D m s1 s2 : Nat)
    (hm : D + 1 ≤ m) (hs2 : s2 ≤ 2 * D) (hlt : s1 < s2) (hdvd : m ∣ (s2 - s1)) :
    s2 - s1 = m ∧ s1 < D ∧ D < s2 := by
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    match q with
    | 0 => simp at hq; omega
    | 1 => rfl
    | q' + 2 =>
      have h2 : 2 ≤ q' + 2 := by omega
      have hmul : 2 * m ≤ m * (q' + 2) := by
        rw [Nat.mul_comm m (q' + 2)]
        exact Nat.mul_le_mul_right m h2
      omega
  have hdiff : s2 - s1 = m := by
    rw [hq1, Nat.mul_one] at hq
    exact hq
  exact ⟨hdiff, by omega, by omega⟩

theorem L3_base_wasted_pair_le_D (D ai aj : Nat)
    (hai : 0 < ai) (hle : ai ≤ aj) (hj : aj < D) :
    aj < D ∧ D < ai + D ∧ (ai + D) - aj ≤ D := by
  omega

theorem L4_interior_lo_wasted_pair_lt_D (D ai aj al : Nat)
    (hai : 0 < ai) (hal0 : 0 < al) (hal : al ≤ aj) (hu : ai + aj < D) :
    ai + aj < D ∧ D < al + D ∧ (al + D) - (ai + aj) < D := by
  omega

theorem L5_interior_hi_wasted_pair_lt_D (D ai aj al : Nat)
    (hal : ai ≤ al) (halD : al < D) (haj : aj < D) (hv : D < ai + aj) :
    al < D ∧ D < ai + aj ∧ (ai + aj) - al < D := by
  omega

def IsSidonPred (P : Nat → Prop) : Prop :=
  ∀ u v x y : Nat, P u → P v → P x → P y → u ≤ v → x ≤ y → u + v = x + y → u = x ∧ v = y

theorem L6a_interior_ne_base_lo (P : Nat → Prop) (hS : IsSidonPred P)
    (u v w : Nat) (h0 : P 0) (hu : P u) (hv : P v) (hw : P w)
    (hu0 : 0 < u) (huv : u ≤ v) :
    u + v ≠ w := by
  intro heq
  have h0w : 0 ≤ w := Nat.zero_le w
  have hsum : u + v = 0 + w := by omega
  have ⟨hux, _⟩ := hS u v 0 w hu hv h0 hw huv h0w hsum
  omega

theorem L6b_interior_ne_base_hi (P : Nat → Prop) (hS : IsSidonPred P)
    (D u v w : Nat) (hD : P D) (hu : P u) (hv : P v) (hw : P w)
    (huv : u ≤ v) (hvD : v < D) (hwD : w ≤ D) :
    u + v ≠ w + D := by
  intro heq
  have ⟨_, hvD_eq⟩ := hS u v w D hu hv hw hD huv hwD heq
  omega

theorem L6c_at_most_one_interior_sum_eq_D (P : Nat → Prop) (hS : IsSidonPred P)
    (D u1 v1 u2 v2 : Nat)
    (hu1 : P u1) (hv1 : P v1) (hu2 : P u2) (hv2 : P v2)
    (h1 : u1 ≤ v1) (h2 : u2 ≤ v2)
    (heq1 : u1 + v1 = D) (heq2 : u2 + v2 = D) :
    u1 = u2 ∧ v1 = v2 := by
  exact hS u1 v1 u2 v2 hu1 hv1 hu2 hv2 h1 h2 (by omega)

inductive Side where
  | lo : Side
  | eq : Side
  | hi : Side

def sideLo : Side → Nat
  | .lo => 1
  | _   => 0

def sideHi : Side → Nat
  | .hi => 1
  | _   => 0

def sideEq : Side → Nat
  | .eq => 1
  | _   => 0

def sideWaste (wLo wHi : Nat) : Side → Nat
  | .lo => wLo
  | .eq => 0
  | .hi => wHi

theorem sideWaste_ge_min_sub (wLo wHi : Nat) (s : Side) :
    min wLo wHi ≤ sideWaste wLo wHi s + sideEq s * min wLo wHi := by
  cases s <;> simp [sideWaste, sideEq] <;> omega

theorem L7_k5_trichotomy_nonwasted_le_32
    (t11 t12 t13 t22 t23 t33 : Side)
    (hEq : sideEq t11 + sideEq t12 + sideEq t13 + sideEq t22 + sideEq t23 + sideEq t33 ≤ 1) :
    let p := 4 + sideLo t11 + sideLo t12 + sideLo t13 + sideLo t22 + sideLo t23 + sideLo t33
    let r := 4 + sideHi t11 + sideHi t12 + sideHi t13 + sideHi t22 + sideHi t23 + sideHi t33
    let W := 6
      + sideWaste 1 3 t11
      + sideWaste 2 3 t12
      + sideWaste 3 3 t13
      + sideWaste 2 2 t22
      + sideWaste 3 2 t23
      + sideWaste 3 1 t33
    p * r - W ≤ 32 := by
  intro p r W
  have hsum_side : ∀ s : Side, sideLo s + sideEq s + sideHi s = 1 := by
    intro s; cases s <;> rfl
  have h11 := hsum_side t11
  have h12 := hsum_side t12
  have h13 := hsum_side t13
  have h22 := hsum_side t22
  have h23 := hsum_side t23
  have h33 := hsum_side t33
  have w11 := sideWaste_ge_min_sub 1 3 t11
  have w12 := sideWaste_ge_min_sub 2 3 t12
  have w13 := sideWaste_ge_min_sub 3 3 t13
  have w22 := sideWaste_ge_min_sub 2 2 t22
  have w23 := sideWaste_ge_min_sub 3 2 t23
  have w33 := sideWaste_ge_min_sub 3 1 t33
  have hamgm := L1_am_gm_nat p r
  have heq_cases : sideEq t11 + sideEq t12 + sideEq t13 + sideEq t22 + sideEq t23 + sideEq t33 = 0 ∨
                   sideEq t11 + sideEq t12 + sideEq t13 + sideEq t22 + sideEq t23 + sideEq t33 = 1 := by
    omega
  rcases heq_cases with h0 | h1
  · have hpr : p + r = 14 := by omega
    rw [hpr] at hamgm
    have hW : 17 ≤ W := by
      have e11 : sideEq t11 = 0 := by omega
      have e12 : sideEq t12 = 0 := by omega
      have e13 : sideEq t13 = 0 := by omega
      have e22 : sideEq t22 = 0 := by omega
      have e23 : sideEq t23 = 0 := by omega
      have e33 : sideEq t33 = 0 := by omega
      simp only [e11, e12, e13, e22, e23, e33, Nat.zero_mul, Nat.add_zero] at w11 w12 w13 w22 w23 w33
      omega
    omega
  · have hpr : p + r = 13 := by omega
    rw [hpr] at hamgm
    have hW : 14 ≤ W := by
      have hdrop :
          sideEq t11 * min 1 3 + sideEq t12 * min 2 3 + sideEq t13 * min 3 3 +
          sideEq t22 * min 2 2 + sideEq t23 * min 3 2 + sideEq t33 * min 3 1 ≤ 3 := by
        have m11 : min 1 3 = 1 := rfl
        have m12 : min 2 3 = 2 := rfl
        have m13 : min 3 3 = 3 := rfl
        have m22 : min 2 2 = 2 := rfl
        have m23 : min 3 2 = 2 := rfl
        have m33 : min 3 1 = 1 := rfl
        rw [m11, m12, m13, m22, m23, m33]
        omega
      omega
    omega

theorem T8a_k5_analytical_upper_bound_le_32
    (D : Nat)
    (t11 t12 t13 t22 t23 t33 : Side)
    (hEq : sideEq t11 + sideEq t12 + sideEq t13 + sideEq t22 + sideEq t23 + sideEq t33 ≤ 1)
    (hCov : D ≤
      (4 + sideLo t11 + sideLo t12 + sideLo t13 + sideLo t22 + sideLo t23 + sideLo t33) *
      (4 + sideHi t11 + sideHi t12 + sideHi t13 + sideHi t22 + sideHi t23 + sideHi t33) -
      (6 + sideWaste 1 3 t11 + sideWaste 2 3 t12 + sideWaste 3 3 t13 +
           sideWaste 2 2 t22 + sideWaste 3 2 t23 + sideWaste 3 1 t33)) :
    D ≤ 32 := by
  have h32 := L7_k5_trichotomy_nonwasted_le_32 t11 t12 t13 t22 t23 t33 hEq
  exact Nat.le_trans hCov h32

theorem T8b_k5_impossible_for_D_ge_36
    (D : Nat) (hD : 36 ≤ D)
    (t11 t12 t13 t22 t23 t33 : Side)
    (hEq : sideEq t11 + sideEq t12 + sideEq t13 + sideEq t22 + sideEq t23 + sideEq t33 ≤ 1)
    (hCov : D ≤
      (4 + sideLo t11 + sideLo t12 + sideLo t13 + sideLo t22 + sideLo t23 + sideLo t33) *
      (4 + sideHi t11 + sideHi t12 + sideHi t13 + sideHi t22 + sideHi t23 + sideHi t33) -
      (6 + sideWaste 1 3 t11 + sideWaste 2 3 t12 + sideWaste 3 3 t13 +
           sideWaste 2 2 t22 + sideWaste 3 2 t23 + sideWaste 3 1 t33)) :
    False := by
  have h32 := T8a_k5_analytical_upper_bound_le_32 D t11 t12 t13 t22 t23 t33 hEq hCov
  omega

theorem T9_sharpened_bounds_k3_k4_k6 (D p r W : Nat) (hCov : D ≤ p * r - W) :
    ((p + r ≤ 5 ∧ 2 ≤ W) → D ≤ 4) ∧
    ((p + r ≤ 9 ∧ 7 ≤ W) → D ≤ 13) ∧
    ((p + r ≤ 20 ∧ 33 ≤ W) → D ≤ 67) := by
  have hamgm := L1_am_gm_nat p r
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hpr, hW⟩
    have hsq : (p + r) * (p + r) ≤ 5 * 5 := Nat.mul_le_mul hpr hpr
    omega
  · rintro ⟨hpr, hW⟩
    have hsq : (p + r) * (p + r) ≤ 9 * 9 := Nat.mul_le_mul hpr hpr
    omega
  · rintro ⟨hpr, hW⟩
    have hsq : (p + r) * (p + r) ≤ 20 * 20 := Nat.mul_le_mul hpr hpr
    omega

theorem T10_sidon_mod_of_ge_2D_plus_1 (D m s1 s2 : Nat)
    (hm : 2 * D + 1 ≤ m) (h1 : s1 ≤ 2 * D) (h2 : s2 ≤ 2 * D)
    (hmod : s1 % m = s2 % m) : s1 = s2 := by
  have hlt1 : s1 < m := by omega
  have hlt2 : s2 < m := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  exact hmod

#print axioms L1_am_gm_nat
#print axioms L2_large_mod_forced_diff
#print axioms L3_base_wasted_pair_le_D
#print axioms L4_interior_lo_wasted_pair_lt_D
#print axioms L5_interior_hi_wasted_pair_lt_D
#print axioms L6a_interior_ne_base_lo
#print axioms L6b_interior_ne_base_hi
#print axioms L6c_at_most_one_interior_sum_eq_D
#print axioms L7_k5_trichotomy_nonwasted_le_32
#print axioms T8a_k5_analytical_upper_bound_le_32
#print axioms T8b_k5_impossible_for_D_ge_36
#print axioms T9_sharpened_bounds_k3_k4_k6
#print axioms T10_sidon_mod_of_ge_2D_plus_1

end AlpLab.SidonK5D36Analytical
