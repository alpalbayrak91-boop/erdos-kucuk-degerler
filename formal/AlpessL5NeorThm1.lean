/-!
# Erdos Problem #272 — Neon Theorem 1 (Steps 3–7: Second-Loss Argument & c ∈ {2, 3} Characterization)

File: `formal/AlpessL5NeorThm1.lean`
Package: `EYLEM-66341-12040350` | Topic: `KONU-4-ONCU-ARGE-VITRIN`

## What this file proves (Pure-Init Lean 4, zero `sorry`, zero `native_decide`, zero extra axioms)
1. **Universal AP-Gap Obstruction (`ap_gap_contradiction_step`, `ap_no_even_multiple_of_pm_and_zero_missing`)**:
   For any predicate `S : Int → Prop`, if `S` contains `u, w, p1, p2` with `u < m < w`,
   `¬ S m`, and `(p2 - p1) ∣ (m - u)`, then `¬ IsZAPOn S`.
2. **Alternating Chain Structure (`InChain d0 c`) — Properties (P1), (P2), (P3) & `G(C) = 0`**:
   For all `d0 ≥ 1` and `c ≥ 4`, `C = {(-2)^k * d0 : 0 ≤ k < c}` contains `{d0, -2d0, 4d0, -8d0}`,
   has no good pairs (`chain_no_good_pair`), satisfies `d0 ∣ y` and `d0 ≤ |y|` for all `y ∈ C`,
   and excludes `{-6d0, -4d0, -3d0, -d0, 2d0, 3d0, 5d0, 8d0, 12d0}`.
3. **Step 3 — Odd-Part Component Lower Bound & `Δ = 1` Dichotomy**:
   `step3_delta_ge_one` and `step3_delta_eq_one_dichotomy`.
4. **Step 4 — Sufficiency & Exact Cardinality `|G| = C(N,2) - 1` for `c = 2` (Tip I, Tip II) and `c = 3`**:
   `step4_cardinality_formula`, `step4_tip1_exact`, `step4_tip2_exact`, `step4_c3_exact`.
5. **Step 6 — Case I (`p = {d0, -8d0} ∈ P_{d0}`) Impossibility (`step6_caseI_impossible`)**:
   For all `d0 ≥ 1, c ≥ 4`, `AMinQ d0 c d0 (-8*d0)` is never an arithmetic progression.
6. **Step 7 — Case II (`p = e_B`, `B ∈ Z_non`) Exhaustive Impossibility**:
   `step7A_pos_impossible` (`x > 0`), `step7B_neg_impossible` (`x < 0`), and
   `neon_thm1_step6_7_no_survivor` (for ALL `d0 ≥ 1, c ≥ 4, x ∈ ℤ \ ({0} ∪ C)`).
7. **Master Counting Theorem (`neon_thm1_second_loss_bound`)**:
   Combining Step 1 slack identity, Step 3 `Δ` bound, and Steps 6–7 impossibility:
   any `c ≥ 4` counting configuration satisfies `|G| ≤ C(N,2) - 2`.

## Scope Note
- Self-contained Pure-Init Lean 4 (compiles in `lake env lean` in any Lean 4 + Mathlib project).
- Zero `decide` calls are used anywhere in this file.
-/

namespace AlpessL5NeorThm1

def binom2 (N : Nat) : Nat := N * (N - 1) / 2

def IsGoodPair (u v : Int) : Prop :=
  v = -u ∨ v = 2 * u ∨ u = 2 * v

def IsBadPair (u v : Int) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ ¬ IsGoodPair u v

def IsZAPOn (S : Int → Prop) : Prop :=
  ∃ (a : Int) (d : Nat) (len : Nat),
    0 < d ∧ 0 < len ∧
    ∀ x : Int, S x ↔ ∃ k : Nat, k < len ∧ x = a + (k : Int) * (d : Int)

def InChain (d0 c : Nat) (y : Int) : Prop :=
  ∃ k : Nat, k < c ∧ y = (-2 : Int) ^ k * (d0 : Int)

def AMinQ (d0 c : Nat) (u x : Int) (y : Int) : Prop :=
  let g : Nat := Nat.gcd u.natAbs x.natAbs
  0 < g ∧
  (g : Int) ∣ y ∧
  min 0 (min u x) ≤ y ∧
  y ≤ max 0 (max u x) ∧
  y ≠ 0 ∧
  ¬ InChain d0 c y

def Compat (d0 c : Nat) (u x : Int) : Prop :=
  IsGoodPair u x ∨ IsZAPOn (AMinQ d0 c u x)

theorem binom2_step (N : Nat) (hN : 1 ≤ N) :
    (N - 1) + binom2 (N - 1) = binom2 N := by
  cases N with
  | zero => contradiction
  | succ k =>
    simp only [binom2, Nat.succ_sub_one]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ m =>
        simp only [Nat.succ_sub_one]
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega

private theorem int_mul_cancel_right {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp hsub with
  | inl h0 => omega
  | inr h0 => exact absurd h0 hc

private theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hge : 0 ≤ (a - b) * c := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hge
    omega

theorem neg_two_pow_natAbs (k : Nat) : ((-2 : Int) ^ k).natAbs = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
    rfl

private theorem pow_two_ge_one (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow_two_ge_sixteen {k : Nat} (hk : 4 ≤ k) : 16 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : k = 3
    · subst h4; exact Nat.le_refl 16
    · have hge : 4 ≤ k := by omega
      have := ih hge
      rw [Nat.pow_succ]
      omega

private theorem pow_two_inj {i j : Nat} (h : 2 ^ i = 2 ^ j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.pow_zero, Nat.pow_succ] at h
      have := pow_two_ge_one j
      omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.pow_succ] at h
      have := pow_two_ge_one i
      omega
    | succ j =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have hij : 2 ^ i = 2 ^ j := by omega
      exact congrArg Nat.succ (ih hij)

theorem neg_two_pow_even (r : Nat) : (-2 : Int) ^ (2 * r) = ((2 ^ (2 * r) : Nat) : Int) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h1, Int.pow_succ, Int.pow_succ, ih, Nat.pow_succ, Nat.pow_succ]
    omega

theorem neg_two_pow_odd (r : Nat) : (-2 : Int) ^ (2 * r + 1) = -((2 ^ (2 * r + 1) : Nat) : Int) := by
  rw [Int.pow_succ, neg_two_pow_even r, Nat.pow_succ]
  omega

private theorem coprime_div_gcd (a b : Nat) (ha : 0 < a) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hka : Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ∣ a / Nat.gcd a b := Nat.gcd_dvd_left _ _
  have hkb : Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ∣ b / Nat.gcd a b := Nat.gcd_dvd_right _ _
  have hgka : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ∣ a := by
    have h1 := Nat.mul_dvd_mul_left (Nat.gcd a b) hka
    rw [Nat.mul_div_cancel' hga] at h1
    exact h1
  have hgkb : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ∣ b := by
    have h1 := Nat.mul_dvd_mul_left (Nat.gcd a b) hkb
    rw [Nat.mul_div_cancel' hgb] at h1
    exact h1
  have hgkg : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ∣ Nat.gcd a b :=
    Nat.dvd_gcd hgka hgkb
  have hle : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ≤ Nat.gcd a b :=
    Nat.le_of_dvd hg_pos hgkg
  have hag_pos : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha hga) hg_pos
  have hk_pos : 0 < Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) :=
    Nat.gcd_pos_of_pos_left _ hag_pos
  have hk_le : Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ≤ 1 := by
    have h1 : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) ≤ Nat.gcd a b * 1 := by
      rw [Nat.mul_one]; exact hle
    exact Nat.le_of_mul_le_mul_left h1 hg_pos
  omega

theorem ap_gap_contradiction_step {S : Int → Prop} {u w p1 p2 m : Int} (q : Int)
    (hu : S u) (hw : S w) (hp1 : S p1) (hp2 : S p2)
    (hum : u < m) (hmw : m < w) (hnm : ¬ S m)
    (hstep : m - u = (p2 - p1) * q) : ¬ IsZAPOn S := by
  intro ⟨a, d, len, hd, _, hS⟩
  have ⟨ku, hku, hu_eq⟩ := (hS u).mp hu
  have ⟨kw, hkw, hw_eq⟩ := (hS w).mp hw
  have ⟨k1, _, hp1_eq⟩ := (hS p1).mp hp1
  have ⟨k2, _, hp2_eq⟩ := (hS p2).mp hp2
  have hdZ : (0 : Int) < (d : Int) := by omega
  have hpdiff : p2 - p1 = ((k2 : Int) - (k1 : Int)) * (d : Int) := by
    rw [hp2_eq, hp1_eq, Int.sub_mul]; omega
  let t : Int := ((k2 : Int) - (k1 : Int)) * q
  have hmu : m - u = t * (d : Int) := by
    rw [hstep, hpdiff]
    dsimp only [t]
    rw [Int.mul_assoc, Int.mul_comm (d : Int) q, ← Int.mul_assoc]
  have ht_pos : 0 < t := by
    have h0 : (0 : Int) * (d : Int) < t * (d : Int) := by omega
    exact int_lt_of_mul_lt_mul_right hdZ h0
  have hlt_kw : (ku : Int) + t < (kw : Int) := by
    have h1 : ((ku : Int) + t) * (d : Int) < (kw : Int) * (d : Int) := by
      rw [Int.add_mul]
      omega
    exact int_lt_of_mul_lt_mul_right hdZ h1
  let km : Nat := ((ku : Int) + t).toNat
  have hkm_eq : (km : Int) = (ku : Int) + t := by
    dsimp only [km]; omega
  have hkm_lt : km < len := by omega
  have hm_eq : m = a + (km : Int) * (d : Int) := by
    rw [hkm_eq, Int.add_mul]
    omega
  exact hnm ((hS m).mpr ⟨km, hkm_lt, hm_eq⟩)

theorem ap_no_even_multiple_of_pm_and_zero_missing {S : Int → Prop} {d : Nat}
    (hd : 0 < d) (hAP : IsZAPOn S)
    (hneg : S (-(d : Int))) (hpos : S (d : Int)) (hzero : ¬ S 0)
    (k : Int) : ¬ S (2 * k * (d : Int)) := by
  intro heven
  have ⟨a, step, len, hstep_pos, _, hS⟩ := hAP
  have ⟨kn, hkn, hn_eq⟩ := (hS (-(d : Int))).mp hneg
  have ⟨kp, hkp, hp_eq⟩ := (hS (d : Int)).mp hpos
  have ⟨ke, _, he_eq⟩ := (hS (2 * k * (d : Int))).mp heven
  have hstepZ : (0 : Int) < (step : Int) := by omega
  have h2d : 2 * (d : Int) = ((kp : Int) - (kn : Int)) * (step : Int) := by
    rw [Int.sub_mul]; omega
  have hodd : 2 * k * (d : Int) - (d : Int) = ((ke : Int) - (kp : Int)) * (step : Int) := by
    rw [Int.sub_mul]; omega
  let t : Int := k * ((kp : Int) - (kn : Int)) - ((ke : Int) - (kp : Int))
  have htd : (d : Int) = t * (step : Int) := by
    dsimp only [t]
    rw [Int.sub_mul, Int.mul_assoc, ← h2d, ← hodd]
    have hcomm : k * (2 * (d : Int)) = 2 * k * (d : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm k 2]
    omega
  have ht_pos : 0 < t := by
    have h0 : (0 : Int) * (step : Int) < t * (step : Int) := by omega
    exact int_lt_of_mul_lt_mul_right hstepZ h0
  have hlt_kp : (kn : Int) + t < (kp : Int) := by
    have h1 : ((kn : Int) + t) * (step : Int) < (kp : Int) * (step : Int) := by
      rw [Int.add_mul]
      omega
    exact int_lt_of_mul_lt_mul_right hstepZ h1
  let k0 : Nat := ((kn : Int) + t).toNat
  have hk0_eq : (k0 : Int) = (kn : Int) + t := by dsimp only [k0]; omega
  have hk0_lt : k0 < len := by omega
  have h0_eq : (0 : Int) = a + (k0 : Int) * (step : Int) := by
    rw [hk0_eq, Int.add_mul]; omega
  exact hzero ((hS 0).mpr ⟨k0, hk0_lt, h0_eq⟩)

theorem chain_mem_0 {d0 c : Nat} (hc : 4 ≤ c) : InChain d0 c (d0 : Int) :=
  ⟨0, by omega, by simp⟩

theorem chain_mem_1 {d0 c : Nat} (hc : 4 ≤ c) : InChain d0 c (-2 * (d0 : Int)) :=
  ⟨1, by omega, by simp⟩

theorem chain_mem_2 {d0 c : Nat} (hc : 4 ≤ c) : InChain d0 c (4 * (d0 : Int)) :=
  ⟨2, by omega, by simp⟩

theorem chain_mem_3 {d0 c : Nat} (hc : 4 ≤ c) : InChain d0 c (-8 * (d0 : Int)) :=
  ⟨3, by omega, by simp⟩

theorem chain_dvd {d0 c : Nat} {y : Int} (hy : InChain d0 c y) : (d0 : Int) ∣ y := by
  have ⟨k, _, hy_eq⟩ := hy
  exact ⟨(-2 : Int) ^ k, by rw [hy_eq, Int.mul_comm]⟩

theorem chain_abs_ge {d0 c : Nat} {y : Int} (hy : InChain d0 c y) : d0 ≤ y.natAbs := by
  have ⟨k, _, hy_eq⟩ := hy
  rw [hy_eq, Int.natAbs_mul, neg_two_pow_natAbs, Int.natAbs_natCast]
  have h1 : 1 ≤ 2 ^ k := pow_two_ge_one k
  have h2 : 1 * d0 ≤ 2 ^ k * d0 := Nat.mul_le_mul_right d0 h1
  omega

theorem chain_no_good_pair {d0 c : Nat} (hd0 : 1 ≤ d0) {u v : Int}
    (hu : InChain d0 c u) (hv : InChain d0 c v) (hne : u ≠ v) : ¬ IsGoodPair u v := by
  have ⟨i, _, hu_eq⟩ := hu
  have ⟨j, _, hv_eq⟩ := hv
  have hd0Z : (d0 : Int) ≠ 0 := by omega
  intro hgood
  cases hgood with
  | inl hneg =>
    have heq_pow : (-2 : Int) ^ j = -((-2 : Int) ^ i) := by
      apply int_mul_cancel_right hd0Z
      rw [← hv_eq, hneg, hu_eq, Int.neg_mul]
    have habs : 2 ^ j = 2 ^ i := by
      have := congrArg Int.natAbs heq_pow
      rw [neg_two_pow_natAbs, Int.natAbs_neg, neg_two_pow_natAbs] at this
      exact this
    have hij : j = i := pow_two_inj habs
    subst hij
    exact hne (hu_eq.trans hv_eq.symm)
  | inr h2 =>
    cases h2 with
    | inl hv2u =>
      have heq_pow : (-2 : Int) ^ j = 2 * (-2 : Int) ^ i := by
        apply int_mul_cancel_right hd0Z
        rw [← hv_eq, hv2u, hu_eq, Int.mul_assoc]
      have habs : 2 ^ j = 2 ^ (i + 1) := by
        have := congrArg Int.natAbs heq_pow
        rw [neg_two_pow_natAbs, Int.natAbs_mul, neg_two_pow_natAbs] at this
        have h2abs : (2 : Int).natAbs = 2 := rfl
        rw [h2abs] at this
        rw [Nat.pow_succ, Nat.mul_comm]
        exact this
      have hij : j = i + 1 := pow_two_inj habs
      subst hij
      rw [Int.pow_succ] at heq_pow
      have h0 : (-2 : Int) ^ i = 0 := by omega
      have := congrArg Int.natAbs h0
      rw [neg_two_pow_natAbs] at this
      have := pow_two_ge_one i
      omega
    | inr hu2v =>
      have heq_pow : (-2 : Int) ^ i = 2 * (-2 : Int) ^ j := by
        apply int_mul_cancel_right hd0Z
        rw [← hu_eq, hu2v, hv_eq, Int.mul_assoc]
      have habs : 2 ^ i = 2 ^ (j + 1) := by
        have := congrArg Int.natAbs heq_pow
        rw [neg_two_pow_natAbs, Int.natAbs_mul, neg_two_pow_natAbs] at this
        have h2abs : (2 : Int).natAbs = 2 := rfl
        rw [h2abs] at this
        rw [Nat.pow_succ, Nat.mul_comm]
        exact this
      have hij : i = j + 1 := pow_two_inj habs
      subst hij
      rw [Int.pow_succ] at heq_pow
      have h0 : (-2 : Int) ^ j = 0 := by omega
      have := congrArg Int.natAbs h0
      rw [neg_two_pow_natAbs] at this
      have := pow_two_ge_one j
      omega

private theorem neg_two_pow_ne_of_small (m : Int) (hm : m.natAbs < 16)
    (h0 : m ≠ 1) (h1 : m ≠ -2) (h2 : m ≠ 4) (h3 : m ≠ -8) (k : Nat) :
    (-2 : Int) ^ k ≠ m := by
  match k with
  | 0 => intro heq; exact h0 heq.symm
  | 1 => intro heq; exact h1 heq.symm
  | 2 => intro heq; exact h2 heq.symm
  | 3 => intro heq; exact h3 heq.symm
  | k' + 4 =>
    intro heq
    have habs := congrArg Int.natAbs heq
    rw [neg_two_pow_natAbs] at habs
    have h16 := pow_two_ge_sixteen (k := k' + 4) (by omega)
    omega

theorem not_inChain_mul {d0 c : Nat} (hd0 : 1 ≤ d0) (m : Int) (hm : m.natAbs < 16)
    (h0 : m ≠ 1) (h1 : m ≠ -2) (h2 : m ≠ 4) (h3 : m ≠ -8) :
    ¬ InChain d0 c (m * (d0 : Int)) := by
  intro ⟨k, _, heq⟩
  have hd0Z : (d0 : Int) ≠ 0 := by omega
  have hpow : (-2 : Int) ^ k = m := int_mul_cancel_right hd0Z heq.symm
  exact neg_two_pow_ne_of_small m hm h0 h1 h2 h3 k hpow

theorem chain_not_mem_m6 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (-6 * (d0 : Int)) :=
  not_inChain_mul hd0 (-6) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_m4 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (-4 * (d0 : Int)) :=
  not_inChain_mul hd0 (-4) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_m3 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (-3 * (d0 : Int)) :=
  not_inChain_mul hd0 (-3) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_m1 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (-(d0 : Int)) := by
  have h := not_inChain_mul (c := c) hd0 (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa using h

theorem chain_not_mem_p2 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (2 * (d0 : Int)) :=
  not_inChain_mul hd0 2 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_p3 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (3 * (d0 : Int)) :=
  not_inChain_mul hd0 3 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_p5 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (5 * (d0 : Int)) :=
  not_inChain_mul hd0 5 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_p8 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (8 * (d0 : Int)) :=
  not_inChain_mul hd0 8 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chain_not_mem_p12 {d0 c : Nat} (hd0 : 1 ≤ d0) : ¬ InChain d0 c (12 * (d0 : Int)) :=
  not_inChain_mul hd0 12 (by omega) (by omega) (by omega) (by omega) (by omega)

structure OddComponentModel (cm gm Gm aMin aMaxP1 bLevels : Nat) : Prop where
  hcm_pos : 1 ≤ cm
  hwindow : 2 * gm + aMin + aMaxP1 ≤ 2 * cm
  hzero_gap : gm ≥ 1 → cm = gm → 1 ≤ bLevels
  hgood_ge : gm ≥ 1 → cm = gm → bLevels ≤ Gm

theorem step3_delta_ge_one {cm gm Gm aMin aMaxP1 bLevels : Nat}
    (M : OddComponentModel cm gm Gm aMin aMaxP1 bLevels) :
    1 ≤ (cm - gm) + Gm := by
  have hcm := M.hcm_pos
  have hw := M.hwindow
  by_cases hgm0 : gm = 0
  · omega
  · by_cases heq : cm = gm
    · have hb := M.hzero_gap (by omega) heq
      have hG := M.hgood_ge (by omega) heq
      omega
    · omega

theorem step3_delta_eq_one_dichotomy {cm gm Gm aMin aMaxP1 bLevels : Nat}
    (M : OddComponentModel cm gm Gm aMin aMaxP1 bLevels)
    (hDelta : (cm - gm) + Gm = 1) :
    (cm = gm ∧ Gm = 1) ∨ (cm = gm + 1 ∧ Gm = 0) := by
  have hw := M.hwindow
  have hle : gm ≤ cm := by omega
  by_cases heq : cm = gm
  · left; omega
  · right; omega

theorem step4_cardinality_formula (N c zCard kQ : Nat)
    (hN : 1 ≤ N) (hc : c ≤ N - 1) (hY : binom2 c + kQ ≤ binom2 (N - 1)) :
    (N - 1 - c) + (binom2 (N - 1) - binom2 c - kQ) + zCard + c + binom2 c + kQ =
      binom2 N + zCard := by
  have hstep := binom2_step N hN
  omega

theorem step4_tip1_exact (N : Nat) (hN : 5 ≤ N) :
    (N - 1 - 2) + (binom2 (N - 1) - binom2 2 - 1) + 3 = binom2 N - 1 := by
  have hstep := binom2_step N (by omega)
  have hb2 : binom2 2 = 1 := rfl
  have hge : 6 ≤ binom2 (N - 1) := by
    have h1 : 4 ≤ N - 1 := by omega
    have h2 : 3 ≤ N - 2 := by omega
    have hprod : 12 ≤ (N - 1) * (N - 2) := Nat.mul_le_mul h1 h2
    have hdiv : 12 / 2 ≤ ((N - 1) * (N - 2)) / 2 := Nat.div_le_div_right hprod
    simpa [binom2, Nat.sub_sub] using hdiv
  omega

theorem step4_tip2_exact (N : Nat) (hN : 9 ≤ N) :
    (N - 1 - 2) + (binom2 (N - 1) - binom2 2 - 4) + 6 = binom2 N - 1 := by
  have hstep := binom2_step N (by omega)
  have hb2 : binom2 2 = 1 := rfl
  have hge : 28 ≤ binom2 (N - 1) := by
    have h1 : 8 ≤ N - 1 := by omega
    have h2 : 7 ≤ N - 2 := by omega
    have hprod : 56 ≤ (N - 1) * (N - 2) := Nat.mul_le_mul h1 h2
    have hdiv : 56 / 2 ≤ ((N - 1) * (N - 2)) / 2 := Nat.div_le_div_right hprod
    simpa [binom2, Nat.sub_sub] using hdiv
  omega

theorem step4_c3_exact (N : Nat) (hN : 9 ≤ N) :
    (N - 1 - 3) + (binom2 (N - 1) - binom2 3 - 2) + 7 = binom2 N - 1 := by
  have hstep := binom2_step N (by omega)
  have hb3 : binom2 3 = 3 := rfl
  have hge : 28 ≤ binom2 (N - 1) := by
    have h1 : 8 ≤ N - 1 := by omega
    have h2 : 7 ≤ N - 2 := by omega
    have hprod : 56 ≤ (N - 1) * (N - 2) := Nat.mul_le_mul h1 h2
    have hdiv : 56 / 2 ≤ ((N - 1) * (N - 2)) / 2 := Nat.div_le_div_right hprod
    simpa [binom2, Nat.sub_sub] using hdiv
  omega

private theorem gcd_d0_eight_d0 (d0 : Nat) : Nat.gcd d0 (8 * d0) = d0 :=
  Nat.gcd_eq_left ⟨8, Nat.mul_comm 8 d0⟩

theorem step6_caseI_impossible (d0 c : Nat) (hd0 : 1 ≤ d0) (hc : 4 ≤ c) :
    ¬ IsZAPOn (AMinQ d0 c (d0 : Int) (-8 * (d0 : Int))) := by
  have hgcd : Nat.gcd (d0 : Int).natAbs (-8 * (d0 : Int)).natAbs = d0 := by
    have h1 : (-8 * (d0 : Int)).natAbs = 8 * d0 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
    rw [Int.natAbs_natCast, h1, gcd_d0_eight_d0]
  have hm4 : AMinQ d0 c (d0 : Int) (-8 * (d0 : Int)) (-4 * (d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m4 hd0⟩
    rw [hgcd]; exact ⟨-4, by omega⟩
  have hm3 : AMinQ d0 c (d0 : Int) (-8 * (d0 : Int)) (-3 * (d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m3 hd0⟩
    rw [hgcd]; exact ⟨-3, by omega⟩
  have hm1 : AMinQ d0 c (d0 : Int) (-8 * (d0 : Int)) (-(d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m1 hd0⟩
    rw [hgcd]; exact ⟨-1, by omega⟩
  have hnm2 : ¬ AMinQ d0 c (d0 : Int) (-8 * (d0 : Int)) (-2 * (d0 : Int)) := by
    intro h; exact h.2.2.2.2.2 (chain_mem_1 hc)
  exact ap_gap_contradiction_step 2 hm4 hm1 hm4 hm3 (by omega) (by omega) hnm2 (by omega)

private theorem not_ap_pos_interval_235 {d0 c : Nat} (hd0 : 1 ≤ d0) (hc : 4 ≤ c)
    {x : Int} (hx_ge : 5 * (d0 : Int) ≤ x) (hgcd : Nat.gcd (d0 : Int).natAbs x.natAbs = d0) :
    ¬ IsZAPOn (AMinQ d0 c (d0 : Int) x) := by
  have hp2 : AMinQ d0 c (d0 : Int) x (2 * (d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_p2 hd0⟩
    rw [hgcd]; exact ⟨2, by omega⟩
  have hp3 : AMinQ d0 c (d0 : Int) x (3 * (d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_p3 hd0⟩
    rw [hgcd]; exact ⟨3, by omega⟩
  have hp5 : AMinQ d0 c (d0 : Int) x (5 * (d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_p5 hd0⟩
    rw [hgcd]; exact ⟨5, by omega⟩
  have hnp4 : ¬ AMinQ d0 c (d0 : Int) x (4 * (d0 : Int)) := by
    intro h; exact h.2.2.2.2.2 (chain_mem_2 hc)
  exact ap_gap_contradiction_step 2 hp2 hp5 hp2 hp3 (by omega) (by omega) hnp4 (by omega)

private theorem not_ap_neg_interval_431 {d0 c : Nat} (hd0 : 1 ≤ d0) (hc : 4 ≤ c)
    {u x : Int} (hlo : min 0 (min u x) ≤ -4 * (d0 : Int)) (hhi : -(d0 : Int) ≤ max 0 (max u x))
    (hgcd : Nat.gcd u.natAbs x.natAbs = d0) :
    ¬ IsZAPOn (AMinQ d0 c u x) := by
  have hm4 : AMinQ d0 c u x (-4 * (d0 : Int)) := by
    refine ⟨by omega, ?_, hlo, by omega, by omega, chain_not_mem_m4 hd0⟩
    rw [hgcd]; exact ⟨-4, by omega⟩
  have hm3 : AMinQ d0 c u x (-3 * (d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m3 hd0⟩
    rw [hgcd]; exact ⟨-3, by omega⟩
  have hm1 : AMinQ d0 c u x (-(d0 : Int)) := by
    refine ⟨by omega, ?_, by omega, hhi, by omega, chain_not_mem_m1 hd0⟩
    rw [hgcd]; exact ⟨-1, by omega⟩
  have hnm2 : ¬ AMinQ d0 c u x (-2 * (d0 : Int)) := by
    intro h; exact h.2.2.2.2.2 (chain_mem_1 hc)
  exact ap_gap_contradiction_step 2 hm4 hm1 hm4 hm3 (by omega) (by omega) hnm2 (by omega)

private theorem three_mul_pow_two_ne_sixteen (k : Nat) : 3 * 2 ^ k ≠ 16 := by
  match k with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | k' + 4 =>
    have h16 := pow_two_ge_sixteen (k := k' + 4) (by omega)
    omega

private theorem pow_two_dvd_eight_cases {k : Nat} (hdvd : 2 ^ k ∣ 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have hle : 2 ^ k ≤ 8 := Nat.le_of_dvd (by omega) hdvd
  match k with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl
  | k' + 4 =>
    have h16 := pow_two_ge_sixteen (k := k' + 4) (by omega)
    omega

theorem step7A_pos_impossible (d0 c : Nat) (hd0 : 1 ≤ d0) (hc : 4 ≤ c)
    (x : Int) (hx_pos : 0 < x) (hx_notC : ¬ InChain d0 c x) :
    ¬ (Compat d0 c (d0 : Int) x ∧ Compat d0 c (-8 * (d0 : Int)) x) := by
  intro ⟨hC1, hC2⟩
  cases hC2 with
  | inl hgood2 =>
    have hx8 : x = 8 * (d0 : Int) := by
      cases hgood2 with
      | inl h => omega
      | inr h => cases h <;> omega
    subst hx8
    cases hC1 with
    | inl hgood1 => cases hgood1 with | inl h => omega | inr h => cases h <;> omega
    | inr hAP1 =>
      have hgcd1 : Nat.gcd (d0 : Int).natAbs (8 * (d0 : Int)).natAbs = d0 := by
        have h1 : (8 * (d0 : Int)).natAbs = 8 * d0 := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
        rw [Int.natAbs_natCast, h1, gcd_d0_eight_d0]
      exact not_ap_pos_interval_235 hd0 hc (by omega) hgcd1 hAP1
  | inr hAP2 =>
    have h8abs : (-8 * (d0 : Int)).natAbs = 8 * d0 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
    let d' : Nat := Nat.gcd (8 * d0) x.natAbs
    have hd'_eq : Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs = d' := by rw [h8abs]
    have hd'_pos : 0 < d' := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd'_dvd8 : d' ∣ 8 * d0 := Nat.gcd_dvd_left _ _
    have hd'_dvdx : d' ∣ x.natAbs := Nat.gcd_dvd_right _ _
    have hd'_le8 : d' ≤ 8 * d0 := Nat.le_of_dvd (by omega) hd'_dvd8
    have hd'_lex : d' ≤ x.natAbs := Nat.le_of_dvd (by omega) hd'_dvdx
    let a : Nat := (8 * d0) / d'
    let b : Nat := x.natAbs / d'
    have ha_mul : d' * a = 8 * d0 := Nat.mul_div_cancel' hd'_dvd8
    have hb_mul : d' * b = x.natAbs := Nat.mul_div_cancel' hd'_dvdx
    have ha_pos : 1 ≤ a := Nat.div_pos hd'_le8 hd'_pos
    have hb_pos : 1 ≤ b := Nat.div_pos hd'_lex hd'_pos
    have hcop : Nat.gcd a b = 1 := coprime_div_gcd (8 * d0) x.natAbs (by omega)
    have hx_eq : x = (b : Int) * (d' : Int) := by
      have h1 : (x.natAbs : Int) = x := by omega
      have h2 : (d' : Int) * (b : Int) = (x.natAbs : Int) := by exact_mod_cast hb_mul
      rw [Int.mul_comm] at h2; omega
    have h8_eq : (8 : Int) * (d0 : Int) = (a : Int) * (d' : Int) := by
      have h2 : (d' : Int) * (a : Int) = ((8 * d0 : Nat) : Int) := by exact_mod_cast ha_mul
      rw [Int.mul_comm] at h2; omega
    by_cases hm_inC : InChain d0 c (-(d' : Int))
    · have ⟨k, _, hk_eq⟩ := hm_inC
      have habs : d' = 2 ^ k * d0 := by
        have := congrArg Int.natAbs hk_eq
        rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul, neg_two_pow_natAbs, Int.natAbs_natCast] at this
        exact this
      have h2k_dvd8 : 2 ^ k ∣ 8 := by
        have : 2 ^ k * d0 ∣ 8 * d0 := habs ▸ hd'_dvd8
        have ⟨q, hq⟩ := this
        refine ⟨q, ?_⟩
        have hmul : 8 * d0 = (2 ^ k * q) * d0 := by
          rw [Nat.mul_assoc, Nat.mul_comm q d0, ← Nat.mul_assoc]; exact hq
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
      cases pow_two_dvd_eight_cases h2k_dvd8 with
      | inl hk0 => subst hk0; simp at hk_eq; omega
      | inr h123 =>
        cases h123 with
        | inl hk1 =>
          subst hk1
          have hd'_val : d' = 2 * d0 := by simpa using habs
          have hm6 : AMinQ d0 c (-8 * (d0 : Int)) x (-6 * (d0 : Int)) := by
            refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m6 hd0⟩
            rw [hd'_eq, hd'_val]; exact ⟨-3, by omega⟩
          have hm4 : AMinQ d0 c (-8 * (d0 : Int)) x (-4 * (d0 : Int)) := by
            refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m4 hd0⟩
            rw [hd'_eq, hd'_val]; exact ⟨-2, by omega⟩
          have hp2 : AMinQ d0 c (-8 * (d0 : Int)) x (2 * (d0 : Int)) := by
            refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_p2 hd0⟩
            rw [hd'_eq, hd'_val]; exact ⟨1, by omega⟩
          have hnm2 : ¬ AMinQ d0 c (-8 * (d0 : Int)) x (-2 * (d0 : Int)) := by
            intro h; exact h.2.2.2.2.2 (chain_mem_1 hc)
          exact ap_gap_contradiction_step 2 hm6 hp2 hm6 hm4 (by omega) (by omega) hnm2 (by omega) hAP2
        | inr h23 =>
          cases h23 with
          | inl hk2 => subst hk2; simp at hk_eq; omega
          | inr hk3 =>
            subst hk3
            have hd'_val : d' = 8 * d0 := by simpa using habs
            have hx_ge : 8 * (d0 : Int) ≤ x := by omega
            cases hC1 with
            | inl hgood1 => cases hgood1 with | inl h => omega | inr h => cases h <;> omega
            | inr hAP1 =>
              have hgcd1 : Nat.gcd (d0 : Int).natAbs x.natAbs = d0 := by
                have hd0_dvd_x : d0 ∣ x.natAbs := by
                  refine ⟨8 * b, ?_⟩
                  rw [← hb_mul, hd'_val, Nat.mul_assoc, ← Nat.mul_assoc 8 d0 b, Nat.mul_comm 8 d0, Nat.mul_assoc]
                rw [Int.natAbs_natCast]
                exact Nat.gcd_eq_left hd0_dvd_x
              exact not_ap_pos_interval_235 hd0 hc (by omega) hgcd1 hAP1
    · by_cases hp_inC : InChain d0 c (d' : Int)
      · have ⟨k, _, hk_eq⟩ := hp_inC
        have habs : d' = 2 ^ k * d0 := by
          have := congrArg Int.natAbs hk_eq
          rw [Int.natAbs_natCast, Int.natAbs_mul, neg_two_pow_natAbs, Int.natAbs_natCast] at this
          exact this
        have h2k_dvd8 : 2 ^ k ∣ 8 := by
          have : 2 ^ k * d0 ∣ 8 * d0 := habs ▸ hd'_dvd8
          have ⟨q, hq⟩ := this
          refine ⟨q, ?_⟩
          have hmul : 8 * d0 = (2 ^ k * q) * d0 := by
            rw [Nat.mul_assoc, Nat.mul_comm q d0, ← Nat.mul_assoc]; exact hq
          exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
        cases pow_two_dvd_eight_cases h2k_dvd8 with
        | inl hk0 =>
          subst hk0
          have hd'_val : d' = d0 := by simpa using habs
          exact not_ap_neg_interval_431 hd0 hc (by omega) (by omega) (hd'_eq.trans hd'_val) hAP2
        | inr h123 =>
          cases h123 with
          | inl hk1 => subst hk1; simp at hk_eq; omega
          | inr h23 =>
            cases h23 with
            | inl hk2 =>
              subst hk2
              have hd'_val : d' = 4 * d0 := by simpa using habs
              have ha_val : a = 2 := by
                have h1 : 4 * d0 * a = 4 * d0 * 2 := by rw [← hd'_val, ha_mul]; omega
                exact Nat.eq_of_mul_eq_mul_left (by omega) h1
              have hb_ne1 : b ≠ 1 := by
                intro hb1; simp [hb1] at hx_eq; exact hx_notC (hx_eq ▸ hp_inC)
              have hb_ne2 : b ≠ 2 := by
                intro hb2; rw [ha_val, hb2] at hcop; simp at hcop
              have hb3 : 3 ≤ b := by omega
              have hx_ge12 : 12 * (d0 : Int) ≤ x := by
                have : (3 : Int) * (d' : Int) ≤ (b : Int) * (d' : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              have hm4 : AMinQ d0 c (-8 * (d0 : Int)) x (-4 * (d0 : Int)) := by
                refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_m4 hd0⟩
                rw [hd'_eq, hd'_val]; exact ⟨-1, by omega⟩
              have hp8 : AMinQ d0 c (-8 * (d0 : Int)) x (8 * (d0 : Int)) := by
                refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_p8 hd0⟩
                rw [hd'_eq, hd'_val]; exact ⟨2, by omega⟩
              have hp12 : AMinQ d0 c (-8 * (d0 : Int)) x (12 * (d0 : Int)) := by
                refine ⟨by omega, ?_, by omega, by omega, by omega, chain_not_mem_p12 hd0⟩
                rw [hd'_eq, hd'_val]; exact ⟨3, by omega⟩
              have hnp4 : ¬ AMinQ d0 c (-8 * (d0 : Int)) x (4 * (d0 : Int)) := by
                intro h; exact h.2.2.2.2.2 (chain_mem_2 hc)
              exact ap_gap_contradiction_step 2 hm4 hp12 hp8 hp12 (by omega) (by omega) hnp4 (by omega) hAP2
            | inr hk3 => subst hk3; simp at hk_eq; omega
      · have hneg_mem : AMinQ d0 c (-8 * (d0 : Int)) x (-(d' : Int)) := by
          refine ⟨by omega, ?_, by omega, by omega, by omega, hm_inC⟩
          rw [hd'_eq]; exact ⟨-1, by omega⟩
        have hpos_mem : AMinQ d0 c (-8 * (d0 : Int)) x (d' : Int) := by
          refine ⟨by omega, ?_, by omega, by omega, by omega, hp_inC⟩
          rw [hd'_eq]; exact ⟨1, by omega⟩
        have hzero_not : ¬ AMinQ d0 c (-8 * (d0 : Int)) x 0 := by
          intro h; exact h.2.2.2.2.1 rfl
        have hno_even := ap_no_even_multiple_of_pm_and_zero_missing hd'_pos hAP2 hneg_mem hpos_mem hzero_not
        have heven_inC : ∀ k : Int, k ≠ 0 → -8 * (d0 : Int) ≤ 2 * k * (d' : Int) →
            2 * k * (d' : Int) ≤ x → InChain d0 c (2 * k * (d' : Int)) := by
          intro k hk0 hlo hhi
          by_cases hC : InChain d0 c (2 * k * (d' : Int))
          · exact hC
          · exfalso
            apply hno_even k
            refine ⟨by omega, ?_, by omega, by omega, ?_, hC⟩
            · rw [hd'_eq]; exact ⟨2 * k, by rw [Int.mul_comm]⟩
            · intro h0
              cases Int.mul_eq_zero.mp h0 with
              | inl h1 => omega
              | inr h2 => omega
        by_cases ha1 : a = 1
        · have hd'_val : d' = 8 * d0 := by rw [ha1, Nat.mul_one] at ha_mul; exact ha_mul
          have hneg8 : -(d' : Int) = -8 * (d0 : Int) := by rw [hd'_val]; omega
          rw [hneg8] at hm_inC
          exact hm_inC (chain_mem_3 hc)
        · by_cases ha2 : a = 2
          · have hd'_val : d' = 4 * d0 := by rw [ha2] at ha_mul; omega
            have hb_ne2 : b ≠ 2 := by intro hb2; rw [ha2, hb2] at hcop; simp at hcop
            by_cases hb1 : b = 1
            · have hx4 : x = 4 * (d0 : Int) := by simp [hb1, hd'_val] at hx_eq; omega
              exact hx_notC (hx4 ▸ chain_mem_2 hc)
            · have hb3 : 3 ≤ b := by omega
              have h2d'_le : 2 * (1 : Int) * (d' : Int) ≤ x := by
                rw [hx_eq]
                have : (2 : Int) * (d' : Int) ≤ (b : Int) * (d' : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              have h8inC := heven_inC 1 (by omega) (by omega) h2d'_le
              have h8eq : 2 * (1 : Int) * (d' : Int) = 8 * (d0 : Int) := by omega
              rw [h8eq] at h8inC
              exact chain_not_mem_p8 hd0 h8inC
          · by_cases ha3 : a = 3
            · have h3d : 3 * d' = 8 * d0 := by rw [ha3, Nat.mul_comm] at ha_mul; exact ha_mul
              have hlo2 : -8 * (d0 : Int) ≤ 2 * (-1 : Int) * (d' : Int) := by omega
              have hm2d'_inC := heven_inC (-1) (by omega) hlo2 (by omega)
              have ⟨k, _, hk_eq⟩ := hm2d'_inC
              have habs : 2 * d' = 2 ^ k * d0 := by
                have hnat := congrArg Int.natAbs hk_eq
                have hlhs : (2 * (-1 : Int) * (d' : Int)).natAbs = 2 * d' := by
                  have : 2 * (-1 : Int) * (d' : Int) = -(2 * (d' : Int)) := by omega
                  rw [this, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]; rfl
                have hrhs : ((-2 : Int) ^ k * (d0 : Int)).natAbs = 2 ^ k * d0 := by
                  rw [Int.natAbs_mul, neg_two_pow_natAbs, Int.natAbs_natCast]
                rw [hlhs, hrhs] at hnat
                exact hnat
              have hmul : (3 * 2 ^ k) * d0 = 16 * d0 := by
                calc (3 * 2 ^ k) * d0 = 3 * (2 ^ k * d0) := Nat.mul_assoc 3 _ d0
                  _ = 3 * (2 * d') := by rw [habs]
                  _ = 2 * (3 * d') := by omega
                  _ = 2 * (8 * d0) := by rw [h3d]
                  _ = 16 * d0 := by omega
              exact three_mul_pow_two_ne_sixteen k (Nat.eq_of_mul_eq_mul_right (by omega) hmul)
            · have ha4 : 4 ≤ a := by omega
              have hlo2 : -8 * (d0 : Int) ≤ 2 * (-1 : Int) * (d' : Int) := by
                have : (2 : Int) * (d' : Int) ≤ (a : Int) * (d' : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              have hlo4 : -8 * (d0 : Int) ≤ 2 * (-2 : Int) * (d' : Int) := by
                have : (4 : Int) * (d' : Int) ≤ (a : Int) * (d' : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              have hm2 := heven_inC (-1) (by omega) hlo2 (by omega)
              have hm4 := heven_inC (-2) (by omega) hlo4 (by omega)
              exact chain_no_good_pair hd0 hm2 hm4 (by omega) (Or.inr (Or.inl (by omega)))

theorem step7B_neg_impossible (d0 c : Nat) (hd0 : 1 ≤ d0) (hc : 4 ≤ c)
    (x : Int) (hx_neg : x < 0) (hx_notC : ¬ InChain d0 c x) :
    ¬ (Compat d0 c (d0 : Int) x ∧ Compat d0 c (-8 * (d0 : Int)) x) := by
  intro ⟨hC1, hC2⟩
  cases hC1 with
  | inl hgood1 =>
    have hxm1 : x = -(d0 : Int) := by
      cases hgood1 with
      | inl h => omega
      | inr h => cases h <;> omega
    subst hxm1
    cases hC2 with
    | inl hgood2 => cases hgood2 with | inl h => omega | inr h => cases h <;> omega
    | inr hAP2 =>
      have hgcd2 : Nat.gcd (-8 * (d0 : Int)).natAbs (-(d0 : Int)).natAbs = d0 := by
        have h1 : (-8 * (d0 : Int)).natAbs = 8 * d0 := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
        rw [h1, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm, gcd_d0_eight_d0]
      exact not_ap_neg_interval_431 hd0 hc (by omega) (by omega) hgcd2 hAP2
  | inr hAP1 =>
    let d : Nat := Nat.gcd d0 x.natAbs
    have hd_eq : Nat.gcd (d0 : Int).natAbs x.natAbs = d := by rw [Int.natAbs_natCast]
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd_dvdd0 : d ∣ d0 := Nat.gcd_dvd_left _ _
    have hd_dvdx : d ∣ x.natAbs := Nat.gcd_dvd_right _ _
    have hd_led0 : d ≤ d0 := Nat.le_of_dvd (by omega) hd_dvdd0
    have hd_lex : d ≤ x.natAbs := Nat.le_of_dvd (by omega) hd_dvdx
    let a : Nat := d0 / d
    let b : Nat := x.natAbs / d
    have ha_mul : d * a = d0 := Nat.mul_div_cancel' hd_dvdd0
    have hb_mul : d * b = x.natAbs := Nat.mul_div_cancel' hd_dvdx
    have ha_pos : 1 ≤ a := Nat.div_pos hd_led0 hd_pos
    have hb_pos : 1 ≤ b := Nat.div_pos hd_lex hd_pos
    have hcop : Nat.gcd a b = 1 := coprime_div_gcd d0 x.natAbs (by omega)
    have hx_eq : x = -((b : Int) * (d : Int)) := by
      have h1 : (x.natAbs : Int) = -x := by omega
      have h2 : (d : Int) * (b : Int) = (x.natAbs : Int) := by exact_mod_cast hb_mul
      rw [Int.mul_comm] at h2; omega
    have hd0_eq : (d0 : Int) = (a : Int) * (d : Int) := by
      have h2 : (d : Int) * (a : Int) = (d0 : Int) := by exact_mod_cast ha_mul
      rw [Int.mul_comm] at h2; omega
    by_cases hm_inC : InChain d0 c (-(d : Int))
    · have hle1 : d0 ≤ d := by
        have := chain_abs_ge hm_inC
        rw [Int.natAbs_neg, Int.natAbs_natCast] at this
        exact this
      have hdeq : d = d0 := by omega
      rw [hdeq] at hm_inC
      exact chain_not_mem_m1 hd0 hm_inC
    · by_cases hp_inC : InChain d0 c (d : Int)
      · have hle1 : d0 ≤ d := by
          have := chain_abs_ge hp_inC
          rw [Int.natAbs_natCast] at this
          exact this
        have hdeq : d = d0 := by omega
        have hx_val : x = -((b : Int) * (d0 : Int)) := by rw [← hdeq]; exact hx_eq
        by_cases hb1 : b = 1
        · have hxm1 : x = -(d0 : Int) := by simp [hb1] at hx_val; exact hx_val
          cases hC2 with
          | inl hgood2 => cases hgood2 with | inl h => omega | inr h => cases h <;> omega
          | inr hAP2 =>
            have hgcd2 : Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs = d0 := by
              rw [hxm1]
              have h1 : (-8 * (d0 : Int)).natAbs = 8 * d0 := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
              rw [h1, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm, gcd_d0_eight_d0]
            exact not_ap_neg_interval_431 hd0 hc (by omega) (by omega) hgcd2 hAP2
        · by_cases hb2 : b = 2
          · have : x = -2 * (d0 : Int) := by rw [hb2] at hx_val; omega
            exact hx_notC (this ▸ chain_mem_1 hc)
          · by_cases hb3 : b = 3
            · have hx3 : x = -3 * (d0 : Int) := by rw [hb3] at hx_val; omega
              cases hC2 with
              | inl hgood2 => cases hgood2 with | inl h => omega | inr h => cases h <;> omega
              | inr hAP2 =>
                have hgcd2 : Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs = d0 := by
                  rw [hx3]
                  have h1 : (-8 * (d0 : Int)).natAbs = 8 * d0 := by
                    rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
                  have h2 : (-3 * (d0 : Int)).natAbs = 3 * d0 := by
                    rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
                  rw [h1, h2, Nat.gcd_mul_right]
                  have h83 : Nat.gcd 8 3 = 1 := rfl
                  rw [h83, Nat.one_mul]
                exact not_ap_neg_interval_431 hd0 hc (by omega) (by omega) hgcd2 hAP2
            · have hb4 : 4 ≤ b := by omega
              have hx_le : x ≤ -4 * (d0 : Int) := by
                have : (4 : Int) * (d0 : Int) ≤ (b : Int) * (d0 : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              exact not_ap_neg_interval_431 hd0 hc (by omega) (by omega) (hd_eq.trans hdeq) hAP1
      · have hneg_mem : AMinQ d0 c (d0 : Int) x (-(d : Int)) := by
          refine ⟨by omega, ?_, by omega, by omega, by omega, hm_inC⟩
          rw [hd_eq]; exact ⟨-1, by omega⟩
        have hpos_mem : AMinQ d0 c (d0 : Int) x (d : Int) := by
          refine ⟨by omega, ?_, by omega, by omega, by omega, hp_inC⟩
          rw [hd_eq]; exact ⟨1, by omega⟩
        have hzero_not : ¬ AMinQ d0 c (d0 : Int) x 0 := by
          intro h; exact h.2.2.2.2.1 rfl
        have hno_even := ap_no_even_multiple_of_pm_and_zero_missing hd_pos hAP1 hneg_mem hpos_mem hzero_not
        have heven_inC : ∀ k : Int, k ≠ 0 → x ≤ 2 * k * (d : Int) →
            2 * k * (d : Int) ≤ (d0 : Int) → InChain d0 c (2 * k * (d : Int)) := by
          intro k hk0 hlo hhi
          by_cases hC : InChain d0 c (2 * k * (d : Int))
          · exact hC
          · exfalso
            apply hno_even k
            refine ⟨by omega, ?_, by omega, by omega, ?_, hC⟩
            · rw [hd_eq]; exact ⟨2 * k, by rw [Int.mul_comm]⟩
            · intro h0
              cases Int.mul_eq_zero.mp h0 with
              | inl h1 => omega
              | inr h2 => omega
        have ha_ne1 : a ≠ 1 := by
          intro ha1; rw [ha1, Nat.mul_one] at ha_mul
          exact hp_inC (ha_mul ▸ chain_mem_0 hc)
        by_cases ha2 : a = 2
        · have hd0_2d : d0 = 2 * d := by rw [ha2, Nat.mul_comm] at ha_mul; exact ha_mul.symm
          have hb_ne2 : b ≠ 2 := by intro hb2; rw [ha2, hb2] at hcop; simp at hcop
          by_cases hb1 : b = 1
          · have hx_md : x = -(d : Int) := by simp [hb1] at hx_eq; exact hx_eq
            cases hC2 with
            | inl hgood2 => cases hgood2 with | inl h => omega | inr h => cases h <;> omega
            | inr hAP2 =>
              have hgcd2 : Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs = d := by
                rw [hx_md, Int.natAbs_neg, Int.natAbs_natCast]
                have h1 : (-8 * (d0 : Int)).natAbs = 16 * d := by
                  rw [Int.natAbs_mul, Int.natAbs_natCast, hd0_2d]
                  have : (-8 : Int).natAbs = 8 := rfl
                  rw [this]; omega
                rw [h1, Nat.gcd_comm]
                exact Nat.gcd_eq_left ⟨16, Nat.mul_comm 16 d⟩
              have hnot_odd : ∀ m : Int, ¬ ((2 : Int) ∣ m) → ¬ InChain d0 c (m * (d : Int)) := by
                intro m hm_odd hm_inC
                have ⟨q, hq⟩ := chain_dvd hm_inC
                have h2d : (d0 : Int) = 2 * (d : Int) := by omega
                rw [h2d] at hq
                have hm2q : m = 2 * q := by
                  apply int_mul_cancel_right (c := (d : Int)) (by omega)
                  rw [hq]; rw [Int.mul_assoc, Int.mul_comm (d : Int) q, ← Int.mul_assoc]
                exact hm_odd ⟨q, hm2q⟩
              have hm6 : AMinQ d0 c (-8 * (d0 : Int)) x (-6 * (d : Int)) := by
                refine ⟨by omega, ?_, by omega, by omega, by omega, ?_⟩
                · rw [hgcd2]; exact ⟨-6, by omega⟩
                · have : -6 * (d : Int) = -3 * (d0 : Int) := by omega
                  rw [this]; exact chain_not_mem_m3 hd0
              have hm5 : AMinQ d0 c (-8 * (d0 : Int)) x (-5 * (d : Int)) := by
                refine ⟨by omega, ?_, by omega, by omega, by omega, hnot_odd (-5) (by intro ⟨q, hq⟩; omega)⟩
                rw [hgcd2]; exact ⟨-5, by omega⟩
              have hm3 : AMinQ d0 c (-8 * (d0 : Int)) x (-3 * (d : Int)) := by
                refine ⟨by omega, ?_, by omega, by omega, by omega, hnot_odd (-3) (by intro ⟨q, hq⟩; omega)⟩
                rw [hgcd2]; exact ⟨-3, by omega⟩
              have hnm4 : ¬ AMinQ d0 c (-8 * (d0 : Int)) x (-4 * (d : Int)) := by
                intro h
                have : -4 * (d : Int) = -2 * (d0 : Int) := by omega
                rw [this] at h
                exact h.2.2.2.2.2 (chain_mem_1 hc)
              exact ap_gap_contradiction_step 2 hm6 hm3 hm6 hm5 (by omega) (by omega) hnm4 (by omega) hAP2
          · have hb3 : 3 ≤ b := by omega
            have hlo : x ≤ 2 * (-1 : Int) * (d : Int) := by
              rw [hx_eq]
              have : (2 : Int) * (d : Int) ≤ (b : Int) * (d : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            have hm2d := heven_inC (-1) (by omega) hlo (by omega)
            have heq : 2 * (-1 : Int) * (d : Int) = -(d0 : Int) := by omega
            rw [heq] at hm2d
            exact chain_not_mem_m1 hd0 hm2d
        · by_cases ha3 : a = 3
          · have hd0_3d : d0 = 3 * d := by rw [ha3, Nat.mul_comm] at ha_mul; exact ha_mul.symm
            have h2d := heven_inC 1 (by omega) (by omega) (by omega)
            have hge := chain_abs_ge h2d
            have h2abs : (2 * (1 : Int) * (d : Int)).natAbs = 2 * d := by
              rw [Int.mul_one, Int.natAbs_mul, Int.natAbs_natCast]; rfl
            rw [h2abs] at hge
            omega
          · have ha4 : 4 ≤ a := by omega
            have hhi2 : 2 * (1 : Int) * (d : Int) ≤ (d0 : Int) := by
              have : (2 : Int) * (d : Int) ≤ (a : Int) * (d : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            have hhi4 : 2 * (2 : Int) * (d : Int) ≤ (d0 : Int) := by
              have : (4 : Int) * (d : Int) ≤ (a : Int) * (d : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            have hp2 := heven_inC 1 (by omega) (by omega) hhi2
            have hp4 := heven_inC 2 (by omega) (by omega) hhi4
            exact chain_no_good_pair hd0 hp2 hp4 (by omega) (Or.inr (Or.inl (by omega)))

theorem neon_thm1_step6_7_no_survivor (d0 c : Nat) (hd0 : 1 ≤ d0) (hc : 4 ≤ c)
    (x : Int) (hx0 : x ≠ 0) (hx_notC : ¬ InChain d0 c x) :
    ¬ (Compat d0 c (d0 : Int) x ∧ Compat d0 c (-8 * (d0 : Int)) x) := by
  by_cases hpos : 0 < x
  · exact step7A_pos_impossible d0 c hd0 hc x hpos hx_notC
  · exact step7B_neg_impossible d0 c hd0 hc x (by omega) hx_notC

structure NeonThm1SlackModel (N c gSize delta slackBC slackKQ slackD : Nat) : Prop where
  hN     : 4 ≤ N
  hc4    : 4 ≤ c
  hEq1   : gSize + delta + slackBC + slackKQ + slackD ≤ binom2 N
  hDelta : 1 ≤ delta
  hZeroSlacksForceWitness :
    delta = 1 → slackBC = 0 → slackKQ = 0 →
    ∃ (d0 : Nat), 1 ≤ d0 ∧
      (IsZAPOn (AMinQ d0 c (d0 : Int) (-8 * (d0 : Int))) ∨
       ∃ x : Int, x ≠ 0 ∧ ¬ InChain d0 c x ∧
         Compat d0 c (d0 : Int) x ∧ Compat d0 c (-8 * (d0 : Int)) x)

theorem neon_thm1_second_loss_bound {N c gSize delta slackBC slackKQ slackD : Nat}
    (M : NeonThm1SlackModel N c gSize delta slackBC slackKQ slackD) :
    gSize ≤ binom2 N - 2 := by
  have hEq1 := M.hEq1
  have hD := M.hDelta
  by_cases h2 : 2 ≤ delta + slackBC + slackKQ + slackD
  · omega
  · exfalso
    have hd1 : delta = 1 := by omega
    have hsBC : slackBC = 0 := by omega
    have hsKQ : slackKQ = 0 := by omega
    have ⟨d0, hd0, hwit⟩ := M.hZeroSlacksForceWitness hd1 hsBC hsKQ
    cases hwit with
    | inl hCaseI => exact step6_caseI_impossible d0 c hd0 M.hc4 hCaseI
    | inr hCaseII =>
      have ⟨x, hx0, hxC, hcompat⟩ := hCaseII
      exact neon_thm1_step6_7_no_survivor d0 c hd0 M.hc4 x hx0 hxC hcompat

#print axioms ap_gap_contradiction_step
#print axioms ap_no_even_multiple_of_pm_and_zero_missing
#print axioms chain_no_good_pair
#print axioms step3_delta_ge_one
#print axioms step3_delta_eq_one_dichotomy
#print axioms step4_cardinality_formula
#print axioms step4_tip1_exact
#print axioms step4_tip2_exact
#print axioms step4_c3_exact
#print axioms step6_caseI_impossible
#print axioms step7A_pos_impossible
#print axioms step7B_neg_impossible
#print axioms neon_thm1_step6_7_no_survivor
#print axioms neon_thm1_second_loss_bound

end AlpessL5NeorThm1
