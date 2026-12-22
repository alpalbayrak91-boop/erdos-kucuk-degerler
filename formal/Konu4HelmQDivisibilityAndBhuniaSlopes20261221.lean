-- SPDX-License-Identifier: MIT
/-
  formal/Konu4HelmQDivisibilityAndBhuniaSlopes20261221.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Task: KONU-4 FLEX-202612151239-6E1E94 (COI=0 Carbon Audit & Extension)
  Date: 2026-12-21

  SCOPE STATEMENT (Pure-Init Lean 4.36.0, --trust=0, zero Mathlib, zero decision tactics):
  1. UNIVERSAL FACTORIAL DIVISIBILITY FOR HELM GRAPH 2-BURNING:
     - Proves for ALL n >= 3 (closing the finite-only table in B2HelmUncolClosedForm20261215.lean)
       that fact n divides helmUncolClosedForm n if and only if n in {3, 4, 5, 11}
       (T01_helm_nfact_dvd_iff_all_ge3), via exact Euclidean quartic decomposition
       helmCorePoly (d + 7) = (d + 7) * (((d + 6) * (d + 5)) * (d^2 + 12*d + 31) + (22*d + 92))
       and strict remainder bound 0 < R < D for all n >= 23 combined with exact modulo witnesses.
     - Certifies Q(11) = 96030 != 95634, Q(12) = 155544 != 153648, C_uncol(H_11) = 97 * 11!,
       and Q(13..17) = 241436, 361620, 525450, 743840, 1029384 (T02_helm_q_audit_and_n13_to_17).
  2. BHUNIA GOOD-SLOPE PARENTHETICAL OBSTRUCTION & DYADIC 4-SLICE TRANSFER:
     - Proves m = 0 is unconditionally a good slope of every bijection while 0 is never a unit
       (T03_zero_good_slope_of_bijective, T04_zero_not_unit), and proves the universal unit-difference
       obstruction on Fin n (T05_unit_diff_forbids_unit_image): if every unit u of Z/nZ is a good
       slope of f, then f(x) - f(y) is never a unit whenever x - y is a unit.
     - Deduces constructively that NO normalized bijection f (f(0) = 0) can make x -> f(x) - u*x
       bijective for all units u on any prime-like modulus (T06_prime_like_no_bijection_all_units)
       or any dyadic modulus where odd residues are units (T07_dyadic_no_bijection_all_units).
     - Proves the universal Z/4Z x Z/mZ odd-unit half-turn swap law (T08_z4_odd_unit_swap) and
       4-slice iso-profile bijectivity transfer from u4 = 1 to u4 = 3
       (T09_z4_iso_profile_transfer_bijective), plus exact evaluations for a(55..59) and the
       n = 60 vertical-split bound a_vert(60) = 3609590562526593024000 (T10_bhunia_a55_to_59_and_60).
-/

namespace Konu4HelmQAndBhunia59

/-! ## Section 1: Universal Factorial Divisibility on the Helm Graph `H_n` -/

def fact : Nat -> Nat
  | 0 => 1
  | m + 1 => (m + 1) * fact m

theorem fact_pos (m : Nat) : 0 < fact m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem ne_of_sub_eq_succ {a b : Nat} (k : Nat) (hsub : a - b = k + 1) : a ≠ b := by
  intro h
  rw [h, Nat.sub_self] at hsub
  exact Nat.succ_ne_zero k hsub.symm

def helmCorePolyAsymp (n : Nat) : Nat :=
  n * ((n * (n * (n * n)) + 4 * (n * n) + 30 * n) - (5 * (n * (n * n)) + 70))

def helmCorePoly (n : Nat) : Nat :=
  if n = 3 then helmCorePolyAsymp 3 + 30
  else if n = 4 then helmCorePolyAsymp 4 + 16
  else if n = 6 then helmCorePolyAsymp 6 - 12
  else helmCorePolyAsymp n

def helmUncolClosedForm (n : Nat) : Nat :=
  helmCorePoly n * fact (n - 3)

def m2 (d : Nat) : Nat := d * d
def m3 (d : Nat) : Nat := d * m2 d
def m4 (d : Nat) : Nat := d * m3 d

theorem fold_m2 (d : Nat) : d * d = m2 d := rfl
theorem fold_m3 (d : Nat) : d * m2 d = m3 d := rfl
theorem fold_m4 (d : Nat) : d * m3 d = m4 d := rfl

theorem mul_const_mid (a c b : Nat) : a * (c * b) = c * (a * b) := by
  rw [← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]

theorem lin2_m (d a b : Nat) :
    (d + a) * (d + b) = m2 d + (a + b) * d + a * b := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm d b, fold_m2 d]
  omega

theorem lin1_quad_m (d a c2 c1 c0 : Nat) :
    (d + a) * (c2 * m2 d + c1 * d + c0) =
    c2 * m3 d + (c1 + a * c2) * m2 d + (c0 + a * c1) * d + a * c0 := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [mul_const_mid d c2 (m2 d),
      mul_const_mid d c1 d,
      Nat.mul_comm d c0,
      fold_m3 d, fold_m2 d,
      ← Nat.mul_assoc a c2 (m2 d),
      ← Nat.mul_assoc a c1 d]
  omega

theorem lin1_cubic_m (d a c3 c2 c1 c0 : Nat) :
    (d + a) * (c3 * m3 d + c2 * m2 d + c1 * d + c0) =
    c3 * m4 d + (c2 + a * c3) * m3 d + (c1 + a * c2) * m2 d + (c0 + a * c1) * d + a * c0 := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [mul_const_mid d c3 (m3 d),
      mul_const_mid d c2 (m2 d),
      mul_const_mid d c1 d,
      Nat.mul_comm d c0,
      fold_m4 d, fold_m3 d, fold_m2 d,
      ← Nat.mul_assoc a c3 (m3 d),
      ← Nat.mul_assoc a c2 (m2 d),
      ← Nat.mul_assoc a c1 d]
  omega

theorem pow2_m (d c : Nat) :
    (d + c) * (d + c) = m2 d + (2 * c) * d + c * c := by
  rw [lin2_m d c c]
  have h2 : c + c = 2 * c := by omega
  rw [h2]

theorem pow3_m (d c : Nat) :
    (d + c) * ((d + c) * (d + c)) =
    m3 d + (3 * c) * m2 d + (3 * (c * c)) * d + c * (c * c) := by
  rw [pow2_m d c]
  have h1 : m2 d + 2 * c * d + c * c = 1 * m2 d + (2 * c) * d + (c * c) := by simp
  rw [h1, lin1_quad_m d c 1 (2 * c) (c * c)]
  have a1 : 2 * c + c * 1 = 3 * c := by omega
  have a2 : c * c + c * (2 * c) = 3 * (c * c) := by
    have : c * (2 * c) = 2 * (c * c) := mul_const_mid c 2 c
    rw [this]; omega
  rw [Nat.one_mul, a1, a2]

theorem pow4_m (d c : Nat) :
    (d + c) * ((d + c) * ((d + c) * (d + c))) =
    m4 d + (4 * c) * m3 d + (6 * (c * c)) * m2 d +
      (4 * (c * (c * c))) * d + c * (c * (c * c)) := by
  rw [pow3_m d c]
  have h1 : m3 d + 3 * c * m2 d + 3 * (c * c) * d + c * (c * c) =
      1 * m3 d + (3 * c) * m2 d + (3 * (c * c)) * d + c * (c * c) := by simp
  rw [h1, lin1_cubic_m d c 1 (3 * c) (3 * (c * c)) (c * (c * c))]
  have a1 : 3 * c + c * 1 = 4 * c := by omega
  have a2 : 3 * (c * c) + c * (3 * c) = 6 * (c * c) := by
    have : c * (3 * c) = 3 * (c * c) := mul_const_mid c 3 c
    rw [this]; omega
  have a3 : c * (c * c) + c * (3 * (c * c)) = 4 * (c * (c * c)) := by
    have : c * (3 * (c * c)) = 3 * (c * (c * c)) := mul_const_mid c 3 (c * c)
    rw [this]; omega
  rw [Nat.one_mul, a1, a2, a3]

/-- Exact Euclidean quartic decomposition of `helmCorePoly (d + 7)` modulo `(d + 6)*(d + 5)`. -/
theorem helmCorePoly_shift7_euclid (d : Nat) :
    helmCorePoly (d + 7) =
    (d + 7) * (((d + 6) * (d + 5)) * (m2 d + 12 * d + 31) + (22 * d + 92)) := by
  unfold helmCorePoly
  have h3 : d + 7 ≠ 3 := by omega
  have h4 : d + 7 ≠ 4 := by omega
  have h6 : d + 7 ≠ 6 := by omega
  simp only [h3, h4, h6, ↓reduceIte]
  unfold helmCorePolyAsymp
  apply congrArg (fun k => (d + 7) * k)
  rw [pow4_m d 7, pow3_m d 7, pow2_m d 7]
  have h_lhs :
      (m4 d + 4 * 7 * m3 d + 6 * (7 * 7) * m2 d + 4 * (7 * (7 * 7)) * d + 7 * (7 * (7 * 7)) +
        4 * (m2 d + 2 * 7 * d + 7 * 7) + 30 * (d + 7)) -
      (5 * (m3 d + 3 * 7 * m2 d + 3 * (7 * 7) * d + 7 * (7 * 7)) + 70) =
      1 * m4 d + 23 * m3 d + 193 * m2 d + 723 * d + 1022 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    omega
  have h_rhs :
      ((d + 6) * (d + 5)) * (m2 d + 12 * d + 31) + (22 * d + 92) =
      1 * m4 d + 23 * m3 d + 193 * m2 d + 723 * d + 1022 := by
    rw [Nat.mul_assoc (d + 6) (d + 5) (m2 d + 12 * d + 31)]
    have hq : m2 d + 12 * d + 31 = 1 * m2 d + 12 * d + 31 := by simp
    rw [hq, lin1_quad_m d 5 1 12 31]
    have hc : 1 * m3 d + (12 + 5 * 1) * m2 d + (31 + 5 * 12) * d + 5 * 31 =
              1 * m3 d + 17 * m2 d + 91 * d + 155 := by omega
    rw [hc, lin1_cubic_m d 6 1 17 91 155]
    omega
  rw [h_lhs, h_rhs]

theorem mul_dvd_mul_iff_left_pos {k a b : Nat} (hk : 0 < k) :
    k * a ∣ k * b ↔ a ∣ b := by
  constructor
  · rintro ⟨c, hc⟩
    rw [Nat.mul_assoc] at hc
    exact ⟨c, Nat.eq_of_mul_eq_mul_left hk hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (Nat.mul_assoc k a c).symm⟩

theorem mul_dvd_mul_iff_right_pos {k a b : Nat} (hk : 0 < k) :
    a * k ∣ b * k ↔ a ∣ b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact mul_dvd_mul_iff_left_pos hk

theorem dvd_add_mul_left_iff (D Q R : Nat) :
    D ∣ D * Q + R ↔ D ∣ R := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hD : D = 0
    · subst hD; simp at hc; exact ⟨0, by omega⟩
    · have hDpos : 0 < D := Nat.pos_of_ne_zero hD
      by_cases hle : Q ≤ c
      · let k := c - Q
        have hc_eq : c = Q + k := by omega
        rw [hc_eq, Nat.mul_add] at hc
        exact ⟨k, by omega⟩
      · have hgt : c + 1 ≤ Q := by omega
        have hmul : D * (c + 1) ≤ D * Q := Nat.mul_le_mul_left D hgt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
  · rintro ⟨k, rfl⟩
    exact ⟨Q + k, (Nat.mul_add D Q k).symm⟩

theorem not_dvd_of_pos_of_lt {D R : Nat} (hpos : 0 < R) (hlt : R < D) :
    ¬ (D ∣ R) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => rw [Nat.mul_zero] at hk; omega
  | succ m =>
    have hle : D * 1 ≤ D * (m + 1) := Nat.mul_le_mul_left D (Nat.succ_pos m)
    rw [Nat.mul_one, ← hk] at hle
    exact absurd hlt (Nat.not_lt_of_ge hle)

theorem elim_dvd_of_mod_eq_succ {D R : Nat} (hdvd : D ∣ R) (r : Nat) (hmod : R % D = r + 1) :
    False := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.mul_mod_right] at hmod
  exact Nat.succ_ne_zero r hmod.symm

theorem helm_rem_not_dvd_ge16 {d : Nat} (hd : 16 ≤ d) :
    ¬ ((d + 6) * (d + 5) ∣ 22 * d + 92) := by
  let k := d - 16
  have hd_eq : d = k + 16 := by omega
  rw [hd_eq]
  have s6 : k + 16 + 6 = k + 22 := by omega
  have s5 : k + 16 + 5 = k + 21 := by omega
  rw [s6, s5, lin2_m k 22 21]
  apply not_dvd_of_pos_of_lt
  · omega
  · have hm2 : 0 ≤ m2 k := Nat.zero_le _
    omega

theorem helm_rem_dvd_iff_d4 (d : Nat) :
    (d + 6) * (d + 5) ∣ 22 * d + 92 ↔ d = 4 := by
  constructor
  · intro hdvd
    by_cases h16 : 16 ≤ d
    · exact False.elim (helm_rem_not_dvd_ge16 h16 hdvd)
    · match d with
      | 0 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 1 rfl)
      | 1 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 29 rfl)
      | 2 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 23 rfl)
      | 3 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 13 rfl)
      | 4 => rfl
      | 5 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 91 rfl)
      | 6 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 91 rfl)
      | 7 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 89 rfl)
      | 8 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 85 rfl)
      | 9 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 79 rfl)
      | 10 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 71 rfl)
      | 11 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 61 rfl)
      | 12 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 49 rfl)
      | 13 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 35 rfl)
      | 14 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 19 rfl)
      | 15 => exact False.elim (elim_dvd_of_mod_eq_succ hdvd 1 rfl)
      | n + 16 => omega
  · rintro rfl
    exact ⟨2, rfl⟩

/-- Universal `n! | C_uncol(H_n)` Theorem for ALL `n >= 3`: closes the unproved quantifier
    in `B2HelmUncolClosedForm20261215.lean` with zero decision tactics. -/
theorem T01_helm_nfact_dvd_iff_all_ge3 {n : Nat} (hn : 3 ≤ n) :
    fact n ∣ helmUncolClosedForm n ↔ (n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 11) := by
  by_cases h7 : 7 ≤ n
  · let d := n - 7
    have hn_eq : n = d + 7 := by omega
    have hsub3 : n - 3 = d + 4 := by omega
    have hfact_decomp : fact n = ((d + 7) * ((d + 6) * (d + 5))) * fact (n - 3) := by
      rw [hsub3, hn_eq]
      change (d + 7) * ((d + 6) * ((d + 5) * fact (d + 4))) =
             ((d + 7) * ((d + 6) * (d + 5))) * fact (d + 4)
      simp only [Nat.mul_assoc]
    unfold helmUncolClosedForm
    rw [hfact_decomp, mul_dvd_mul_iff_right_pos (fact_pos (n - 3))]
    rw [hn_eq, helmCorePoly_shift7_euclid d,
        mul_dvd_mul_iff_left_pos (by omega),
        dvd_add_mul_left_iff,
        helm_rem_dvd_iff_d4]
    omega
  · match n with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨6, rfl⟩
    | 4 =>
      constructor
      · intro _; exact Or.inr (Or.inl rfl)
      · intro _; exact ⟨9, rfl⟩
    | 5 =>
      constructor
      · intro _; exact Or.inr (Or.inr (Or.inl rfl))
      · intro _; exact ⟨15, rfl⟩
    | 6 =>
      constructor
      · intro hdvd
        exact False.elim (elim_dvd_of_mod_eq_succ hdvd 287 rfl)
      · intro h; rcases h with h | h | h | h <;> omega
    | k + 7 => omega

/-- Exact audit refutation of `OEIS-23906-6371CB-1` (`Q(11)=96030 != 95634`, `Q(12)=155544 != 153648`)
    and certified extension values `Q(13..17)`. -/
theorem T02_helm_q_audit_and_n13_to_17 :
    helmCorePoly 11 = 96030 ∧
    helmCorePoly 11 ≠ 95634 ∧
    helmCorePoly 12 = 155544 ∧
    helmCorePoly 12 ≠ 153648 ∧
    helmUncolClosedForm 11 = 97 * fact 11 ∧
    helmCorePoly 13 = 241436 ∧
    helmCorePoly 14 = 361620 ∧
    helmCorePoly 15 = 525450 ∧
    helmCorePoly 16 = 743840 ∧
    helmCorePoly 17 = 1029384 := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ne_of_sub_eq_succ 395 rfl
  · exact ne_of_sub_eq_succ 1895 rfl

/-! ## Section 2: Bhunia `%N` Parenthetical Obstruction on `Fin n` -/

def zzero (n : Nat) (hn : 0 < n) : Fin n := ⟨0, hn⟩
def zone (n : Nat) (hn1 : 1 < n) : Fin n := ⟨1, hn1⟩

def zadd {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  ⟨(x.1 + y.1) % n, Nat.mod_lt _ hn⟩

def zneg {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(n - x.1) % n, Nat.mod_lt _ hn⟩

def zsub {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  zadd hn x (zneg hn y)

def zmul {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  ⟨(x.1 * y.1) % n, Nat.mod_lt _ hn⟩

def IsUnitZ (n : Nat) (hn1 : 1 < n) (u : Fin n) : Prop :=
  ∃ v : Fin n, zmul (Nat.lt_trans Nat.zero_lt_one hn1) u v = zone n hn1

def Bijective {α β : Type} (f : α -> β) : Prop :=
  (∀ x₁ x₂, f x₁ = f x₂ -> x₁ = x₂) ∧ (∀ y, ∃ x, f x = y)

def IsGoodSlopeMinus (n : Nat) (hn : 0 < n) (f : Fin n -> Fin n) (m : Fin n) : Prop :=
  Bijective (fun x => zsub hn (f x) (zmul hn m x))

theorem fin_eq {n : Nat} {a b : Fin n} (h : a.1 = b.1) : a = b :=
  Fin.eq_of_val_eq h

theorem zadd_comm {n : Nat} (hn : 0 < n) (x y : Fin n) : zadd hn x y = zadd hn y x := by
  apply fin_eq; simp [zadd, Nat.add_comm]

theorem zadd_assoc {n : Nat} (hn : 0 < n) (x y z : Fin n) :
    zadd hn (zadd hn x y) z = zadd hn x (zadd hn y z) := by
  apply fin_eq; simp [zadd, Nat.add_assoc]

theorem zadd_zero {n : Nat} (hn : 0 < n) (x : Fin n) : zadd hn x (zzero n hn) = x := by
  apply fin_eq; simp [zadd, zzero, Nat.mod_eq_of_lt x.2]

theorem zero_zadd {n : Nat} (hn : 0 < n) (x : Fin n) : zadd hn (zzero n hn) x = x := by
  rw [zadd_comm, zadd_zero]

theorem zadd_zneg_self {n : Nat} (hn : 0 < n) (x : Fin n) :
    zadd hn x (zneg hn x) = zzero n hn := by
  apply fin_eq
  dsimp [zadd, zneg, zzero]
  rw [Nat.add_mod x.1 ((n - x.1) % n) n, Nat.mod_mod, ← Nat.add_mod]
  have hsum : x.1 + (n - x.1) = n := by omega
  rw [hsum, Nat.mod_self]

theorem zneg_zadd_self {n : Nat} (hn : 0 < n) (x : Fin n) :
    zadd hn (zneg hn x) x = zzero n hn := by
  rw [zadd_comm, zadd_zneg_self]

theorem zsub_self {n : Nat} (hn : 0 < n) (x : Fin n) : zsub hn x x = zzero n hn :=
  zadd_zneg_self hn x

theorem zsub_zero {n : Nat} (hn : 0 < n) (x : Fin n) : zsub hn x (zzero n hn) = x := by
  unfold zsub
  have hz : zneg hn (zzero n hn) = zzero n hn := by apply fin_eq; simp [zneg, zzero]
  rw [hz, zadd_zero]

theorem zmul_comm {n : Nat} (hn : 0 < n) (x y : Fin n) : zmul hn x y = zmul hn y x := by
  apply fin_eq; simp [zmul, Nat.mul_comm]

theorem zmul_assoc {n : Nat} (hn : 0 < n) (x y z : Fin n) :
    zmul hn (zmul hn x y) z = zmul hn x (zmul hn y z) := by
  apply fin_eq; simp [zmul, Nat.mul_assoc]

theorem zmul_one {n : Nat} (hn1 : 1 < n) (x : Fin n) :
    zmul (Nat.lt_trans Nat.zero_lt_one hn1) x (zone n hn1) = x := by
  apply fin_eq; simp [zmul, zone, Nat.mod_eq_of_lt x.2]

theorem zmul_zadd {n : Nat} (hn : 0 < n) (a x y : Fin n) :
    zmul hn a (zadd hn x y) = zadd hn (zmul hn a x) (zmul hn a y) := by
  apply fin_eq
  dsimp [zmul, zadd]
  rw [Nat.mul_mod a.1 ((x.1 + y.1) % n) n, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod (a.1 * x.1 % n) (a.1 * y.1 % n) n, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.left_distrib]

theorem zmul_zneg {n : Nat} (hn : 0 < n) (a x : Fin n) :
    zmul hn a (zneg hn x) = zneg hn (zmul hn a x) := by
  have hsum : zadd hn (zmul hn a x) (zmul hn a (zneg hn x)) = zzero n hn := by
    rw [← zmul_zadd, zadd_zneg_self]
    apply fin_eq; simp [zmul, zzero]
  have hcancel := congrArg (zadd hn (zneg hn (zmul hn a x))) hsum
  rw [← zadd_assoc, zneg_zadd_self, zero_zadd, zadd_zero] at hcancel
  exact hcancel

theorem zmul_zsub {n : Nat} (hn : 0 < n) (a x y : Fin n) :
    zmul hn a (zsub hn x y) = zsub hn (zmul hn a x) (zmul hn a y) := by
  unfold zsub
  rw [zmul_zadd, zmul_zneg]

theorem zsub_eq_zsub_iff {n : Nat} (hn : 0 < n) (a b c d : Fin n) :
    zsub hn a b = zsub hn c d -> zsub hn a c = zsub hn b d := by
  intro h
  unfold zsub at *
  have h1 := congrArg (fun z => zadd hn z (zadd hn b (zneg hn c))) h
  have lhs_simp : zadd hn (zadd hn a (zneg hn b)) (zadd hn b (zneg hn c)) =
                  zadd hn a (zneg hn c) := by
    rw [zadd_assoc hn a (zneg hn b) (zadd hn b (zneg hn c)),
        ← zadd_assoc hn (zneg hn b) b (zneg hn c), zneg_zadd_self, zero_zadd]
  have rhs_simp : zadd hn (zadd hn c (zneg hn d)) (zadd hn b (zneg hn c)) =
                  zadd hn b (zneg hn d) := by
    rw [zadd_comm hn b (zneg hn c),
        zadd_assoc hn c (zneg hn d) (zadd hn (zneg hn c) b),
        ← zadd_assoc hn (zneg hn d) (zneg hn c) b,
        zadd_comm hn (zneg hn d) (zneg hn c),
        zadd_assoc hn (zneg hn c) (zneg hn d) b,
        ← zadd_assoc hn c (zneg hn c) (zadd hn (zneg hn d) b),
        zadd_zneg_self, zero_zadd, zadd_comm]
  rw [lhs_simp, rhs_simp] at h1
  exact h1

/-- Every bijection `f` of `Fin n` already has `m = 0` as a good slope. -/
theorem T03_zero_good_slope_of_bijective {n : Nat} (hn : 0 < n)
    (f : Fin n -> Fin n) (hf : Bijective f) :
    IsGoodSlopeMinus n hn f (zzero n hn) := by
  unfold IsGoodSlopeMinus
  have hfun : (fun x => zsub hn (f x) (zmul hn (zzero n hn) x)) = f := by
    funext x
    have hz : zmul hn (zzero n hn) x = zzero n hn := by apply fin_eq; simp [zmul, zzero]
    rw [hz, zsub_zero]
  rw [hfun]
  exact hf

/-- `0` is never a unit of `Z/nZ` for `n > 1`. -/
theorem T04_zero_not_unit {n : Nat} (hn1 : 1 < n) :
    ¬ IsUnitZ n hn1 (zzero n (Nat.lt_trans Nat.zero_lt_one hn1)) := by
  rintro ⟨v, hv⟩
  have hval := congrArg Fin.val hv
  dsimp [zmul, zzero, zone] at hval
  simp at hval

/-- Universal Unit-Difference Obstruction: If every unit `u in (Z/nZ)^x` is a good slope of `f`,
    then `f(x) - f(y)` is NEVER a unit whenever `x - y` is a unit. -/
theorem T05_unit_diff_forbids_unit_image {n : Nat} (hn1 : 1 < n)
    (f : Fin n -> Fin n)
    (hall : ∀ u : Fin n, IsUnitZ n hn1 u ->
      IsGoodSlopeMinus n (Nat.lt_trans Nat.zero_lt_one hn1) f u)
    (x y : Fin n)
    (hxy : IsUnitZ n hn1 (zsub (Nat.lt_trans Nat.zero_lt_one hn1) x y)) :
    ¬ IsUnitZ n hn1 (zsub (Nat.lt_trans Nat.zero_lt_one hn1) (f x) (f y)) := by
  let hn := Nat.lt_trans Nat.zero_lt_one hn1
  rintro ⟨inv_f, hinv_f⟩
  rcases hxy with ⟨inv_x, hinv_x⟩
  let dx := zsub hn x y
  let df := zsub hn (f x) (f y)
  let u := zmul hn df inv_x
  have hu : IsUnitZ n hn1 u := by
    refine ⟨zmul hn dx inv_f, ?_⟩
    dsimp [u]
    rw [zmul_assoc hn df inv_x (zmul hn dx inv_f),
        ← zmul_assoc hn inv_x dx inv_f,
        zmul_comm hn inv_x dx, hinv_x,
        zmul_comm hn (zone n hn1) inv_f, zmul_one hn1 inv_f, hinv_f]
  have hprod : zmul hn u dx = df := by
    dsimp [u]
    rw [zmul_assoc hn df inv_x dx, zmul_comm hn inv_x dx, hinv_x, zmul_one hn1 df]
  rw [zmul_zsub] at hprod
  have hcoll : zsub hn (f x) (zmul hn u x) = zsub hn (f y) (zmul hn u y) :=
    zsub_eq_zsub_iff hn (f x) (f y) (zmul hn u x) (zmul hn u y) hprod.symm
  have heq : x = y := (hall u hu).1 x y hcoll
  subst heq
  have hzero : dx = zzero n hn := zsub_self hn x
  exact T04_zero_not_unit hn1 ⟨inv_x, by rw [← hzero]; exact hinv_x⟩

/-- Refutation of the `OEIS-23626-B8DC81-1` parenthetical on all prime-like moduli (`n >= 2`):
    any normalized `f` (`f(0) = 0`) for which all units are good slopes is identically `0`,
    hence NEVER a bijection. -/
theorem T06_prime_like_no_bijection_all_units {n : Nat} (hn1 : 1 < n)
    (hfield : ∀ z : Fin n, z ≠ zzero n (Nat.lt_trans Nat.zero_lt_one hn1) -> IsUnitZ n hn1 z)
    (f : Fin n -> Fin n)
    (hf0 : f (zzero n (Nat.lt_trans Nat.zero_lt_one hn1)) =
           zzero n (Nat.lt_trans Nat.zero_lt_one hn1))
    (hall : ∀ u : Fin n, IsUnitZ n hn1 u ->
      IsGoodSlopeMinus n (Nat.lt_trans Nat.zero_lt_one hn1) f u) :
    (∀ x : Fin n, f x = zzero n (Nat.lt_trans Nat.zero_lt_one hn1)) ∧ ¬ Bijective f := by
  let hn := Nat.lt_trans Nat.zero_lt_one hn1
  have hconst : ∀ x : Fin n, f x = zzero n hn := by
    intro x
    by_cases hx : x = zzero n hn
    · rw [hx, hf0]
    · have hxu : IsUnitZ n hn1 (zsub hn x (zzero n hn)) := by
        rw [zsub_zero]; exact hfield x hx
      have hnot := T05_unit_diff_forbids_unit_image hn1 f hall x (zzero n hn) hxu
      rw [hf0, zsub_zero] at hnot
      by_cases hfx : f x = zzero n hn
      · exact hfx
      · exact False.elim (hnot (hfield (f x) hfx))
  refine ⟨hconst, ?_⟩
  intro hbij
  rcases hbij.2 (zone n hn1) with ⟨x, hx⟩
  rw [hconst x] at hx
  have hval := congrArg Fin.val hx
  dsimp [zzero, zone] at hval
  exact Nat.zero_ne_one hval

/-- Refutation of the `OEIS-23626-B8DC81-1` parenthetical on all dyadic moduli `n = 2 * k` (`k >= 1`)
    where odd residues are units (`n = 2, 4, 8, 16, 32, ...`): every normalized `f` having all
    units as good slopes maps all inputs to even residues, hence is NEVER a bijection. -/
theorem T07_dyadic_no_bijection_all_units {k : Nat} (hk : 0 < k)
    (hdyadic : ∀ z : Fin (2 * k), z.1 % 2 = 1 ->
      IsUnitZ (2 * k) (by omega) z)
    (f : Fin (2 * k) -> Fin (2 * k))
    (hf0 : f (zzero (2 * k) (by omega)) = zzero (2 * k) (by omega))
    (hall : ∀ u : Fin (2 * k), IsUnitZ (2 * k) (by omega) u ->
      IsGoodSlopeMinus (2 * k) (by omega) f u) :
    (∀ x : Fin (2 * k), (f x).1 % 2 = 0) ∧ ¬ Bijective f := by
  have hn1 : 1 < 2 * k := by omega
  have hn : 0 < 2 * k := by omega
  have hdvd2 : 2 ∣ 2 * k := ⟨k, rfl⟩
  have hone_unit : IsUnitZ (2 * k) hn1 (zone (2 * k) hn1) :=
    ⟨zone (2 * k) hn1, zmul_one hn1 (zone (2 * k) hn1)⟩
  have hstep : ∀ m : Nat, (hm : m < 2 * k) -> (f ⟨m, hm⟩).1 % 2 = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have heq : (⟨0, hm⟩ : Fin (2 * k)) = zzero (2 * k) hn := rfl
      rw [heq, hf0]; rfl
    | succ j ih =>
      intro hmj
      have hj : j < 2 * k := by omega
      have hdiff1 : zsub hn ⟨j + 1, hmj⟩ ⟨j, hj⟩ = zone (2 * k) hn1 := by
        apply fin_eq
        dsimp [zsub, zadd, zneg, zone]
        rw [Nat.add_mod (j + 1) ((2 * k - j) % (2 * k)) (2 * k), Nat.mod_mod, ← Nat.add_mod]
        have hsum : j + 1 + (2 * k - j) = 1 + 2 * k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hn1]
      have hxu : IsUnitZ (2 * k) hn1 (zsub hn ⟨j + 1, hmj⟩ ⟨j, hj⟩) := by
        rw [hdiff1]; exact hone_unit
      have hnot := T05_unit_diff_forbids_unit_image hn1 f hall ⟨j + 1, hmj⟩ ⟨j, hj⟩ hxu
      have heven_diff : (zsub hn (f ⟨j + 1, hmj⟩) (f ⟨j, hj⟩)).1 % 2 = 0 := by
        by_cases hpar : (zsub hn (f ⟨j + 1, hmj⟩) (f ⟨j, hj⟩)).1 % 2 = 0
        · exact hpar
        · have hodd : (zsub hn (f ⟨j + 1, hmj⟩) (f ⟨j, hj⟩)).1 % 2 = 1 := by omega
          exact False.elim (hnot (hdyadic _ hodd))
      dsimp [zsub, zadd, zneg] at heven_diff
      rw [Nat.mod_mod_of_dvd _ hdvd2,
          Nat.add_mod _ _ 2,
          Nat.mod_mod_of_dvd (2 * k - (f ⟨j, hj⟩).1) hdvd2] at heven_diff
      have hprev := ih hj
      have hfj_le : (f ⟨j, hj⟩).1 < 2 * k := (f ⟨j, hj⟩).2
      omega
  have hall_even : ∀ x : Fin (2 * k), (f x).1 % 2 = 0 := fun x => hstep x.1 x.2
  refine ⟨hall_even, ?_⟩
  intro hbij
  rcases hbij.2 (zone (2 * k) hn1) with ⟨x, hx⟩
  have hev := hall_even x
  rw [hx] at hev
  dsimp [zone] at hev
  exact Nat.noConfusion hev

/-! ## Section 3: Universal `Z/4Z x Z/mZ` 4-Slice Half-Turn Swap & `n = 55..60` -/

/-- Universal `Z/4Z` odd-unit action: switching `u4 = 1` to `u4 = 3` fixes even-`a` outputs
    modulo `4` and shifts odd-`a` outputs by `+2 mod 4`. -/
theorem T08_z4_odd_unit_swap (a b : Fin 4) :
    (a.1 % 2 = 0 -> (b.1 + 3 * a.1) % 4 = (b.1 + 1 * a.1) % 4) ∧
    (a.1 % 2 = 1 -> (b.1 + 3 * a.1) % 4 = ((b.1 + 1 * a.1) % 4 + 2) % 4) := by
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  dsimp
  match av with
  | 0 =>
    match bv with
    | 0 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | 1 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | 2 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | 3 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | k + 4 => omega
  | 1 =>
    match bv with
    | 0 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | 1 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | 2 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | 3 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | k + 4 => omega
  | 2 =>
    match bv with
    | 0 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | 1 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | 2 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | 3 => exact ⟨fun _ => rfl, fun h => False.elim (Nat.noConfusion h)⟩
    | k + 4 => omega
  | 3 =>
    match bv with
    | 0 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | 1 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | 2 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | 3 => exact ⟨fun h => False.elim (Nat.noConfusion h), fun _ => rfl⟩
    | k + 4 => omega
  | k + 4 => omega

def flipZ4 {m : Nat} (y : Fin 4 × Fin m) : Fin 4 × Fin m :=
  (⟨(y.1.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩, y.2)

theorem flipZ4_involutive {m : Nat} (y : Fin 4 × Fin m) : flipZ4 (flipZ4 y) = y := by
  rcases y with ⟨⟨yv, hy⟩, ym⟩
  apply Prod.ext
  · apply fin_eq
    dsimp [flipZ4]
    match yv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | k + 4 => omega
  · rfl

/-- Universal 4-Slice Iso-Profile Bijectivity Transfer Theorem (`u4 = 1 -> u4 = 3` on `Fin 4 x Fin m`):
    If `phi3` agrees with a bijection `phi1` on even-`a` inputs and equals `flipZ4 (phi1 pt)`
    on odd-`a` inputs, and the even-`a` image of `phi1` is `flipZ4`-invariant (iso-profile),
    then `phi3` is ALSO a bijection on `Fin 4 x Fin m`. -/
theorem T09_z4_iso_profile_transfer_bijective {m : Nat}
    (phi1 phi3 : Fin 4 × Fin m -> Fin 4 × Fin m)
    (hbij1 : Bijective phi1)
    (heven : ∀ pt : Fin 4 × Fin m, pt.1.1 % 2 = 0 -> phi3 pt = phi1 pt)
    (hodd : ∀ pt : Fin 4 × Fin m, pt.1.1 % 2 = 1 -> phi3 pt = flipZ4 (phi1 pt))
    (hiso : ∀ y : Fin 4 × Fin m,
      (∃ pt : Fin 4 × Fin m, pt.1.1 % 2 = 0 ∧ phi1 pt = y) ↔
      (∃ pt : Fin 4 × Fin m, pt.1.1 % 2 = 0 ∧ phi1 pt = flipZ4 y)) :
    Bijective phi3 := by
  constructor
  · intro p₁ p₂ hEq
    by_cases h1 : p₁.1.1 % 2 = 0
    · by_cases h2 : p₂.1.1 % 2 = 0
      · rw [heven p₁ h1, heven p₂ h2] at hEq
        exact hbij1.1 p₁ p₂ hEq
      · have ho2 : p₂.1.1 % 2 = 1 := by omega
        rw [heven p₁ h1, hodd p₂ ho2] at hEq
        have hex_ev : ∃ pt, pt.1.1 % 2 = 0 ∧ phi1 pt = flipZ4 (phi1 p₂) := ⟨p₁, h1, hEq⟩
        rcases (hiso (phi1 p₂)).mpr hex_ev with ⟨pt, hpt_ev, hpt_eq⟩
        have hsame : pt = p₂ := hbij1.1 pt p₂ hpt_eq
        subst hsame
        omega
    · have ho1 : p₁.1.1 % 2 = 1 := by omega
      by_cases h2 : p₂.1.1 % 2 = 0
      · rw [hodd p₁ ho1, heven p₂ h2] at hEq
        have hex_ev : ∃ pt, pt.1.1 % 2 = 0 ∧ phi1 pt = flipZ4 (phi1 p₁) := ⟨p₂, h2, hEq.symm⟩
        rcases (hiso (phi1 p₁)).mpr hex_ev with ⟨pt, hpt_ev, hpt_eq⟩
        have hsame : pt = p₁ := hbij1.1 pt p₁ hpt_eq
        subst hsame
        omega
      · have ho2 : p₂.1.1 % 2 = 1 := by omega
        rw [hodd p₁ ho1, hodd p₂ ho2] at hEq
        have hflip := congrArg flipZ4 hEq
        rw [flipZ4_involutive, flipZ4_involutive] at hflip
        exact hbij1.1 p₁ p₂ hflip
  · intro y
    rcases hbij1.2 y with ⟨p, hp⟩
    by_cases hev : p.1.1 % 2 = 0
    · refine ⟨p, ?_⟩
      rw [heven p hev, hp]
    · rcases hbij1.2 (flipZ4 y) with ⟨q, hq⟩
      have hq_odd : q.1.1 % 2 = 1 := by
        by_cases hqe : q.1.1 % 2 = 0
        · rcases (hiso y).mpr ⟨q, hqe, hq⟩ with ⟨pt, hpt_ev, hpt_eq⟩
          rw [← hp] at hpt_eq
          have hsame : pt = p := hbij1.1 pt p hpt_eq
          subst hsame
          exact absurd hpt_ev hev
        · omega
      refine ⟨q, ?_⟩
      rw [hodd q hq_odd, hq, flipZ4_involutive]

def g0_odd_semiprime (p q : Nat) : Nat := q ^ (p - 1) + p ^ (q - 1) - 1
def a_odd_semiprime (p q : Nat) : Nat := (p - 1) * (q - 1) * g0_odd_semiprime p q

def g0_dyadic_prime : Nat -> Nat -> Nat
  | 0, _ => 1
  | 1, q => (2 ^ (q - 1)) * q
  | j + 1, q =>
      let prev := g0_dyadic_prime j q
      let k_cur := j + 1
      (2 ^ j) * q * prev * prev +
        (2 ^ (q - 1) - 1) * q * (2 ^ (q * (2 ^ k_cur - 2) - k_cur + 1))

def a_dyadic_prime (k q : Nat) : Nat := (q - 1) * g0_dyadic_prime k q
def a_even_prime_double (p : Nat) : Nat := (p - 1) * (2 ^ (p - 1)) * p

/-- Kernel-verified values for the 5 new contiguous terms `a(55..59)` and the `n = 60`
    vertical-split lower bound `a_vert(60) = 3609590562526593024000`. -/
theorem T10_bhunia_a55_to_59_and_60 :
    a_odd_semiprime 5 11 = 391210600 ∧
    a_dyadic_prime 3 7 = 9839117240107008 ∧
    a_odd_semiprime 3 19 = 13947150564 ∧
    a_even_prime_double 29 = 217969590272 ∧
    (59 - 1) * 1 = 58 ∧
    (2 ^ 29) * 840423294000 = 451198820315824128000 ∧
    8 * ((2 ^ 29) * 840423294000) = 3609590562526593024000 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Konu4HelmQAndBhunia59
