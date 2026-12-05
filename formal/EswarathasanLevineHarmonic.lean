/-
Formal verification of two theorems from `google-deepmind/formal-conjectures`,
`FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`:

1. `EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty`:
   No harmonic number `H_n` (`n ≥ 1`) has an even numerator.
2. `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`:
   For every prime `p ≥ 5`, `{p - 1, p^2 - p, p^2 - 1} ⊆ J_p`, where `J_p` is the set
   of positive integers `n` such that `p` divides the numerator of `H_n`.
   (Proved via Wolstenholme's harmonic congruence `p^2 ∣ (harmonic (p - 1)).num`.)

Scope note: This file proves ONLY the two theorems above. It does NOT prove the open
Eswarathasan-Levine conjecture that `J_p` is finite for every prime `p`, nor the open
question of whether infinitely many harmonic primes exist.
-/

import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace EswarathasanLevineConjecture

def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

section Helpers

private lemma eq_num_mul_eq_mul_den {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (hq : q = (a : ℚ) / (b : ℚ)) : q.num * (b : ℤ) = a * (q.den : ℤ) := by
  have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hmul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have := congrArg (fun x : ℚ => x * (q.den : ℚ) * (b : ℚ)) hq'
    rw [div_mul_cancel₀ _ hden, mul_right_comm, div_mul_cancel₀ _ hb'] at this
    exact this
  exact_mod_cast hmul

private lemma not_dvd_den_of_eq_div {p : ℕ} {q : ℚ} {a : ℤ} {b : ℕ}
    (hpb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) : ¬ p ∣ q.den := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact hpb (dvd_zero p)
  have hmul := eq_num_mul_eq_mul_den hb hq
  have habs : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hmul
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd_mul : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by linarith⟩
  have hdvd_b : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  exact fun h => hpb (dvd_trans h hdvd_b)

private lemma pow_dvd_num_of_eq_div {p k : ℕ} (hp : p.Prime) {q : ℚ} {a : ℤ} {b : ℕ}
    (hpb : ¬ p ∣ b) (ha : (p ^ k : ℤ) ∣ a) (hq : q = (a : ℚ) / (b : ℚ)) :
    (p ^ k : ℤ) ∣ q.num := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact hpb (dvd_zero p)
  have hmul := eq_num_mul_eq_mul_den hb hq
  have hdvd_mul : ((p ^ k : ℕ) : ℤ) ∣ q.num * (b : ℤ) := by
    rw [hmul, Nat.cast_pow]
    exact dvd_mul_of_dvd_left ha (q.den : ℤ)
  have hdvd_abs : p ^ k ∣ q.num.natAbs * b := by
    have h := Int.ofNat_dvd_left.mp hdvd_mul
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hcop_nat : Nat.Coprime (p ^ k) b := (hp.coprime_iff_not_dvd.mpr hpb).pow_left k
  have hdvd_num_abs : p ^ k ∣ q.num.natAbs := hcop_nat.dvd_of_dvd_mul_right hdvd_abs
  simpa only [Nat.cast_pow] using Int.ofNat_dvd_left.mpr hdvd_num_abs

private lemma not_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (g : α → ℕ) (hg : ∀ i ∈ s, ¬ p ∣ g i) : ¬ p ∣ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hg a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) h2

private def v2 (n : ℕ) : ℕ :=
  if _ : n = 0 then 0
  else if n % 2 = 0 then v2 (n / 2) + 1
  else 0
termination_by n
decreasing_by omega

private def oddPart (n : ℕ) : ℕ :=
  if _ : n = 0 then 1
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by omega

private lemma oddPart_not_dvd_two (n : ℕ) : ¬ 2 ∣ oddPart n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold oddPart
    split_ifs with h0 heven
    · omega
    · exact ih (n / 2) (by omega)
    · omega

private lemma two_pow_v2_mul_oddPart {n : ℕ} (hn : n ≠ 0) : 2 ^ v2 n * oddPart n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold v2 oddPart
    split_ifs with h0 heven
    · exact absurd h0 hn
    · have hhalf : n / 2 ≠ 0 := by omega
      have hrec := ih (n / 2) (by omega) hhalf
      rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, hrec]
      omega
    · simp

private lemma exists_pow_two_le_lt {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by omega, by omega⟩
    · obtain ⟨k, hk1, hk2⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ (2 : ℕ) (k + 1)]; omega

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ j ∈ Finset.Icc 1 n, ((j : ℚ)⁻¹) := by
  unfold harmonic
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma add_dvd_num_and_not_dvd_den {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : ¬ p ∣ q₁.den ∧ (p : ℤ) ∣ q₁.num)
    (h₂ : ¬ p ∣ q₂.den ∧ (p : ℤ) ∣ q₂.num) :
    ¬ p ∣ (q₁ + q₂).den ∧ (p : ℤ) ∣ (q₁ + q₂).num := by
  have hden_prod : ¬ p ∣ q₁.den * q₂.den := fun h =>
    (hp.dvd_mul.mp h).elim h₁.1 h₂.1
  have hnum_add : (p : ℤ) ∣ q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) :=
    dvd_add (dvd_mul_of_dvd_left h₁.2 _) (dvd_mul_of_dvd_left h₂.2 _)
  have heq : q₁ + q₂ =
      ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
    have hd₁ : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd₂ : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    rw [div_add_div _ _ hd₁ hd₂]
    push_cast
    ring
  refine ⟨not_dvd_den_of_eq_div hden_prod heq, ?_⟩
  simpa only [pow_one] using pow_dvd_num_of_eq_div (k := 1) hp hden_prod (by simpa using hnum_add) heq

private lemma sum_dvd_num_and_not_dvd_den {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den ∧ (p : ℤ) ∣ (f i).num) :
    ¬ p ∣ (∑ i ∈ s, f i).den ∧ (p : ℤ) ∣ (∑ i ∈ s, f i).num := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Rat.den_ofNat, Rat.num_ofNat, dvd_zero, and_true]
    exact hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_dvd_num_and_not_dvd_den hp
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sum_inv_dvd_num_and_not_dvd_den {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (g : α → ℕ)
    (hg : ∀ i ∈ s, ¬ p ∣ g i)
    (hsum_zmod : ∑ i ∈ s, ((g i : ZMod p)⁻¹) = 0) :
    ¬ p ∣ (∑ i ∈ s, ((g i : ℚ)⁻¹)).den ∧ (p : ℤ) ∣ (∑ i ∈ s, ((g i : ℚ)⁻¹)).num := by
  have : Fact p.Prime := ⟨hp⟩
  let D : ℕ := ∏ i ∈ s, g i
  let N : ℕ := ∑ i ∈ s, ∏ j ∈ s.erase i, g j
  have hpD : ¬ p ∣ D := not_dvd_finset_prod hp s g hg
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpD (h ▸ dvd_zero p))
  have heq : (∑ i ∈ s, ((g i : ℚ)⁻¹)) = ((N : ℤ) : ℚ) / (D : ℚ) := by
    rw [eq_div_iff hD_ne, Finset.sum_mul]
    push_cast [N, D]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hgi_ne : (g i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hg i hi (h ▸ dvd_zero p))
    rw [← Finset.mul_prod_erase s (fun j => (g j : ℚ)) hi, inv_mul_cancel_left₀ hgi_ne]
  have hN_zmod : (N : ZMod p) = 0 := by
    have hN_eq : (N : ZMod p) = (D : ZMod p) * ∑ i ∈ s, ((g i : ZMod p)⁻¹) := by
      rw [Finset.mul_sum]
      push_cast [N, D]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgi_ne : (g i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact hg i hi
      rw [← Finset.mul_prod_erase s (fun j => (g j : ZMod p)) hi,
        mul_comm (g i : ZMod p), mul_assoc, mul_inv_cancel₀ hgi_ne, mul_one]
    rw [hN_eq, hsum_zmod, mul_zero]
  have hpN : p ∣ N := (ZMod.natCast_eq_zero_iff N p).mp hN_zmod
  have hpN_int : (p : ℤ) ∣ (N : ℤ) := Int.ofNat_dvd.mpr hpN
  refine ⟨not_dvd_den_of_eq_div hpD heq, ?_⟩
  simpa only [pow_one] using pow_dvd_num_of_eq_div (k := 1) hp hpD (by simpa using hpN_int) heq

private lemma sum_range_sq_mul_six (n : ℕ) :
    6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_range_id_mul_two (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_Ico_zmod_inv_pow {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ m = ∑ k ∈ Finset.range p, (k : ZMod p) ^ m := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ m =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ m := by
    refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Ico] at hk₁ hk₂
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hk₁.2, ZMod.val_natCast_of_lt hk₂.2] at this
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_Ico]
      refine ⟨?_, x.val_lt⟩
      by_contra h0
      have hx0 : x.val = 0 := by omega
      exact hx (by rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero])
    · intro k _
      rfl
  have h2 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ m =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ m := by
    refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact inv_ne_zero hx
    · intro x₁ _ x₂ _ h
      exact inv_injective h
    · intro x hx
      refine ⟨x⁻¹, ?_, inv_inv x⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact inv_ne_zero hx
    · intro x _
      rfl
  have h3 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ m = ∑ x : ZMod p, x ^ m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add]
  have h4 : ∑ x : ZMod p, x ^ m = ∑ k ∈ Finset.range p, (k : ZMod p) ^ m := by
    symm
    refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_range] at hk₁ hk₂
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at this
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  rw [h1, h2, h3, h4]

private lemma wolstenholme_harmonic {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ∣ (harmonic (p - 1)).den ∧ (p ^ 2 : ℤ) ∣ (harmonic (p - 1)).num := by
  have : Fact p.Prime := ⟨hp⟩
  have hH_Ico : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, ((k : ℚ)⁻¹) := by
    unfold harmonic
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Ico]
      omega
    · intro i₁ _ i₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hH_rev : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (((p - k : ℕ) : ℚ)⁻¹) := by
    rw [hH_Ico]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨p - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      congr 2
      omega
  let S : ℚ := ∑ k ∈ Finset.Ico 1 p, (((k * (p - k) : ℕ) : ℚ)⁻¹)
  have h2H : 2 * harmonic (p - 1) = (p : ℚ) * S := by
    rw [two_mul]
    conv_lhs =>
      arg 1; rw [hH_Ico]
    conv_lhs =>
      arg 2; rw [hH_rev]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (k : ℚ) + ((p - k : ℕ) : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le (le_of_lt hk.2)
    rw [inv_add_inv hk0 hpk0, hsum, Nat.cast_mul, div_eq_mul_inv]
  have hS_zmod : ∑ k ∈ Finset.Ico 1 p, (((k * (p - k) : ℕ) : ZMod p)⁻¹) = 0 := by
    have hstep : ∑ k ∈ Finset.Ico 1 p, (((k * (p - k) : ℕ) : ZMod p)⁻¹) =
        -(∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.2), ZMod.natCast_self, zero_sub]
      rw [Nat.cast_mul, hpk, mul_neg, inv_neg, ← sq, inv_pow]
    rw [hstep, sum_Ico_zmod_inv_pow hp 2 (by omega), neg_eq_zero]
    have h6 := sum_range_sq_mul_six (p - 1)
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1] at h6
    have hp_dvd_6sum : p ∣ 6 * ∑ k ∈ Finset.range p, k ^ 2 := by
      rw [h6]
      exact dvd_mul_of_dvd_left (dvd_mul_left p (p - 1)) _
    have hp_ndvd_6 : ¬ p ∣ 6 := by
      intro h
      have hle : p ≤ 6 := Nat.le_of_dvd (by omega) h
      have h6_not_prime : ¬ Nat.Prime 6 := by decide
      have hp_eq : p = 5 ∨ p = 6 := by omega
      rcases hp_eq with rfl | rfl
      · omega
      · exact h6_not_prime hp
    have hp_dvd_sum : p ∣ ∑ k ∈ Finset.range p, k ^ 2 :=
      (hp.dvd_mul.mp hp_dvd_6sum).resolve_left hp_ndvd_6
    have hz : ((∑ k ∈ Finset.range p, k ^ 2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
    simpa only [Nat.cast_sum, Nat.cast_pow] using hz
  have hS : ¬ p ∣ S.den ∧ (p : ℤ) ∣ S.num := by
    refine sum_inv_dvd_num_and_not_dvd_den hp (Finset.Ico 1 p) (fun k => k * (p - k)) ?_ hS_zmod
    intro k hk hdiv
    simp only [Finset.mem_Ico] at hk
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
  have hH_eq : harmonic (p - 1) = (((p : ℤ) * S.num : ℤ) : ℚ) / ((2 * S.den : ℕ) : ℚ) := by
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    have hSden : (S.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.den_nz
    rw [← Rat.num_div_den S] at h2H
    have hH1 : harmonic (p - 1) = (p : ℚ) * ((S.num : ℚ) / (S.den : ℚ)) / 2 := by
      rw [eq_div_iff h2ne, mul_comm, h2H]
    rw [hH1]
    push_cast
    field_simp
  have hp_ndvd_2den : ¬ p ∣ 2 * S.den := by
    intro h
    rcases hp.dvd_mul.mp h with h2 | hd
    · have := Nat.le_of_dvd (by omega) h2; omega
    · exact hS.1 hd
  have hp2_dvd : (p ^ 2 : ℤ) ∣ (p : ℤ) * S.num := by
    rcases hS.2 with ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩
  exact ⟨not_dvd_den_of_eq_div hp_ndvd_2den hH_eq,
    pow_dvd_num_of_eq_div (k := 2) hp hp_ndvd_2den hp2_dvd hH_eq⟩

private lemma block_sum_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (q : ℕ) :
    ¬ p ∣ (∑ r ∈ Finset.Ico 1 p, (((q * p + r : ℕ) : ℚ)⁻¹)).den ∧
    (p : ℤ) ∣ (∑ r ∈ Finset.Ico 1 p, (((q * p + r : ℕ) : ℚ)⁻¹)).num := by
  have : Fact p.Prime := ⟨hp⟩
  refine sum_inv_dvd_num_and_not_dvd_den hp (Finset.Ico 1 p) (fun r => q * p + r) ?_ ?_
  · intro r hr hdiv
    simp only [Finset.mem_Ico] at hr
    have hr_dvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p q)).mp hdiv
    exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2 hr_dvd
  · have hstep : ∑ r ∈ Finset.Ico 1 p, (((q * p + r : ℕ) : ZMod p)⁻¹) =
        ∑ r ∈ Finset.Ico 1 p, ((r : ZMod p)⁻¹) ^ 1 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, pow_one]
    rw [hstep, sum_Ico_zmod_inv_pow hp 1 (le_refl 1)]
    have h2 := sum_range_id_mul_two (p - 1)
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1] at h2
    have hp_dvd_2sum : p ∣ 2 * ∑ k ∈ Finset.range p, k := by
      rw [h2]
      exact dvd_mul_left p (p - 1)
    have hp_ndvd_2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hp_dvd_sum : p ∣ ∑ k ∈ Finset.range p, k :=
      (hp.dvd_mul.mp hp_dvd_2sum).resolve_left hp_ndvd_2
    have hz : ((∑ k ∈ Finset.range p, k : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
    simpa only [pow_one, Nat.cast_sum] using hz

private lemma harmonic_add (a b : ℕ) :
    harmonic (a + b) = harmonic a + ∑ i ∈ Finset.range b, (((a + i + 1 : ℕ) : ℚ)⁻¹) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, harmonic_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma harmonic_mul_split {p : ℕ} (hp1 : 1 ≤ p) (m : ℕ) :
    harmonic (p * m) = (p : ℚ)⁻¹ * harmonic m +
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.Ico 1 p, (((q * p + r : ℕ) : ℚ)⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, harmonic_add, ih, harmonic_succ, mul_add, Finset.sum_range_succ]
    have hblock : ∑ i ∈ Finset.range p, (((p * m + i + 1 : ℕ) : ℚ)⁻¹) =
        (∑ r ∈ Finset.Ico 1 p, (((m * p + r : ℕ) : ℚ)⁻¹)) + (p : ℚ)⁻¹ * (((m + 1 : ℕ) : ℚ)⁻¹) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs =>
        arg 1
        rw [hp_eq]
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_range] at hi
          simp only [Finset.mem_Ico]
          omega
        · intro i₁ _ i₂ _ h; omega
        · intro r hr
          simp only [Finset.mem_Ico] at hr
          exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _
          have hnat : p * m + i + 1 = m * p + (i + 1) := by ring
          rw [hnat]
      · have hnat : p * m + (p - 1) + 1 = p * (m + 1) := by
          have hmul : p * (m + 1) = p * m + p := Nat.mul_succ p m
          omega
        rw [hnat, Nat.cast_mul, mul_inv]
    rw [hblock]
    ring

end Helpers

theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by
  ext n
  simp only [harmonicNumDivisibleSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hn hdiv
  obtain ⟨k, hk_le, hk_lt⟩ := exists_pow_two_le_lt hn
  let S : Finset ℕ := Finset.Icc 1 n
  let M : ℕ := ∏ j ∈ S, oddPart j
  have hM_odd : ¬ 2 ∣ M :=
    not_dvd_finset_prod Nat.prime_two S oddPart (fun j _ => oddPart_not_dvd_two j)
  have hM_ne : M ≠ 0 := fun h => hM_odd (h ▸ dvd_zero 2)
  have h2k_mem : 2 ^ k ∈ S := Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, hk_le⟩
  have hv_lt_all : ∀ j ∈ S.erase (2 ^ k), v2 j < k := by
    intro j hj
    simp only [Finset.mem_erase, S, Finset.mem_Icc] at hj
    by_contra hge
    have hle_v : k ≤ v2 j := by omega
    have hj_eq := two_pow_v2_mul_oddPart (by omega : j ≠ 0)
    have h2k_dvd_j : 2 ^ k ∣ j := by
      rw [← hj_eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle_v) _
    rcases h2k_dvd_j with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      by_contra hc0
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      omega
    have hc_lt : c < 2 := by
      by_contra hc2
      have h2_le : 2 ≤ c := by omega
      have : 2 ^ (k + 1) ≤ j := by
        rw [pow_succ, hc]
        exact Nat.mul_le_mul_left (2 ^ k) h2_le
      omega
    have : c = 1 := by omega
    rw [this, mul_one] at hc
    exact hj.1 hc
  let K : ℕ := M + ∑ j ∈ S.erase (2 ^ k), 2 ^ (k - v2 j) * (∏ i ∈ S.erase j, oddPart i)
  have hK_odd : ¬ 2 ∣ K := by
    have hsum_even : 2 ∣ ∑ j ∈ S.erase (2 ^ k), 2 ^ (k - v2 j) * (∏ i ∈ S.erase j, oddPart i) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hv_lt := hv_lt_all j hj
      have hpow_even : 2 ∣ 2 ^ (k - v2 j) := by
        have hpos : 1 ≤ k - v2 j := by omega
        rw [← Nat.sub_add_cancel hpos, pow_succ]
        exact dvd_mul_left 2 _
      exact dvd_mul_of_dvd_left hpow_even _
    intro h2K
    exact hM_odd ((Nat.dvd_add_left hsum_even).mp h2K)
  have hD_ne : 2 ^ k * M ≠ 0 := mul_ne_zero (by positivity) hM_ne
  have hHeq : harmonic n = ((K : ℤ) : ℚ) / ((2 ^ k * M : ℕ) : ℚ) := by
    have hD_q : ((2 ^ k * M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
    rw [eq_div_iff hD_q, harmonic_eq_sum_Icc, Finset.sum_mul,
      ← Finset.add_sum_erase _ _ h2k_mem]
    push_cast [K]
    congr 1
    · have h2k_q : ((2 : ℚ) ^ k) ≠ 0 := by positivity
      rw [inv_mul_cancel_left₀ h2k_q]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hv_lt := hv_lt_all j hj
      have hj_mem : j ∈ S := (Finset.mem_erase.mp hj).2
      have hj_bounds : 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj_mem
      have hj_ne : j ≠ 0 := by omega
      have hj_eq := two_pow_v2_mul_oddPart hj_ne
      have hM_split : M = oddPart j * ∏ i ∈ S.erase j, oddPart i :=
        (Finset.mul_prod_erase S oddPart hj_mem).symm
      have hnat_mul : j * (2 ^ (k - v2 j) * ∏ i ∈ S.erase j, oddPart i) = 2 ^ k * M := by
        calc j * (2 ^ (k - v2 j) * ∏ i ∈ S.erase j, oddPart i)
            = (2 ^ v2 j * oddPart j) * (2 ^ (k - v2 j) * ∏ i ∈ S.erase j, oddPart i) := by
              rw [hj_eq]
          _ = (2 ^ v2 j * 2 ^ (k - v2 j)) * (oddPart j * ∏ i ∈ S.erase j, oddPart i) := by ring
          _ = 2 ^ (v2 j + (k - v2 j)) * M := by rw [← pow_add, ← hM_split]
          _ = 2 ^ k * M := by rw [Nat.add_sub_of_le (le_of_lt hv_lt)]
      have hj_q : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne
      rw [inv_mul_eq_iff_eq_mul₀ hj_q]
      exact_mod_cast hnat_mul.symm
  have hmul := eq_num_mul_eq_mul_den hD_ne hHeq
  have h2_dvd_rhs : (2 : ℤ) ∣ (K : ℤ) * ((harmonic n).den : ℤ) := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left hdiv _
  have h2_dvd_nat : 2 ∣ K * (harmonic n).den := Int.ofNat_dvd.mp (by exact_mod_cast h2_dvd_rhs)
  have h2_dvd_den : 2 ∣ (harmonic n).den :=
    (Nat.prime_two.dvd_mul.mp h2_dvd_nat).resolve_left hK_odd
  have h2_dvd_abs : 2 ∣ (harmonic n).num.natAbs := Int.ofNat_dvd_left.mp hdiv
  have h2_dvd_one : 2 ∣ Nat.gcd (harmonic n).num.natAbs (harmonic n).den :=
    Nat.dvd_gcd h2_dvd_abs h2_dvd_den
  rw [(harmonic n).reduced] at h2_dvd_one
  omega

theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  have hW := wolstenholme_harmonic hp hp5
  have h_pm1 : p - 1 ∈ harmonicNumDivisibleSet p := by
    refine ⟨by omega, ?_⟩
    exact dvd_trans (by exact ⟨p, by ring⟩) hW.2
  have h_p2mp_both : ¬ p ∣ (harmonic (p ^ 2 - p)).den ∧ (p : ℤ) ∣ (harmonic (p ^ 2 - p)).num := by
    have hmul_eq : p ^ 2 - p = p * (p - 1) := by
      zify [show p ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]
      ring
    rw [hmul_eq, harmonic_mul_split (by omega) (p - 1)]
    have hfirst : ¬ p ∣ ((p : ℚ)⁻¹ * harmonic (p - 1)).den ∧
        (p : ℤ) ∣ ((p : ℚ)⁻¹ * harmonic (p - 1)).num := by
      rcases hW.2 with ⟨c, hc⟩
      have hpeq : (p : ℚ)⁻¹ * harmonic (p - 1) =
          (((p : ℤ) * c : ℤ) : ℚ) / ((harmonic (p - 1)).den : ℚ) := by
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        conv_lhs => rw [← Rat.num_div_den (harmonic (p - 1)), hc]
        push_cast
        field_simp
      refine ⟨not_dvd_den_of_eq_div hW.1 hpeq, ?_⟩
      simpa only [pow_one] using
        pow_dvd_num_of_eq_div (k := 1) hp hW.1 (by simp) hpeq
    have hsecond : ¬ p ∣ (∑ q ∈ Finset.range (p - 1),
          ∑ r ∈ Finset.Ico 1 p, (((q * p + r : ℕ) : ℚ)⁻¹)).den ∧
        (p : ℤ) ∣ (∑ q ∈ Finset.range (p - 1),
          ∑ r ∈ Finset.Ico 1 p, (((q * p + r : ℕ) : ℚ)⁻¹)).num :=
      sum_dvd_num_and_not_dvd_den hp (Finset.range (p - 1)) _ (fun q _ => block_sum_dvd hp hp5 q)
    exact add_dvd_num_and_not_dvd_den hp hfirst hsecond
  have h_p2mp : p ^ 2 - p ∈ harmonicNumDivisibleSet p := by
    refine ⟨?_, h_p2mp_both.2⟩
    have : p + 1 ≤ p ^ 2 := by nlinarith
    omega
  have h_p2m1 : p ^ 2 - 1 ∈ harmonicNumDivisibleSet p := by
    refine ⟨?_, ?_⟩
    · have : 2 ≤ p ^ 2 := by nlinarith
      omega
    have hadd_eq : p ^ 2 - 1 = (p ^ 2 - p) + (p - 1) := by
      zify [show 1 ≤ p ^ 2 by nlinarith, show p ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]
      ring
    rw [hadd_eq, harmonic_add]
    have htail : ∑ i ∈ Finset.range (p - 1), (((p ^ 2 - p + i + 1 : ℕ) : ℚ)⁻¹) =
        ∑ r ∈ Finset.Ico 1 p, ((((p - 1) * p + r : ℕ) : ℚ)⁻¹) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Ico]
        omega
      · intro i₁ _ i₂ _ h; omega
      · intro r hr
        simp only [Finset.mem_Ico] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        have hnat : p ^ 2 - p + i + 1 = (p - 1) * p + (i + 1) := by
          zify [show p ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]
          ring
        rw [hnat]
    rw [htail]
    exact (add_dvd_num_and_not_dvd_den hp h_p2mp_both (block_sum_dvd hp hp5 (p - 1))).2
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · exact h_pm1
  · exact h_p2mp
  · exact h_p2m1

end EswarathasanLevineConjecture
