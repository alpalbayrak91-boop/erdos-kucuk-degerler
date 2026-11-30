import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Erdos1026

open Filter

/--
The set of sums of monotonic subsequences of a finite real sequence x.
-/
def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n), (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

/--
The set of admissible constants c for weighted monotonic subsequences of
distinct positive real numbers.
-/
def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
    (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x, (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

/--
A construction of Cambie shows that c <= 1: on n = k^2 indices arranged in
k blocks of size k that decrease within each block and increase across blocks,
every monotonic subsequence has length at most k while all entries lie in
[1, 1 + (c - 1) / 4].
-/
theorem erdos_1026.variants.upper_bound : 1 ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra hc_gt
  have hc1 : 1 < c := lt_of_not_ge hc_gt
  have hε : 0 < (c - 1) / 2 := by linarith
  have hev := hc ((c - 1) / 2) hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let k : ℕ := max N 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hk_ge_N : N ≤ k := le_max_left N 1
  have hk_le_sq : k ≤ k ^ 2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right k hk_pos
  have hN_le_sq : N ≤ k ^ 2 := le_trans hk_ge_N hk_le_sq
  let M : Fin (k ^ 2) → ℕ := fun i => (i.val / k) * k + (k - 1 - i.val % k)
  have hdiv_lt : ∀ i : Fin (k ^ 2), i.val / k < k := by
    intro i
    exact Nat.div_lt_of_lt_mul (by simpa [pow_two] using i.isLt)
  have hmod_lt : ∀ i : Fin (k ^ 2), i.val % k < k := by
    intro i
    exact Nat.mod_lt i.val hk_pos
  have hM_lt : ∀ i : Fin (k ^ 2), M i < k ^ 2 := by
    intro i
    have hq := hdiv_lt i
    have hr := hmod_lt i
    have h1 : k - 1 - i.val % k < k := by omega
    have h2 : (i.val / k) * k + (k - 1 - i.val % k) < (i.val / k + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : (i.val / k + 1) * k ≤ k * k := Nat.mul_le_mul_right k hq
    simpa [M, pow_two] using lt_of_lt_of_le h2 h3
  have hM_same_block : ∀ i j : Fin (k ^ 2), i < j → i.val / k = j.val / k → M j < M i := by
    intro i j hij hq
    have hi_eq := Nat.div_add_mod i.val k
    have hj_eq := Nat.div_add_mod j.val k
    rw [hq] at hi_eq
    have hij' : i.val < j.val := hij
    have hrj := hmod_lt j
    have hr_lt : i.val % k < j.val % k := by omega
    dsimp [M]
    rw [hq]
    omega
  have hM_diff_block : ∀ i j : Fin (k ^ 2), i.val / k < j.val / k → M i < M j := by
    intro i j hq
    have h1 : k - 1 - i.val % k < k := by omega
    have h2 : (i.val / k) * k + (k - 1 - i.val % k) < (i.val / k + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : (i.val / k + 1) * k ≤ (j.val / k) * k := Nat.mul_le_mul_right k hq
    dsimp [M]
    omega
  have hM_inj : Function.Injective M := by
    intro i j hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_or_eq_of_le (Nat.div_le_div_right (le_of_lt hij)) with hq | hq
      · exact absurd hEq (ne_of_lt (hM_diff_block i j hq))
      · exact absurd hEq (ne_of_gt (hM_same_block i j hij hq))
    · rfl
    · rcases lt_or_eq_of_le (Nat.div_le_div_right (le_of_lt hji)) with hq | hq
      · exact absurd hEq.symm (ne_of_lt (hM_diff_block j i hq))
      · exact absurd hEq.symm (ne_of_gt (hM_same_block j i hji hq))
  let δ : ℝ := (c - 1) / (4 * ((k ^ 2 : ℕ) : ℝ))
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk2_real_pos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  let x : Fin (k ^ 2) → ℝ := fun i => 1 + δ * (M i : ℝ)
  have hx_inj : Function.Injective x := by
    intro i j hEq
    dsimp [x] at hEq
    have h2 : δ * (M i : ℝ) = δ * (M j : ℝ) := by linarith
    have h1 : (M i : ℝ) = (M j : ℝ) := mul_left_cancel₀ (ne_of_gt hδ_pos) h2
    exact hM_inj (Nat.cast_injective h1)
  have hx_ge_one : ∀ i, 1 ≤ x i := by
    intro i
    dsimp [x]
    have hnn : 0 ≤ δ * (M i : ℝ) := by positivity
    linarith
  have hx_pos : ∀ i, 0 < x i := by
    intro i
    linarith [hx_ge_one i]
  have hx_le_top : ∀ i, x i ≤ 1 + (c - 1) / 4 := by
    intro i
    dsimp [x, δ]
    have hMi : (M i : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast le_of_lt (hM_lt i)
    have hmul : (c - 1) / (4 * ((k ^ 2 : ℕ) : ℝ)) * (M i : ℝ) ≤
        (c - 1) / (4 * ((k ^ 2 : ℕ) : ℝ)) * ((k ^ 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hMi (by positivity)
    have hsimp : (c - 1) / (4 * ((k ^ 2 : ℕ) : ℝ)) * ((k ^ 2 : ℕ) : ℝ) = (c - 1) / 4 := by
      field_simp
    linarith
  obtain ⟨S, ⟨I, hI_mono, rfl⟩, hS_ge⟩ := hN (k ^ 2) hN_le_sq x hx_inj hx_pos
  have hI_card : I.card ≤ k := by
    rcases hI_mono with hMono | hAnti
    · have h_card_le : I.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin (k ^ 2) => i.val / k)
        · intro i _
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hdiv_lt i))
        · intro i hi j hj hq
          dsimp only at hq
          rcases lt_trichotomy i j with hij | rfl | hji
          · have hM_lt' : M j < M i := hM_same_block i j hij hq
            have hx_lt : x j < x i := by
              dsimp [x]
              have hcast : (M j : ℝ) < (M i : ℝ) := Nat.cast_lt.mpr hM_lt'
              nlinarith
            have hx_le : x i ≤ x j := hMono hi hj (le_of_lt hij)
            linarith
          · rfl
          · have hM_lt' : M i < M j := hM_same_block j i hji hq.symm
            have hx_lt : x i < x j := by
              dsimp [x]
              have hcast : (M i : ℝ) < (M j : ℝ) := Nat.cast_lt.mpr hM_lt'
              nlinarith
            have hx_le : x j ≤ x i := hMono hj hi (le_of_lt hji)
            linarith
      simpa [Finset.card_range] using h_card_le
    · have h_card_le : I.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin (k ^ 2) => i.val % k)
        · intro i _
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hmod_lt i))
        · intro i hi j hj hr
          dsimp only at hr
          rcases lt_trichotomy i j with hij | rfl | hji
          · have hq : i.val / k < j.val / k := by
              have hi_eq := Nat.div_add_mod i.val k
              have hj_eq := Nat.div_add_mod j.val k
              rw [hr] at hi_eq
              have hij' : i.val < j.val := hij
              by_contra hnot
              have hle : j.val / k ≤ i.val / k := Nat.le_of_not_lt hnot
              have hmul : k * (j.val / k) ≤ k * (i.val / k) := Nat.mul_le_mul_left k hle
              omega
            have hM_lt' : M i < M j := hM_diff_block i j hq
            have hx_lt : x i < x j := by
              dsimp [x]
              have hcast : (M i : ℝ) < (M j : ℝ) := Nat.cast_lt.mpr hM_lt'
              nlinarith
            have hx_le : x j ≤ x i := hAnti hi hj (le_of_lt hij)
            linarith
          · rfl
          · have hq : j.val / k < i.val / k := by
              have hi_eq := Nat.div_add_mod i.val k
              have hj_eq := Nat.div_add_mod j.val k
              rw [hr] at hi_eq
              have hji' : j.val < i.val := hji
              by_contra hnot
              have hle : i.val / k ≤ j.val / k := Nat.le_of_not_lt hnot
              have hmul : k * (i.val / k) ≤ k * (j.val / k) := Nat.mul_le_mul_left k hle
              omega
            have hM_lt' : M j < M i := hM_diff_block j i hq
            have hx_lt : x j < x i := by
              dsimp [x]
              have hcast : (M j : ℝ) < (M i : ℝ) := Nat.cast_lt.mpr hM_lt'
              nlinarith
            have hx_le : x i ≤ x j := hAnti hj hi (le_of_lt hji)
            linarith
      simpa [Finset.card_range] using h_card_le
  have hsum_I_le : (∑ i ∈ I, x i) ≤ (k : ℝ) * (1 + (c - 1) / 4) := by
    calc ∑ i ∈ I, x i
        ≤ ∑ _i ∈ I, (1 + (c - 1) / 4) := Finset.sum_le_sum (fun i _ => hx_le_top i)
      _ = (I.card : ℝ) * (1 + (c - 1) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (1 + (c - 1) / 4) := by
          have hcard : (I.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hI_card
          have hpos : 0 ≤ 1 + (c - 1) / 4 := by linarith
          exact mul_le_mul_of_nonneg_right hcard hpos
  have hsum_all_ge : ((k ^ 2 : ℕ) : ℝ) ≤ ∑ i : Fin (k ^ 2), x i := by
    calc ((k ^ 2 : ℕ) : ℝ)
        = ∑ _i : Fin (k ^ 2), (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin (k ^ 2), x i := Finset.sum_le_sum (fun i _ => hx_ge_one i)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
  rw [hsqrt] at hS_ge
  have hcoeff_pos : 0 ≤ (c - (c - 1) / 2) / (k : ℝ) := by
    have hpos : 0 < c - (c - 1) / 2 := by linarith
    positivity
  have h_lower : (k : ℝ) * (c - (c - 1) / 2) ≤ (c - (c - 1) / 2) / (k : ℝ) * (∑ i, x i) := by
    have h1 : (c - (c - 1) / 2) / (k : ℝ) * ((k ^ 2 : ℕ) : ℝ) ≤
        (c - (c - 1) / 2) / (k : ℝ) * (∑ i, x i) :=
      mul_le_mul_of_nonneg_left hsum_all_ge hcoeff_pos
    have h2 : (c - (c - 1) / 2) / (k : ℝ) * ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) * (c - (c - 1) / 2) := by
      rw [Nat.cast_pow]
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_real_pos
      field_simp
    linarith
  have h_ineq : (k : ℝ) * (c - (c - 1) / 2) ≤ (k : ℝ) * (1 + (c - 1) / 4) :=
    le_trans h_lower (le_trans hS_ge hsum_I_le)
  nlinarith

end Erdos1026
