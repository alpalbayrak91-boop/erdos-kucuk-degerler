import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

def IsAddComplete {M : Type*} [AddCommMonoid M] [Preorder M] (A : Set M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

theorem subsetSums_mono {M : Type*} [AddCommMonoid M] {A B : Set M} (h : A ⊆ B) :
    subsetSums A ⊆ subsetSums B :=
  fun _ ⟨C, hC⟩ => ⟨C, hC.1.trans h, hC.2⟩

theorem IsAddComplete.mono {M : Type*} [AddCommMonoid M] [Preorder M] {A B : Set M}
    (h : A ⊆ B) (ha : IsAddComplete A) : IsAddComplete B := by
  filter_upwards [ha] with x hx
  exact (subsetSums_mono h) hx

namespace Erdos349

open Set Filter Real Nat Function

def IsGoodPair (t α : ℝ) : Prop :=
  IsAddComplete (range (fun n ↦ ⌊t * α ^ n⌋))

theorem alpha_le_one_not_isGoodPair (t α : ℝ) (ht : 0 < t) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ IsGoodPair t α := by
  intro hgood
  let A := range (fun n : ℕ ↦ ⌊t * α ^ n⌋)
  let U : Finset ℤ := (Finset.Icc (0 : ℕ) ⌊t⌋.toNat).image (Nat.cast : ℕ → ℤ)
  have hU_nonneg : ∀ x ∈ U, (0 : ℤ) ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    omega
  have hA_sub : ∀ x ∈ A, x ∈ U := by
    rintro x ⟨n, rfl⟩
    have hpow_nonneg : (0 : ℝ) ≤ α ^ n := by positivity
    have hpow_le : α ^ n ≤ 1 := pow_le_one₀ (le_of_lt hα0) hα1
    have hmul_nonneg : (0 : ℝ) ≤ t * α ^ n := mul_nonneg (le_of_lt ht) hpow_nonneg
    have hmul_le : t * α ^ n ≤ t := by nlinarith
    have hfl_nonneg : (0 : ℤ) ≤ ⌊t * α ^ n⌋ := Int.floor_nonneg.mpr hmul_nonneg
    have hfl_le : ⌊t * α ^ n⌋ ≤ ⌊t⌋ := Int.floor_mono hmul_le
    refine Finset.mem_image.mpr ⟨⌊t * α ^ n⌋.toNat, ?_, Int.toNat_of_nonneg hfl_nonneg⟩
    rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, Int.toNat_le_toNat hfl_le⟩
  let S : ℤ := ∑ x ∈ U, x
  have hsum_le : ∀ s ∈ subsetSums A, s ≤ S := by
    rintro s ⟨B, hB, rfl⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => hA_sub x (hB hx)) ?_
    intro x hx _
    exact hU_nonneg x hx
  rcases Filter.eventually_atTop.mp hgood with ⟨N, hN⟩
  let M : ℤ := max N (S + 1)
  have hM_mem : M ∈ subsetSums A := hN M (le_max_left N (S + 1))
  have hM_le : M ≤ S := hsum_le M hM_mem
  have hS_lt : S + 1 ≤ M := le_max_right N (S + 1)
  omega

theorem exists_finsetSum_two_pow (k : ℕ) :
    ∃ E : Finset ℕ, k = ∑ i ∈ E, 2 ^ i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨∅, by simp⟩
    · obtain ⟨E', hE'⟩ := ih (k / 2) (Nat.div_lt_self hk (by decide))
      let E₁ : Finset ℕ := E'.image (· + 1)
      have hinj : ∀ a ∈ E', ∀ b ∈ E', a + 1 = b + 1 → a = b := by
        intro a _ b _ hab
        omega
      have hsum₁ : ∑ j ∈ E₁, 2 ^ j = 2 * (k / 2) := by
        dsimp [E₁]
        rw [Finset.sum_image hinj]
        have hmul : ∑ x ∈ E', 2 ^ (x + 1) = 2 * ∑ x ∈ E', 2 ^ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => by ring)
        rw [hmul, ← hE']
      have h0_not_mem : 0 ∉ E₁ := by
        intro h0
        rcases Finset.mem_image.mp h0 with ⟨x, _, hx⟩
        omega
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · refine ⟨E₁, ?_⟩
        omega
      · refine ⟨insert 0 E₁, ?_⟩
        rw [Finset.sum_insert h0_not_mem, pow_zero, hsum₁]
        omega

theorem int_two_pow_strictMono : StrictMono (fun i : ℕ => (2 : ℤ) ^ i) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hpow : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
  linarith

theorem one_two_isGoodPair : IsGoodPair 1 2 := by
  unfold IsGoodPair IsAddComplete
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with k hk
  obtain ⟨E, hE⟩ := exists_finsetSum_two_pow k.toNat
  let B : Finset ℤ := E.image (fun i : ℕ => (2 : ℤ) ^ i)
  refine ⟨B, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    refine ⟨i, ?_⟩
    dsimp only
    have hcast : (1 : ℝ) * (2 : ℝ) ^ i = (((2 : ℤ) ^ i : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Int.floor_intCast]
  · dsimp [B]
    rw [Finset.sum_image (fun a _ b _ hab => int_two_pow_strictMono.injective hab)]
    have hsum_cast : (k.toNat : ℤ) = ∑ i ∈ E, (2 : ℤ) ^ i := by
      rw [hE, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => by push_cast; rfl)
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    linarith

theorem dyadic_two_isGoodPair (k : ℕ) : IsGoodPair (1 / 2 ^ k) 2 := by
  refine IsAddComplete.mono ?_ one_two_isGoodPair
  rintro x ⟨m, rfl⟩
  refine ⟨m + k, ?_⟩
  dsimp only
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hpow : (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (m + k) = (1 : ℝ) * (2 : ℝ) ^ m := by
    rw [pow_add]
    field_simp
  rw [hpow]

theorem int_coeff_ge_two_not_isGoodPair (t : ℤ) (ht : 2 ≤ t) (α : ℤ) :
    ¬ IsGoodPair (t : ℝ) (α : ℝ) := by
  intro hgood
  have hdvd_range : ∀ x ∈ range (fun n : ℕ ↦ ⌊(t : ℝ) * (α : ℝ) ^ n⌋), t ∣ x := by
    rintro x ⟨n, rfl⟩
    dsimp only
    have hcast : (t : ℝ) * (α : ℝ) ^ n = ((t * α ^ n : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Int.floor_intCast]
    exact dvd_mul_right t (α ^ n)
  have hdvd_sums : ∀ s ∈ subsetSums (range (fun n : ℕ ↦ ⌊(t : ℝ) * (α : ℝ) ^ n⌋)), t ∣ s := by
    rintro s ⟨B, hB, rfl⟩
    exact Finset.dvd_sum (fun x hx => hdvd_range x (hB hx))
  rcases Filter.eventually_atTop.mp hgood with ⟨N, hN⟩
  have h1 : t ∣ N := hdvd_sums N (hN N le_rfl)
  have h2 : t ∣ (N + 1) := hdvd_sums (N + 1) (hN (N + 1) (by omega))
  have hdvd1 : t ∣ 1 := by
    have hsub : t ∣ (N + 1 - N) := dvd_sub h2 h1
    simpa using hsub
  have htle : t ≤ 1 := Int.le_of_dvd (by decide) hdvd1
  omega

theorem one_int_base_ge_three_not_isGoodPair (α : ℤ) (hα : 3 ≤ α) :
    ¬ IsGoodPair (1 : ℝ) (α : ℝ) := by
  intro hgood
  let A := range (fun n : ℕ ↦ ⌊(1 : ℝ) * (α : ℝ) ^ n⌋)
  have hA : ∀ x ∈ A, x = 1 ∨ α ∣ x := by
    rintro x ⟨n, rfl⟩
    rcases n with _ | m
    · left
      dsimp only
      have hval : ⌊(1 : ℝ) * (α : ℝ) ^ (0 : ℕ)⌋ = 1 := by
        rw [pow_zero, mul_one]
        exact Int.floor_one
      exact hval
    · right
      dsimp only
      have hcast : (1 : ℝ) * (α : ℝ) ^ (m + 1) = ((α * α ^ m : ℤ) : ℝ) := by
        rw [pow_succ]
        push_cast
        ring
      rw [hcast, Int.floor_intCast]
      exact dvd_mul_right α (α ^ m)
  have hsums : ∀ s ∈ subsetSums A, α ∣ s ∨ α ∣ (s - 1) := by
    rintro s ⟨B, hB, rfl⟩
    have hdvd_erase : α ∣ ∑ x ∈ B.erase 1, x := by
      refine Finset.dvd_sum (fun x hx => ?_)
      have hx_ne : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx_mem : x ∈ A := hB (Finset.erase_subset 1 B hx)
      rcases hA x hx_mem with h1 | h3
      · exact False.elim (hx_ne h1)
      · exact h3
    by_cases h1 : (1 : ℤ) ∈ B
    · right
      have hsum_eq : (1 : ℤ) + ∑ x ∈ B.erase 1, x = ∑ x ∈ B, x := Finset.add_sum_erase B id h1
      have hsub : ∑ x ∈ B, x - 1 = ∑ x ∈ B.erase 1, x := by linarith
      rw [hsub]
      exact hdvd_erase
    · left
      rw [← Finset.erase_eq_of_notMem h1]
      exact hdvd_erase
  rcases Filter.eventually_atTop.mp hgood with ⟨N, hN⟩
  let m : ℤ := max N 0
  have hm_ge : N ≤ α * m + 2 := by
    have hNm : N ≤ m := le_max_left N 0
    have hm0 : 0 ≤ m := le_max_right N 0
    nlinarith
  have hmem : α * m + 2 ∈ subsetSums A := hN (α * m + 2) hm_ge
  rcases hsums (α * m + 2) hmem with hd1 | hd2
  · have hdvd2 : α ∣ 2 := by
      have hsub : α ∣ (α * m + 2 - α * m) := dvd_sub hd1 (dvd_mul_right α m)
      simpa using hsub
    have hle2 : α ≤ 2 := Int.le_of_dvd (by decide) hdvd2
    omega
  · have hdvd1 : α ∣ 1 := by
      have hsub : α ∣ (α * m + 2 - 1 - α * m) := dvd_sub hd2 (dvd_mul_right α m)
      have heq : α * m + 2 - 1 - α * m = 1 := by ring
      rw [heq] at hsub
      exact hsub
    have hle1 : α ≤ 1 := Int.le_of_dvd (by decide) hdvd1
    omega

theorem integer_isGoodPair_iff (t α : ℤ) (ht : 1 ≤ t) (hα : 1 ≤ α) :
    IsGoodPair (t : ℝ) (α : ℝ) ↔ t = 1 ∧ α = 2 := by
  constructor
  · intro hgood
    have ht1 : t = 1 := by
      by_contra hne
      have ht2 : 2 ≤ t := by omega
      exact int_coeff_ge_two_not_isGoodPair t ht2 α hgood
    subst ht1
    have hα_ne1 : α ≠ 1 := by
      intro h1
      subst h1
      exact alpha_le_one_not_isGoodPair 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by simpa using hgood)
    have hα_lt3 : α < 3 := by
      by_contra hge3
      have hge3' : 3 ≤ α := by omega
      exact one_int_base_ge_three_not_isGoodPair α hge3' (by simpa using hgood)
    refine ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    simpa using one_two_isGoodPair

theorem three_halves_two_not_isGoodPair : ¬ IsGoodPair (3 / 2) 2 := by
  intro hgood
  let A := range (fun n : ℕ ↦ ⌊(3 / 2 : ℝ) * (2 : ℝ) ^ n⌋)
  have hA : ∀ x ∈ A, x = 1 ∨ (3 : ℤ) ∣ x := by
    rintro x ⟨n, rfl⟩
    rcases n with _ | m
    · left
      dsimp only
      have hval : ⌊(3 / 2 : ℝ) * (2 : ℝ) ^ (0 : ℕ)⌋ = 1 := by
        rw [pow_zero, mul_one]
        exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      exact hval
    · right
      dsimp only
      have hcast : (3 / 2 : ℝ) * (2 : ℝ) ^ (m + 1) = ((3 * (2 : ℤ) ^ m : ℤ) : ℝ) := by
        rw [pow_succ]
        push_cast
        ring
      rw [hcast, Int.floor_intCast]
      exact dvd_mul_right 3 ((2 : ℤ) ^ m)
  have hsums : ∀ s ∈ subsetSums A, (3 : ℤ) ∣ s ∨ (3 : ℤ) ∣ (s - 1) := by
    rintro s ⟨B, hB, rfl⟩
    have hdvd_erase : (3 : ℤ) ∣ ∑ x ∈ B.erase 1, x := by
      refine Finset.dvd_sum (fun x hx => ?_)
      have hx_ne : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx_mem : x ∈ A := hB (Finset.erase_subset 1 B hx)
      rcases hA x hx_mem with h1 | h3
      · exact False.elim (hx_ne h1)
      · exact h3
    by_cases h1 : (1 : ℤ) ∈ B
    · right
      have hsum_eq : (1 : ℤ) + ∑ x ∈ B.erase 1, x = ∑ x ∈ B, x := Finset.add_sum_erase B id h1
      have hsub : ∑ x ∈ B, x - 1 = ∑ x ∈ B.erase 1, x := by linarith
      rw [hsub]
      exact hdvd_erase
    · left
      rw [← Finset.erase_eq_of_notMem h1]
      exact hdvd_erase
  rcases Filter.eventually_atTop.mp hgood with ⟨N, hN⟩
  let m : ℤ := max N 0
  have hm_ge : N ≤ 3 * m + 2 := by
    have : N ≤ m := le_max_left N 0
    have : 0 ≤ m := le_max_right N 0
    omega
  have hmem : 3 * m + 2 ∈ subsetSums A := hN (3 * m + 2) hm_ge
  rcases hsums (3 * m + 2) hmem with ⟨c, hc⟩ | ⟨c, hc⟩ <;> omega

end Erdos349
