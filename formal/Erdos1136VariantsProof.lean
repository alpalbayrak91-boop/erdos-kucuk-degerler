import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Complete Lean 4 Proof of Erdős Problem 1136 and All Three Solved Variants

Targets upstream `google-deepmind/formal-conjectures`:
`FormalConjectures/ErdosProblems/1136.lean`

Proves with zero `sorry` and standard Lean axioms only:
1. `erdos_1136.variants.multiples_of_three`
2. `erdos_1136.variants.mueller` (Müller 2011)
3. `erdos_1136.variants.upper_bound` (Müller 2011)
4. `erdos_1136` (immediate corollary of `mueller`)
-/

namespace Erdos1136

open Filter
open scoped Topology

/-! ### Upstream density definitions matching `FormalConjecturesForMathlib.Data.Set.Density` -/

@[inline]
noncomputable abbrev partialDensity (S : Set ℕ) (b : ℕ) : ℝ :=
  ((S ∩ Set.univ) ∩ Set.Iio b).ncard / ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard

noncomputable def lowerDensity (S : Set ℕ) : ℝ :=
  atTop.liminf fun (b : ℕ) ↦ partialDensity S b

def HasDensity (S : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun (b : ℕ) => partialDensity S b) atTop (𝓝 α)

/-! ### Upstream Erdős 1136 definitions matching `FormalConjectures/ErdosProblems/1136.lean` -/

def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

/-! ### Elementary cardinality and density lemmas -/

private lemma ncard_Iio_nat (b : ℕ) : (Set.Iio b).ncard = b := by
  have h : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext x; simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

private lemma partialDensity_eq (S : Set ℕ) (b : ℕ) :
    partialDensity S b = ((S ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
  simp [partialDensity, ncard_Iio_nat]

private lemma ncard_modEq_Iio_bounds (m r N : ℕ) (hm : 0 < m) (hr : r < m) :
    N / m ≤ ({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard ∧
    ({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard ≤ N / m + 1 := by
  let f : ℕ → ℕ := fun k => k * m + r
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have h1 : a * m = b * m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm h1
  have hfin : ({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  constructor
  · have hsub : f '' (Finset.range (N / m) : Set ℕ) ⊆ {n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨?_, ?_⟩
      · show (k * m + r) % m = r % m
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      · simp only [Set.mem_Iio, f]
        have hkm : (k + 1) * m ≤ (N / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk)
        have hdiv : (N / m) * m ≤ N := Nat.div_mul_le_self N m
        nlinarith
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Finset.card_range] at hcard
    exact hcard
  · have hsub : {n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N ⊆ f '' (Finset.range (N / m + 1) : Set ℕ) := by
      rintro n ⟨hmod, hn⟩
      simp only [Set.mem_Iio] at hn
      refine ⟨n / m, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        have hle : n / m ≤ N / m := Nat.div_le_div_right (le_of_lt hn)
        omega
      · show (n / m) * m + r = n
        have hrem : n % m = r := by
          have : n % m = r % m := hmod
          rw [this, Nat.mod_eq_of_lt hr]
        have hdiv := Nat.div_add_mod n m
        linarith
    have hcard := Set.ncard_le_ncard hsub ((Finset.range (N / m + 1)).finite_toSet.image f)
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Finset.card_range] at hcard
    exact hcard

private lemma nat_div_real_lower (N m : ℕ) (hm : 0 < m) :
    (N : ℝ) / (m : ℝ) - 1 ≤ (N / m : ℕ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlt : N < (N / m + 1) * m := by
    have h1 := Nat.div_add_mod N m
    have h2 := Nat.mod_lt N hm
    nlinarith
  have hltR : (N : ℝ) < ((N / m : ℕ) + 1 : ℝ) * (m : ℝ) := by exact_mod_cast hlt
  rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
  linarith

private lemma nat_div_real_upper (N m : ℕ) (hm : 0 < m) :
    ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hle : (N / m) * m ≤ N := Nat.div_mul_le_self N m
  have hleR : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  rwa [le_div_iff₀ hm_pos]

private lemma hasDensity_modEq (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    HasDensity {n : ℕ | n ≡ r [MOD m]} (1 / (m : ℝ)) := by
  rw [HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1N : 1 / (N : ℝ) < ε := by
    have hgt : (1 / ε : ℝ) < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN0)
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.dist_eq, partialDensity_eq]
  obtain ⟨hlo, hhi⟩ := ncard_modEq_Iio_bounds m r N hm hr
  have hloR : (N / m : ℕ) ≤ (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hlo
  have hhiR : (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) ≤ (N / m : ℕ) + 1 := by exact_mod_cast hhi
  have hdiv_lo := nat_div_real_lower N m hm
  have hdiv_hi := nat_div_real_upper N m hm
  have hlow_bound : 1 / (m : ℝ) - 1 / (N : ℝ) ≤ (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    have hmul : (1 / (m : ℝ) - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / (m : ℝ) - 1 := by
      field_simp
    linarith
  have hhigh_bound : (({n : ℕ | n ≡ r [MOD m]} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ 1 / (m : ℝ) + 1 / (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    have hmul : (1 / (m : ℝ) + 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / (m : ℝ) + 1 := by
      field_simp
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-! ### 1. Multiples of 3 variant -/

theorem erdos_1136.variants.multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  constructor
  · intro a ha b hb k hab
    have h3 : 3 ∣ a + b := dvd_add ha hb
    rw [hab] at h3
    have h32 : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3)
    omega
  · have hset : {n : ℕ | 3 ∣ n} = {n : ℕ | n ≡ 0 [MOD 3]} := by
      ext n; simp [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
    rw [hset]
    simpa using hasDensity_modEq 3 0 (by norm_num) (by norm_num)

/-! ### 2. Müller's set avoids powers of two and has density 1/2 -/

private lemma odd_gt_one_not_dvd_pow_two {m k : ℕ} (hodd : m % 2 = 1) (hgt : 1 < m) :
    ¬ (m ∣ 2 ^ k) := by
  intro hdvd
  have hcop : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcopk : Nat.Coprime m (2 ^ k) := hcop.pow_right k
  have h1 : m ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl m) hdvd
    rwa [hcopk.gcd_eq_one] at this
  exact absurd (Nat.dvd_one.mp h1) (by omega)

private lemma mueller_mem_form {a i : ℕ} (ha : a ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]) :
    ∃ p : ℕ, a = 2 ^ i * (4 * p + 3) := by
  have hlt : 3 * 2 ^ i < 2 ^ (i + 2) := by
    have : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
    have hp : 0 < 2 ^ i := by positivity
    omega
  have hrem : a % 2 ^ (i + 2) = 3 * 2 ^ i := by
    have : a % 2 ^ (i + 2) = (3 * 2 ^ i) % 2 ^ (i + 2) := ha
    rwa [Nat.mod_eq_of_lt hlt] at this
  set p := a / 2 ^ (i + 2)
  refine ⟨p, ?_⟩
  have hdiv : 2 ^ (i + 2) * p + a % 2 ^ (i + 2) = a := Nat.div_add_mod a (2 ^ (i + 2))
  have hpow : 2 ^ (i + 2) = 2 ^ i * 4 := by ring
  rw [hrem, hpow] at hdiv
  linarith

private lemma mueller_avoids_ordered {a b i j k : ℕ}
    (ha : a ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)])
    (hb : b ≡ 3 * 2 ^ j [MOD 2 ^ (j + 2)])
    (hij : i ≤ j) : a + b ≠ 2 ^ k := by
  obtain ⟨p, rfl⟩ := mueller_mem_form ha
  obtain ⟨q, rfl⟩ := mueller_mem_form hb
  intro heq
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hsum : 2 ^ i * (4 * p + 3) + 2 ^ i * (4 * q + 3) = 2 ^ (i + 1) * (2 * p + 2 * q + 3) := by
      ring
    rw [hsum] at heq
    have hdvd : (2 * p + 2 * q + 3) ∣ 2 ^ k := ⟨2 ^ (i + 1), by linarith⟩
    exact odd_gt_one_not_dvd_pow_two (by omega) (by omega) hdvd
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have hpow : 2 ^ (i + 1 + d) = 2 ^ i * (2 * 2 ^ d) := by ring
    set t := 2 ^ d * (4 * q + 3)
    have hsum : 2 ^ i * (4 * p + 3) + 2 ^ (i + 1 + d) * (4 * q + 3) =
        2 ^ i * ((4 * p + 3) + 2 * t) := by
      rw [hpow]; dsimp only [t]; ring
    rw [hsum] at heq
    have hdvd : ((4 * p + 3) + 2 * t) ∣ 2 ^ k := ⟨2 ^ i, by linarith⟩
    exact odd_gt_one_not_dvd_pow_two (by omega) (by omega) hdvd

private lemma mueller_avoids : AvoidsPowersOfTwo muellerSet := by
  rintro a ⟨i, hi⟩ b ⟨j, hj⟩ k
  rcases le_total i j with hij | hji
  · exact mueller_avoids_ordered hi hj hij
  · rw [add_comm]
    exact mueller_avoids_ordered hj hi hji

private def muellerPiece (i : ℕ) : Set ℕ := {n | n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

private lemma muellerPiece_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (muellerPiece i) (muellerPiece j) := by
  rw [Set.disjoint_left]
  intro n hni hnj
  obtain ⟨p, hp⟩ := mueller_mem_form hni
  obtain ⟨q, hq⟩ := mueller_mem_form hnj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have hpow : 2 ^ (i + 1 + d) = 2 ^ i * (2 * 2 ^ d) := by ring
    set t := 2 ^ d * (4 * q + 3)
    have hcancel : 4 * p + 3 = 2 * t := by
      have hpos : 0 < 2 ^ i := by positivity
      have h1 : 2 ^ i * (4 * p + 3) = 2 ^ i * (2 * t) := by
        rw [← hp, hq, hpow]; dsimp only [t]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - j - 1, by omega⟩
    have hpow : 2 ^ (j + 1 + d) = 2 ^ j * (2 * 2 ^ d) := by ring
    set t := 2 ^ d * (4 * p + 3)
    have hcancel : 4 * q + 3 = 2 * t := by
      have hpos : 0 < 2 ^ j := by positivity
      have h1 : 2 ^ j * (4 * q + 3) = 2 ^ j * (2 * t) := by
        rw [← hq, hp, hpow]; dsimp only [t]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    omega

private lemma ncard_biUnion_muellerPiece (M N : ℕ) :
    ((⋃ i ∈ Finset.range M, muellerPiece i) ∩ Set.Iio N).ncard =
    ∑ i ∈ Finset.range M, (muellerPiece i ∩ Set.Iio N).ncard := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.sum_insert (by simp)]
    have hunion : (⋃ i ∈ insert m (Finset.range m), muellerPiece i) ∩ Set.Iio N =
        (muellerPiece m ∩ Set.Iio N) ∪ ((⋃ i ∈ Finset.range m, muellerPiece i) ∩ Set.Iio N) := by
      ext x; simp [or_and_right]
    rw [hunion, Set.ncard_union_eq]
    · rw [ih]
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range] at hx1 hx2
      rcases hx2.1 with ⟨i, hi, hxi⟩
      exact Set.disjoint_left.mp (muellerPiece_disjoint (by omega)) hx1.1 hxi

private lemma geom_sum_mueller (M : ℕ) :
    ∑ i ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (i + 2) = 1 / 2 - 1 / (2 : ℝ) ^ (M + 1) := by
  induction M with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
    rw [hpow]
    have hne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    field_simp
    ring

private lemma mueller_hasDensity : HasDensity muellerSet (1 / 2) := by
  rw [HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / (2 : ℝ) ^ (M + 1) < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
      have h1 : M < 2 ^ (M + 1) := by
        have := Nat.lt_two_pow_self (n := M)
        have : 2 ^ M < 2 ^ (M + 1) := by
          have : 2 ^ (M + 1) = 2 * 2 ^ M := by ring
          have : 0 < 2 ^ M := by positivity
          omega
        omega
      exact_mod_cast h1
    have hgt : 2 / ε < (2 : ℝ) ^ (M + 1) := lt_trans hM hpow
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M + 1) := by positivity
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((M : ℝ) + 1) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMN : ((M : ℝ) + 1) / (N : ℝ) < ε / 2 := by
    have hgt : 2 * ((M : ℝ) + 1) / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN0)
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.dist_eq, partialDensity_eq]
  have hsub_lo : (⋃ i ∈ Finset.range M, muellerPiece i) ∩ Set.Iio N ⊆ muellerSet ∩ Set.Iio N := by
    rintro x ⟨hx, hlt⟩
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨i, _, hxi⟩
    exact ⟨⟨i, hxi⟩, hlt⟩
  have hcard_lo : ∑ i ∈ Finset.range M, (muellerPiece i ∩ Set.Iio N).ncard ≤
      (muellerSet ∩ Set.Iio N).ncard := by
    rw [← ncard_biUnion_muellerPiece]
    exact Set.ncard_le_ncard hsub_lo ((Set.finite_Iio N).subset Set.inter_subset_right)
  have hsub_hi : muellerSet ∩ Set.Iio N ⊆
      ((⋃ i ∈ Finset.range M, muellerPiece i) ∩ Set.Iio N) ∪
      ({n : ℕ | n ≡ 0 [MOD 2 ^ M]} ∩ Set.Iio N) := by
    rintro x ⟨⟨i, hxi⟩, hlt⟩
    by_cases hi : i < M
    · left
      exact ⟨Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hxi⟩, hlt⟩
    · right
      refine ⟨?_, hlt⟩
      obtain ⟨p, rfl⟩ := mueller_mem_form hxi
      show (2 ^ i * (4 * p + 3)) % 2 ^ M = 0 % 2 ^ M
      have hdvd : 2 ^ M ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
      have hdvd2 : 2 ^ M ∣ 2 ^ i * (4 * p + 3) := dvd_mul_of_dvd_left hdvd _
      simp [Nat.dvd_iff_mod_eq_zero.mp hdvd2]
  have hcard_hi : (muellerSet ∩ Set.Iio N).ncard ≤
      (∑ i ∈ Finset.range M, (muellerPiece i ∩ Set.Iio N).ncard) +
      ({n : ℕ | n ≡ 0 [MOD 2 ^ M]} ∩ Set.Iio N).ncard := by
    have h1 := Set.ncard_le_ncard hsub_hi
      (((Set.finite_Iio N).subset Set.inter_subset_right).union
       ((Set.finite_Iio N).subset Set.inter_subset_right))
    have h2 := Set.ncard_union_le
      ((⋃ i ∈ Finset.range M, muellerPiece i) ∩ Set.Iio N)
      ({n : ℕ | n ≡ 0 [MOD 2 ^ M]} ∩ Set.Iio N)
    rw [ncard_biUnion_muellerPiece] at h2
    exact le_trans h1 h2
  have hsum_lo_R : (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (M + 1)) - (M : ℝ) ≤
      ((muellerSet ∩ Set.Iio N).ncard : ℝ) := by
    have h1 : (∑ i ∈ Finset.range M, ((N : ℝ) / (2 : ℝ) ^ (i + 2) - 1)) ≤
        ∑ i ∈ Finset.range M, ((muellerPiece i ∩ Set.Iio N).ncard : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hlt3 : 3 * 2 ^ i < 2 ^ (i + 2) := by
        have : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
        have : 0 < 2 ^ i := by positivity
        omega
      have hpiece := (ncard_modEq_Iio_bounds (2 ^ (i + 2)) (3 * 2 ^ i) N (by positivity) hlt3).1
      have hdiv := nat_div_real_lower N (2 ^ (i + 2)) (by positivity)
      have hpieceR : ((N / 2 ^ (i + 2) : ℕ) : ℝ) ≤ ((muellerPiece i ∩ Set.Iio N).ncard : ℝ) := by
        exact_mod_cast hpiece
      have hcast : ((2 ^ (i + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 2) := by push_cast; rfl
      rw [hcast] at hdiv
      exact le_trans hdiv hpieceR
    have h2 : ∑ i ∈ Finset.range M, ((N : ℝ) / (2 : ℝ) ^ (i + 2) - 1) =
        (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (M + 1)) - (M : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hfactor : ∑ i ∈ Finset.range M, (N : ℝ) / (2 : ℝ) ^ (i + 2) =
          (N : ℝ) * ∑ i ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (i + 2) := by
        rw [Finset.mul_sum]
        congr 1; ext i; ring
      rw [hfactor, geom_sum_mueller]
    have hcard_loR : (∑ i ∈ Finset.range M, ((muellerPiece i ∩ Set.Iio N).ncard : ℝ)) ≤
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hcard_lo
    linarith
  have hsum_hi_R : ((muellerSet ∩ Set.Iio N).ncard : ℝ) ≤
      (N : ℝ) * (1 / 2 + 1 / (2 : ℝ) ^ (M + 1)) + ((M : ℝ) + 1) := by
    have h1 : ∑ i ∈ Finset.range M, ((muellerPiece i ∩ Set.Iio N).ncard : ℝ) ≤
        ∑ i ∈ Finset.range M, ((N : ℝ) / (2 : ℝ) ^ (i + 2) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hlt3 : 3 * 2 ^ i < 2 ^ (i + 2) := by
        have : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
        have : 0 < 2 ^ i := by positivity
        omega
      have hpiece := (ncard_modEq_Iio_bounds (2 ^ (i + 2)) (3 * 2 ^ i) N (by positivity) hlt3).2
      have hdiv := nat_div_real_upper N (2 ^ (i + 2)) (by positivity)
      have hpieceR : ((muellerPiece i ∩ Set.Iio N).ncard : ℝ) ≤ ((N / 2 ^ (i + 2) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hpiece
      have hcast : ((2 ^ (i + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 2) := by push_cast; rfl
      rw [hcast] at hdiv
      linarith
    have h2 : ∑ i ∈ Finset.range M, ((N : ℝ) / (2 : ℝ) ^ (i + 2) + 1) =
        (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (M + 1)) + (M : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hfactor : ∑ i ∈ Finset.range M, (N : ℝ) / (2 : ℝ) ^ (i + 2) =
          (N : ℝ) * ∑ i ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (i + 2) := by
        rw [Finset.mul_sum]
        congr 1; ext i; ring
      rw [hfactor, geom_sum_mueller]
    have htail : (({n : ℕ | n ≡ 0 [MOD 2 ^ M]} ∩ Set.Iio N).ncard : ℝ) ≤
        (N : ℝ) / (2 : ℝ) ^ M + 1 := by
      have ht := (ncard_modEq_Iio_bounds (2 ^ M) 0 N (by positivity) (by positivity)).2
      have hdiv := nat_div_real_upper N (2 ^ M) (by positivity)
      have htR : (({n : ℕ | n ≡ 0 [MOD 2 ^ M]} ∩ Set.Iio N).ncard : ℝ) ≤ ((N / 2 ^ M : ℕ) : ℝ) + 1 := by
        exact_mod_cast ht
      have hcast : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by push_cast; rfl
      rw [hcast] at hdiv
      linarith
    have hcard_hiR : ((muellerSet ∩ Set.Iio N).ncard : ℝ) ≤
        (∑ i ∈ Finset.range M, ((muellerPiece i ∩ Set.Iio N).ncard : ℝ)) +
        (({n : ℕ | n ≡ 0 [MOD 2 ^ M]} ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hcard_hi
    have hpowM : (N : ℝ) / (2 : ℝ) ^ M = (N : ℝ) * (2 / (2 : ℝ) ^ (M + 1)) := by
      have h2p : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by ring
      rw [h2p]; field_simp
    have hcomb : (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (M + 1)) + (N : ℝ) * (2 / (2 : ℝ) ^ (M + 1)) =
        (N : ℝ) * (1 / 2 + 1 / (2 : ℝ) ^ (M + 1)) := by ring
    linarith
  rw [abs_lt]
  constructor
  · have hdiv_lo : 1 / 2 - 1 / (2 : ℝ) ^ (M + 1) - (M : ℝ) / (N : ℝ) ≤
        ((muellerSet ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have hmul : (1 / 2 - 1 / (2 : ℝ) ^ (M + 1) - (M : ℝ) / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * (1 / 2 - 1 / (2 : ℝ) ^ (M + 1)) - (M : ℝ) := by
        field_simp
      linarith
    have hMle : (M : ℝ) / (N : ℝ) ≤ ((M : ℝ) + 1) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
    linarith
  · have hdiv_hi : ((muellerSet ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤
        1 / 2 + 1 / (2 : ℝ) ^ (M + 1) + ((M : ℝ) + 1) / (N : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have hmul : (1 / 2 + 1 / (2 : ℝ) ^ (M + 1) + ((M : ℝ) + 1) / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * (1 / 2 + 1 / (2 : ℝ) ^ (M + 1)) + ((M : ℝ) + 1) := by
        field_simp
      linarith
    linarith

theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ HasDensity muellerSet (1 / 2) :=
  ⟨mueller_avoids, mueller_hasDensity⟩

/-! ### 3. Müller's upper bound: lower density ≤ 1/2 -/

private lemma card_avoids_pow_two_le (A : Set ℕ) (hA : AvoidsPowersOfTwo A) (k : ℕ) :
    2 * (A ∩ Set.Iio (2 ^ k)).ncard ≤ 2 ^ k + 1 := by
  classical
  let S := (Finset.range (2 ^ k)).filter (· ∈ A)
  have hS_eq : (A ∩ Set.Iio (2 ^ k)).ncard = S.card := by
    have hset : A ∩ Set.Iio (2 ^ k) = (S : Set ℕ) := by
      ext x; simp [S, and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [hS_eq]
  let I := Finset.Ioo 0 (2 ^ k)
  let S_pos := I.filter (· ∈ A)
  let S_neg := I.filter (· ∉ A)
  have hmap : S_pos.card ≤ S_neg.card := by
    refine Finset.card_le_card_of_injOn (fun x => 2 ^ k - x) ?_ ?_
    · intro x hx
      simp only [S_pos, S_neg, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
      refine ⟨⟨by omega, by omega⟩, fun hmem => ?_⟩
      have hsum : x + (2 ^ k - x) = 2 ^ k := by omega
      exact hA x hx.2 (2 ^ k - x) hmem k hsum
    · intro x hx y hy hxy
      dsimp only at hxy
      simp only [S_pos, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx hy
      omega
  have hpart : S_pos.card + S_neg.card = I.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not I I (· ∈ A))]
    congr 1
    ext x
    simp
    tauto
  have hIcard : I.card = 2 ^ k - 1 := by
    simp [I]
  have h2pos : 2 * S_pos.card ≤ 2 ^ k - 1 := by omega
  have hSsub : S ⊆ insert 0 S_pos := by
    intro x hx
    simp only [S, S_pos, I, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo] at hx ⊢
    by_cases hx0 : x = 0
    · left; exact hx0
    · right; exact ⟨⟨by omega, hx.1⟩, hx.2⟩
  have hScard : S.card ≤ S_pos.card + 1 := by
    have := Finset.card_le_card hSsub
    exact le_trans this (Finset.card_insert_le 0 S_pos)
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    lowerDensity A ≤ 1 / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [lowerDensity, Filter.liminf_eq]
  apply Real.sSup_le
  · rintro a ha
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    obtain ⟨N₀, hN₀⟩ := ha
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (1 / (2 * ε))
    let k := max (max N₀ k₁) 1
    have hkN₀ : N₀ ≤ 2 ^ k := by
      have h1 : N₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
      exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
    have ha_le : a ≤ partialDensity A (2 ^ k) := hN₀ (2 ^ k) hkN₀
    have hcard := card_avoids_pow_two_le A hA k
    have hcardR : 2 * ((A ∩ Set.Iio (2 ^ k)).ncard : ℝ) ≤ (2 : ℝ) ^ k + 1 := by
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [← hcast]
      exact_mod_cast hcard
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpd : partialDensity A (2 ^ k) ≤ 1 / 2 + 1 / (2 * (2 : ℝ) ^ k) := by
      rw [partialDensity_eq]
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [hcast, div_le_iff₀ hpow_pos]
      have hmul : (1 / 2 + 1 / (2 * (2 : ℝ) ^ k)) * (2 : ℝ) ^ k = ((2 : ℝ) ^ k + 1) / 2 := by
        field_simp
      linarith
    have htail : 1 / (2 * (2 : ℝ) ^ k) ≤ ε := by
      have hk1_le : k₁ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1_lt : (k₁ : ℝ) < (2 : ℝ) ^ k := by
        have hnat : k₁ < 2 ^ k := lt_of_le_of_lt hk1_le Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hgt : 1 / (2 * ε) < (2 : ℝ) ^ k := lt_trans hk₁ hk1_lt
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hgt
      linarith
    linarith
  · linarith

/-! ### 4. Main Erdős 1136 theorem (corollary of Müller's construction) -/

theorem erdos_1136 :
    ∃ A : Set ℕ, (1 / 3 : ℝ) < lowerDensity A ∧ AvoidsPowersOfTwo A := by
  refine ⟨muellerSet, ?_, mueller_avoids⟩
  have hlim : lowerDensity muellerSet = 1 / 2 := mueller_hasDensity.liminf_eq
  rw [hlim]
  norm_num

#print axioms erdos_1136.variants.multiples_of_three
#print axioms erdos_1136.variants.mueller
#print axioms erdos_1136.variants.upper_bound
#print axioms erdos_1136

end Erdos1136
