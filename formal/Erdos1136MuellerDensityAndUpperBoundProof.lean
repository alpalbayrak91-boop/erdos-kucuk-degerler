/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-
Standalone Lean 4 + Mathlib formal proof of Erdos Problem 1136:
- Erdos1136.erdos_1136.variants.upper_bound : A.lowerDensity <= 1 / 2 (Muller 2011)
- Erdos1136.erdos_1136.variants.mueller : AvoidsPowersOfTwo muellerSet /\ muellerSet.HasDensity (1 / 2)
- Erdos1136.erdos_1136 : existence of A with lowerDensity > 1 / 3 avoiding powers of 2
Definitions and theorem statements match google-deepmind/formal-conjectures verbatim:
  FormalConjecturesForMathlib/Data/Set/Density.lean
  FormalConjectures/ErdosProblems/1136.lean
-/

open Filter
open scoped Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos1136

/--
A set `A` of natural numbers has the property in the question if `a + b ≠ 2 ^ k` for all
`a, b ∈ A` (not necessarily distinct) and all `k ≥ 0`.
-/
def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- The set of all integers congruent to `3 * 2 ^ i [MOD 2 ^ (i + 2)]` for some `i ≥ 0`. -/
def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

/-- Helper: `(Set.univ ∩ Set.Iio b).ncard = b` for `b : ℕ`. -/
private lemma ncard_univ_inter_Iio (b : ℕ) :
    ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
  rw [Set.univ_inter]
  have h : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext x; simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

/-- Helper: `((A ∩ Set.univ) ∩ Set.Iio b).ncard` equals the cardinality of the filtered range. -/
private lemma ncard_inter_Iio_eq_filter_card (A : Set ℕ) [DecidablePred (· ∈ A)] (b : ℕ) :
    ((A ∩ Set.univ) ∩ Set.Iio b).ncard = ((Finset.range b).filter (· ∈ A)).card := by
  rw [Set.inter_univ]
  have h : A ∩ Set.Iio b = (((Finset.range b).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext x; simp [and_comm]
  rw [h, Set.ncard_coe_finset]

/--
Pairing bound on `Finset.range (2 ^ k)`: if `A` avoids sums equal to `2 ^ k`, then at most
`2 ^ (k - 1)` elements of `A` lie in `{0, 1, ..., 2 ^ k - 1}` for every `k ≥ 1`.
-/
private lemma card_filter_range_two_pow_le (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hA : AvoidsPowersOfTwo A) {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.range (2 ^ k)).filter (· ∈ A)).card ≤ 2 ^ (k - 1) := by
  set S := (Finset.range (2 ^ k)).filter (· ∈ A)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', pow_succ]
    ring
  have hmid : 2 ^ (k - 1) ∉ S := by
    intro hmem
    have hmemA : 2 ^ (k - 1) ∈ A := (Finset.mem_filter.mp hmem).2
    have hsum : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by omega
    exact hA _ hmemA _ hmemA k hsum
  set f : ℕ → ℕ := fun x => min x (2 ^ k - x)
  have hmaps : Set.MapsTo f (S.erase 0 : Set ℕ) (Finset.Ico 1 (2 ^ (k - 1)) : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_erase] at hx
    obtain ⟨hx0, hxS⟩ := hx
    have hxlt : x < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hxS).1
    have hxne : x ≠ 2 ^ (k - 1) := fun heq => hmid (heq ▸ hxS)
    rw [Finset.mem_coe, Finset.mem_Ico]
    constructor
    · exact le_min (by omega) (by omega)
    · by_cases hlt : x < 2 ^ (k - 1)
      · exact lt_of_le_of_lt (min_le_left _ _) hlt
      · have hgt : 2 ^ (k - 1) < x := by omega
        exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hinj : Set.InjOn f (S.erase 0 : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_erase] at hx hy
    have hxlt : x < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hx.2).1
    have hylt : y < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hy.2).1
    have hxA : x ∈ A := (Finset.mem_filter.mp hx.2).2
    have hyA : y ∈ A := (Finset.mem_filter.mp hy.2).2
    simp only [f] at hxy
    rcases le_total x (2 ^ k - x) with hxl | hxr <;> rcases le_total y (2 ^ k - y) with hyl | hyr
    · rw [min_eq_left hxl, min_eq_left hyl] at hxy; exact hxy
    · rw [min_eq_left hxl, min_eq_right hyr] at hxy
      exfalso; exact hA x hxA y hyA k (by omega)
    · rw [min_eq_right hxr, min_eq_left hyl] at hxy
      exfalso; exact hA x hxA y hyA k (by omega)
    · rw [min_eq_right hxr, min_eq_right hyr] at hxy; omega
  have hcard_erase : (S.erase 0).card ≤ (Finset.Ico 1 (2 ^ (k - 1))).card := by
    exact Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Ico] at hcard_erase
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hS : S.card ≤ (S.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ S
    · rw [Finset.card_erase_of_mem h0]; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  omega

/--
Along the subsequence `b = 2 ^ k` (`k ≥ 1`), the partial density of any set avoiding powers of 2
is at most `1 / 2`.
-/
private lemma partialDensity_two_pow_le_half (A : Set ℕ) (hA : AvoidsPowersOfTwo A)
    {k : ℕ} (hk : 1 ≤ k) :
    A.partialDensity Set.univ (2 ^ k) ≤ 1 / 2 := by
  classical
  unfold Set.partialDensity
  rw [ncard_inter_Iio_eq_filter_card, ncard_univ_inter_Iio]
  have hle : ((Finset.range (2 ^ k)).filter (· ∈ A)).card ≤ 2 ^ (k - 1) :=
    card_filter_range_two_pow_le A hA hk
  have hpow : ((2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have hk' : k = (k - 1) + 1 := by omega
    have hnat : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [hk', pow_succ]
      ring
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) := by positivity
  have hcast : (((Finset.range (2 ^ k)).filter (· ∈ A)).card : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) :=
    by exact_mod_cast hle
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/--
Muller also proved this is best possible, in that `A` with the property in the question has
lower density at most `1 / 2`.
-/
theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  apply Real.sSup_le
  · intro a ha
    change ∀ᶠ n in atTop, a ≤ A.partialDensity Set.univ n at ha
    rw [Filter.eventually_atTop] at ha
    obtain ⟨N, hN⟩ := ha
    set k := max 1 N
    have hk1 : 1 ≤ k := le_max_left 1 N
    have hNk : N ≤ 2 ^ k := le_trans (le_max_right 1 N) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact le_trans (hN (2 ^ k) hNk) (partialDensity_two_pow_le_half A hA hk1)
  · norm_num

/-! ### Part 2: Muller's construction avoids powers of 2 and has natural density `1 / 2` -/

/-- The `i`-th dyadic residue class `M i = {n | n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}`. -/
private def muellerLayer (i : ℕ) : Set ℕ :=
  {n | n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

private lemma muellerLayer_mod (i n : ℕ) (hn : n ∈ muellerLayer i) :
    n % 2 ^ (i + 2) = 3 * 2 ^ i := by
  change n % 2 ^ (i + 2) = (3 * 2 ^ i) % 2 ^ (i + 2) at hn
  have hlt : 3 * 2 ^ i < 2 ^ (i + 2) := by
    have : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
    have : 0 < 2 ^ i := Nat.two_pow_pos i
    omega
  rw [Nat.mod_eq_of_lt hlt] at hn
  exact hn

private lemma muellerLayer_ge (i n : ℕ) (hn : n ∈ muellerLayer i) :
    3 * 2 ^ i ≤ n := by
  have h := muellerLayer_mod i n hn
  have hle : n % 2 ^ (i + 2) ≤ n := Nat.mod_le n _
  omega

private lemma muellerLayer_two_pow_dvd (i n : ℕ) (hn : n ∈ muellerLayer i) :
    2 ^ i ∣ n := by
  have h := muellerLayer_mod i n hn
  have hdiv : n = 2 ^ (i + 2) * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := by
    have := Nat.div_add_mod n (2 ^ (i + 2))
    omega
  rw [hdiv]
  refine dvd_add ?_ ⟨3, by ring⟩
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _

private lemma muellerLayer_not_two_pow_succ_dvd (i n : ℕ) (hn : n ∈ muellerLayer i) :
    ¬ 2 ^ (i + 1) ∣ n := by
  intro hdvd
  have h := muellerLayer_mod i n hn
  have hdiv : n = 2 ^ (i + 2) * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := by
    have := Nat.div_add_mod n (2 ^ (i + 2))
    omega
  have h1 : 2 ^ (i + 1) ∣ 2 ^ (i + 2) * (n / 2 ^ (i + 2)) :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
  rw [hdiv] at hdvd
  have h2 : 2 ^ (i + 1) ∣ 3 * 2 ^ i := (Nat.dvd_add_right h1).mp hdvd
  obtain ⟨c, hc⟩ := h2
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  rw [hpow] at hc
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have h3 : 3 = 2 * c := by
    have : 3 * 2 ^ i = (2 * c) * 2 ^ i := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos this
  omega

private lemma muellerLayer_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (muellerLayer i) (muellerLayer j) := by
  rw [Set.disjoint_left]
  intro n hni hnj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hdvd : 2 ^ (i + 1) ∣ n :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (muellerLayer_two_pow_dvd j n hnj)
    exact muellerLayer_not_two_pow_succ_dvd i n hni hdvd
  · have hdvd : 2 ^ (j + 1) ∣ n :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (muellerLayer_two_pow_dvd i n hni)
    exact muellerLayer_not_two_pow_succ_dvd j n hnj hdvd

/-- Core arithmetic proof that `muellerSet` avoids all sums equal to a power of 2. -/
private lemma avoidsPowersOfTwo_muellerSet : AvoidsPowersOfTwo muellerSet := by
  intro a ha b hb k hab
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  change a ∈ muellerLayer i at hi
  change b ∈ muellerLayer j at hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · -- Case `i < j`: `2^(i+1) ∣ b` and `¬ 2^(i+1) ∣ a`, so `¬ 2^(i+1) ∣ a + b`, forcing `k ≤ i`.
    have hbdvd : 2 ^ (i + 1) ∣ b :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (muellerLayer_two_pow_dvd j b hj)
    have hnot : ¬ 2 ^ (i + 1) ∣ a + b := by
      intro hd
      exact muellerLayer_not_two_pow_succ_dvd i a hi ((Nat.dvd_add_left hbdvd).mp hd)
    have hklt : k < i + 1 := by
      by_contra hge
      push Not at hge
      apply hnot
      rw [hab]
      exact Nat.pow_dvd_pow 2 hge
    have hkle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hage : 3 * 2 ^ i ≤ a := muellerLayer_ge i a hi
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    omega
  · -- Case `i = j`: `(a + b) % 2^(i+2) = 2^(i+1)`, so `¬ 2^(i+2) ∣ a + b`, forcing `k ≤ i + 1`.
    have hmoda := muellerLayer_mod i a hi
    have hmodb := muellerLayer_mod i b hj
    have ha_eq : a = 2 ^ (i + 2) * (a / 2 ^ (i + 2)) + 3 * 2 ^ i := by
      have := Nat.div_add_mod a (2 ^ (i + 2)); omega
    have hb_eq : b = 2 ^ (i + 2) * (b / 2 ^ (i + 2)) + 3 * 2 ^ i := by
      have := Nat.div_add_mod b (2 ^ (i + 2)); omega
    have hpow2 : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
    have hpow1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    have hnot : ¬ 2 ^ (i + 2) ∣ a + b := by
      intro hd
      have hsum : a + b = 2 ^ (i + 2) * (a / 2 ^ (i + 2) + b / 2 ^ (i + 2) + 1) + 2 ^ (i + 1) := by
        conv_lhs => rw [ha_eq, hb_eq]
        rw [hpow2, hpow1]
        ring
      rw [hsum] at hd
      have h1 : 2 ^ (i + 2) ∣ 2 ^ (i + 2) * (a / 2 ^ (i + 2) + b / 2 ^ (i + 2) + 1) :=
        dvd_mul_right _ _
      have h2 : 2 ^ (i + 2) ∣ 2 ^ (i + 1) := (Nat.dvd_add_right h1).mp hd
      have hle : 2 ^ (i + 2) ≤ 2 ^ (i + 1) := Nat.le_of_dvd (Nat.two_pow_pos _) h2
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      omega
    have hklt : k < i + 2 := by
      by_contra hge
      push Not at hge
      apply hnot
      rw [hab]
      exact Nat.pow_dvd_pow 2 hge
    have hkle : 2 ^ k ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hage : 3 * 2 ^ i ≤ a := muellerLayer_ge i a hi
    have hbge : 3 * 2 ^ i ≤ b := muellerLayer_ge i b hj
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    omega
  · -- Case `j < i`: symmetric to `i < j`.
    have hadvd : 2 ^ (j + 1) ∣ a :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (muellerLayer_two_pow_dvd i a hi)
    have hnot : ¬ 2 ^ (j + 1) ∣ a + b := by
      intro hd
      exact muellerLayer_not_two_pow_succ_dvd j b hj ((Nat.dvd_add_right hadvd).mp hd)
    have hklt : k < j + 1 := by
      by_contra hge
      push Not at hge
      apply hnot
      rw [hab]
      exact Nat.pow_dvd_pow 2 hge
    have hkle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbge : 3 * 2 ^ j ≤ b := muellerLayer_ge j b hj
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    omega

/-- Counting elements in a single residue class `n % m = r` (`r < m`) inside `Finset.range b`. -/
private lemma card_filter_mod_bounds (b m r : ℕ) (hm : 0 < m) (hr : r < m) :
    b / m ≤ ((Finset.range b).filter (fun n => n % m = r)).card ∧
    ((Finset.range b).filter (fun n => n % m = r)).card ≤ b / m + 1 := by
  set F := (Finset.range b).filter (fun n => n % m = r)
  constructor
  · -- Lower bound: `q ↦ m * q + r` injects `Finset.range (b / m)` into `F`.
    have hmaps : Set.MapsTo (fun q => m * q + r) (Finset.range (b / m) : Set ℕ) (F : Set ℕ) := by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_range] at hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : m * (q + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hq)
        have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
        have h3 : m * q + r < m * (q + 1) := by rw [Nat.mul_succ]; omega
        linarith
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hinj : Set.InjOn (fun q => m * q + r) (Finset.range (b / m) : Set ℕ) := by
      intro q₁ _ q₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  · -- Upper bound: `n ↦ n / m` injects `F` into `Finset.range (b / m + 1)`.
    have hmaps : Set.MapsTo (fun n => n / m) (F : Set ℕ) (Finset.range (b / m + 1) : Set ℕ) := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le)
    have hinj : Set.InjOn (fun n => n / m) (F : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have h1 := Nat.div_add_mod n₁ m
      have h2 := Nat.div_add_mod n₂ m
      dsimp only at h
      rw [← h1, ← h2, h, hn₁.2, hn₂.2]
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

/-- Counting multiples of `m` (`0 < m`) inside `Finset.range b`: at most `b / m + 1`. -/
private lemma card_filter_dvd_le (b m : ℕ) (hm : 0 < m) :
    ((Finset.range b).filter (fun n => m ∣ n)).card ≤ b / m + 1 := by
  have h := (card_filter_mod_bounds b m 0 hm hm).2
  convert h using 2
  ext n
  simp [Nat.dvd_iff_mod_eq_zero]

/-- Finite geometric sum identity: `∑ i ∈ range K, (1 / 2 ^ (i + 2) : ℝ) = 1 / 2 - 1 / (2 * 2 ^ K)`. -/
private lemma sum_inv_two_pow_add_two (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ) = 1 / 2 - 1 / (2 * (2 ^ K : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : (2 ^ K : ℝ) ≠ 0 := by positivity
    have hpow1 : (2 ^ (K + 1) : ℝ) = 2 * (2 ^ K : ℝ) := by rw [pow_succ]; ring
    have hpow2 : (2 ^ (K + 2) : ℝ) = 4 * (2 ^ K : ℝ) := by rw [pow_add]; ring
    rw [hpow1, hpow2]
    field_simp
    ring

/-- Exact upper and lower bounds on `((Finset.range b).filter (· ∈ muellerSet)).card` for every `K`. -/
private lemma muellerSet_filter_card_bounds [DecidablePred (· ∈ muellerSet)] (K b : ℕ) :
    (∑ i ∈ Finset.range K, b / 2 ^ (i + 2)) ≤
      ((Finset.range b).filter (fun n => n ∈ muellerSet)).card ∧
    ((Finset.range b).filter (fun n => n ∈ muellerSet)).card ≤
      (∑ i ∈ Finset.range K, (b / 2 ^ (i + 2) + 1)) + (b / 2 ^ K + 1) := by
  classical
  set S := (Finset.range b).filter (fun n => n ∈ muellerSet)
  set L : ℕ → Finset ℕ := fun i => (Finset.range b).filter (fun n => n ∈ muellerLayer i)
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) L := by
    intro i _ j _ hij
    change Disjoint (L i) (L j)
    rw [Finset.disjoint_left]
    intro n hni hnj
    exact Set.disjoint_left.mp (muellerLayer_disjoint hij)
      (Finset.mem_filter.mp hni).2 (Finset.mem_filter.mp hnj).2
  have hbi_sub : (Finset.range K).biUnion L ⊆ S := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    obtain ⟨i, _, hni⟩ := hn
    rw [Finset.mem_filter] at hni ⊢
    exact ⟨hni.1, ⟨i, hni.2⟩⟩
  have hlayer_bounds : ∀ i, b / 2 ^ (i + 2) ≤ (L i).card ∧ (L i).card ≤ b / 2 ^ (i + 2) + 1 := by
    intro i
    have hm : 0 < 2 ^ (i + 2) := Nat.two_pow_pos _
    have hr : 3 * 2 ^ i < 2 ^ (i + 2) := by
      have : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
      have : 0 < 2 ^ i := Nat.two_pow_pos i
      omega
    have heq : L i = (Finset.range b).filter (fun n => n % 2 ^ (i + 2) = 3 * 2 ^ i) := by
      ext n
      simp only [L, Finset.mem_filter, muellerLayer, Set.mem_ofPred_eq, Nat.ModEq,
        Nat.mod_eq_of_lt hr]
    rw [heq]
    exact card_filter_mod_bounds b (2 ^ (i + 2)) (3 * 2 ^ i) hm hr
  constructor
  · calc ∑ i ∈ Finset.range K, b / 2 ^ (i + 2)
        ≤ ∑ i ∈ Finset.range K, (L i).card := Finset.sum_le_sum (fun i _ => (hlayer_bounds i).1)
      _ = ((Finset.range K).biUnion L).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hbi_sub
  · set T := (Finset.range b).filter (fun n => 2 ^ K ∣ n)
    have hcover : S ⊆ (Finset.range K).biUnion L ∪ T := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hn_range, i, hi⟩ := hn
      rw [Finset.mem_union]
      by_cases hiK : i < K
      · left
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiK, Finset.mem_filter.mpr ⟨hn_range, hi⟩⟩
      · right
        rw [Finset.mem_filter]
        exact ⟨hn_range, dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (muellerLayer_two_pow_dvd i n hi)⟩
    calc S.card
        ≤ ((Finset.range K).biUnion L ∪ T).card := Finset.card_le_card hcover
      _ ≤ ((Finset.range K).biUnion L).card + T.card := Finset.card_union_le _ _
      _ = (∑ i ∈ Finset.range K, (L i).card) + T.card := by rw [Finset.card_biUnion hdisj]
      _ ≤ (∑ i ∈ Finset.range K, (b / 2 ^ (i + 2) + 1)) + (b / 2 ^ K + 1) :=
          Nat.add_le_add (Finset.sum_le_sum (fun i _ => (hlayer_bounds i).2))
            (card_filter_dvd_le b (2 ^ K) (Nat.two_pow_pos K))

/-- Real-valued density squeeze for `muellerSet.partialDensity Set.univ b`. -/
private lemma muellerSet_partialDensity_bounds (K b : ℕ) (hb : 0 < b) :
    1 / 2 - 1 / (2 * (2 ^ K : ℝ)) - (K : ℝ) / (b : ℝ) ≤
      muellerSet.partialDensity Set.univ b ∧
    muellerSet.partialDensity Set.univ b ≤
      1 / 2 + 1 / (2 * (2 ^ K : ℝ)) + ((K + 1 : ℕ) : ℝ) / (b : ℝ) := by
  classical
  unfold Set.partialDensity
  rw [ncard_inter_Iio_eq_filter_card, ncard_univ_inter_Iio]
  obtain ⟨hlo, hhi⟩ := muellerSet_filter_card_bounds K b
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv_ge : ∀ m : ℕ, 0 < m → (b : ℝ) / (m : ℝ) - 1 ≤ ((b / m : ℕ) : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnat : b < m * (b / m + 1) := by
      have h1 := Nat.div_add_mod b m
      have h2 := Nat.mod_lt b hm
      rw [Nat.mul_succ]; omega
    have hreal : (b : ℝ) < (m : ℝ) * (((b / m : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv : (b : ℝ) / (m : ℝ) < ((b / m : ℕ) : ℝ) + 1 := (div_lt_iff₀ hm_pos).mpr (by linarith)
    linarith
  have hdiv_le : ∀ m : ℕ, 0 < m → ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnat : m * (b / m) ≤ b := Nat.mul_div_le b m
    have hreal : (m : ℝ) * ((b / m : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
    exact (le_div_iff₀ hm_pos).mpr (by linarith)
  constructor
  · have hlo_r : (∑ i ∈ Finset.range K, ((b / 2 ^ (i + 2) : ℕ) : ℝ)) ≤
        (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ) := by
      exact_mod_cast hlo
    have hsum_ge : ∑ i ∈ Finset.range K, ((b : ℝ) / (2 ^ (i + 2) : ℝ) - 1) ≤
        ∑ i ∈ Finset.range K, ((b / 2 ^ (i + 2) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 := hdiv_ge (2 ^ (i + 2)) (Nat.two_pow_pos _)
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h1
      exact h1
    have hsum_eval : ∑ i ∈ Finset.range K, ((b : ℝ) / (2 ^ (i + 2) : ℝ) - 1) =
        (b : ℝ) * (1 / 2 - 1 / (2 * (2 ^ K : ℝ))) - (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hmul : ∑ i ∈ Finset.range K, (b : ℝ) / (2 ^ (i + 2) : ℝ) =
          (b : ℝ) * ∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hmul, sum_inv_two_pow_add_two]
    have hcard_ge : (b : ℝ) * (1 / 2 - 1 / (2 * (2 ^ K : ℝ))) - (K : ℝ) ≤
        (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ) := by
      linarith
    rw [le_div_iff₀ hb_pos]
    have hrew : (1 / 2 - 1 / (2 * (2 ^ K : ℝ)) - (K : ℝ) / (b : ℝ)) * (b : ℝ) =
        (b : ℝ) * (1 / 2 - 1 / (2 * (2 ^ K : ℝ))) - (K : ℝ) := by
      field_simp
    linarith
  · have hhi_r : (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ) ≤
        (∑ i ∈ Finset.range K, (((b / 2 ^ (i + 2) : ℕ) : ℝ) + 1)) +
          (((b / 2 ^ K : ℕ) : ℝ) + 1) := by
      exact_mod_cast hhi
    have hsum_le : ∑ i ∈ Finset.range K, (((b / 2 ^ (i + 2) : ℕ) : ℝ) + 1) ≤
        ∑ i ∈ Finset.range K, ((b : ℝ) / (2 ^ (i + 2) : ℝ) + 1) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 := hdiv_le (2 ^ (i + 2)) (Nat.two_pow_pos _)
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h1
      linarith
    have htail_le : ((b / 2 ^ K : ℕ) : ℝ) + 1 ≤ (b : ℝ) / (2 ^ K : ℝ) + 1 := by
      have h1 := hdiv_le (2 ^ K) (Nat.two_pow_pos K)
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h1
      linarith
    have hsum_eval : ∑ i ∈ Finset.range K, ((b : ℝ) / (2 ^ (i + 2) : ℝ) + 1) =
        (b : ℝ) * (1 / 2 - 1 / (2 * (2 ^ K : ℝ))) + (K : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hmul : ∑ i ∈ Finset.range K, (b : ℝ) / (2 ^ (i + 2) : ℝ) =
          (b : ℝ) * ∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hmul, sum_inv_two_pow_add_two]
    have hcomb : (b : ℝ) * (1 / 2 - 1 / (2 * (2 ^ K : ℝ))) + (b : ℝ) / (2 ^ K : ℝ) =
        (b : ℝ) * (1 / 2 + 1 / (2 * (2 ^ K : ℝ))) := by
      have hpos : (2 ^ K : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hcard_le : (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ) ≤
        (b : ℝ) * (1 / 2 + 1 / (2 * (2 ^ K : ℝ))) + ((K + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [div_le_iff₀ hb_pos]
    have hrew : (1 / 2 + 1 / (2 * (2 ^ K : ℝ)) + ((K + 1 : ℕ) : ℝ) / (b : ℝ)) * (b : ℝ) =
        (b : ℝ) * (1 / 2 + 1 / (2 * (2 ^ K : ℝ))) + ((K + 1 : ℕ) : ℝ) := by
      field_simp
    linarith

/-- `muellerSet` has exact natural density `1 / 2`. -/
private lemma hasDensity_muellerSet : muellerSet.HasDensity (1 / 2) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK_bound : 1 / (2 * (2 ^ K : ℝ)) < ε / 2 := by
    have hpow_gt : (K : ℝ) < (2 ^ K : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have h2K : 1 / ε < (2 ^ K : ℝ) := lt_trans hK hpow_gt
    have h2K_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 < (2 ^ K : ℝ) * ε := (div_lt_iff₀ hε).mp h2K
    linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (((K + 1 : ℕ) : ℝ) / (ε / 2))
  refine ⟨max 1 B, fun b hb => ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 B) hb)
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hB_le : (B : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans (le_max_right 1 B) hb
  have hB_bound : ((K + 1 : ℕ) : ℝ) / (b : ℝ) < ε / 2 := by
    have h1 : ((K + 1 : ℕ) : ℝ) / (ε / 2) < (b : ℝ) := lt_of_lt_of_le hB hB_le
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ hb_pos_r]
    linarith
  have hK_le_b : (K : ℝ) / (b : ℝ) < ε / 2 := by
    have h1 : (K : ℝ) / (b : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (b : ℝ) := by
      apply div_le_div_of_nonneg_right _ hb_pos_r.le
      push_cast; linarith
    exact lt_of_le_of_lt h1 hB_bound
  obtain ⟨hlo, hhi⟩ := muellerSet_partialDensity_bounds K b hb_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/--
Muller [Mu11] settled this question in the affirmative: in fact one can take `A` to be
the set of all integers congruent to `3 * 2 ^ i [MOD 2 ^ (i + 2)]` for any `i ≥ 0`, which has
density `1 / 2`.
-/
theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) :=
  ⟨avoidsPowersOfTwo_muellerSet, hasDensity_muellerSet⟩

/--
Direct corollary: `erdos_1136` holds with `A = muellerSet` (lower density `1 / 2 > 1 / 3`).
-/
theorem erdos_1136 :
    ∃ A : Set ℕ, (1 / 3 : ℝ) < A.lowerDensity ∧ AvoidsPowersOfTwo A := by
  refine ⟨muellerSet, ?_, avoidsPowersOfTwo_muellerSet⟩
  have hlim : muellerSet.lowerDensity = 1 / 2 :=
    Filter.Tendsto.liminf_eq hasDensity_muellerSet
  rw [hlim]
  norm_num

end Erdos1136
