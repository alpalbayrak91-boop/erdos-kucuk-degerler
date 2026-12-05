import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Denumerable
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproof of Universal Equidistribution of `x * (3 / 2)^n` for Transcendental `x`

Self-contained Lean 4 + Mathlib proof of the upstream `@[category research solved, AMS 11]`
theorem `Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow` from
`google-deepmind/formal-conjectures`:
- `FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`
  (blob SHA `1c289d7d50768ee0d542b705885890d619624845`)
- `FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`
  (blob SHA `20edad5abd86b0a5cfc839b066a3cbaa1db8fee5`)

## What IS proved
We prove unconditionally (universally, without `decide` or `native_decide`) that it is NOT
true that `x * (3 / 2 : ℝ) ^ n` is equidistributed modulo `1` for every transcendental `x : ℝ`.
Specifically, we construct an explicit Cantor-set family `cantorPoint : (ℕ → Bool) → ℝ` via
nested closed intervals `[k_j / L^j, (k_j + 1/10) / L^j]` with `L = (3 / 2 : ℝ) ^ 8`, prove:
1. `cantorPoint` is injective, hence its range is uncountable while `{x : ℝ | IsAlgebraic ℚ x}`
   is countable, yielding a transcendental `x = cantorPoint b`;
2. for every `j : ℕ`, `Int.fract (x * (3 / 2 : ℝ) ^ (8 * j)) ∈ Set.Icc 0 (1 / 10)`;
3. therefore along `n = 8 * m` (`m ≥ 1`) the empirical hitting frequency in `[0, 1 / 10]` is
   at least `1 / 8 > 1 / 10`, contradicting `IsEquidistributedModuloOne`.

## What is NOT proved
This file does NOT resolve the open conjecture `isEquidistributedModuloOne_three_halves_pow`
(whether `(3 / 2 : ℝ) ^ n` itself is equidistributed modulo `1`), nor does it prove
Koksma's metric theorem (almost-everywhere equidistribution) or Hausdorff dimension `1`.
-/

open scoped Classical Topology Polynomial

/-- Upstream definition verbatim from
`FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`. -/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/-- Upstream definition verbatim from
`FormalConjecturesForMathlib/Analysis/Equidistribution/ModOne.lean`. -/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

namespace Equidistribution

private noncomputable abbrev lam8 : ℝ := (3 / 2 : ℝ) ^ 8

private lemma lam8_pos : (0 : ℝ) < lam8 := by
  unfold lam8; positivity

private lemma lam8_gap : (2 : ℝ) + 1 / 10 ≤ (1 / 10 : ℝ) * lam8 := by
  unfold lam8; norm_num

/-- Recursive integer anchor `k_j` for the nested Cantor interval
`[k_j / lam8^j, (k_j + 1/10) / lam8^j]` determined by a binary branch `b : ℕ → Bool`. -/
private noncomputable def cantorAnchor (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.ceil ((cantorAnchor b j : ℝ) * lam8) + if b j then 1 else 0

private noncomputable def leftEnd (b : ℕ → Bool) (j : ℕ) : ℝ :=
  (cantorAnchor b j : ℝ) / lam8 ^ j

private noncomputable def rightEnd (b : ℕ → Bool) (j : ℕ) : ℝ :=
  ((cantorAnchor b j : ℝ) + 1 / 10) / lam8 ^ j

private lemma leftEnd_le_rightEnd (b : ℕ → Bool) (j : ℕ) :
    leftEnd b j ≤ rightEnd b j := by
  unfold leftEnd rightEnd
  apply div_le_div_of_nonneg_right _ (pow_pos lam8_pos j).le
  linarith

private lemma leftEnd_step (b : ℕ → Bool) (j : ℕ) :
    leftEnd b j ≤ leftEnd b (j + 1) := by
  dsimp only [leftEnd]
  rw [cantorAnchor]
  have hpow : (0 : ℝ) < lam8 ^ j := pow_pos lam8_pos j
  have hpow1 : (0 : ℝ) < lam8 ^ (j + 1) := pow_pos lam8_pos (j + 1)
  rw [div_le_div_iff₀ hpow hpow1, pow_succ]
  have hceil : (cantorAnchor b j : ℝ) * lam8 ≤ (Nat.ceil ((cantorAnchor b j : ℝ) * lam8) : ℝ) :=
    Nat.le_ceil _
  have hsum : (cantorAnchor b j : ℝ) * lam8 ≤
      ((Nat.ceil ((cantorAnchor b j : ℝ) * lam8) + if b j then 1 else 0 : ℕ) : ℝ) := by
    cases b j <;> simp <;> linarith
  nlinarith

private lemma rightEnd_step (b : ℕ → Bool) (j : ℕ) :
    rightEnd b (j + 1) ≤ rightEnd b j := by
  dsimp only [rightEnd]
  rw [cantorAnchor]
  have hpow : (0 : ℝ) < lam8 ^ j := pow_pos lam8_pos j
  have hpow1 : (0 : ℝ) < lam8 ^ (j + 1) := pow_pos lam8_pos (j + 1)
  rw [div_le_div_iff₀ hpow1 hpow, pow_succ]
  have hnonneg : (0 : ℝ) ≤ (cantorAnchor b j : ℝ) * lam8 := by positivity
  have hceil_lt : (Nat.ceil ((cantorAnchor b j : ℝ) * lam8) : ℝ) <
      (cantorAnchor b j : ℝ) * lam8 + 1 := Nat.ceil_lt_add_one hnonneg
  have hgap : (2 : ℝ) + 1 / 10 ≤ (1 / 10 : ℝ) * lam8 := lam8_gap
  have hnum : ((Nat.ceil ((cantorAnchor b j : ℝ) * lam8) + if b j then 1 else 0 : ℕ) : ℝ) + 1 / 10 ≤
      ((cantorAnchor b j : ℝ) + 1 / 10) * lam8 := by
    calc ((Nat.ceil ((cantorAnchor b j : ℝ) * lam8) + if b j then 1 else 0 : ℕ) : ℝ) + 1 / 10
        ≤ (Nat.ceil ((cantorAnchor b j : ℝ) * lam8) : ℝ) + 1 + 1 / 10 := by
          cases b j <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero, Nat.cast_one] <;>
            linarith
      _ ≤ ((cantorAnchor b j : ℝ) * lam8 + 1) + 1 + 1 / 10 := add_le_add (add_le_add hceil_lt.le le_rfl) le_rfl
      _ = (cantorAnchor b j : ℝ) * lam8 + (2 + 1 / 10) := by ring
      _ ≤ (cantorAnchor b j : ℝ) * lam8 + (1 / 10) * lam8 := by linarith [hgap]
      _ = ((cantorAnchor b j : ℝ) + 1 / 10) * lam8 := by ring
  have hmul : (((Nat.ceil ((cantorAnchor b j : ℝ) * lam8) + if b j then 1 else 0 : ℕ) : ℝ) + 1 / 10)
      * lam8 ^ j ≤ (((cantorAnchor b j : ℝ) + 1 / 10) * lam8) * lam8 ^ j :=
    mul_le_mul_of_nonneg_right hnum hpow.le
  linarith

private lemma leftEnd_mono (b : ℕ → Bool) : Monotone (leftEnd b) :=
  monotone_nat_of_le_succ (leftEnd_step b)

private lemma rightEnd_anti (b : ℕ → Bool) : Antitone (rightEnd b) :=
  antitone_nat_of_succ_le (rightEnd_step b)

private lemma leftEnd_le_rightEnd_any (b : ℕ → Bool) (i j : ℕ) :
    leftEnd b i ≤ rightEnd b j := by
  rcases le_total i j with hij | hji
  · exact (leftEnd_mono b hij).trans (leftEnd_le_rightEnd b j)
  · exact (leftEnd_le_rightEnd b i).trans (rightEnd_anti b hji)

/-- The unique point in the intersection of the nested intervals for branch `b`. -/
private noncomputable def cantorPoint (b : ℕ → Bool) : ℝ :=
  ⨆ j : ℕ, leftEnd b j

private lemma leftEnd_le_cantorPoint (b : ℕ → Bool) (j : ℕ) :
    leftEnd b j ≤ cantorPoint b := by
  refine le_ciSup ?_ j
  exact ⟨rightEnd b 0, by rintro _ ⟨i, rfl⟩; exact leftEnd_le_rightEnd_any b i 0⟩

private lemma cantorPoint_le_rightEnd (b : ℕ → Bool) (j : ℕ) :
    cantorPoint b ≤ rightEnd b j :=
  ciSup_le fun i => leftEnd_le_rightEnd_any b i j

private lemma cantorAnchor_eq_of_eq_lt {b₁ b₂ : ℕ → Bool} {j : ℕ}
    (h : ∀ i < j, b₁ i = b₂ i) : cantorAnchor b₁ j = cantorAnchor b₂ j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    have hn : cantorAnchor b₁ n = cantorAnchor b₂ n :=
      ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hb : b₁ n = b₂ n := h n (Nat.lt_succ_self n)
    simp only [cantorAnchor, hn, hb]

private lemma cantorPoint_injective : Function.Injective cantorPoint := by
  intro b₁ b₂ heq
  by_contra hne
  have hex : ∃ n, b₁ n ≠ b₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let j := Nat.find hex
  have hj_ne : b₁ j ≠ b₂ j := Nat.find_spec hex
  have hj_eq : ∀ i < j, b₁ i = b₂ i := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi h
  have hanch : cantorAnchor b₁ j = cantorAnchor b₂ j := cantorAnchor_eq_of_eq_lt hj_eq
  have hlt_of_false_true : ∀ (u v : ℕ → Bool), cantorAnchor u j = cantorAnchor v j →
      u j = false → v j = true → cantorPoint u < cantorPoint v := by
    intro u v ha hu hv
    have h1 : cantorPoint u ≤ rightEnd u (j + 1) := cantorPoint_le_rightEnd u (j + 1)
    have h2 : leftEnd v (j + 1) ≤ cantorPoint v := leftEnd_le_cantorPoint v (j + 1)
    have h3 : rightEnd u (j + 1) < leftEnd v (j + 1) := by
      dsimp only [rightEnd, leftEnd]
      rw [cantorAnchor, cantorAnchor, ha, hu, hv]
      have hpow : (0 : ℝ) < lam8 ^ (j + 1) := pow_pos lam8_pos (j + 1)
      apply div_lt_div_of_pos_right _ hpow
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      linarith
    linarith
  cases hb1 : b₁ j <;> cases hb2 : b₂ j
  · exact hj_ne (hb1.trans hb2.symm)
  · exact (hlt_of_false_true b₁ b₂ hanch hb1 hb2).ne heq
  · exact (hlt_of_false_true b₂ b₁ hanch.symm hb2 hb1).ne heq.symm
  · exact hj_ne (hb1.trans hb2.symm)

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have hnn := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at hnn

private lemma countable_rat_poly : Countable ℚ[X] :=
  Function.Injective.countable
    (f := fun p : ℚ[X] => (⟨p.support, p.coeff, fun _ => Polynomial.mem_support_iff⟩ : ℕ →₀ ℚ))
    (fun _ _ h => AddMonoidAlgebra.ext (Finsupp.ext fun n => congrFun (congrArg DFunLike.coe h) n))

private lemma countable_isAlgebraic_rat : ({x : ℝ | IsAlgebraic ℚ x}).Countable := by
  have : Countable ℚ[X] := countable_rat_poly
  have hsub : {x : ℝ | IsAlgebraic ℚ x} ⊆
      ⋃ p : ℚ[X], if p = 0 then (∅ : Set ℝ) else ↑(p.aroots ℝ).toFinset := by
    intro x ⟨p, hp0, hpx⟩
    refine Set.mem_iUnion.2 ⟨p, ?_⟩
    simp only [hp0, ↓reduceIte]
    have hmap : p.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).2 hp0
    simp [Polynomial.mem_roots hmap, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, hpx]
  refine (Set.countable_iUnion fun p : ℚ[X] => ?_).mono hsub
  split_ifs
  · exact Set.countable_empty
  · exact (p.aroots ℝ).toFinset.countable_toSet

private lemma exists_transcendental_cantorPoint :
    ∃ b : ℕ → Bool, Transcendental ℚ (cantorPoint b) := by
  by_contra h
  push Not at h
  have hsub : Set.range cantorPoint ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    rintro _ ⟨b, rfl⟩
    exact not_not.1 (h b)
  have hcr : (Set.range cantorPoint).Countable := countable_isAlgebraic_rat.mono hsub
  have : Countable (Set.range cantorPoint) := hcr.to_subtype
  have hc : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun b => (⟨cantorPoint b, ⟨b, rfl⟩⟩ : Set.range cantorPoint))
      (fun b₁ b₂ heq => cantorPoint_injective (congrArg Subtype.val heq))
  exact not_countable_nat_to_bool hc

private lemma fract_cantorPoint_mul_pow_mem (b : ℕ → Bool) (j : ℕ) :
    Int.fract (cantorPoint b * (3 / 2 : ℝ) ^ (8 * j)) ∈ Set.Icc (0 : ℝ) (1 / 10) := by
  have hpow_eq : (3 / 2 : ℝ) ^ (8 * j) = lam8 ^ j := by
    unfold lam8; rw [pow_mul]
  rw [hpow_eq]
  have hpow : (0 : ℝ) < lam8 ^ j := pow_pos lam8_pos j
  have hL : (cantorAnchor b j : ℝ) ≤ cantorPoint b * lam8 ^ j := by
    have h := leftEnd_le_cantorPoint b j
    unfold leftEnd at h
    exact (div_le_iff₀ hpow).1 h
  have hR : cantorPoint b * lam8 ^ j ≤ (cantorAnchor b j : ℝ) + 1 / 10 := by
    have h := cantorPoint_le_rightEnd b j
    unfold rightEnd at h
    exact (le_div_iff₀ hpow).1 h
  have hfloor : ⌊cantorPoint b * lam8 ^ j⌋ = (cantorAnchor b j : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    refine ⟨hL, hR.trans_lt ?_⟩
    norm_num
  unfold Int.fract
  rw [hfloor, Int.cast_natCast]
  exact ⟨by linarith, by linarith⟩

private lemma not_isEquidistributedModuloOne_cantorPoint (b : ℕ → Bool) :
    ¬ IsEquidistributedModuloOne (fun n ↦ cantorPoint b * (3 / 2 : ℝ) ^ n) := by
  intro heq
  have htend := heq 0 (1 / 10) (by norm_num) (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hlim : ((1 / 10 : ℝ) - 0) / (1 - 0) = 1 / 10 := by norm_num
  rw [hlim] at htend
  have hmul : Filter.Tendsto (fun m : ℕ => 8 * m) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    exact ⟨N, fun m hm => by omega⟩
  have hsub := htend.comp hmul
  have hge : ∀ᶠ m : ℕ in Filter.atTop,
      (1 / 8 : ℝ) ≤ (((Finset.range (8 * m)).filter
        fun k => Int.fract (cantorPoint b * (3 / 2 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) (1 / 10)).card : ℝ)
        / ((8 * m : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have himg : (Finset.range m).image (fun j => 8 * j) ⊆
        (Finset.range (8 * m)).filter
          (fun k => Int.fract (cantorPoint b * (3 / 2 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) (1 / 10)) := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fract_cantorPoint_mul_pow_mem b j⟩
    have hcard : m ≤ ((Finset.range (8 * m)).filter
        (fun k => Int.fract (cantorPoint b * (3 / 2 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) (1 / 10))).card := by
      calc m = (Finset.range m).card := (Finset.card_range m).symm
        _ = ((Finset.range m).image (fun j => 8 * j)).card :=
          (Finset.card_image_of_injective _ fun i j hij => by omega).symm
        _ ≤ _ := Finset.card_le_card himg
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have h8m_pos : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by push_cast; linarith
    rw [le_div_iff₀ h8m_pos]
    have hcardR : (m : ℝ) ≤ (((Finset.range (8 * m)).filter
        (fun k => Int.fract (cantorPoint b * (3 / 2 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) (1 / 10))).card : ℝ) :=
      Nat.cast_le.2 hcard
    push_cast
    linarith
  have hle : (1 / 8 : ℝ) ≤ 1 / 10 := ge_of_tendsto hsub hge
  norm_num at hle

/-- It is not true that for every transcendental number `x` the sequence `x * (3 / 2) ^ n` is
equidistributed modulo `1`.

Upstream statement verbatim from
`FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean`. -/
theorem isEquidistributedModuloOne_transcendental_three_halves_pow :
    ¬ ∀ x : ℝ, Transcendental ℚ x →
      IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n) := by
  intro hall
  obtain ⟨b, hb⟩ := exists_transcendental_cantorPoint
  exact not_isEquidistributedModuloOne_cantorPoint b (hall (cantorPoint b) hb)

end Equidistribution
