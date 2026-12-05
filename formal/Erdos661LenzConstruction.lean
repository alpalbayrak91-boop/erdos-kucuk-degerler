import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Proof of Erdős Problem 661 Variant: Lenz's Construction in ℝ⁴

Target upstream file:
`FormalConjectures/ErdosProblems/661.lean` (blob SHA `a0c0574f653fee800a3e32dbaa2edc9f081519bf`)
in `google-deepmind/formal-conjectures` (`main` HEAD `2e9a436c2d4d8eda08b3ff28dfe73a61ac7549fd`).

What is proved here:
- `Erdos661.erdos_661.variants.lenz` (verbatim upstream statement): for every `n : ℕ`,
  there exist disjoint `n`-element finsets `A, B ⊆ EuclideanSpace ℝ (Fin 4)` such that
  `dist x y = 1` for all `x ∈ A` and `y ∈ B`.
- `Erdos661.minimalCrossDistances_four_eq_one`: as a direct corollary, for every `1 ≤ n`,
  `minimalCrossDistances (EuclideanSpace ℝ (Fin 4)) n = 1`.

What is NOT proved here:
- The open planar conjecture `erdos_661`, `erdos_661.variants.grid_upper_bound`, and
  `erdos_661.variants.little_o_distinct_distances` in `ℝ²` are not proved.

Method:
- Rational circle parametrization `u k = (1 - k^2) / (1 + k^2)`, `v k = 2k / (1 + k^2)`
  scaled by `1 / √2` on two orthogonal coordinate planes `(x₀, x₁, 0, 0)` and `(0, 0, y₂, y₃)`.
- Purely algebraic proof using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  No `sorry`, no `native_decide`, no `decide` finite-case shortcuts.
-/

open Finset

namespace Erdos661

section UpstreamDefs

variable {X : Type*} [MetricSpace X]

/-- The set of distances `d(x, y)` with `x ∈ A` and `y ∈ B`. -/
noncomputable def crossDistanceSet (A B : Finset X) : Finset ℝ :=
  letI : DecidableEq ℝ := Classical.decEq ℝ
  (A ×ˢ B).image fun p : X × X => dist p.1 p.2

variable (X) in
/-- The minimal number of distinct distances `d(x_i, y_j)` over all choices of `2n` distinct
points `x_1, ..., x_n, y_1, ..., y_n` in `X`. -/
noncomputable def minimalCrossDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Finset X, #A = n ∧ #B = n ∧ Disjoint A B ∧
    #(crossDistanceSet A B) = m}

end UpstreamDefs

private noncomputable def ratCos (k : ℕ) : ℝ :=
  (1 - (k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2)

private noncomputable def ratSin (k : ℕ) : ℝ :=
  (2 * (k : ℝ)) / (1 + (k : ℝ) ^ 2)

private lemma one_add_sq_pos (k : ℕ) : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by
  positivity

private lemma ratCos_sq_add_ratSin_sq (k : ℕ) :
    (ratCos k) ^ 2 + (ratSin k) ^ 2 = 1 := by
  unfold ratCos ratSin
  have hpos : (1 + (k : ℝ) ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos k)
  field_simp [hpos]
  ring

private lemma ratCos_injective : Function.Injective ratCos := by
  intro k₁ k₂ h
  unfold ratCos at h
  have h₁ : (1 + (k₁ : ℝ) ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos k₁)
  have h₂ : (1 + (k₂ : ℝ) ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos k₂)
  have hmul : (1 - (k₁ : ℝ) ^ 2) * (1 + (k₂ : ℝ) ^ 2) =
      (1 - (k₂ : ℝ) ^ 2) * (1 + (k₁ : ℝ) ^ 2) := by
    field_simp [h₁, h₂] at h
    linarith
  have hsq : (k₁ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 := by linarith
  have hnat : k₁ ^ 2 = k₂ ^ 2 := by exact_mod_cast hsq
  nlinarith

private noncomputable def lenzScale : ℝ := (Real.sqrt 2)⁻¹

private lemma lenzScale_ne_zero : lenzScale ≠ 0 := by
  unfold lenzScale
  exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

private lemma lenzScale_sq : lenzScale ^ 2 = 1 / 2 := by
  unfold lenzScale
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private noncomputable def lenzPointA (k : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![lenzScale * ratCos k, lenzScale * ratSin k, 0, 0]

private noncomputable def lenzPointB (k : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, lenzScale * ratCos k, lenzScale * ratSin k]

private lemma lenzPointA_injective : Function.Injective lenzPointA := by
  intro k₁ k₂ h
  have h0 : (lenzPointA k₁).ofLp 0 = (lenzPointA k₂).ofLp 0 := by rw [h]
  simp only [lenzPointA, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
  exact ratCos_injective (mul_left_cancel₀ lenzScale_ne_zero h0)

private lemma lenzPointB_injective : Function.Injective lenzPointB := by
  intro k₁ k₂ h
  have h2 : (lenzPointB k₁).ofLp 2 = (lenzPointB k₂).ofLp 2 := by rw [h]
  simp only [lenzPointB, WithLp.ofLp_toLp, Matrix.cons_val_two] at h2
  exact ratCos_injective (mul_left_cancel₀ lenzScale_ne_zero h2)

private lemma lenzPointA_ne_lenzPointB (k₁ k₂ : ℕ) : lenzPointA k₁ ≠ lenzPointB k₂ := by
  intro h
  have h0 : (lenzPointA k₁).ofLp 0 = (lenzPointB k₂).ofLp 0 := by rw [h]
  have h1 : (lenzPointA k₁).ofLp 1 = (lenzPointB k₂).ofLp 1 := by rw [h]
  simp only [lenzPointA, lenzPointB, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hc : ratCos k₁ = 0 := (mul_eq_zero.mp h0).resolve_left lenzScale_ne_zero
  have hs : ratSin k₁ = 0 := (mul_eq_zero.mp h1).resolve_left lenzScale_ne_zero
  have hunit := ratCos_sq_add_ratSin_sq k₁
  rw [hc, hs] at hunit
  norm_num at hunit

private lemma dist_lenzPointA_lenzPointB (k₁ k₂ : ℕ) :
    dist (lenzPointA k₁) (lenzPointB k₂) = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
  simp [lenzPointA, lenzPointB, Real.dist_eq, mul_pow, sq_abs]
  have hA := ratCos_sq_add_ratSin_sq k₁
  have hB := ratCos_sq_add_ratSin_sq k₂
  have hsc := lenzScale_sq
  calc
    lenzScale ^ 2 * ratCos k₁ ^ 2 + lenzScale ^ 2 * ratSin k₁ ^ 2 +
        lenzScale ^ 2 * ratCos k₂ ^ 2 + lenzScale ^ 2 * ratSin k₂ ^ 2
      = lenzScale ^ 2 * ((ratCos k₁) ^ 2 + (ratSin k₁) ^ 2) +
        lenzScale ^ 2 * ((ratCos k₂) ^ 2 + (ratSin k₂) ^ 2) := by ring
    _ = (1 / 2) * 1 + (1 / 2) * 1 := by rw [hsc, hA, hB]
    _ = 1 := by norm_num

/--
In `ℝ^4` Lenz observed (as stated on erdosproblems.com/661) that for every `n` there are
`2n` distinct points `x_1, ..., x_n, y_1, ..., y_n ∈ ℝ^4` with `d(x_i, y_j) = 1` for all
`i, j`: take the `x_i` on the circle of radius `1/√2` about the origin in the plane of the
first two coordinates, and the `y_j` on the circle of radius `1/√2` about the origin in the
plane of the last two coordinates.
-/
theorem erdos_661.variants.lenz (n : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧
      ∀ x ∈ A, ∀ y ∈ B, dist x y = 1 := by
  classical
  refine ⟨(Finset.range n).image lenzPointA, (Finset.range n).image lenzPointB, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ lenzPointA_injective, Finset.card_range]
  · rw [Finset.card_image_of_injective _ lenzPointB_injective, Finset.card_range]
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨k₂, _, hEq⟩
    exact lenzPointA_ne_lenzPointB k₁ k₂ hEq.symm
  · intro x hxA y hxB
    rcases Finset.mem_image.mp hxA with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨k₂, _, rfl⟩
    exact dist_lenzPointA_lenzPointB k₁ k₂

/-- Direct corollary: for every `n ≥ 1`, `minimalCrossDistances (EuclideanSpace ℝ (Fin 4)) n = 1`. -/
theorem minimalCrossDistances_four_eq_one {n : ℕ} (hn : 1 ≤ n) :
    minimalCrossDistances (EuclideanSpace ℝ (Fin 4)) n = 1 := by
  classical
  apply le_antisymm
  · obtain ⟨A, B, hA, hB, hdisj, hdist⟩ := erdos_661.variants.lenz n
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hset : crossDistanceSet A B = {1} := by
      ext d
      simp only [crossDistanceSet, Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact hdist x hx y hy
      · rintro rfl
        obtain ⟨x, hx⟩ := hAne
        obtain ⟨y, hy⟩ := hBne
        exact ⟨⟨x, y⟩, ⟨hx, hy⟩, hdist x hx y hy⟩
    exact Nat.sInf_le ⟨A, B, hA, hB, hdisj, by rw [hset, Finset.card_singleton]⟩
  · obtain ⟨A, B, hA, hB, hdisj, _⟩ := erdos_661.variants.lenz n
    have hmem : ∃ m, m ∈ {m : ℕ | ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)),
        #A = n ∧ #B = n ∧ Disjoint A B ∧ #(crossDistanceSet A B) = m} :=
      ⟨#(crossDistanceSet A B), A, B, hA, hB, hdisj, rfl⟩
    rcases Nat.sInf_mem hmem with ⟨A', B', hA', hB', _, hm⟩
    have hAne : A'.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨y, hy⟩ := hBne
    have hpos : 0 < #(crossDistanceSet A' B') := by
      refine Finset.card_pos.mpr ⟨dist x y, ?_⟩
      simp only [crossDistanceSet, Finset.mem_image, Finset.mem_product]
      exact ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [minimalCrossDistances, ← hm]
    exact hpos

#print axioms erdos_661.variants.lenz
#print axioms minimalCrossDistances_four_eq_one

end Erdos661
