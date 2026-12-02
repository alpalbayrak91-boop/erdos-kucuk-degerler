import FormalConjecturesForMathlib.Geometry.Euclidean
import FormalConjecturesForMathlib.Geometry.«2d»
import FormalConjecturesForMathlib.Data.Set.Triplewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Erdos Problem 503 — Planar 6-Point Pentagon-Center Isosceles Witness (R^2 Lower Bound)

Constructive Lean 4 proof of the 6-point planar lower bound for `Erdos503.erdos_503.variants.R2`
(`6 ∈ {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)}`), together with the reduction equivalence
`erdos_503_R2_iff_upper_bound` showing that `IsGreatest {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)} 6`
is equivalent to the 7-point upper bound `∀ A : Set ℝ², A.IsIsosceles → A.ncard ≤ 6`.

We construct the regular pentagon on the circle of radius 4 centered at the origin in `ℝ²`
using algebraic golden-ratio coordinates `s5 = Real.sqrt 5`, `y1 = Real.sqrt (10 + 2 * s5)`,
and `y2 = Real.sqrt (10 - 2 * s5)` satisfying `y1 * y2 = 4 * s5`. Every pair of distinct
pentagon vertices has squared Euclidean distance in `{40 - 8 * s5, 40 + 8 * s5}`, and every
vertex has distance 4 from the origin.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Erdos503

open scoped EuclideanGeometry

def mkVec2 (f : Fin 2 → ℝ) : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm f

lemma mkVec2_ofLp (f : Fin 2 → ℝ) (i : Fin 2) : (mkVec2 f).ofLp i = f i := rfl

lemma dist_mkVec2 (f g : Fin 2 → ℝ) :
    dist (mkVec2 f) (mkVec2 g) = Real.sqrt ((f 0 - g 0) ^ 2 + (f 1 - g 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp [mkVec2_ofLp, Real.dist_eq, sq_abs]

noncomputable def s5 : ℝ := Real.sqrt 5

lemma s5_nonneg : 0 ≤ s5 := Real.sqrt_nonneg 5

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma s5_lt_three : s5 < 3 := by
  unfold s5
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

noncomputable def y1 : ℝ := Real.sqrt (10 + 2 * s5)

lemma y1_nonneg : 0 ≤ y1 := Real.sqrt_nonneg _

lemma y1_sq : y1 ^ 2 = 10 + 2 * s5 := Real.sq_sqrt (by have := s5_nonneg; linarith)

noncomputable def y2 : ℝ := Real.sqrt (10 - 2 * s5)

lemma y2_nonneg : 0 ≤ y2 := Real.sqrt_nonneg _

lemma y2_sq : y2 ^ 2 = 10 - 2 * s5 := Real.sq_sqrt (by have := s5_lt_three; linarith)

lemma y1_mul_y2 : y1 * y2 = 4 * s5 := by
  have h_lhs : 0 ≤ y1 * y2 := mul_nonneg y1_nonneg y2_nonneg
  have h_rhs : 0 ≤ 4 * s5 := by have := s5_nonneg; linarith
  have h_sq : (y1 * y2) ^ 2 = (4 * s5) ^ 2 := by
    rw [mul_pow, y1_sq, y2_sq]
    linear_combination -20 * s5_sq
  have h_sqrt := congrArg Real.sqrt h_sq
  rw [Real.sqrt_sq h_lhs, Real.sqrt_sq h_rhs] at h_sqrt
  exact h_sqrt

noncomputable def pentX : Fin 5 → ℝ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => s5 - 1
  | ⟨2, _⟩ => -s5 - 1
  | ⟨3, _⟩ => -s5 - 1
  | ⟨4, _⟩ => s5 - 1

noncomputable def pentY : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => y1
  | ⟨2, _⟩ => y2
  | ⟨3, _⟩ => -y2
  | ⟨4, _⟩ => -y1

noncomputable def pentPt (k : Fin 5) : ℝ² :=
  mkVec2 (fun i : Fin 2 => if i = 0 then pentX k else pentY k)

noncomputable def originPt : ℝ² :=
  mkVec2 (fun _ : Fin 2 => 0)

lemma dist_pentPt (j k : Fin 5) :
    dist (pentPt j) (pentPt k) = Real.sqrt ((pentX j - pentX k) ^ 2 + (pentY j - pentY k) ^ 2) := by
  unfold pentPt
  rw [dist_mkVec2]
  rfl

lemma dist_originPt_pentPt_sq (k : Fin 5) :
    (0 - pentX k) ^ 2 + (0 - pentY k) ^ 2 = 16 := by
  fin_cases k
  · dsimp [pentX, pentY]; norm_num
  · dsimp [pentX, pentY]; linear_combination s5_sq + y1_sq
  · dsimp [pentX, pentY]; linear_combination s5_sq + y2_sq
  · dsimp [pentX, pentY]; linear_combination s5_sq + y2_sq
  · dsimp [pentX, pentY]; linear_combination s5_sq + y1_sq

lemma dist_originPt_pentPt (k : Fin 5) :
    dist originPt (pentPt k) = 4 := by
  unfold originPt pentPt
  rw [dist_mkVec2]
  change Real.sqrt ((0 - pentX k) ^ 2 + (0 - pentY k) ^ 2) = 4
  rw [dist_originPt_pentPt_sq k]
  have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [h16, Real.sqrt_sq (by norm_num)]

lemma pentPt_sq_two_values {j k : Fin 5} (hjk : j ≠ k) :
    (pentX j - pentX k) ^ 2 + (pentY j - pentY k) ^ 2 = 40 - 8 * s5 ∨
      (pentX j - pentX k) ^ 2 + (pentY j - pentY k) ^ 2 = 40 + 8 * s5 := by
  fin_cases j <;> fin_cases k <;>
    first
    | exact False.elim (hjk rfl)
    | (left; dsimp [pentX, pentY]; linear_combination s5_sq + y1_sq)
    | (left; dsimp [pentX, pentY]; linear_combination 4 * y2_sq)
    | (left; dsimp [pentX, pentY]; linear_combination 4 * s5_sq + y1_sq + y2_sq - 2 * y1_mul_y2)
    | (right; dsimp [pentX, pentY]; linear_combination s5_sq + y2_sq)
    | (right; dsimp [pentX, pentY]; linear_combination 4 * y1_sq)
    | (right; dsimp [pentX, pentY]; linear_combination 4 * s5_sq + y1_sq + y2_sq + 2 * y1_mul_y2)

lemma dist_pentPt_two_values {j k : Fin 5} (hjk : j ≠ k) :
    dist (pentPt j) (pentPt k) = Real.sqrt (40 - 8 * s5) ∨
      dist (pentPt j) (pentPt k) = Real.sqrt (40 + 8 * s5) := by
  rw [dist_pentPt]
  rcases pentPt_sq_two_values hjk with h1 | h2
  · left; rw [h1]
  · right; rw [h2]

lemma pentPt_injective : Function.Injective pentPt := by
  intro j k hEq
  by_contra hjk
  have h_zero : dist (pentPt j) (pentPt k) = 0 := by rw [hEq, dist_self]
  rcases dist_pentPt_two_values hjk with h1 | h2
  · have h_pos : (0 : ℝ) < Real.sqrt (40 - 8 * s5) := by
      apply Real.sqrt_pos.mpr
      have := s5_lt_three
      linarith
    linarith
  · have h_pos : (0 : ℝ) < Real.sqrt (40 + 8 * s5) := by
      apply Real.sqrt_pos.mpr
      have := s5_nonneg
      linarith
    linarith

lemma isosceles_of_two_values2 {α : Type*} [PseudoMetricSpace α] {x y z : α} {a b : ℝ}
    (h1 : dist x y = a ∨ dist x y = b)
    (h2 : dist y z = a ∨ dist y z = b)
    (h3 : dist z x = a ∨ dist z x = b) : IsIsosceles x y z := by
  unfold IsIsosceles
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · left; linarith
  · left; linarith
  · right; right; linarith
  · right; left; linarith
  · right; left; linarith
  · right; right; linarith
  · left; linarith
  · left; linarith

lemma isIsosceles_insert_equidistant2 {α : Type} [PseudoMetricSpace α]
    {A : Set α} {c : α} {r : ℝ}
    (hA : A.IsIsosceles) (hc : ∀ x ∈ A, dist c x = r) :
    (insert c A).IsIsosceles := by
  refine ⟨⟨c, Set.mem_insert c A⟩, ?_⟩
  intro x hx y hy z hz hxy hyz hxz
  rcases Set.mem_insert_iff.mp hx with rfl | hxA
  · have hyA : y ∈ A := (Set.mem_insert_iff.mp hy).resolve_left (Ne.symm hxy)
    have hzA : z ∈ A := (Set.mem_insert_iff.mp hz).resolve_left (Ne.symm hxz)
    unfold IsIsosceles
    right; right
    rw [dist_comm z x, hc y hyA, hc z hzA]
  · rcases Set.mem_insert_iff.mp hy with rfl | hyA
    · have hzA : z ∈ A := (Set.mem_insert_iff.mp hz).resolve_left (Ne.symm hyz)
      unfold IsIsosceles
      left
      rw [dist_comm x y, hc x hxA, hc z hzA]
    · rcases Set.mem_insert_iff.mp hz with rfl | hzA
      · unfold IsIsosceles
        right; left
        rw [dist_comm y z, hc y hyA, hc x hxA]
      · exact hA.2 hxA hyA hzA hxy hyz hxz

noncomputable def pentagonSet : Set ℝ² := Set.range pentPt

lemma pentagonSet_finite : pentagonSet.Finite := Set.finite_range pentPt

lemma pentagonSet_ncard : pentagonSet.ncard = 5 := by
  unfold pentagonSet
  have h_img : Set.range pentPt = pentPt '' (Finset.univ : Finset (Fin 5)) := by
    ext x
    simp
  rw [h_img, Set.InjOn.ncard_image (pentPt_injective.injOn), Set.ncard_coe_finset,
    Finset.card_univ, Fintype.card_fin]

lemma pentagonSet_isIsosceles : pentagonSet.IsIsosceles := by
  refine ⟨⟨pentPt 0, Set.mem_range_self 0⟩, ?_⟩
  intro x hx y hy z hz hxy hyz hxz
  rcases hx with ⟨jx, rfl⟩
  rcases hy with ⟨jy, rfl⟩
  rcases hz with ⟨jz, rfl⟩
  have hjxy : jx ≠ jy := fun h => hxy (congrArg pentPt h)
  have hjyz : jy ≠ jz := fun h => hyz (congrArg pentPt h)
  have hjzx : jz ≠ jx := fun h => hxz (congrArg pentPt h.symm)
  exact isosceles_of_two_values2
    (dist_pentPt_two_values hjxy)
    (dist_pentPt_two_values hjyz)
    (dist_pentPt_two_values hjzx)

noncomputable def pentagonCenterSet : Set ℝ² := insert originPt pentagonSet

lemma originPt_not_mem_pentagonSet : originPt ∉ pentagonSet := by
  rintro ⟨k, hk⟩
  have h_dist : dist originPt (pentPt k) = 4 := dist_originPt_pentPt k
  rw [hk, dist_self] at h_dist
  linarith

lemma pentagonCenterSet_ncard : pentagonCenterSet.ncard = 6 := by
  unfold pentagonCenterSet
  rw [Set.ncard_insert_of_notMem originPt_not_mem_pentagonSet pentagonSet_finite,
    pentagonSet_ncard]

lemma pentagonCenterSet_isIsosceles : pentagonCenterSet.IsIsosceles := by
  unfold pentagonCenterSet
  refine isIsosceles_insert_equidistant2 (r := 4) pentagonSet_isIsosceles ?_
  rintro x ⟨k, rfl⟩
  exact dist_originPt_pentPt k

theorem erdos_503_R2_lower_bound :
    6 ∈ {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)} :=
  ⟨pentagonCenterSet, pentagonCenterSet_isIsosceles, pentagonCenterSet_ncard⟩

theorem erdos_503_R2_iff_upper_bound :
    IsGreatest {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)} 6 ↔
      ∀ A : Set ℝ², A.IsIsosceles → A.ncard ≤ 6 := by
  constructor
  · rintro ⟨_, h_ub⟩ A hA
    exact h_ub ⟨A, hA, rfl⟩
  · intro h_ub
    refine ⟨erdos_503_R2_lower_bound, ?_⟩
    rintro m ⟨A, hA, rfl⟩
    exact h_ub A hA

end Erdos503
