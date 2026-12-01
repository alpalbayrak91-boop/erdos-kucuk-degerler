import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open EuclideanGeometry
open Real

namespace Erdos97

def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

private noncomputable def pt (r s : ℝ) : ℝ² := !₂[r * √3, s]

private lemma pt_apply_zero (r s : ℝ) : (pt r s) 0 = r * √3 := by
  simp [pt]

private lemma pt_apply_one (r s : ℝ) : (pt r s) 1 = s := by
  simp [pt]

private lemma pt_ne_of_snd {r₁ s₁ r₂ s₂ : ℝ} (h : s₁ ≠ s₂) : pt r₁ s₁ ≠ pt r₂ s₂ := by
  intro heq
  have := congrArg (fun p : ℝ² => p 1) heq
  simp [pt] at this
  exact h this

private lemma pt_ne_of_fst {r₁ s₁ r₂ s₂ : ℝ} (h : r₁ ≠ r₂) : pt r₁ s₁ ≠ pt r₂ s₂ := by
  intro heq
  have := congrArg (fun p : ℝ² => p 0) heq
  simp [pt] at this
  exact h this

private lemma eval_sep (α β r s : ℝ) :
    (α * √3) * (pt r s) 0 + β * (pt r s) 1 = 3 * α * r + β * s := by
  rw [pt_apply_zero, pt_apply_one]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    α * √3 * (r * √3) + β * s = α * r * (√3 * √3) + β * s := by ring
    _ = 3 * α * r + β * s := by rw [h3]; ring

private lemma not_mem_convexHull_of_linear_sep {a : ℝ²} {S : Set ℝ²} (α β : ℝ)
    (hsep : ∀ x ∈ S, (α * √3) * x 0 + β * x 1 < (α * √3) * a 0 + β * a 1) :
    a ∉ convexHull ℝ S := by
  have hconv : Convex ℝ {x : ℝ² | (α * √3) * x 0 + β * x 1 < (α * √3) * a 0 + β * a 1} := by
    intro x hx y hy c d hc hd hcd
    change (α * √3) * x 0 + β * x 1 < (α * √3) * a 0 + β * a 1 at hx
    change (α * √3) * y 0 + β * y 1 < (α * √3) * a 0 + β * a 1 at hy
    change (α * √3) * (c • x + d • y) 0 + β * (c • x + d • y) 1 <
      (α * √3) * a 0 + β * a 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin : α * √3 * (c * x 0 + d * y 0) + β * (c * x 1 + d * y 1) =
        c * (α * √3 * x 0 + β * x 1) + d * (α * √3 * y 0 + β * y 1) := by ring
    rw [hlin]
    rcases hc.eq_or_lt with rfl | hc'
    · have hd1 : d = 1 := by linarith
      rw [hd1]; simpa using hy
    · have h1 : c * (α * √3 * x 0 + β * x 1) < c * (α * √3 * a 0 + β * a 1) :=
        mul_lt_mul_of_pos_left hx hc'
      have h2 : d * (α * √3 * y 0 + β * y 1) ≤ d * (α * √3 * a 0 + β * a 1) :=
        mul_le_mul_of_nonneg_left hy.le hd
      have h3 : c * (α * √3 * a 0 + β * a 1) + d * (α * √3 * a 0 + β * a 1) =
          α * √3 * a 0 + β * a 1 := by
        calc c * (α * √3 * a 0 + β * a 1) + d * (α * √3 * a 0 + β * a 1)
            = (c + d) * (α * √3 * a 0 + β * a 1) := by ring
          _ = 1 * (α * √3 * a 0 + β * a 1) := by rw [hcd]
          _ = α * √3 * a 0 + β * a 1 := one_mul _
      linarith
  intro ha
  have hsub : convexHull ℝ S ⊆ {x : ℝ² | (α * √3) * x 0 + β * x 1 < (α * √3) * a 0 + β * a 1} :=
    convexHull_min hsep hconv
  have hlt : (α * √3) * a 0 + β * a 1 < (α * √3) * a 0 + β * a 1 := hsub ha
  exact lt_irrefl _ hlt

private lemma dist_pt_eq (r₁ s₁ r₂ s₂ d : ℝ) (hd : 3 * (r₁ - r₂) ^ 2 + (s₁ - s₂) ^ 2 = d) :
    dist (pt r₁ s₁) (pt r₂ s₂) = √d := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, pt_apply_zero, pt_apply_one, sq_abs]
  congr 1
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcalc : (r₁ * √3 - r₂ * √3) ^ 2 + (s₁ - s₂) ^ 2 =
      3 * (r₁ - r₂) ^ 2 + (s₁ - s₂) ^ 2 := by
    have : (r₁ * √3 - r₂ * √3) ^ 2 = (r₁ - r₂) ^ 2 * (√3) ^ 2 := by ring
    rw [this, h3]; ring
  rw [hcalc, hd]

private lemma hasThreeEquidistant_of_triple (A : Finset ℝ²) {p q₁ q₂ q₃ : ℝ²} {d : ℝ}
    (hd : 0 < d)
    (hq₁ : q₁ ∈ A) (hq₂ : q₂ ∈ A) (hq₃ : q₃ ∈ A)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hd₁ : dist p q₁ = √d) (hd₂ : dist p q₂ = √d) (hd₃ : dist p q₃ = √d) :
    HasNEquidistantPointsAt 3 A p := by
  classical
  refine ⟨√d, Real.sqrt_pos.mpr hd, ?_⟩
  have hsub : ({q₁, q₂, q₃} : Finset ℝ²) ⊆ A.filter (fun q ↦ dist p q = √d) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [Finset.mem_filter]
    rcases hq with rfl | rfl | rfl
    · exact ⟨hq₁, hd₁⟩
    · exact ⟨hq₂, hd₂⟩
    · exact ⟨hq₃, hd₃⟩
  have hcard : ({q₁, q₂, q₃} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  exact hcard ▸ Finset.card_le_card hsub

theorem erdos_97.variants.three_equidistant :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNEquidistantProperty 3 A := by
  let A₁ : ℝ² := pt (-1) (-1)
  let A₂ : ℝ² := pt 1 (-1)
  let A₃ : ℝ² := pt 0 2
  let B₁ : ℝ² := pt (-8991 / 10927) (-26503 / 10927)
  let B₂ : ℝ² := pt (17747 / 10927) (-235 / 10927)
  let B₃ : ℝ² := pt (-8756 / 10927) (26738 / 10927)
  let C₁ : ℝ² := pt (-10753 / 18529) (-44665 / 18529)
  let C₂ : ℝ² := pt (27709 / 18529) (6203 / 18529)
  let C₃ : ℝ² := pt (-16956 / 18529) (38462 / 18529)
  let S : Finset ℝ² := {A₁, A₂, A₃, B₁, B₂, B₃, C₁, C₂, C₃}
  refine ⟨S, ⟨A₁, by simp [S]⟩, ?_, ?_⟩
  · intro a ha
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    have hmem : ∀ {x : ℝ²}, x ∈ (S : Set ℝ²) \ {a} →
        (x = A₁ ∨ x = A₂ ∨ x = A₃ ∨ x = B₁ ∨ x = B₂ ∨ x = B₃ ∨ x = C₁ ∨ x = C₂ ∨ x = C₃) ∧ x ≠ a := by
      intro x hx
      refine ⟨?_, hx.2⟩
      simpa [S] using hx.1
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_convexHull_of_linear_sep (-1) 0 (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep 1 (-2) (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep 1 3 (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep (-1) (-1) (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep 1 (-1) (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep 0 1 (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep 1 (-4) (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        all_goals (rw [eval_sep, eval_sep]; norm_num))
    · exact not_mem_convexHull_of_linear_sep 1 2 (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim
        · rw [eval_sep, eval_sep]; norm_num)
    · exact not_mem_convexHull_of_linear_sep (-3) 1 (fun x hx => by
        rcases hmem hx with ⟨hx', hne⟩
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · rw [eval_sep, eval_sep]; norm_num
        · exact (hne rfl).elim)
  · intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hasThreeEquidistant_of_triple S (q₁ := A₂) (q₂ := A₃) (q₃ := B₃) (d := 12)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := A₁) (q₂ := A₃) (q₃ := B₁) (d := 12)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := A₁) (q₂ := A₂) (q₃ := B₂) (d := 12)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_fst (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := B₂) (q₂ := B₃) (q₃ := C₂) (d := 259428 / 10927)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := B₁) (q₂ := B₃) (q₃ := C₃) (d := 259428 / 10927)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := B₁) (q₂ := B₂) (q₃ := C₁) (d := 259428 / 10927)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := A₃) (q₂ := C₂) (q₃ := C₃) (d := 379164 / 18529)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := A₁) (q₂ := C₁) (q₃ := C₃) (d := 379164 / 18529)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
    · exact hasThreeEquidistant_of_triple S (q₁ := A₂) (q₂ := C₁) (q₃ := C₂) (d := 379164 / 18529)
        (by norm_num) (by simp [S]) (by simp [S]) (by simp [S])
        (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num)) (pt_ne_of_snd (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))
        (dist_pt_eq _ _ _ _ _ (by norm_num))

end Erdos97
