/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 214

*References:*
- [erdosproblems.com/214](https://www.erdosproblems.com/214)
- [CsTo94] Csizmadia, György and Tóth, Géza, *Note on a Ramsey-type problem in geometry*.
  J. Combin. Theory Ser. A (1994), 302-306.
- [EGMRSS75] Erdős, P. and Graham, R. L. and Montgomery, P. and Rothschild, B. L. and Spencer, J.
  and Straus, E. G., *Euclidean Ramsey theorems. II*. (1975), 529-557.
- [Ju79] Juhász, Rozália, *Ramsey type theorems in the plane*. J. Combin. Theory Ser. A (1979),
  152-160.
-/

@[expose] public section

open scoped Congruent EuclideanGeometry

namespace Erdos214

/-- The four vertices of a unit square. -/
def unitSquare : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$\mathbb{R}^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Any unit-distance-avoiding colouring contains a congruent red copy of every set of `n`
points. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- The largest integer `k` such that any unit-distance-avoiding colouring contains a congruent
red copy of every set of `k` points. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

set_option linter.style.formal_proof_palomar false in
/--
Let $S\subset \mathbb{R}^2$ be such that no two points in $S$ are distance $1$ apart. Must the
complement of $S$ contain four points which form a unit square?

The answer is yes, proved by Juhász [Ju79], who proved more generally that the complement of $S$
must contain a congruent copy of any set of four points.
-/
@[category research solved, question, AMS 5 52, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos214.lean"]
theorem erdos_214 :
    ∀ S : Set ℝ², UnitDistanceAvoiding S →
      ∃ p : Fin 4 → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ unitSquare) := by
  sorry

/--
The answer is yes, proved by Juhász [Ju79], who proved more generally that the complement of $S$
must contain a congruent copy of any set of four points.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.juhasz : HasRedCopies 4 := by
  sorry

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS75] had earlier showed that
$3\leq k\leq 10^{12}$.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  sorry

private lemma dist_sq_eq_r2 (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private noncomputable def latticePt (a b : ℤ) : ℝ² :=
  !₂[2 * (a : ℝ) + (b : ℝ), Real.sqrt 3 * (b : ℝ)]

private def blueSet : Set ℝ² :=
  {x | ∃ a b : ℤ, dist x (latticePt a b) < 1 / 2}

private lemma int_quad_form_ge_one {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    (1 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := by
    have h4 : (2 * m + n) ^ 2 + 3 * n ^ 2 = 4 * (m ^ 2 + m * n + n ^ 2) := by ring
    have hpos : 0 < (2 * m + n) ^ 2 + 3 * n ^ 2 := by
      rcases h with hm | hn
      · by_cases hn0 : n = 0
        · subst hn0
          have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
          linarith
        · have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn0
          have hsq : 0 ≤ (2 * m + n) ^ 2 := sq_nonneg _
          linarith
      · have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
        have hsq : 0 ≤ (2 * m + n) ^ 2 := sq_nonneg _
        linarith
    omega
  exact_mod_cast h1

private lemma blueSet_unitDistanceAvoiding : UnitDistanceAvoiding blueSet := by
  intro x hx y hy hxy
  rcases hx with ⟨a₁, b₁, hx⟩
  rcases hy with ⟨a₂, b₂, hy⟩
  by_cases heq : a₁ = a₂ ∧ b₁ = b₂
  · rcases heq with ⟨rfl, rfl⟩
    have htri : dist x y ≤ dist x (latticePt a₁ b₁) + dist (latticePt a₁ b₁) y :=
      dist_triangle x (latticePt a₁ b₁) y
    rw [dist_comm (latticePt a₁ b₁) y] at htri
    linarith
  · have hne : a₁ - a₂ ≠ 0 ∨ b₁ - b₂ ≠ 0 := by omega
    have hq := int_quad_form_ge_one hne
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdsq : dist (latticePt a₁ b₁) (latticePt a₂ b₂) ^ 2 ≥ 4 := by
      rw [dist_sq_eq_r2]
      simp only [latticePt, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcalc : (2 * (a₁ : ℝ) + (b₁ : ℝ) - (2 * (a₂ : ℝ) + (b₂ : ℝ))) ^ 2 +
          (Real.sqrt 3 * (b₁ : ℝ) - Real.sqrt 3 * (b₂ : ℝ)) ^ 2 =
          4 * (((a₁ - a₂ : ℤ) : ℝ) ^ 2 + ((a₁ - a₂ : ℤ) : ℝ) * ((b₁ - b₂ : ℤ) : ℝ) +
            ((b₁ - b₂ : ℤ) : ℝ) ^ 2) := by
        have h1 : (Real.sqrt 3 * (b₁ : ℝ) - Real.sqrt 3 * (b₂ : ℝ)) ^ 2 =
            Real.sqrt 3 ^ 2 * ((b₁ : ℝ) - (b₂ : ℝ)) ^ 2 := by ring
        rw [h1, hsq3]
        push_cast
        ring
      rw [hcalc]
      linarith
    have hdge2 : 2 ≤ dist (latticePt a₁ b₁) (latticePt a₂ b₂) := by
      have hnn : 0 ≤ dist (latticePt a₁ b₁) (latticePt a₂ b₂) := dist_nonneg
      nlinarith
    have htri1 : dist (latticePt a₁ b₁) (latticePt a₂ b₂) ≤
        dist (latticePt a₁ b₁) x + dist x (latticePt a₂ b₂) :=
      dist_triangle _ _ _
    have htri2 : dist x (latticePt a₂ b₂) ≤ dist x y + dist y (latticePt a₂ b₂) :=
      dist_triangle _ _ _
    rw [dist_comm (latticePt a₁ b₁) x] at htri1
    linarith

private lemma exists_latticePt_close (O0 O1 : ℝ) :
    ∃ a b : ℤ, (latticePt a b 0 - O0) ^ 2 + (latticePt a b 1 - O1) ^ 2 ≤ 4 / 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let b₀ : ℤ := ⌊O1 / Real.sqrt 3⌋
  let t : ℝ := O1 / Real.sqrt 3 - (b₀ : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht1 : t < 1 := by
    have := Int.lt_floor_add_one (O1 / Real.sqrt 3)
    linarith
  have hy0 : O1 - Real.sqrt 3 * (b₀ : ℝ) = Real.sqrt 3 * t := by
    dsimp [t]
    field_simp [hs3_pos.ne']
  have hy1 : O1 - Real.sqrt 3 * ((b₀ + 1 : ℤ) : ℝ) = -(Real.sqrt 3 * (1 - t)) := by
    push_cast
    linarith [hy0]
  let a₀ : ℤ := ⌊(O0 - (b₀ : ℝ)) / 2 + 1 / 2⌋
  have ha0_lo : (a₀ : ℝ) ≤ (O0 - (b₀ : ℝ)) / 2 + 1 / 2 := Int.floor_le _
  have ha0_hi : (O0 - (b₀ : ℝ)) / 2 + 1 / 2 < (a₀ : ℝ) + 1 := Int.lt_floor_add_one _
  let δ : ℝ := O0 - (2 * (a₀ : ℝ) + (b₀ : ℝ))
  have hδ_lo : -1 ≤ δ := by dsimp [δ]; linarith
  have hδ_hi : δ < 1 := by dsimp [δ]; linarith
  let u : ℝ := |δ|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu1 : u ≤ 1 := abs_le.mpr ⟨hδ_lo, hδ_hi.le⟩
  have hu_sq : δ ^ 2 = u ^ 2 := (sq_abs δ).symm
  by_cases hcase : u + 3 * t ≤ 2
  · refine ⟨a₀, b₀, ?_⟩
    simp only [latticePt, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcalc : (2 * (a₀ : ℝ) + (b₀ : ℝ) - O0) ^ 2 + (Real.sqrt 3 * (b₀ : ℝ) - O1) ^ 2 =
        u ^ 2 + 3 * t ^ 2 := by
      have h1 : 2 * (a₀ : ℝ) + (b₀ : ℝ) - O0 = -δ := by dsimp [δ]; ring
      have h2 : Real.sqrt 3 * (b₀ : ℝ) - O1 = -(Real.sqrt 3 * t) := by linarith [hy0]
      rw [h1, h2, neg_sq, neg_sq, mul_pow, hs3_sq, hu_sq]
    rw [hcalc]
    have h9 : 9 * t ^ 2 ≤ (2 - u) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  · push Not at hcase
    have h9 : 9 * (1 - t) ^ 2 ≤ (2 - (1 - u)) ^ 2 := by nlinarith
    have hbd : (1 - u) ^ 2 + 3 * (1 - t) ^ 2 ≤ 4 / 3 := by
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
    by_cases hδ0 : 0 ≤ δ
    · refine ⟨a₀, b₀ + 1, ?_⟩
      simp only [latticePt, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hu_eq : u = δ := abs_of_nonneg hδ0
      have hx1 : 2 * (a₀ : ℝ) + ((b₀ + 1 : ℤ) : ℝ) - O0 = 1 - u := by
        push_cast; dsimp [δ] at hu_eq; linarith
      have hy1' : Real.sqrt 3 * ((b₀ + 1 : ℤ) : ℝ) - O1 = Real.sqrt 3 * (1 - t) := by
        linarith [hy1]
      rw [hx1, hy1']
      have hcalc : (1 - u) ^ 2 + (Real.sqrt 3 * (1 - t)) ^ 2 =
          (1 - u) ^ 2 + 3 * (1 - t) ^ 2 := by
        rw [mul_pow, hs3_sq]
      rw [hcalc]
      exact hbd
    · push Not at hδ0
      refine ⟨a₀ - 1, b₀ + 1, ?_⟩
      simp only [latticePt, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hu_eq : u = -δ := abs_of_neg hδ0
      have hx1 : 2 * ((a₀ - 1 : ℤ) : ℝ) + ((b₀ + 1 : ℤ) : ℝ) - O0 = -(1 - u) := by
        push_cast; dsimp [δ] at hu_eq; linarith
      have hy1' : Real.sqrt 3 * ((b₀ + 1 : ℤ) : ℝ) - O1 = Real.sqrt 3 * (1 - t) := by
        linarith [hy1]
      rw [hx1, hy1']
      have hcalc : (-(1 - u)) ^ 2 + (Real.sqrt 3 * (1 - t)) ^ 2 =
          (1 - u) ^ 2 + 3 * (1 - t) ^ 2 := by
        rw [neg_sq, mul_pow, hs3_sq]
      rw [hcalc]
      exact hbd

private def twelveInt : Fin 12 → ℤ × ℤ :=
  ![(1, 0), (-1, 0), (0, 1), (0, -1),
    (3, 0), (-3, 0), (0, 3), (0, -3),
    (2, 2), (2, -2), (-2, 2), (-2, -2)]

private noncomputable def twelvePts (i : Fin 12) : ℝ² :=
  !₂[((twelveInt i).1 : ℝ) / 3, ((twelveInt i).2 : ℝ) / 3]

private lemma twelveInt_injective : Function.Injective twelveInt := by
  decide

private lemma twelvePts_injective : Function.Injective twelvePts := by
  intro i j hij
  apply twelveInt_injective
  have h0 : twelvePts i 0 = twelvePts j 0 := congr_arg (fun v : ℝ² => v 0) hij
  have h1 : twelvePts i 1 = twelvePts j 1 := congr_arg (fun v : ℝ² => v 1) hij
  simp only [twelvePts, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hz0 : (twelveInt i).1 = (twelveInt j).1 := by
    have : ((twelveInt i).1 : ℝ) = ((twelveInt j).1 : ℝ) := by linarith
    exact_mod_cast this
  have hz1 : (twelveInt i).2 = (twelveInt j).2 := by
    have : ((twelveInt i).2 : ℝ) = ((twelveInt j).2 : ℝ) := by linarith
    exact_mod_cast this
  exact Prod.ext hz0 hz1

private lemma octant_cover (x y : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (hball : x ^ 2 + y ^ 2 ≤ 4 / 3) :
    (x - 1 / 3) ^ 2 + y ^ 2 < 1 / 4 ∨
    (x - 1) ^ 2 + y ^ 2 < 1 / 4 ∨
    (x - 2 / 3) ^ 2 + (y - 2 / 3) ^ 2 < 1 / 4 := by
  by_cases h1 : x ≤ 2 / 3 ∧ 6 * x + 12 * y ≤ 7
  · left
    by_cases hy3 : y ≤ 1 / 3
    · nlinarith
    · push Not at hy3
      nlinarith
  · by_cases h2 : 2 / 3 ≤ x ∧ 1 ≤ 6 * x - 12 * y
    · right; left
      by_cases hx25 : 25 / 24 < x
      · nlinarith
      · push Not at hx25
        have hy_le : y ≤ (6 * x - 1) / 12 := by linarith
        have hy_sq : y ^ 2 ≤ ((6 * x - 1) / 12) ^ 2 := by nlinarith
        nlinarith [mul_nonneg (show 0 ≤ x - 2 / 3 by linarith) (show 0 ≤ 25 / 24 - x by linarith)]
    · right; right
      have h6a : 7 ≤ 6 * x + 12 * y := by
        by_contra hlt
        push Not at hlt
        have hx23 : 2 / 3 < x := by
          by_contra hxle
          push Not at hxle
          exact h1 ⟨hxle, hlt.le⟩
        have h6b : 6 * x - 12 * y < 1 := by
          by_contra hge
          push Not at hge
          exact h2 ⟨hx23.le, hge⟩
        linarith
      have h6b : 6 * x - 12 * y ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hx23 : x < 2 / 3 := by
          by_contra hxge
          push Not at hxge
          exact h2 ⟨hxge, hgt.le⟩
        have : 6 * x + 12 * y > 7 := by
          by_contra hle
          push Not at hle
          exact h1 ⟨hx23.le, hle⟩
        linarith
      by_cases hxy32 : 3 / 2 ≤ x + y
      · nlinarith
      · push Not at hxy32
        by_cases hx56 : 5 / 6 ≤ x
        · by_cases hy23 : y ≤ 2 / 3
          · have hdy : (y - 2 / 3) ^ 2 ≤ (3 / 4 - x / 2) ^ 2 := by nlinarith
            nlinarith [mul_nonneg (show 0 ≤ x - 5 / 6 by linarith) (show 0 ≤ 19 / 18 - x by linarith)]
          · push Not at hy23
            nlinarith
        · push Not at hx56
          by_cases hx12 : 1 / 2 ≤ x
          · nlinarith
          · push Not at hx12
            nlinarith

private lemma disk_cover (x y : ℝ) (hball : x ^ 2 + y ^ 2 ≤ 4 / 3) :
    ∃ i : Fin 12, (x - twelvePts i 0) ^ 2 + (y - twelvePts i 1) ^ 2 < 1 / 4 := by
  by_cases hxy : |y| ≤ |x|
  · have ho := octant_cover |x| |y| (abs_nonneg y) hxy (by rwa [sq_abs, sq_abs])
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at ho
      rcases ho with h | h | h
      · exact ⟨0, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨4, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨8, by simp [twelvePts, twelveInt]; linarith⟩
    · push Not at hy
      rw [abs_of_nonneg hx, abs_of_neg hy] at ho
      rcases ho with h | h | h
      · exact ⟨0, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨4, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨9, by simp [twelvePts, twelveInt]; linarith⟩
    · push Not at hx
      rw [abs_of_neg hx, abs_of_nonneg hy] at ho
      rcases ho with h | h | h
      · exact ⟨1, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨5, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨10, by simp [twelvePts, twelveInt]; linarith⟩
    · push Not at hx hy
      rw [abs_of_neg hx, abs_of_neg hy] at ho
      rcases ho with h | h | h
      · exact ⟨1, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨5, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨11, by simp [twelvePts, twelveInt]; linarith⟩
  · push Not at hxy
    have ho := octant_cover |y| |x| (abs_nonneg x) hxy.le (by rw [sq_abs, sq_abs]; linarith)
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy, abs_of_nonneg hx] at ho
      rcases ho with h | h | h
      · exact ⟨2, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨6, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨8, by simp [twelvePts, twelveInt]; linarith⟩
    · push Not at hy
      rw [abs_of_neg hy, abs_of_nonneg hx] at ho
      rcases ho with h | h | h
      · exact ⟨3, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨7, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨9, by simp [twelvePts, twelveInt]; linarith⟩
    · push Not at hx
      rw [abs_of_nonneg hy, abs_of_neg hx] at ho
      rcases ho with h | h | h
      · exact ⟨2, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨6, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨10, by simp [twelvePts, twelveInt]; linarith⟩
    · push Not at hx hy
      rw [abs_of_neg hy, abs_of_neg hx] at ho
      rcases ho with h | h | h
      · exact ⟨3, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨7, by simp [twelvePts, twelveInt]; linarith⟩
      · exact ⟨11, by simp [twelvePts, twelveInt]; linarith⟩

private lemma ortho2d_coords (u0 u1 v0 v1 w0 w1 a b : ℝ)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (hv : v0 ^ 2 + v1 ^ 2 = 1)
    (huv : u0 * v0 + u1 * v1 = 0) :
    ((w0 * u0 + w1 * u1) ^ 2 + (w0 * v0 + w1 * v1) ^ 2 = w0 ^ 2 + w1 ^ 2) ∧
    ((a * u0 + b * v0 - w0) ^ 2 + (a * u1 + b * v1 - w1) ^ 2 =
      (w0 * u0 + w1 * u1 - a) ^ 2 + (w0 * v0 + w1 * v1 - b) ^ 2) := by
  have hdet : (u0 * v1 - u1 * v0) ^ 2 = 1 := by
    have h : (u0 * v1 - u1 * v0) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) - (u0 * v0 + u1 * v1) ^ 2 := by ring
    rw [h, hu, hv, huv]; norm_num
  have hpm : u0 * v1 - u1 * v0 = 1 ∨ u0 * v1 - u1 * v0 = -1 := by
    have h : (u0 * v1 - u1 * v0 - 1) * (u0 * v1 - u1 * v0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h with h1 | h1
    · left; linarith
    · right; linarith
  rcases hpm with h | h
  · have hsum : (v0 + u1) ^ 2 + (v1 - u0) ^ 2 = 0 := by
      have hid : (v0 + u1) ^ 2 + (v1 - u0) ^ 2 = (u0 ^ 2 + u1 ^ 2) + (v0 ^ 2 + v1 ^ 2) - 2 * (u0 * v1 - u1 * v0) := by ring
      rw [hid, hu, hv, h]; norm_num
    have h1 : v0 = -u1 := by nlinarith [sq_nonneg (v0 + u1), sq_nonneg (v1 - u0)]
    have h2 : v1 = u0 := by nlinarith [sq_nonneg (v0 + u1), sq_nonneg (v1 - u0)]
    rw [h1, h2]
    constructor
    · have hid : (w0 * u0 + w1 * u1) ^ 2 + (w0 * -u1 + w1 * u0) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (w0 ^ 2 + w1 ^ 2) := by ring
      rw [hid, hu]; ring
    · have hid : (a * u0 + b * -u1 - w0) ^ 2 + (a * u1 + b * u0 - w1) ^ 2 -
          ((w0 * u0 + w1 * u1 - a) ^ 2 + (w0 * -u1 + w1 * u0 - b) ^ 2) =
          (u0 ^ 2 + u1 ^ 2 - 1) * (a ^ 2 + b ^ 2 - w0 ^ 2 - w1 ^ 2) := by ring
      rw [hu] at hid; linarith
  · have hsum : (v0 - u1) ^ 2 + (v1 + u0) ^ 2 = 0 := by
      have hid : (v0 - u1) ^ 2 + (v1 + u0) ^ 2 = (u0 ^ 2 + u1 ^ 2) + (v0 ^ 2 + v1 ^ 2) + 2 * (u0 * v1 - u1 * v0) := by ring
      rw [hid, hu, hv, h]; norm_num
    have h1 : v0 = u1 := by nlinarith [sq_nonneg (v0 - u1), sq_nonneg (v1 + u0)]
    have h2 : v1 = -u0 := by nlinarith [sq_nonneg (v0 - u1), sq_nonneg (v1 + u0)]
    rw [h1, h2]
    constructor
    · have hid : (w0 * u0 + w1 * u1) ^ 2 + (w0 * u1 + w1 * -u0) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (w0 ^ 2 + w1 ^ 2) := by ring
      rw [hid, hu]; ring
    · have hid : (a * u0 + b * u1 - w0) ^ 2 + (a * u1 + b * -u0 - w1) ^ 2 -
          ((w0 * u0 + w1 * u1 - a) ^ 2 + (w0 * u1 + w1 * -u0 - b) ^ 2) =
          (u0 ^ 2 + u1 ^ 2 - 1) * (a ^ 2 + b ^ 2 - w0 ^ 2 - w1 ^ 2) := by ring
      rw [hu] at hid; linarith

/--
Juhász [Ju79] also improved the upper bound to $k\leq 11$.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  intro hrc
  obtain ⟨p, hp_red, hp_cong⟩ := hrc blueSet blueSet_unitDistanceAvoiding twelvePts twelvePts_injective
  have hdist : ∀ i j : Fin 12, dist (p i) (p j) ^ 2 = dist (twelvePts i) (twelvePts j) ^ 2 := by
    intro i j
    have hd : dist (p i) (p j) = dist (twelvePts i) (twelvePts j) :=
      (congruent_iff_dist_eq.mp hp_cong) i j
    rw [hd]
  let O0 : ℝ := (p 4 0 + p 5 0) / 2
  let O1 : ℝ := (p 4 1 + p 5 1) / 2
  let u0 : ℝ := p 4 0 - O0
  let u1 : ℝ := p 4 1 - O1
  let v0 : ℝ := p 6 0 - O0
  let v1 : ℝ := p 6 1 - O1
  have hd45 : (p 4 0 - p 5 0) ^ 2 + (p 4 1 - p 5 1) ^ 2 = 4 := by
    have h := hdist 4 5
    rw [dist_sq_eq_r2, dist_sq_eq_r2] at h
    simp only [twelvePts, twelveInt, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h
    linarith
  have hd64 : (p 6 0 - p 4 0) ^ 2 + (p 6 1 - p 4 1) ^ 2 = 2 := by
    have h := hdist 6 4
    rw [dist_sq_eq_r2, dist_sq_eq_r2] at h
    simp only [twelvePts, twelveInt, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h
    linarith
  have hd65 : (p 6 0 - p 5 0) ^ 2 + (p 6 1 - p 5 1) ^ 2 = 2 := by
    have h := hdist 6 5
    rw [dist_sq_eq_r2, dist_sq_eq_r2] at h
    simp only [twelvePts, twelveInt, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h
    linarith
  have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
    have : 4 * (u0 ^ 2 + u1 ^ 2) = (p 4 0 - p 5 0) ^ 2 + (p 4 1 - p 5 1) ^ 2 := by
      dsimp [u0, u1, O0, O1]; ring
    linarith
  have hv : v0 ^ 2 + v1 ^ 2 = 1 := by
    have : 2 * (v0 ^ 2 + v1 ^ 2) + 2 * (u0 ^ 2 + u1 ^ 2) =
        ((p 6 0 - p 4 0) ^ 2 + (p 6 1 - p 4 1) ^ 2) + ((p 6 0 - p 5 0) ^ 2 + (p 6 1 - p 5 1) ^ 2) := by
      dsimp [u0, u1, v0, v1, O0, O1]; ring
    linarith
  have huv : u0 * v0 + u1 * v1 = 0 := by
    have : 4 * (u0 * v0 + u1 * v1) =
        ((p 6 0 - p 5 0) ^ 2 + (p 6 1 - p 5 1) ^ 2) - ((p 6 0 - p 4 0) ^ 2 + (p 6 1 - p 4 1) ^ 2) := by
      dsimp [u0, u1, v0, v1, O0, O1]; ring
    linarith
  have hpi : ∀ i : Fin 12,
      p i 0 = O0 + twelvePts i 0 * u0 + twelvePts i 1 * v0 ∧
      p i 1 = O1 + twelvePts i 0 * u1 + twelvePts i 1 * v1 := by
    intro i
    have hi4 := hdist i 4
    have hi5 := hdist i 5
    have hi6 := hdist i 6
    rw [dist_sq_eq_r2, dist_sq_eq_r2] at hi4 hi5 hi6
    have h4val : twelvePts 4 0 = 1 ∧ twelvePts 4 1 = 0 := by
      simp [twelvePts, twelveInt]
    have h5val : twelvePts 5 0 = -1 ∧ twelvePts 5 1 = 0 := by
      simp [twelvePts, twelveInt]
    have h6val : twelvePts 6 0 = 0 ∧ twelvePts 6 1 = 1 := by
      simp [twelvePts, twelveInt]
    rw [h4val.1, h4val.2] at hi4
    rw [h5val.1, h5val.2] at hi5
    rw [h6val.1, h6val.2] at hi6
    set x0 := p i 0 - O0
    set x1 := p i 1 - O1
    set a := twelvePts i 0
    set b := twelvePts i 1
    have hp4 : p i 0 - p 4 0 = x0 - u0 ∧ p i 1 - p 4 1 = x1 - u1 := ⟨by dsimp [x0, u0]; ring, by dsimp [x1, u1]; ring⟩
    have hp5 : p i 0 - p 5 0 = x0 + u0 ∧ p i 1 - p 5 1 = x1 + u1 := ⟨by dsimp [x0, u0, O0]; ring, by dsimp [x1, u1, O1]; ring⟩
    have hp6 : p i 0 - p 6 0 = x0 - v0 ∧ p i 1 - p 6 1 = x1 - v1 := ⟨by dsimp [x0, v0]; ring, by dsimp [x1, v1]; ring⟩
    rw [hp4.1, hp4.2] at hi4
    rw [hp5.1, hp5.2] at hi5
    rw [hp6.1, hp6.2] at hi6
    have hdot_u : x0 * u0 + x1 * u1 = a := by
      have hid1 : 4 * (x0 * u0 + x1 * u1) = ((x0 + u0) ^ 2 + (x1 + u1) ^ 2) - ((x0 - u0) ^ 2 + (x1 - u1) ^ 2) := by ring
      have hid2 : 4 * a = ((a - -1) ^ 2 + (b - 0) ^ 2) - ((a - 1) ^ 2 + (b - 0) ^ 2) := by ring
      linarith
    have hnorm : x0 ^ 2 + x1 ^ 2 = a ^ 2 + b ^ 2 := by
      have hid1 : 2 * (x0 ^ 2 + x1 ^ 2) + 2 * (u0 ^ 2 + u1 ^ 2) =
          ((x0 + u0) ^ 2 + (x1 + u1) ^ 2) + ((x0 - u0) ^ 2 + (x1 - u1) ^ 2) := by ring
      have hid2 : 2 * (a ^ 2 + b ^ 2) + 2 =
          ((a - -1) ^ 2 + (b - 0) ^ 2) + ((a - 1) ^ 2 + (b - 0) ^ 2) := by ring
      linarith
    have hdot_v : x0 * v0 + x1 * v1 = b := by
      have hid1 : (x0 - v0) ^ 2 + (x1 - v1) ^ 2 = (x0 ^ 2 + x1 ^ 2) + (v0 ^ 2 + v1 ^ 2) - 2 * (x0 * v0 + x1 * v1) := by ring
      have hid2 : (a - 0) ^ 2 + (b - 1) ^ 2 = (a ^ 2 + b ^ 2) + 1 - 2 * b := by ring
      linarith
    have hzero : (x0 - (a * u0 + b * v0)) ^ 2 + (x1 - (a * u1 + b * v1)) ^ 2 = 0 := by
      have hid : (x0 - (a * u0 + b * v0)) ^ 2 + (x1 - (a * u1 + b * v1)) ^ 2 =
          (x0 ^ 2 + x1 ^ 2) - 2 * a * (x0 * u0 + x1 * u1) - 2 * b * (x0 * v0 + x1 * v1) +
          a ^ 2 * (u0 ^ 2 + u1 ^ 2) + b ^ 2 * (v0 ^ 2 + v1 ^ 2) + 2 * a * b * (u0 * v0 + u1 * v1) := by ring
      rw [hid, hnorm, hdot_u, hdot_v, hu, hv, huv]
      ring
    have hboth := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hzero
    have hx0 : p i 0 - O0 = a * u0 + b * v0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hboth.1)
    have hx1 : p i 1 - O1 = a * u1 + b * v1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hboth.2)
    exact ⟨by linarith only [hx0], by linarith only [hx1]⟩
  obtain ⟨la, lb, hclose⟩ := exists_latticePt_close O0 O1
  let w0 : ℝ := latticePt la lb 0 - O0
  let w1 : ℝ := latticePt la lb 1 - O1
  have hw_ball : w0 ^ 2 + w1 ^ 2 ≤ 4 / 3 := hclose
  let cx : ℝ := w0 * u0 + w1 * u1
  let cy : ℝ := w0 * v0 + w1 * v1
  have hcxcy : cx ^ 2 + cy ^ 2 ≤ 4 / 3 := by
    have ho := (ortho2d_coords u0 u1 v0 v1 w0 w1 0 0 hu hv huv).1
    dsimp [cx, cy]
    linarith only [ho, hw_ball]
  obtain ⟨i, hi_cov⟩ := disk_cover cx cy hcxcy
  have hpi_eq := hpi i
  have hdist_pi : dist (p i) (latticePt la lb) ^ 2 < 1 / 4 := by
    rw [dist_sq_eq_r2]
    have ho2 := (ortho2d_coords u0 u1 v0 v1 w0 w1 (twelvePts i 0) (twelvePts i 1) hu hv huv).2
    have hdiff0 : p i 0 - latticePt la lb 0 = twelvePts i 0 * u0 + twelvePts i 1 * v0 - w0 := by
      dsimp [w0]; linarith only [hpi_eq.1]
    have hdiff1 : p i 1 - latticePt la lb 1 = twelvePts i 0 * u1 + twelvePts i 1 * v1 - w1 := by
      dsimp [w1]; linarith only [hpi_eq.2]
    rw [hdiff0, hdiff1, ho2]
    exact hi_cov
  have hlt : dist (p i) (latticePt la lb) < 1 / 2 := by
    have hnn : 0 ≤ dist (p i) (latticePt la lb) := dist_nonneg
    nlinarith only [hdist_pi, hnn]
  exact hp_red i ⟨la, lb, hlt⟩

/--
The upper bound was improved further by Csizmadia and Tóth [CsTo94] to $k\leq 7$.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.csizmadia_toth : ¬ HasRedCopies 8 := by
  sorry

/--
The best known bounds currently are
$$4\leq k\leq 7.$$
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.bounds : 4 ≤ k ∧ k ≤ 7 := by
  sorry

end Erdos214
