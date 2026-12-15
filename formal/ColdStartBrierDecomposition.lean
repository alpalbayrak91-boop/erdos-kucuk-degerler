/-
SPDX-License-Identifier: MIT
ColdStartBrierDecomposition.lean
KONU-4-ONCU-ARGE-VITRIN / KOMUTAN-DALGA-20261214-22-fsporkulubu9 (IS-BLG-9B97D402)
Pure-Init Lean 4 (0 Mathlib, 0 sorry, 0 native_decide, 0 decide, 0 chr36).

Universal integer/rational-scaled theorems proving:
1. Pointwise & Bernoulli conditional Brier decomposition:
   E[(Y - p_prior)^2 | H] = E[(Y - p_post)^2 | H] + (p_post - p_prior)^2
2. General discrete conditional expectation Brier decomposition for arbitrary
   weighted conditional distributions satisfying E[Y | H] = p_post.
3. Non-negativity of expected Brier reduction under Bayes posterior updating:
   E[(p_post - p_prior)^2] >= 0, and strict positivity (> 0) whenever at least
   one positive-weight history shifts p_post != p_prior.
4. Cold-start (t = 0) exact zero-gain theorem: when p_post = p_prior, gain = 0.
5. Monotone Brier gain across visit horizons (t = 0 -> 1 -> 2 -> 3) under
   martingale / tower-property history refinement E[p_post2 | H1] = p_post1.
-/

namespace ColdStartBrierDecomposition

/-- Non-negativity of integer squares without Mathlib. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

/-- Strict positivity of non-zero integer squares. -/
theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hneg : 0 < -x := by omega
    have hmul : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hmul

/-- Expansion of (a - b)^2 over Int using only Init ring axioms. -/
theorem sub_sq_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

/-- Expansion of (a + b)^2 over Int using only Init ring axioms. -/
theorem add_sq_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

/-- Fundamental shifted-square decomposition:
    (y - p0)^2 = (y - p1)^2 + 2*(p1 - p0)*(y - p1) + (p1 - p0)^2. -/
theorem shifted_sq_identity (y p1 p0 : Int) :
    (y - p0) * (y - p0) =
      (y - p1) * (y - p1) + 2 * ((p1 - p0) * (y - p1)) + (p1 - p0) * (p1 - p0) := by
  have hsplit : y - p0 = (y - p1) + (p1 - p0) := by omega
  rw [hsplit, add_sq_expand (y - p1) (p1 - p0), Int.mul_comm (y - p1) (p1 - p0)]

/-! ### Part 1: Bernoulli Conditional Brier Decomposition (Scaled by S) -/

/-- Scaled Bernoulli conditional Brier loss S^3 * E[(Y - q/S)^2 | H]
    where Y in {0, 1} has P(Y = 1 | H) = p_post / S and P(Y = 0 | H) = (S - p_post) / S. -/
def bernoulliCondBrierScaled (S p_post q : Int) : Int :=
  p_post * ((S - q) * (S - q)) + (S - p_post) * (q * q)

/-- Normalized S^2 * E[(Y - q/S)^2 | H] quadratic form. -/
def bernoulliCondBrierQuad (S p_post q : Int) : Int :=
  p_post * S - 2 * (p_post * q) + q * q

/-- Exact factorization: bernoulliCondBrierScaled S p_post q = S * bernoulliCondBrierQuad S p_post q. -/
theorem bernoulliCondBrierScaled_eq_mul_quad (S p_post q : Int) :
    bernoulliCondBrierScaled S p_post q = S * bernoulliCondBrierQuad S p_post q := by
  unfold bernoulliCondBrierScaled bernoulliCondBrierQuad
  rw [sub_sq_expand S q]
  rw [Int.mul_add, Int.mul_sub, Int.sub_mul]
  have h1 : p_post * (S * S) = S * (p_post * S) := by
    rw [Int.mul_comm p_post (S * S), Int.mul_assoc, Int.mul_comm S p_post]
  have h2 : p_post * (2 * (S * q)) = S * (2 * (p_post * q)) := by
    have ha : p_post * (2 * (S * q)) = 2 * (p_post * (S * q)) := by
      rw [← Int.mul_assoc, Int.mul_comm p_post 2, Int.mul_assoc]
    have hb : p_post * (S * q) = S * (p_post * q) := by
      rw [← Int.mul_assoc, Int.mul_comm p_post S, Int.mul_assoc]
    have hc : 2 * (S * (p_post * q)) = S * (2 * (p_post * q)) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 S, Int.mul_assoc]
    rw [ha, hb, hc]
  rw [h1, h2, Int.mul_add, Int.mul_sub]
  omega

/-- Universal Bernoulli Conditional Brier Decomposition (normalized scale S^2):
    E[(Y - p_prior)^2 | H] = E[(Y - p_post)^2 | H] + (p_post - p_prior)^2. -/
theorem bernoulli_cond_brier_quad_decomposition (S p_post p_prior : Int) :
    bernoulliCondBrierQuad S p_post p_prior =
      bernoulliCondBrierQuad S p_post p_post + (p_post - p_prior) * (p_post - p_prior) := by
  unfold bernoulliCondBrierQuad
  rw [sub_sq_expand p_post p_prior]
  omega

/-- Universal Bernoulli Conditional Brier Decomposition (two-point expectation scale S^3):
    p_post*(S - p_prior)^2 + (S - p_post)*p_prior^2
      = [p_post*(S - p_post)^2 + (S - p_post)*p_post^2] + S*(p_post - p_prior)^2. -/
theorem bernoulli_cond_brier_scaled_decomposition (S p_post p_prior : Int) :
    bernoulliCondBrierScaled S p_post p_prior =
      bernoulliCondBrierScaled S p_post p_post + S * ((p_post - p_prior) * (p_post - p_prior)) := by
  rw [bernoulliCondBrierScaled_eq_mul_quad S p_post p_prior]
  rw [bernoulliCondBrierScaled_eq_mul_quad S p_post p_post]
  rw [bernoulli_cond_brier_quad_decomposition S p_post p_prior]
  rw [Int.mul_add]

/-! ### Part 2: General Discrete Conditional Expectation Brier Decomposition -/

/-- Total probability weight sum_i w_i of a discrete conditional distribution. -/
def totalWeight : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: rest => w + totalWeight rest

/-- Weighted outcome sum sum_i w_i * y_i. -/
def weightedSumY : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: rest => w * y + weightedSumY rest

/-- Weighted squared error sum_i w_i * (y_i - q)^2. -/
def weightedSqErr (samples : List (Int × Int)) (q : Int) : Int :=
  match samples with
  | [] => 0
  | (w, y) :: rest => w * ((y - q) * (y - q)) + weightedSqErr rest q

/-- Exact unconditioned expansion of sum_i w_i * (y_i - p_prior)^2 around any anchor p_post. -/
theorem weightedSqErr_shift_lemma (samples : List (Int × Int)) (p_post p_prior : Int) :
    weightedSqErr samples p_prior =
      weightedSqErr samples p_post +
      2 * (p_post - p_prior) * (weightedSumY samples - totalWeight samples * p_post) +
      totalWeight samples * ((p_post - p_prior) * (p_post - p_prior)) := by
  induction samples with
  | nil =>
    simp [weightedSqErr, weightedSumY, totalWeight]
  | cons hd tl ih =>
    cases hd with
    | mk w y =>
      simp only [weightedSqErr, weightedSumY, totalWeight]
      rw [shifted_sq_identity y p_post p_prior]
      rw [Int.mul_add, Int.mul_add]
      have hcross :
          w * (2 * ((p_post - p_prior) * (y - p_post))) =
            2 * (p_post - p_prior) * (w * y - w * p_post) := by
        have h1 : w * (y - p_post) = w * y - w * p_post := Int.mul_sub w y p_post
        rw [← h1]
        have h2 : 2 * ((p_post - p_prior) * (y - p_post)) =
            (2 * (p_post - p_prior)) * (y - p_post) := by
          rw [Int.mul_assoc]
        rw [h2, ← Int.mul_assoc, Int.mul_comm w (2 * (p_post - p_prior)), Int.mul_assoc]
      rw [hcross, ih]
      rw [Int.add_mul (w) (totalWeight tl) p_post]
      rw [Int.add_mul (w) (totalWeight tl) ((p_post - p_prior) * (p_post - p_prior))]
      have hsub :
          (w * y + weightedSumY tl) - (w * p_post + totalWeight tl * p_post) =
            (w * y - w * p_post) + (weightedSumY tl - totalWeight tl * p_post) := by
        omega
      rw [hsub, Int.mul_add (2 * (p_post - p_prior))]
      omega

/-- General Conditional Expectation Brier Decomposition Theorem:
    Whenever E[Y | H] = p_post (encoded in integer scale as sum_i w_i * y_i = W * p_post),
    E[(Y - p_prior)^2 | H] = E[(Y - p_post)^2 | H] + (p_post - p_prior)^2. -/
theorem general_cond_brier_decomposition
    (samples : List (Int × Int)) (p_post p_prior : Int)
    (h_mean : weightedSumY samples = totalWeight samples * p_post) :
    weightedSqErr samples p_prior =
      weightedSqErr samples p_post +
      totalWeight samples * ((p_post - p_prior) * (p_post - p_prior)) := by
  rw [weightedSqErr_shift_lemma samples p_post p_prior, h_mean]
  have hz : totalWeight samples * p_post - totalWeight samples * p_post = 0 := by omega
  rw [hz, Int.mul_zero]
  omega

/-! ### Part 3: Outer Expectation Over Histories, Cold-Start Zero Gain & Strict Positivity -/

/-- Outer expectation of Bernoulli Brier loss across histories (weight v_h, posterior p_post_h)
    under constant prior prediction p_prior. -/
def expectedPriorBrier (S p_prior : Int) : List (Int × Int) → Int
  | [] => 0
  | (v, p_post) :: rest =>
      v * bernoulliCondBrierQuad S p_post p_prior + expectedPriorBrier S p_prior rest

/-- Outer expectation of Bernoulli Brier loss across histories under Bayes posterior p_post_h. -/
def expectedPosteriorBrier (S : Int) : List (Int × Int) → Int
  | [] => 0
  | (v, p_post) :: rest =>
      v * bernoulliCondBrierQuad S p_post p_post + expectedPosteriorBrier S rest

/-- Expected squared posterior update E[(p_post - p_prior)^2]. -/
def expectedPosteriorUpdateSq (p_prior : Int) : List (Int × Int) → Int
  | [] => 0
  | (v, p_post) :: rest =>
      v * ((p_post - p_prior) * (p_post - p_prior)) + expectedPosteriorUpdateSq p_prior rest

/-- Predicate asserting all history weights v_h are non-negative. -/
def AllWeightsNonneg : List (Int × Int) → Prop
  | [] => True
  | (v, _) :: rest => 0 ≤ v ∧ AllWeightsNonneg rest

/-- Predicate asserting cold-start condition p_post_h = p_prior for every history entry. -/
def AllColdStart (p_prior : Int) : List (Int × Int) → Prop
  | [] => True
  | (_, p_post) :: rest => p_post = p_prior ∧ AllColdStart p_prior rest

/-- Predicate asserting at least one positive-weight history shifts p_post_h != p_prior. -/
def HasInformativeHistory (p_prior : Int) : List (Int × Int) → Prop
  | [] => False
  | (v, p_post) :: rest => (0 < v ∧ p_post ≠ p_prior) ∨ HasInformativeHistory p_prior rest

/-- Law of Total Brier Variance Reduction:
    E[(Y - p_prior)^2] = E[(Y - p_post)^2] + E[(p_post - p_prior)^2]. -/
theorem total_brier_variance_reduction (S p_prior : Int) (histories : List (Int × Int)) :
    expectedPriorBrier S p_prior histories =
      expectedPosteriorBrier S histories + expectedPosteriorUpdateSq p_prior histories := by
  induction histories with
  | nil =>
    simp [expectedPriorBrier, expectedPosteriorBrier, expectedPosteriorUpdateSq]
  | cons hd tl ih =>
    cases hd with
    | mk v p_post =>
      simp only [expectedPriorBrier, expectedPosteriorBrier, expectedPosteriorUpdateSq]
      rw [bernoulli_cond_brier_quad_decomposition S p_post p_prior]
      rw [Int.mul_add, ih]
      omega

/-- Expected Bayes Brier reduction E[(p_post - p_prior)^2] is universally non-negative. -/
theorem expected_brier_gain_nonneg (p_prior : Int) (histories : List (Int × Int))
    (hw : AllWeightsNonneg histories) :
    0 ≤ expectedPosteriorUpdateSq p_prior histories := by
  induction histories with
  | nil =>
    simp [expectedPosteriorUpdateSq]
  | cons hd tl ih =>
    cases hd with
    | mk v p_post =>
      simp only [AllWeightsNonneg] at hw
      simp only [expectedPosteriorUpdateSq]
      have hsq : 0 ≤ (p_post - p_prior) * (p_post - p_prior) := int_sq_nonneg (p_post - p_prior)
      have hterm : 0 ≤ v * ((p_post - p_prior) * (p_post - p_prior)) := Int.mul_nonneg hw.1 hsq
      have hrest : 0 ≤ expectedPosteriorUpdateSq p_prior tl := ih hw.2
      omega

/-- Posterior Brier loss never exceeds prior Brier loss: E[(Y - p_post)^2] <= E[(Y - p_prior)^2]. -/
theorem posterior_brier_le_prior_brier (S p_prior : Int) (histories : List (Int × Int))
    (hw : AllWeightsNonneg histories) :
    expectedPosteriorBrier S histories ≤ expectedPriorBrier S p_prior histories := by
  rw [total_brier_variance_reduction S p_prior histories]
  have hgain : 0 ≤ expectedPosteriorUpdateSq p_prior histories :=
    expected_brier_gain_nonneg p_prior histories hw
  omega

/-- Cold-Start Zero-Gain Theorem (t = 0):
    When no prior patient visits exist (p_post = p_prior everywhere), the expected squared
    update E[(p_post - p_prior)^2] is identically 0. -/
theorem cold_start_update_sq_zero (p_prior : Int) (histories : List (Int × Int))
    (hcs : AllColdStart p_prior histories) :
    expectedPosteriorUpdateSq p_prior histories = 0 := by
  induction histories with
  | nil =>
    rfl
  | cons hd tl ih =>
    cases hd with
    | mk v p_post =>
      simp only [AllColdStart] at hcs
      simp only [expectedPosteriorUpdateSq]
      rw [hcs.1]
      have hz : p_prior - p_prior = 0 := by omega
      rw [hz, Int.mul_zero, Int.mul_zero, ih hcs.2]
      omega

/-- Cold-Start Brier Equality Theorem (t = 0):
    When p_post = p_prior everywhere, posterior Brier loss equals prior Brier loss (gain = 0). -/
theorem cold_start_zero_brier_gain (S p_prior : Int) (histories : List (Int × Int))
    (hcs : AllColdStart p_prior histories) :
    expectedPriorBrier S p_prior histories - expectedPosteriorBrier S histories = 0 := by
  rw [total_brier_variance_reduction S p_prior histories]
  rw [cold_start_update_sq_zero p_prior histories hcs]
  omega

/-- Strict Positivity Theorem (t >= 1 informative history):
    Whenever at least one positive-weight history induces p_post != p_prior,
    Bayes posterior updating strictly reduces expected Brier loss. -/
theorem expected_brier_gain_pos_of_informative (p_prior : Int) (histories : List (Int × Int))
    (hw : AllWeightsNonneg histories)
    (hinf : HasInformativeHistory p_prior histories) :
    0 < expectedPosteriorUpdateSq p_prior histories := by
  induction histories with
  | nil =>
    cases hinf
  | cons hd tl ih =>
    cases hd with
    | mk v p_post =>
      simp only [AllWeightsNonneg] at hw
      simp only [HasInformativeHistory] at hinf
      simp only [expectedPosteriorUpdateSq]
      cases hinf with
      | inl hhead =>
        have hne : p_post - p_prior ≠ 0 := by omega
        have hsq : 0 < (p_post - p_prior) * (p_post - p_prior) := int_sq_pos hne
        have hterm : 0 < v * ((p_post - p_prior) * (p_post - p_prior)) :=
          Int.mul_pos hhead.1 hsq
        have hrest : 0 ≤ expectedPosteriorUpdateSq p_prior tl :=
          expected_brier_gain_nonneg p_prior tl hw.2
        omega
      | inr htail =>
        have hsq : 0 ≤ (p_post - p_prior) * (p_post - p_prior) := int_sq_nonneg (p_post - p_prior)
        have hterm : 0 ≤ v * ((p_post - p_prior) * (p_post - p_prior)) :=
          Int.mul_nonneg hw.1 hsq
        have hrest : 0 < expectedPosteriorUpdateSq p_prior tl := ih hw.2 htail
        omega

/-! ### Part 4: Monotone Horizon Growth (t = 0 -> 1 -> 2 -> 3 Martingale Refinement) -/

/-- Structural equivalence between weightedSqErr and expectedPosteriorUpdateSq. -/
theorem weightedSqErr_eq_expectedPosteriorUpdateSq
    (sub : List (Int × Int)) (anchor : Int) :
    weightedSqErr sub anchor = expectedPosteriorUpdateSq anchor sub := by
  induction sub with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk v p2 =>
      simp only [weightedSqErr, expectedPosteriorUpdateSq]
      rw [ih]

/-- Monotone Refinement Theorem:
    For a coarse history branch H_1 refined into fine sub-histories `sub : List (Int × Int)`
    (each `(v_j, p_post2_j)`), if martingale consistency holds:
    `weightedSumY sub = totalWeight sub * p_post1`,
    then the expected squared update from `p_prior` to `p_post2` is at least as large as
    the coarse update `(p_post1 - p_prior)^2`, with exact excess `sum_j v_j * (p_post2_j - p_post1)^2 >= 0`. -/
theorem refinement_monotone_brier_gain
    (sub : List (Int × Int)) (p_post1 p_prior : Int)
    (hw : AllWeightsNonneg sub)
    (h_martingale : weightedSumY sub = totalWeight sub * p_post1) :
    totalWeight sub * ((p_post1 - p_prior) * (p_post1 - p_prior)) ≤
      weightedSqErr sub p_prior := by
  have hdec := general_cond_brier_decomposition sub p_post1 p_prior h_martingale
  have heq := weightedSqErr_eq_expectedPosteriorUpdateSq sub p_post1
  have hinc : 0 ≤ expectedPosteriorUpdateSq p_post1 sub :=
    expected_brier_gain_nonneg p_post1 sub hw
  omega

end ColdStartBrierDecomposition
