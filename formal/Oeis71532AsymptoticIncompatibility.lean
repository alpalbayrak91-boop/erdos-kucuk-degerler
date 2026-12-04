import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OeisA71532

open Finset Filter
open scoped Asymptotics

/-- The sequence `a(n) = - ∑_{k=1}^n (-1)^(floor((3/2)^k))` verbatim from
    `FormalConjectures/OEIS/71532.lean`. -/
def a (n : ℕ) : ℤ :=
  - ∑ k ∈ Icc 1 n, (-1 : ℤ) ^ (3 ^ k / 2 ^ k)

theorem a_1 : a 1 = 1 := by decide
theorem a_2 : a 2 = 0 := by decide
theorem a_3 : a 3 = 1 := by decide
theorem a_4 : a 4 = 2 := by decide
theorem a_5 : a 5 = 3 := by decide

/-- Analytical mutual incompatibility of `OeisA71532.conjecture2` and `OeisA71532.conjecture3`
    in `FormalConjectures/OEIS/71532.lean`: both are marked `@[category research open]`,
    yet they cannot hold simultaneously because `(log n)^2 = o(sqrt n)`. -/
theorem not_conjecture2_and_conjecture3 :
    ¬ ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n : ℝ) > Real.sqrt (n : ℝ)) ∧
       (∃ C : ℝ, 0 < C ∧ (fun n : ℕ ↦ (a n : ℝ)) ~[atTop] (fun n : ℕ ↦ C * Real.log (n : ℝ) ^ 2))) := by
  rintro ⟨⟨N, hN⟩, ⟨C, _, hEq⟩⟩
  have hlog : Real.log =o[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hlog2 : (fun n : ℕ ↦ C * Real.log (n : ℝ) ^ 2) =o[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
    refine (((hlog.mul hlog).const_mul_left C).comp_tendsto tendsto_natCast_atTop_atTop).congr'
      (Eventually.of_forall fun n ↦ by simp only [Function.comp_apply, sq]) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add hn', show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hao : (fun n : ℕ ↦ (a n : ℝ)) =o[atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ) :=
    hEq.isBigO.trans_isLittleO hlog2
  have hbot : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hao.bound zero_lt_one, eventually_atTop.mpr ⟨N, hN⟩] with n hle hgt
    have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hsqrt.trans hgt.le), abs_of_nonneg hsqrt] at hle
    exact not_lt_of_ge hle hgt
  exact hbot.exists.elim fun _ ↦ id

/-- Corollary: `OeisA71532.conjecture2` and `OeisA71532.conjecture3_value` are mutually
    incompatible for every real value `c` satisfying `|c - 1.4| < 0.1`. -/
theorem not_conjecture2_and_conjecture3_value (c : ℝ) :
    ¬ ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n : ℝ) > Real.sqrt (n : ℝ)) ∧
       (|c - 1.4| < 0.1 ∧
        (fun n : ℕ ↦ (a n : ℝ)) ~[atTop] (fun n : ℕ ↦ c * Real.log (n : ℝ) ^ 2))) := by
  rintro ⟨h2, hc, hEq⟩
  have hc_pos : 0 < c := by
    have := (abs_lt.mp hc).1
    linarith
  exact not_conjecture2_and_conjecture3 ⟨h2, ⟨c, hc_pos, hEq⟩⟩

#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
#print axioms a_5
#print axioms not_conjecture2_and_conjecture3
#print axioms not_conjecture2_and_conjecture3_value

end OeisA71532
