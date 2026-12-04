import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# FormalConjectures/OptimizationConstants/7a.lean — Dirichlet Lower Bound on Irrationality Exponent

## Scope: What Is Proved vs. What Is Not Proved
- **PROVED (universal, no `sorry`, no `decide`, no `native_decide`, standard axioms only)**:
  1. `Constant7a.liouvilleWith_two_of_irrational`: Every irrational real number `x` satisfies
     `LiouvilleWith 2 x` (with constant `C = 1`), proved from Dirichlet's approximation theorem
     (`Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`) by showing that for any
     denominator bound `N`, only finitely many good approximations `q` have `q.den < N`.
  2. `Constant7a.two_le_irrationalityExponent`: Every irrational real number `x` has
     `2 ≤ irrationalityExponent x` (matching `FormalConjectures/OptimizationConstants/7a.lean`
     declaration signature verbatim).
- **NOT PROVED in this file**:
  - Roth's theorem (`Constant7a.irrationalityExponent_of_algebraic`), Mahler/Rhin-Viola/Zeilberger-Zudilin
    upper bounds for `π`, and `Constant7a.c7a_eq_two` (`C7a = 2`) remain open/external.
  - `Constant7a.c7a_lower_bound` (`2 ≤ irrationalityExponent π`) follows immediately in upstream
    `7a.lean` as `two_le_irrationalityExponent irrational_pi` (already a 1-line body in upstream).
-/

namespace Constant7a

open Real ENNReal Set NNReal Filter

/-- The irrationality exponent of a real number (verbatim from `OptimizationConstants/7a.lean`). -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup ((↑) '' {p : ℝ≥0 | LiouvilleWith p x})

/-- Every irrational real number satisfies `LiouvilleWith 2 x` with constant `C = 1`,
by Dirichlet's approximation theorem (`Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`). -/
theorem liouvilleWith_two_of_irrational {x : ℝ} (hx : Irrational x) :
    LiouvilleWith 2 x := by
  refine ⟨1, Filter.frequently_atTop.mpr fun N => ?_⟩
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  have hfin : {q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧ q.den < N}.Finite := by
    let K : ℤ := ⌈(|x| + 1) * (N : ℝ)⌉
    have hsub : {q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧ q.den < N} ⊆
        (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2) '' (Set.Icc (-K) K ×ˢ Set.Iio N) := by
      intro q ⟨hq1, hq2⟩
      have hden1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
      have hsq : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
      have hlt1 : |x - (q : ℝ)| < 1 := hq1.trans_le (div_le_one_of_le₀ hsq (by positivity))
      have hqabs : |(q : ℝ)| < |x| + 1 := by
        have htri : |(q : ℝ)| - |x| ≤ |(q : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at htri
        linarith
      have hnum : (|q.num| : ℝ) ≤ (|x| + 1) * (N : ℝ) := by
        have hmul : |(q : ℝ)| * (q.den : ℝ) = (|q.num| : ℝ) := by
          rw [Rat.cast_def, abs_div, Nat.abs_cast, div_mul_cancel₀ _ (by positivity)]
        have hdenN : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq2.le
        nlinarith [abs_nonneg (q : ℝ)]
      have hleK : |q.num| ≤ K := by
        have hreal : ((|q.num| : ℤ) : ℝ) ≤ (K : ℝ) := by
          simpa [Int.cast_abs] using hnum.trans (Int.le_ceil _)
        exact_mod_cast hreal
      exact ⟨(q.num, q.den), ⟨abs_le.mp hleK, hq2⟩, Rat.num_div_den q⟩
    exact ((Set.finite_Icc (-K) K).prod (Set.finite_lt_nat N)).image _ |>.subset hsub
  have hdiff : ({q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2} \
      {q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧ q.den < N}).Nonempty :=
    (hinf.sdiff hfin).nonempty
  obtain ⟨q, hq, hnot⟩ := hdiff
  have hN : N ≤ q.den := by
    by_contra hlt
    exact hnot ⟨hq, Nat.lt_of_not_ge hlt⟩
  refine ⟨q.den, hN, q.num, ?_, ?_⟩
  · rw [← Rat.cast_def q]
    exact hx.ne_rat q
  · rw [← Rat.cast_def q, Real.rpow_two]
    exact hq

/-- Every irrational real number has irrationality exponent at least two by Dirichlet's
approximation theorem [D1842]. -/
theorem two_le_irrationalityExponent {x : ℝ} (hx : Irrational x) :
    2 ≤ irrationalityExponent x := by
  apply le_sSup
  exact ⟨2, liouvilleWith_two_of_irrational hx, by norm_num⟩

#print axioms liouvilleWith_two_of_irrational
#print axioms two_le_irrationalityExponent

end Constant7a
