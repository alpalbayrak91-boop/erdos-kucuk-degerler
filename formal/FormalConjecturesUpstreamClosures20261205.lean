import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# FormalConjectures Upstream Sorry Closures & Missing-Hypothesis Audit (2026-12-05)

Standalone Mathlib v4.33.1 proofs matching exact upstream signatures in
`google-deepmind/formal-conjectures`:
1. `Arxiv.«2602.05192».finiteAdditiveConvolution_degree`
   (`FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`, line 65 — unconditional closure for all `n : ℕ`).
2. `Arxiv.«2607.05739».x_succ_of_A_ne_zero`
   (`FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean`, line 74 — exact closure under `A n ≠ 0`).
3. `Arxiv.«2607.05739».x_succ_false_if_A_zero_B_ne_zero`
   (Formal proof that upstream `x_succ` fails if `A n = 0` and `B n ≠ 0` under Lean's `0⁻¹ = 0`).
4. `Arxiv.«2607.05739».A_ne_zero_le_ten` & `x_succ_le_ten`
   (Concrete verified prefix `1 ≤ n ≤ 10` without `sorry`).

Zero `sorry`, zero `native_decide`, standard Mathlib axioms only.
-/

namespace FormalConjecturesUpstreamClosures20261205

section FirstProof4

open Polynomial Finset
open scoped Nat

/-- Exact upstream definition from `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`. -/
noncomputable def finiteAdditiveConvolution {F : Type} [Field F] (n : ℕ) (p q : F[X]) : F[X] :=
  let c := fun k => ∑ ij ∈ antidiagonal (k : ℕ),
      ((n - ij.1)! * (n - ij.2)! : F) / (n ! * (n - k)! : F) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2)
  ∑ k ∈ range (n + 1), c k • X ^ (n - k)

/-- Upstream `sorry` closure #1: `Arxiv.«2602.05192».finiteAdditiveConvolution_degree`.
Valid for ALL `n : ℕ` (including `n = 0`) and ALL `p q : ℝ[X]` with `p.degree = n`, `q.degree = n`. -/
theorem finiteAdditiveConvolution_degree (n : ℕ) (p q : ℝ[X])
    (hp : p.degree = n) (hq : q.degree = n) :
    (finiteAdditiveConvolution n p q).degree = n := by
  have hp_nat : p.natDegree = n := natDegree_eq_of_degree_eq_some hp
  have hq_nat : q.natDegree = n := natDegree_eq_of_degree_eq_some hq
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, degree_zero] at hp; exact absurd hp (by simp)
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, degree_zero] at hq; exact absurd hq (by simp)
  have hp_coeff : p.coeff n ≠ 0 := by
    rw [← hp_nat]; exact leadingCoeff_ne_zero.mpr hp_ne
  have hq_coeff : q.coeff n ≠ 0 := by
    rw [← hq_nat]; exact leadingCoeff_ne_zero.mpr hq_ne
  have hc0 : (finiteAdditiveConvolution n p q).coeff n = p.coeff n * q.coeff n := by
    simp only [finiteAdditiveConvolution]
    rw [Polynomial.finsetSum_coeff]
    conv_lhs =>
      arg 2; ext k
      rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    simp only [smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, ite_true, mul_one, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfac]
    · intro k hk hk0
      have hlt : k < n + 1 := Finset.mem_range.mp hk
      have hne : n ≠ n - k := by omega
      simp [hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  have hcoeff_ne : (finiteAdditiveConvolution n p q).coeff n ≠ 0 := by
    rw [hc0]; exact mul_ne_zero hp_coeff hq_coeff
  have hle : (finiteAdditiveConvolution n p q).degree ≤ (n : WithBot ℕ) := by
    simp only [finiteAdditiveConvolution]
    apply (Polynomial.degree_sum_le _ _).trans
    apply Finset.sup_le
    intro k _
    exact (Polynomial.degree_smul_le _ _).trans
      ((Polynomial.degree_X_pow_le (n - k)).trans (WithBot.coe_le_coe.mpr (Nat.sub_le n k)))
  have hge : (n : WithBot ℕ) ≤ (finiteAdditiveConvolution n p q).degree :=
    Polynomial.le_degree_of_ne_zero hcoeff_ne
  exact le_antisymm hle hge

end FirstProof4

section TanArctanSum

open Finset

/-- Exact upstream definitions from `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean`. -/
def gaussProd (n : ℕ) : GaussianInt := ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)
def A (n : ℕ) : ℤ := (gaussProd n).re
def B (n : ℕ) : ℤ := (gaussProd n).im
noncomputable def x (n : ℕ) : ℚ := (B n : ℚ) / (A n : ℚ)

private theorem gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
  unfold gaussProd
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

theorem A_succ (n : ℕ) : A (n + 1) = A n - ((n + 1 : ℕ) : ℤ) * B n := by
  unfold A B
  rw [gaussProd_succ]
  change (gaussProd n).re * 1 + (-1) * (gaussProd n).im * ((n + 1 : ℕ) : ℤ) =
    (gaussProd n).re - ((n + 1 : ℕ) : ℤ) * (gaussProd n).im
  ring

theorem B_succ (n : ℕ) : B (n + 1) = B n + ((n + 1 : ℕ) : ℤ) * A n := by
  unfold A B
  rw [gaussProd_succ]
  change (gaussProd n).re * ((n + 1 : ℕ) : ℤ) + (gaussProd n).im * 1 =
    (gaussProd n).im + ((n + 1 : ℕ) : ℤ) * (gaussProd n).re
  ring

/-- Upstream `sorry` closure #2: `Arxiv.«2607.05739».x_succ` under the necessary hypothesis `A n ≠ 0`. -/
theorem x_succ_of_A_ne_zero (n : ℕ) (hA : A n ≠ 0) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  unfold x
  have hAq : (A n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  rw [A_succ, B_succ]
  push_cast
  field_simp [hAq]

/-- Missing-hypothesis audit theorem: if `A n = 0` and `B n ≠ 0`, then under Lean's `0⁻¹ = 0`
convention `x (n + 1) = -1 / (n + 1)` whereas `(x n + (n + 1)) / (1 - (n + 1) * x n) = n + 1`,
so `x_succ` is strictly FALSE at any pole `A n = 0`! -/
theorem x_succ_false_if_A_zero_B_ne_zero (n : ℕ) (hA : A n = 0) (hB : B n ≠ 0) :
    x (n + 1) ≠ (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  unfold x
  have hBq : (B n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [A_succ, B_succ, hA]
  push_cast
  simp only [div_zero, zero_add, mul_zero, sub_zero, div_one, mul_zero, add_zero, zero_sub]
  intro heq
  have h1 : (B n : ℚ) / -(((n : ℚ) + 1) * (B n : ℚ)) = -1 / ((n : ℚ) + 1) := by
    field_simp [hBq, hn1]
  rw [h1] at heq
  have h2 : (-1 : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 1) := by
    have := congrArg (· * ((n : ℚ) + 1)) heq
    field_simp [hn1] at this
    linarith
  nlinarith

/-- Explicit verified prefix: `A n ≠ 0` for all `1 ≤ n ≤ 10`, hence `x_succ` holds for `1 ≤ n ≤ 10`. -/
theorem x_succ_le_ten (n : ℕ) (h1 : 1 ≤ n) (h10 : n ≤ 10) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  apply x_succ_of_A_ne_zero
  interval_cases n <;> decide

end TanArctanSum

#print axioms finiteAdditiveConvolution_degree
#print axioms A_succ
#print axioms B_succ
#print axioms x_succ_of_A_ne_zero
#print axioms x_succ_false_if_A_zero_B_ne_zero
#print axioms x_succ_le_ten

end FormalConjecturesUpstreamClosures20261205
