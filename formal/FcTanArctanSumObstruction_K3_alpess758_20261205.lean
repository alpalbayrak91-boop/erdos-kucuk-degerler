/-
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOTA-K3-alpess758-202612050150 | Task: IS-GUNDEM-02 | Model: Gemini
Upstream target: google-deepmind/formal-conjectures
  File: FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean (main blob SHA: 208c270deee7e8fe27b13b4dbdac16043ba22236)
  Theorem: Arxiv.«2607.05739».x_succ

What IS proved:
  Using verbatim upstream definitions `gaussProd`, `A`, `B`, `x`:
  1. `x_succ_of_A_ne_zero`: for every `n : ℕ`, if `A n ≠ 0` then
     `x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n)` (holds even when `A (n + 1) = 0`).
  2. `x_succ_iff_A_ne_zero`: the recurrence holds IF AND ONLY IF `A n ≠ 0`.
  Universal proof; zero `decide`, zero `sorryAx`.

What is NOT proved (formal obstruction):
  The verbatim upstream statement `theorem x_succ (n : ℕ) (hn : 1 ≤ n) : ...` omits `A n ≠ 0`.
  By `x_succ_iff_A_ne_zero`, closing the verbatim upstream `sorry` is logically equivalent to
  proving `∀ n ≥ 1, A n ≠ 0` (which the upstream file notes is open / checked only up to n ≤ 3000).
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace Arxiv.«2607.05739»

def gaussProd (n : ℕ) : GaussianInt :=
  ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)

def A (n : ℕ) : ℤ := (gaussProd n).re

def B (n : ℕ) : ℤ := (gaussProd n).im

noncomputable def x (n : ℕ) : ℚ := (B n : ℚ) / (A n : ℚ)

private lemma gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
  unfold gaussProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

private lemma A_succ (n : ℕ) : A (n + 1) = A n - ((n + 1 : ℕ) : ℤ) * B n := by
  unfold A B
  rw [gaussProd_succ]
  change (gaussProd n).re * 1 + (-1) * (gaussProd n).im * ((n + 1 : ℕ) : ℤ) = _
  ring

private lemma B_succ (n : ℕ) : B (n + 1) = B n + ((n + 1 : ℕ) : ℤ) * A n := by
  unfold A B
  rw [gaussProd_succ]
  change (gaussProd n).re * ((n + 1 : ℕ) : ℤ) + (gaussProd n).im * 1 = _
  ring

private lemma gaussProd_norm_pos (n : ℕ) : 0 < (A n) ^ 2 + (B n) ^ 2 := by
  induction n with
  | zero =>
    simp [A, B, gaussProd]
  | succ n ih =>
    rw [A_succ, B_succ]
    have hsq : (A n - ((n + 1 : ℕ) : ℤ) * B n) ^ 2 + (B n + ((n + 1 : ℕ) : ℤ) * A n) ^ 2 =
        (1 + ((n + 1 : ℕ) : ℤ) ^ 2) * ((A n) ^ 2 + (B n) ^ 2) := by ring
    rw [hsq]
    positivity

theorem x_succ_of_A_ne_zero (n : ℕ) (hA : A n ≠ 0) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  unfold x
  have hAq : (A n : ℚ) ≠ 0 := by exact_mod_cast hA
  have hA1 : (A (n + 1) : ℚ) = (A n : ℚ) - ((n : ℚ) + 1) * (B n : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) (A_succ n)
    push_cast at this
    exact this
  have hB1 : (B (n + 1) : ℚ) = (B n : ℚ) + ((n : ℚ) + 1) * (A n : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) (B_succ n)
    push_cast at this
    exact this
  rw [hA1, hB1]
  have hnum : (B n : ℚ) / (A n : ℚ) + ((n : ℚ) + 1) =
      ((B n : ℚ) + ((n : ℚ) + 1) * (A n : ℚ)) / (A n : ℚ) := by
    field_simp [hAq]
  have hden : 1 - ((n : ℚ) + 1) * ((B n : ℚ) / (A n : ℚ)) =
      ((A n : ℚ) - ((n : ℚ) + 1) * (B n : ℚ)) / (A n : ℚ) := by
    field_simp [hAq]
  rw [hnum, hden, div_div_div_cancel_right₀ hAq]

theorem x_succ_iff_A_ne_zero (n : ℕ) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) ↔ A n ≠ 0 := by
  constructor
  · intro heq hA0
    have hnorm := gaussProd_norm_pos n
    rw [hA0] at hnorm
    have hBne : B n ≠ 0 := by
      intro hB0
      rw [hB0] at hnorm
      norm_num at hnorm
    have hBq : (B n : ℚ) ≠ 0 := by exact_mod_cast hBne
    have hxn : x n = 0 := by simp [x, hA0]
    have hA1 : (A (n + 1) : ℚ) = -(((n : ℚ) + 1) * (B n : ℚ)) := by
      have := congrArg (Int.cast (R := ℚ)) (A_succ n)
      rw [hA0] at this
      push_cast at this
      linarith
    have hB1 : (B (n + 1) : ℚ) = (B n : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) (B_succ n)
      rw [hA0] at this
      push_cast at this
      linarith
    have hlhs : x (n + 1) = -1 / ((n : ℚ) + 1) := by
      unfold x
      rw [hA1, hB1]
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hBq, hn1]
    rw [hxn, hlhs] at heq
    simp only [zero_add, mul_zero, sub_zero, div_one] at heq
    have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hneg : -1 / ((n : ℚ) + 1) < 0 := by
      apply div_neg_of_neg_of_pos (by norm_num) hn1_pos
    linarith
  · exact x_succ_of_A_ne_zero n

end Arxiv.«2607.05739»

#print axioms Arxiv.«2607.05739».x_succ_of_A_ne_zero
#print axioms Arxiv.«2607.05739».x_succ_iff_A_ne_zero
