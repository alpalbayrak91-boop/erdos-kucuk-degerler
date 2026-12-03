/-
# Erdos311.delta_ge_inv_lcm (IS-GUNDEM-02 / SAAT-mahokardas1-202612030250)

* Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/311.lean
* What this file proves: Universal textbook lower bound `delta_ge_inv_lcm (N : ℕ) : 1 / ((Icc 1 N).lcm id : ℝ) ≤ delta N`
  for all natural numbers N, using exact integer clearing by L = lcm(1..N) and le_csInf.
* What this file does NOT prove: Does NOT prove the open conjecture `erdos_311` or the asymptotic `delta_ge_exp`.
-/

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Erdos311

open Finset

noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

theorem delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N := by
  set L : ℕ := (Icc 1 N).lcm id
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨n, hn, hn0⟩
    simp only [Finset.mem_Icc, id_eq] at hn hn0
    omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  unfold delta
  apply le_csInf
  · refine ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩
  · rintro x ⟨hx_ne, A, hA, rfl⟩
    have hdiv : ∀ n ∈ A, n ∣ L := fun n hn => Finset.dvd_lcm (hA hn)
    have hmul : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)) =
        ((L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ) : ℤ) := by
      rw [mul_sub, mul_one, Finset.mul_sum]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_Icc.mp (hA hn)).1
        exact_mod_cast (show 0 < n by omega)
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [mul_one_div, div_eq_iff hne]
      exact_mod_cast (Nat.div_mul_cancel (hdiv n hn)).symm
    set m : ℤ := (L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ)
    have hm_abs : (L : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)| = (m.natAbs : ℝ) := by
      rw [← abs_of_pos hL_posR, ← abs_mul, hmul]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hm_ne : m ≠ 0 := by
      intro hm0
      have : (L : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)| = 0 := by
        rw [hm_abs, hm0]; simp
      rcases mul_eq_zero.mp this with hL0 | hx0
      · exact hL_posR.ne' hL0
      · exact hx_ne hx0
    have h1_le : (1 : ℝ) ≤ (m.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hm_ne
    rw [div_le_iff₀ hL_posR, mul_comm]
    linarith

end Erdos311
