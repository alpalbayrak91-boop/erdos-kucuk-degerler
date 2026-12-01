import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos311

open Finset

noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

theorem lcm_Icc_pos (N : ℕ) : 0 < ((Icc 1 N).lcm id : ℕ) := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  simp only [id_eq, Finset.mem_Icc] at hx hx0
  omega

theorem delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N := by
  unfold delta
  apply le_csInf
  · exact ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩
  · rintro x ⟨hx_ne, A, hA, rfl⟩
    let L : ℕ := (Icc 1 N).lcm id
    have hL_pos : 0 < L := lcm_Icc_pos N
    have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    rw [div_le_iff₀ hL_real_pos]
    have h_term : ∀ n ∈ A, (1 : ℝ) / (n : ℝ) * (L : ℝ) = ((L / n : ℕ) : ℝ) := by
      intro n hn
      have hn_mem := Finset.mem_Icc.mp (hA hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_mem.1
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hdvd : n ∣ L := Finset.dvd_lcm (hA hn)
      have hmul : (L / n) * n = L := Nat.div_mul_cancel hdvd
      have hmulR : ((L / n : ℕ) : ℝ) * (n : ℝ) = (L : ℝ) := by exact_mod_cast hmul
      rw [one_div_mul_eq_div, div_eq_iff hn_ne, hmulR]
    have h_sum : (∑ n ∈ A, (1 : ℝ) / n) * (L : ℝ) = ((∑ n ∈ A, (L / n) : ℕ) : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl h_term, Nat.cast_sum]
    let z : ℤ := (L : ℤ) - ((∑ n ∈ A, (L / n) : ℕ) : ℤ)
    have hz_cast : (z : ℝ) = (L : ℝ) - ((∑ n ∈ A, (L / n) : ℕ) : ℝ) := by
      dsimp [z]
      push_cast
      rfl
    have h_prod : |1 - ∑ n ∈ A, (1 : ℝ) / n| * (L : ℝ) = |(z : ℝ)| := by
      have hL_abs : (L : ℝ) = |(L : ℝ)| := (abs_of_pos hL_real_pos).symm
      calc |1 - ∑ n ∈ A, (1 : ℝ) / n| * (L : ℝ)
          = |1 - ∑ n ∈ A, (1 : ℝ) / n| * |(L : ℝ)| := by rw [← hL_abs]
        _ = |(1 - ∑ n ∈ A, (1 : ℝ) / n) * (L : ℝ)| := (abs_mul _ _).symm
        _ = |(L : ℝ) - (∑ n ∈ A, (1 : ℝ) / n) * (L : ℝ)| := by ring_nf
        _ = |(L : ℝ) - ((∑ n ∈ A, (L / n) : ℕ) : ℝ)| := by rw [h_sum]
        _ = |(z : ℝ)| := by rw [← hz_cast]
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx_ne
      have hprod0 : |1 - ∑ n ∈ A, (1 : ℝ) / n| * (L : ℝ) = 0 := by
        rw [h_prod, hz0]
        simp
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · exact h1
      · exact False.elim (ne_of_gt hL_real_pos h2)
    have hz_ge : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    have hz_real : (1 : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hz_ge
    linarith [h_prod, hz_real]

end Erdos311
