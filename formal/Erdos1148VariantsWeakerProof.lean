import Mathlib.Data.Real.Sqrt

namespace Erdos1148

def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n

theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  intro n
  set k := Nat.sqrt n
  have hk_sq : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_lt : n < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have h_sqrt_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
    exact_mod_cast hk_sq
  rcases eq_or_lt_of_le hk_sq with hk_eq | hk_lt
  · refine ⟨k, 0, 0, ?_, ?_, ?_, ?_⟩
    · rw [← hk_eq]; simp
    · calc ((k ^ 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hk_eq
        _ ≤ n + 2 * Real.sqrt n := le_add_of_nonneg_right (by positivity)
    · norm_num; positivity
    · norm_num; positivity
  · set d := n - k ^ 2
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hk_lt
    have hd_le : d ≤ 2 * k := by
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_ge1 : 1 ≤ m := by omega
      have hm_le_k : m ≤ k := by omega
      have hk_sq_add2 : k ^ 2 + 2 ≤ n := by omega
      refine ⟨k + 1, k - m, k - m + 1, ?_, ?_, ?_, ?_⟩
      · zify [show k - m ≤ k - m + 1 by omega]
        have h_n_eq : (n : ℤ) = (k : ℤ) ^ 2 + 2 * (m : ℤ) := by omega
        have h_km : ((k - m : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) := by omega
        have h_km1 : ((k - m + 1 : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) + 1 := by omega
        have h_z : (n : ℤ) = (k + 1 : ℤ) ^ 2 + ((k - m : ℕ) : ℤ) ^ 2 - ((k - m + 1 : ℕ) : ℤ) ^ 2 := by
          rw [h_n_eq, h_km, h_km1]
          ring
        omega
      · have h_k1_sq : (((k + 1) ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by
          push_cast; ring
        have h_ksq_le : (k : ℝ) ^ 2 + 2 ≤ (n : ℝ) := by exact_mod_cast hk_sq_add2
        linarith
      · have h_le_k2 : (k - m) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k m) 2
        have h_le_n : ((k - m) ^ 2 : ℝ) ≤ n := by exact_mod_cast le_trans h_le_k2 hk_sq
        linarith
      · have h_le_k2 : (k - m + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h_le_n : ((k - m + 1) ^ 2 : ℝ) ≤ n := by exact_mod_cast le_trans h_le_k2 hk_sq
        linarith
    · have hm_lt_k : m + 1 ≤ k := by omega
      refine ⟨k, m + 1, m, ?_, ?_, ?_, ?_⟩
      · have h_n_eq : n = k ^ 2 + (2 * m + 1) := by omega
        have h_m1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        omega
      · have h_le_n : (k ^ 2 : ℝ) ≤ n := by exact_mod_cast hk_sq
        linarith
      · have h_le_k2 : (m + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hm_lt_k 2
        have h_le_n : ((m + 1) ^ 2 : ℝ) ≤ n := by exact_mod_cast le_trans h_le_k2 hk_sq
        linarith
      · have h_le_k2 : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h_le_n : (m ^ 2 : ℝ) ≤ n := by exact_mod_cast le_trans h_le_k2 hk_sq
        linarith

end Erdos1148
