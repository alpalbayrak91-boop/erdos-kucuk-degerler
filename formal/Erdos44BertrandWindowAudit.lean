import Mathlib.NumberTheory.Bertrand

/-!
Modular Lean 4 audit of the Bertrand prime-window step used in
`Erdos44.sidon_set_lower_bound` (`google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/44.lean`).
-/

namespace Erdos44BertrandAudit

theorem bertrand_sidon_prime_window (N : ℕ) (hN : 4 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 - 1 ≤ N ∧ N ≤ (2 * p) ^ 2 := by
  let M : ℕ := Nat.sqrt N
  have hM_ge : 2 ≤ M := by
    rw [Nat.le_sqrt]
    omega
  let m : ℕ := M / 2
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  have hp_le_M : p ≤ M := by omega
  have hp2_le_N : p ^ 2 - 1 ≤ N := by
    have h1 : p ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hp_le_M 2
    have h2 : M ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    omega
  have hN_lt : N < (M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  have hM1_le : M + 1 ≤ 2 * p := by omega
  have hN_le : N ≤ (2 * p) ^ 2 := le_trans (le_of_lt hN_lt) (Nat.pow_le_pow_left hM1_le 2)
  exact ⟨p, hp, hp2_le_N, hN_le⟩

#print axioms bertrand_sidon_prime_window

end Erdos44BertrandAudit
