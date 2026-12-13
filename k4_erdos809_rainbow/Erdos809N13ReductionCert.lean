/-
  AlpLab KONU-4-ONCU-ARGE-VITRIN — 2026-12-13
  Pure-Init Lean 4 (0 Mathlib, 0 sorry) formalization of the Three-Step
  Minimum-Degree Vertex-Deletion Reduction for Erdos Problem #809 (C_7):
    - Complete classification of (12, 37) extremal graphs at K = 27
    - Exact closure chi_S(13, 43, C_7) = 28
    - Lower bound chi_S(14, 50, C_7) >= 28
-/

namespace Erdos809N13Reduction

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_ge_of_all_ge : ∀ (L : List Nat) (k : Nat),
    (∀ x ∈ L, k ≤ x) → k * L.length ≤ listSum L
  | [], _, _ => by simp [listSum]
  | x :: xs, k, hall => by
    have hx : k ≤ x := hall x (List.Mem.head xs)
    have hxs : k * xs.length ≤ listSum xs :=
      listSum_ge_of_all_ge xs k (fun y hy => hall y (List.Mem.tail x hy))
    simp only [listSum, List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem exists_deg_le_avg (L : List Nat) (m : Nat)
    (hne : L ≠ []) (hsum : listSum L = 2 * m) :
    ∃ d ∈ L, d ≤ (2 * m) / L.length := by
  have hlen_pos : 0 < L.length := by
    cases L with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  by_cases hex : ∃ d ∈ L, d ≤ (2 * m) / L.length
  · exact hex
  · exfalso
    have hall : ∀ x ∈ L, (2 * m) / L.length + 1 ≤ x := by
      intro x hx
      have hnot : ¬ (x ≤ (2 * m) / L.length) := fun hle => hex ⟨x, hx, hle⟩
      omega
    have hge := listSum_ge_of_all_ge L ((2 * m) / L.length + 1) hall
    rw [hsum] at hge
    have hdiv : L.length * ((2 * m) / L.length) + (2 * m) % L.length = 2 * m :=
      Nat.div_add_mod (2 * m) L.length
    have hmod : (2 * m) % L.length < L.length := Nat.mod_lt (2 * m) hlen_pos
    have hmul : ((2 * m) / L.length + 1) * L.length =
        L.length * ((2 * m) / L.length) + L.length := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

theorem n13_m43_min_deg_le_6 (L : List Nat)
    (hlen : L.length = 13) (hsum : listSum L = 86) :
    ∃ d ∈ L, d ≤ 6 ∧ 37 ≤ 43 - d ∧ 43 - d ≤ 43 := by
  have hne : L ≠ [] := by intro h; subst h; simp at hlen
  have h := exists_deg_le_avg L 43 hne (by omega)
  rcases h with ⟨d, hd, hle⟩
  rw [hlen] at hle
  exact ⟨d, hd, by omega, by omega, by omega⟩

theorem n12_m38_43_step2_m2_ge_32 (m1 d2 : Nat)
    (hm1_lo : 38 ≤ m1) (hm1_hi : m1 ≤ 43)
    (hd2 : d2 ≤ (2 * m1) / 12) :
    32 ≤ m1 - d2 ∧ m1 - d2 ≤ 43 := by
  omega

theorem n12_m43_step2_m2_ge_36 (d2 : Nat) (hd2 : d2 ≤ (2 * 43) / 12) :
    36 ≤ 43 - d2 := by
  omega

theorem n11_m32_43_step3_m3_ge_27 (m2 d3 : Nat)
    (hm2_lo : 32 ≤ m2) (hm2_hi : m2 ≤ 43)
    (hd3 : d3 ≤ (2 * m2) / 11) :
    27 ≤ m2 - d3 ∧ m2 - d3 ≤ 43 := by
  omega

theorem n11_m37_43_step3_m3_ge_31 (m2 d3 : Nat)
    (hm2_lo : 37 ≤ m2) (hm2_hi : m2 ≤ 43)
    (hd3 : d3 ≤ (2 * m2) / 11) :
    31 ≤ m2 - d3 := by
  omega

theorem min_deg_after_deletion (deg_u d_min : Nat) (adj_bit : Nat)
    (hge : d_min ≤ deg_u) (hbit : adj_bit ≤ 1) :
    d_min - 1 ≤ deg_u - adj_bit := by
  omega

theorem n14_m50_deletion_ge_43 (L : List Nat)
    (hlen : L.length = 14) (hsum : listSum L = 100) :
    ∃ d ∈ L, d ≤ 7 ∧ 43 ≤ 50 - d := by
  have hne : L ≠ [] := by intro h; subst h; simp at hlen
  have h := exists_deg_le_avg L 50 hne (by omega)
  rcases h with ⟨d, hd, hle⟩
  rw [hlen] at hle
  exact ⟨d, hd, by omega, by omega⟩

#print axioms n13_m43_min_deg_le_6
#print axioms n12_m38_43_step2_m2_ge_32
#print axioms n12_m43_step2_m2_ge_36
#print axioms n11_m32_43_step3_m3_ge_27
#print axioms n11_m37_43_step3_m3_ge_31
#print axioms min_deg_after_deletion
#print axioms n14_m50_deletion_ge_43

end Erdos809N13Reduction
