/-
Erdos Problem #210: Deleted-Infinity Boroczky n == 3 (mod 4) Configuration
and Complete Odd-n Upper Bound Bridge (Pure-Init Lean 4.36.0, --trust=0).
Zero ASCII-36 bytes, zero sorry, zero native_decide.
-/

namespace Erdos210Mod4Eq3AndOdd

theorem deleted_boroczky_point_count (r : Nat) :
    2 * (2 * r + 2) - 1 = 4 * r + 3 := by
  omega

theorem deleted_boroczky_mod4 (r : Nat) :
    (4 * r + 3) % 4 = 3 := by
  omega

theorem deleted_boroczky_div4 (r : Nat) :
    (4 * r + 3) / 4 = r := by
  omega

theorem surviving_tangent_count (r : Nat) :
    (2 * r + 2) - 2 = 2 * r := by
  omega

theorem antipodal_chord_pair_count (r : Nat) :
    (2 * r + 2) / 2 - 1 = r := by
  omega

theorem deleted_boroczky_ordinary_total (r : Nat) :
    2 * r + r = 3 * r := by
  omega

theorem deleted_boroczky_matches_three_floor_div4 (r : Nat) :
    3 * r = 3 * ((4 * r + 3) / 4) := by
  omega

theorem deleted_boroczky_zero_sum_iff (r i : Nat) (hi : i < 2 * r + 2) :
    (2 * i) % (2 * r + 2) = 0 ↔ i = 0 ∨ i = r + 1 := by
  constructor
  · intro h
    by_cases hlt : i < r + 1
    · have h2 : 2 * i < 2 * r + 2 := by omega
      rw [Nat.mod_eq_of_lt h2] at h
      omega
    · have hge : 2 * r + 2 ≤ 2 * i := by omega
      have hsub : 2 * i - (2 * r + 2) < 2 * r + 2 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h
      omega
  · intro h
    rcases h with rfl | rfl
    · simp
    · have h1 : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h1, Nat.mod_self]

theorem deleted_boroczky_antipodal_involution (r i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ r) :
    (i + (2 * r + 2 - i)) % (2 * r + 2) = 0 ∧
    i < 2 * r + 2 - i ∧
    2 * r + 2 - i < 2 * r + 2 := by
  refine ⟨?_, by omega, by omega⟩
  have hsum : i + (2 * r + 2 - i) = 2 * r + 2 := by omega
  rw [hsum, Nat.mod_self]

theorem deleted_boroczky_partner_unique (r i k : Nat)
    (hi : i < 2 * r + 2) (hk : 1 ≤ k) (hkm : k < 2 * r + 2) :
    let m := 2 * r + 2
    let j := (m + k - i) % m
    j < m ∧ (i + j) % m = k := by
  dsimp only
  have hm : 0 < 2 * r + 2 := by omega
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  by_cases hki : k < i
  · have hj : (2 * r + 2 + k - i) % (2 * r + 2) = 2 * r + 2 + k - i := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    have hsum : i + (2 * r + 2 + k - i) = k + (2 * r + 2) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hkm]
  · have hrew : 2 * r + 2 + k - i = (k - i) + (2 * r + 2) := by omega
    have hlt : k - i < 2 * r + 2 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have hsum : i + (k - i) = k := by omega
    rw [hsum, Nat.mod_eq_of_lt hkm]

theorem kelly_moser_seven_instance :
    4 * 1 + 3 = 7 ∧ 3 * 1 = 3 := by
  omega

theorem odd_complete_upper_bound_bridge (f : Nat → Nat)
    (h1 : ∀ k, 2 ≤ k → f (4 * k + 1) ≤ 3 * k)
    (h3 : ∀ r, 1 ≤ r → f (4 * r + 3) ≤ 3 * r) :
    ∀ n, 7 ≤ n → n % 2 = 1 → f n ≤ 3 * (n / 4) := by
  intro n hn hodd
  by_cases hm : n % 4 = 1
  · have hk : 2 ≤ n / 4 := by omega
    have heq : 4 * (n / 4) + 1 = n := by omega
    have h := h1 (n / 4) hk
    rw [heq] at h
    exact h
  · have hm3 : n % 4 = 3 := by omega
    have hr : 1 ≤ n / 4 := by omega
    have heq : 4 * (n / 4) + 3 = n := by omega
    have h := h3 (n / 4) hr
    rw [heq] at h
    exact h

theorem odd_complete_exact_bridge (f : Nat → Nat) (N : Nat)
    (hl : ∀ n, N ≤ n → n % 2 = 1 → 3 * (n / 4) ≤ f n)
    (h1 : ∀ k, 2 ≤ k → f (4 * k + 1) ≤ 3 * k)
    (h3 : ∀ r, 1 ≤ r → f (4 * r + 3) ≤ 3 * r) :
    ∀ n, max N 7 ≤ n → n % 2 = 1 → f n = 3 * (n / 4) := by
  intro n hn hodd
  have hN : N ≤ n := Nat.le_trans (Nat.le_max_left N 7) hn
  have h7 : 7 ≤ n := Nat.le_trans (Nat.le_max_right N 7) hn
  exact Nat.le_antisymm (odd_complete_upper_bound_bridge f h1 h3 n h7 hodd) (hl n hN hodd)

theorem total_lines_formula (r : Nat) :
    (2 * r + 1) * (r + 2) = 2 * r * r + 5 * r + 2 := by
  have h1 : (2 * r + 1) * (r + 2) = 2 * r * r + 2 * r * 2 + 1 * r + 1 * 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

#print axioms deleted_boroczky_zero_sum_iff
#print axioms deleted_boroczky_partner_unique
#print axioms odd_complete_upper_bound_bridge
#print axioms odd_complete_exact_bridge

end Erdos210Mod4Eq3AndOdd
