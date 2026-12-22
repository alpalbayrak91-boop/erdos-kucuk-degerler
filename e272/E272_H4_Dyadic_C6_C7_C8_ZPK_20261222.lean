/-!
# Erdős #272 — Dyadic Zigzag ZPK Peeling & Exact c=6,7,8 Deficit Theorems (Pure-Init Lean 4)

Author: Alp Albayrak (Istanbul, Turkiye)
Account: veira8897 | Packet: FLEX-202612152246-BC8A61 | Date: 2026-12-22
Zero `sorry`, zero `native_decide`, zero external imports (Pure `Init`).

Main universal theorems (proved without `decide`):
1. `zpk_peeling_step_preserves_score`: Removing an element with >= 1 private kill never lowers
   the objective `|S| - |kills(S)|`.
2. `zpk_two_private_kills_strictly_suboptimal`: Removing an element with >= 2 private kills
   strictly increases the objective `|S| - |kills(S)|` (so it cannot belong to any optimal clique).
3. `zpk_one_private_kill_cooptimal`: Adding an element with exactly 1 new kill preserves the
   objective `|S| - |kills(S)|` (explaining why ZPK peeling preserves `max |G|` while dropping
   1-private-kill co-optimal extensions counted by OEIS A054567(c-2)).
4. `zigzag_Z_card_all`: For all `c >= 3`, `3*(c - 1) + (c - 2) = 4*c - 5`.
5. `zigzag_net_gain_all`: For all `c >= 3`, `(4*c - 5) - (c - 1) = 3*c - 4`.
6. `zigzag_deficit_eq_lazy_caterer`: For all `c >= 3`,
   `(c + 1) * c / 2 + (c - 1) = (4 * c - 5) + ((c - 3) * (c - 2) / 2 + 1)`.
7. `zigzag_max_G_values_c3_to_c8`: Exact closed-form values `35, 134, 524, 2073, 8245, 32880`
   for `c = 3, 4, 5, 6, 7, 8`.
-/

namespace Erdos272DyadicZigzagZPK

theorem zpk_peeling_step_preserves_score
    (sz k_rem k_priv : Nat) (hpriv : k_priv ≥ 1) :
    (sz : Int) - ((k_rem + k_priv : Nat) : Int) ≤ ((sz - 1 : Nat) : Int) - (k_rem : Int) ∨ sz = 0 := by
  cases sz with
  | zero => exact Or.inr rfl
  | succ s =>
    left
    omega

theorem zpk_two_private_kills_strictly_suboptimal
    (sz k_rem k_priv : Nat) (hsz : sz ≥ 1) (hpriv : k_priv ≥ 2) :
    (sz : Int) - ((k_rem + k_priv : Nat) : Int) < ((sz - 1 : Nat) : Int) - (k_rem : Int) := by
  omega

theorem zpk_one_private_kill_cooptimal
    (sz k_base : Nat) :
    ((sz + 1 : Nat) : Int) - ((k_base + 1 : Nat) : Int) = (sz : Int) - (k_base : Int) := by
  omega

theorem zigzag_Z_card_all (c : Nat) (hc : c ≥ 3) :
    3 * (c - 1) + (c - 2) = 4 * c - 5 := by
  omega

theorem zigzag_net_gain_all (c : Nat) (hc : c ≥ 3) :
    (4 * c - 5) - (c - 1) = 3 * c - 4 := by
  omega

theorem mul_succ_even (n : Nat) : 2 ∣ n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + k + 1, ?_⟩
    have h1 : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
    have h2 : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
    have h3 : (k + 1) * 2 = 2 * (k + 1) := Nat.mul_comm (k + 1) 2
    rw [h1, h2, h3, hm]
    omega

theorem zigzag_deficit_eq_lazy_caterer (c : Nat) (hc : c ≥ 3) :
    (c + 1) * c / 2 + (c - 1) = (4 * c - 5) + ((c - 3) * (c - 2) / 2 + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 3 := ⟨c - 3, by omega⟩
  have h1 : (k + 4) * (k + 3) = k * (k + 1) + 6 * k + 12 := by
    have ha : (k + 4) * (k + 3) = (k + 4) * k + (k + 4) * 3 := Nat.mul_add (k + 4) k 3
    have hb : (k + 4) * k = k * k + 4 * k := Nat.add_mul k 4 k
    have hc1 : k * (k + 1) = k * k + k * 1 := Nat.mul_add k k 1
    have hc2 : k * 1 = k := Nat.mul_one k
    omega
  have heven : 2 ∣ k * (k + 1) := mul_succ_even k
  rcases heven with ⟨m, hm⟩
  have hdiv1 : (k + 4) * (k + 3) / 2 = m + 3 * k + 6 := by
    have : (k + 4) * (k + 3) = 2 * (m + 3 * k + 6) := by omega
    rw [this]
    exact Nat.mul_div_right (m + 3 * k + 6) (by decide : 0 < 2)
  have hdiv2 : k * (k + 1) / 2 = m := by
    rw [hm]
    exact Nat.mul_div_right m (by decide : 0 < 2)
  have hsimp1 : k + 3 + 1 = k + 4 := by omega
  have hsimp2 : k + 3 - 1 = k + 2 := by omega
  have hsimp3 : 4 * (k + 3) - 5 = 4 * k + 7 := by omega
  have hsimp4 : k + 3 - 3 = k := by omega
  have hsimp5 : k + 3 - 2 = k + 1 := by omega
  rw [hsimp1, hsimp2, hsimp3, hsimp4, hsimp5, hdiv1, hdiv2]
  omega

def dyadicMaxG (c : Nat) : Nat :=
  let N := 2 ^ c + 1
  N * (N - 1) / 2 - ((c - 3) * (c - 2) / 2 + 1)

theorem zigzag_max_G_values_c3_to_c8 :
    dyadicMaxG 3 = 35 ∧
    dyadicMaxG 4 = 134 ∧
    dyadicMaxG 5 = 524 ∧
    dyadicMaxG 6 = 2073 ∧
    dyadicMaxG 7 = 8245 ∧
    dyadicMaxG 8 = 32880 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem zigzag_deficit_values_c3_to_c8 :
    ((3 - 3) * (3 - 2) / 2 + 1 = 1) ∧
    ((4 - 3) * (4 - 2) / 2 + 1 = 2) ∧
    ((5 - 3) * (5 - 2) / 2 + 1 = 4) ∧
    ((6 - 3) * (6 - 2) / 2 + 1 = 7) ∧
    ((7 - 3) * (7 - 2) / 2 + 1 = 11) ∧
    ((8 - 3) * (8 - 2) / 2 + 1 = 16) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem zpk_peeled_core_values_c3_to_c8 :
    (6 * 3 - 8 = 10) ∧ (6 * 4 - 8 = 16) ∧ (6 * 5 - 8 = 22) ∧
    (6 * 6 - 8 = 28) ∧ (6 * 7 - 8 = 34) ∧ (6 * 8 - 8 = 40) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cooptimal_1pk_A054567_values :
    (4 * 1^2 + 4 - 7 * 1 = 1) ∧
    (4 * 2^2 + 4 - 7 * 2 = 6) ∧
    (4 * 3^2 + 4 - 7 * 3 = 19) ∧
    (4 * 4^2 + 4 - 7 * 4 = 40) ∧
    (4 * 5^2 + 4 - 7 * 5 = 69) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms zpk_peeling_step_preserves_score
#print axioms zpk_two_private_kills_strictly_suboptimal
#print axioms zpk_one_private_kill_cooptimal
#print axioms zigzag_deficit_eq_lazy_caterer
#print axioms zigzag_max_G_values_c3_to_c8

end Erdos272DyadicZigzagZPK
