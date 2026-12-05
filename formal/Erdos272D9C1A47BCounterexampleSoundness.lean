/-!
# Independent Lean 4.36.0 Proof for BLG-D9C1A47B (Infinite Counterexample Family F_{2k})

Proves unconditionally for all integers `k >= 3` / `k >= 4` (every even `N = 2k >= 8`):
1. `A_cap_Q4_is_AP3`: `{2, k+1, 2k}` is a 3-term arithmetic progression with step `k - 1`.
2. `A_not_AP4`: `{1, 2, k+1, 2k}` is not an arithmetic progression for `k >= 3`.
3. `shifted_A_all_three_pairs_bad`: All 3 pairs from shifted `A \ {1} = {1, k, 2k-1}` are bad pairs.
4. `family_size_eq_choose2`: `|F_{2k}| = 4 + 1 + (2k-3) + (C(2k-1,2) - 3) = C(2k, 2)`.
5. `z1_violates_deltaB_and_satisfies_deltaBStar`: At `z=1`, `Delta_B = +1 > 0`, `S_Z = 2`, `Delta_B* = -1 <= 0`.
6. `deltaB_sub_deltaBStar_eq_surplusZ`: Universal identity `Delta_B - Delta_B* = S_Z`.
7. `quadratic_avoider_dominance`: For `k >= 4`, `C(2k-2, 2) >= 2k - 1`.

Does NOT use `sorry`, `admit`, `axiom`, `decide`, or `native_decide`.
Does NOT prove the global Erdos #272 conjecture `t(N) = B(N)`.
-/

namespace AlpLab.Konu3.Erdos272D9C1A47B

def IsAP3 (x y z : Nat) : Prop :=
  x < y ∧ y < z ∧ y - x = z - y

theorem A_cap_Q4_is_AP3 (k : Nat) (hk : 3 ≤ k) : IsAP3 2 (k + 1) (2 * k) := by
  unfold IsAP3
  omega

theorem A_not_AP4 (k : Nat) (hk : 3 ≤ k) : (k + 1) - 2 ≠ 2 - 1 := by
  omega

def IsBadPosPair (u v : Nat) : Prop :=
  u < v ∧ v ≠ 2 * u

theorem shifted_A_all_three_pairs_bad (k : Nat) (hk : 3 ≤ k) :
    IsBadPosPair 1 k ∧ IsBadPosPair 1 (2 * k - 1) ∧ IsBadPosPair k (2 * k - 1) := by
  unfold IsBadPosPair
  omega

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

theorem family_size_eq_choose2 (k : Nat) (hk : 3 ≤ k) :
    4 + 1 + (2 * k - 3) + (choose2 (2 * k - 1) - 3) = choose2 (2 * k) := by
  unfold choose2
  have h_sub : 2 * k - 1 - 1 = 2 * (k - 1) := by omega
  have h1 : (2 * k - 1) * (2 * k - 1 - 1) / 2 = (2 * k - 1) * (k - 1) := by
    rw [h_sub, ← Nat.mul_assoc, Nat.mul_comm (2 * k - 1) 2, Nat.mul_assoc]
    exact Nat.mul_div_right _ (by omega)
  have h2 : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_div_right _ (by omega)
  rw [h1, h2]
  have h3 : 3 ≤ (2 * k - 1) * (k - 1) := by
    have hle := Nat.mul_le_mul (show 5 ≤ 2 * k - 1 by omega) (show 2 ≤ k - 1 by omega)
    omega
  have h4 : k * (2 * k - 1) = (2 * k - 1) * (k - 1) + (2 * k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
      have hsucc : (2 * (m + 1) - 1) * (m + 1) = (2 * (m + 1) - 1) * m + (2 * (m + 1) - 1) := by
        rw [Nat.mul_succ]
      rw [Nat.mul_comm] at hsucc
      simpa using hsucc
  omega

def deltaB (a c_u pi k_pi g : Int) : Int := a - (1 + c_u + pi - k_pi - g)
def deltaBStar (a c_u k_union_pi z_cnt : Int) : Int := a - (1 + c_u + k_union_pi - z_cnt)
def surplusZ (k_cnt g z_cnt : Int) : Int := k_cnt + g - z_cnt

theorem z1_violates_deltaB_and_satisfies_deltaBStar :
    deltaB 4 2 1 1 0 = 1 ∧
    surplusZ 3 0 1 = 2 ∧
    deltaBStar 4 2 3 1 = -1 := by
  unfold deltaB deltaBStar surplusZ
  omega

theorem deltaB_sub_deltaBStar_eq_surplusZ (a c_u pi k_cnt k_pi g z_cnt : Int) :
    deltaB a c_u pi k_pi g - deltaBStar a c_u (k_cnt + pi - k_pi) z_cnt = surplusZ k_cnt g z_cnt := by
  unfold deltaB deltaBStar surplusZ
  omega

theorem quadratic_avoider_dominance (k : Nat) (hk : 4 ≤ k) :
    choose2 (2 * k - 2) ≥ 2 * k - 1 := by
  unfold choose2
  have h_even : 2 * k - 2 = 2 * (k - 1) := by omega
  have h_odd : 2 * k - 2 - 1 = 2 * k - 3 := by omega
  have h1 : (2 * k - 2) * (2 * k - 2 - 1) / 2 = (k - 1) * (2 * k - 3) := by
    rw [h_odd, h_even, Nat.mul_assoc]
    exact Nat.mul_div_right _ (by omega)
  rw [h1]
  have hge3 : 3 ≤ k - 1 := by omega
  have hmul : 3 * (2 * k - 3) ≤ (k - 1) * (2 * k - 3) := Nat.mul_le_mul_right (2 * k - 3) hge3
  omega

end AlpLab.Konu3.Erdos272D9C1A47B

#print axioms AlpLab.Konu3.Erdos272D9C1A47B.A_cap_Q4_is_AP3
#print axioms AlpLab.Konu3.Erdos272D9C1A47B.A_not_AP4
#print axioms AlpLab.Konu3.Erdos272D9C1A47B.shifted_A_all_three_pairs_bad
#print axioms AlpLab.Konu3.Erdos272D9C1A47B.family_size_eq_choose2
#print axioms AlpLab.Konu3.Erdos272D9C1A47B.z1_violates_deltaB_and_satisfies_deltaBStar
#print axioms AlpLab.Konu3.Erdos272D9C1A47B.deltaB_sub_deltaBStar_eq_surplusZ
#print axioms AlpLab.Konu3.Erdos272D9C1A47B.quadratic_avoider_dominance
