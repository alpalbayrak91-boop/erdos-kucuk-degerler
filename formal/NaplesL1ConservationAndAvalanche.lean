/-!
# 1-Naples Parking Rule: L1 Displacement Conservation Law and Sharp Avalanche Bounds

Pure-Init Lean 4 formalization of the universal algebraic and inductive laws
governing classical vs. 1-Naples parking:
1. Stepwise L1 dichotomy: `|s - p| + p = s + 2 * [s < p]` whenever `s >= p` or `s + 1 = p`.
2. Trajectory conservation law: `disp_1 = disp_0 + 2 * B` for all valid outcome permutations.
3. Non-negativity (`disp_1 >= disp_0`), parity (`2 | (disp_1 - disp_0)`), and strict increase
   equivalence (`disp_1 > disp_0 <-> B >= 1`).
4. Spot-barrier sharp upper bound: `sum_{x=0}^n I(x) <= n - 2` whenever `I(0)=I(1)=I(n)=false`.
5. Near-maximal cascade recurrence & convexity laws for `T(n, n-3) = 2^(n-1) + triNum(n) - 1`.
-/

namespace NaplesL1Conservation

def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def isBackward (pref spot : Nat) : Nat :=
  if spot < pref then 1 else 0

theorem step_l1_conservation (pref spot : Nat)
    (h : spot ≥ pref ∨ (pref ≥ 1 ∧ spot + 1 = pref)) :
    natAbsDiff spot pref + pref = spot + 2 * isBackward pref spot := by
  unfold natAbsDiff isBackward
  cases h with
  | inl hge =>
    have hnotlt : ¬ (spot < pref) := by omega
    simp [hge, hnotlt]
  | inr hback =>
    have hlt : spot < pref := by omega
    have hnotge : ¬ (spot ≥ pref) := by omega
    simp [hlt, hnotge]
    omega

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def trajDisp : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, s :: ss => natAbsDiff s p + trajDisp ps ss

def trajBackward : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, s :: ss => isBackward p s + trajBackward ps ss

def ValidClassicalTraj : List Nat → List Nat → Prop
  | [], [] => True
  | p :: ps, s :: ss => s ≥ p ∧ ValidClassicalTraj ps ss
  | _, _ => False

def ValidOneNaplesTraj : List Nat → List Nat → Prop
  | [], [] => True
  | p :: ps, s :: ss => (s ≥ p ∨ (p ≥ 1 ∧ s + 1 = p)) ∧ ValidOneNaplesTraj ps ss
  | _, _ => False

theorem classical_traj_disp_add_pref_sum :
    ∀ (prefs spots : List Nat), ValidClassicalTraj prefs spots →
      trajDisp prefs spots + listSum prefs = listSum spots
  | [], [], _ => rfl
  | p :: ps, s :: ss, ⟨hge, hrest⟩ => by
    have ih := classical_traj_disp_add_pref_sum ps ss hrest
    have hstep : natAbsDiff s p + p = s := by
      unfold natAbsDiff
      simp [hge]
    simp [trajDisp, listSum] at *
    omega

theorem one_naples_traj_disp_add_pref_sum :
    ∀ (prefs spots : List Nat), ValidOneNaplesTraj prefs spots →
      trajDisp prefs spots + listSum prefs = listSum spots + 2 * trajBackward prefs spots
  | [], [], _ => rfl
  | p :: ps, s :: ss, ⟨hdich, hrest⟩ => by
    have ih := one_naples_traj_disp_add_pref_sum ps ss hrest
    have hstep := step_l1_conservation p s hdich
    simp [trajDisp, listSum, trajBackward] at *
    omega

theorem naples_l1_conservation_law (prefs spots0 spots1 : List Nat)
    (h0 : ValidClassicalTraj prefs spots0)
    (h1 : ValidOneNaplesTraj prefs spots1)
    (hsum : listSum spots1 = listSum spots0) :
    trajDisp prefs spots1 = trajDisp prefs spots0 + 2 * trajBackward prefs spots1 := by
  have e0 := classical_traj_disp_add_pref_sum prefs spots0 h0
  have e1 := one_naples_traj_disp_add_pref_sum prefs spots1 h1
  omega

theorem no_strict_l1_braess_decrease (prefs spots0 spots1 : List Nat)
    (h0 : ValidClassicalTraj prefs spots0)
    (h1 : ValidOneNaplesTraj prefs spots1)
    (hsum : listSum spots1 = listSum spots0) :
    trajDisp prefs spots0 ≤ trajDisp prefs spots1 := by
  have hcons := naples_l1_conservation_law prefs spots0 spots1 h0 h1 hsum
  omega

theorem strict_l1_increase_iff_pos_backward (prefs spots0 spots1 : List Nat)
    (h0 : ValidClassicalTraj prefs spots0)
    (h1 : ValidOneNaplesTraj prefs spots1)
    (hsum : listSum spots1 = listSum spots0) :
    trajDisp prefs spots1 > trajDisp prefs spots0 ↔ trajBackward prefs spots1 ≥ 1 := by
  have hcons := naples_l1_conservation_law prefs spots0 spots1 h0 h1 hsum
  omega

theorem l1_excess_always_even (prefs spots0 spots1 : List Nat)
    (h0 : ValidClassicalTraj prefs spots0)
    (h1 : ValidOneNaplesTraj prefs spots1)
    (hsum : listSum spots1 = listSum spots0) :
    (trajDisp prefs spots1 - trajDisp prefs spots0) % 2 = 0 := by
  have hcons := naples_l1_conservation_law prefs spots0 spots1 h0 h1 hsum
  omega

def indicatorPrefixSum (I : Nat → Bool) : Nat → Nat
  | 0 => if I 0 then 1 else 0
  | k + 1 => indicatorPrefixSum I k + (if I (k + 1) then 1 else 0)

theorem indicator_prefix_bound_from_two (I : Nat → Bool)
    (h0 : I 0 = false) (h1 : I 1 = false) :
    ∀ m : Nat, indicatorPrefixSum I (m + 1) ≤ m
  | 0 => by simp [indicatorPrefixSum, h0, h1]
  | m + 1 => by
    have ih := indicator_prefix_bound_from_two I h0 h1 m
    rw [indicatorPrefixSum]
    cases I (m + 2) <;> simp <;> omega

theorem spot_barrier_avalanche_bound (I : Nat → Bool) (n : Nat)
    (hn : n ≥ 2) (h0 : I 0 = false) (h1 : I 1 = false) (hbar : I n = false) :
    indicatorPrefixSum I n ≤ n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hpre := indicator_prefix_bound_from_two I h0 h1 m
  rw [indicatorPrefixSum]
  simp [hbar]
  omega

def triNum : Nat → Nat
  | 0 => 0
  | k + 1 => triNum k + (k + 1)

theorem two_mul_triNum : ∀ k : Nat, 2 * triNum k = k * (k + 1)
  | 0 => rfl
  | k + 1 => by
    have ih := two_mul_triNum k
    rw [triNum, Nat.left_distrib, ih]
    calc k * (k + 1) + 2 * (k + 1)
      _ = (k + 2) * (k + 1) := by rw [Nat.right_distrib k 2 (k + 1)]
      _ = (k + 1) * (k + 2) := Nat.mul_comm (k + 2) (k + 1)

/-- For k = n - 1 (n = k + 1 >= 1), `T(n, n-3) = 2^k + triNum(k+1) - 1 = 2^k + triNum(k) + k`. -/
def nearMaxCascadeAux (k : Nat) : Nat :=
  2 ^ k + triNum k + k

theorem nearMaxCascadeAux_eq_closed_form (k : Nat) :
    nearMaxCascadeAux k + 1 = 2 ^ k + triNum (k + 1) := by
  unfold nearMaxCascadeAux
  have ht : triNum (k + 1) = triNum k + (k + 1) := rfl
  rw [ht]
  omega

theorem near_max_cascade_step (k : Nat) :
    nearMaxCascadeAux (k + 1) = nearMaxCascadeAux k + (2 ^ k + k + 2) := by
  unfold nearMaxCascadeAux
  have hp1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have ht : triNum (k + 1) = triNum k + (k + 1) := rfl
  rw [ht, hp1]
  omega

theorem near_max_cascade_second_diff_step (k : Nat) :
    nearMaxCascadeAux (k + 2) + nearMaxCascadeAux k =
      2 * nearMaxCascadeAux (k + 1) + (2 ^ k + 1) := by
  have s1 := near_max_cascade_step k
  have s2 := near_max_cascade_step (k + 1)
  have hp1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [show (k + 1) + 1 = k + 2 from rfl] at s2
  rw [s2, s1, hp1]
  omega

#print axioms naples_l1_conservation_law
#print axioms spot_barrier_avalanche_bound
#print axioms two_mul_triNum
#print axioms near_max_cascade_second_diff_step

end NaplesL1Conservation
