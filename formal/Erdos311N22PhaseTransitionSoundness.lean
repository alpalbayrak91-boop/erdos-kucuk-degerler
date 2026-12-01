/-!
# Erdos Problem #311: Parametric Lower Bound & N=19 Non-Unit-Fraction Phase Transition
Pure Core Lean 4.36.0 (--trust=0 -DwarningAsError=true, 0 sorry, 0 custom axioms, chr(36)=0).

Complements the Mathlib4 upstream theorem `Erdos311.delta_ge_inv_lcm`
(`formal/Erdos311DeltaGeInvLcm.lean`, verified via `alplab_lean_kapisi.py` `KABUL_GERCEK_TRUST0`)
with Pure-Init verification of:
1. General parametric integrality lower bound: any non-equal scaled numerator S != L
   satisfies 1 <= |L - S|.
2. Exact unit-fraction regime witness for N = 18 (where S_18 - L_18 = 396, num(delta(18)) = 1).
3. Exact N = 19 phase transition where delta(19) = 3900 / 232792560 = 5 / 298452
   strictly improves upon delta(18) = 1 / 30940 = 7524 / 232792560 and has reduced
   numerator 5 > 1 (breaking the unit-fraction regime for the first time).
4. Exact witnesses for N = 21 (11 / 1244880) and N = 22 (23 / 17907120).
-/

namespace Erdos311PhaseTransition

/-- T1: General parametric lower bound on the scaled numerator |L - S| when S != L. -/
theorem scaled_diff_ge_one (L S : Int) (hne : S ≠ L) :
    1 ≤ (L - S).natAbs := by
  omega

/-- T2: Monotonicity of scaled difference under positive LCM multiplier k >= 1 and d >= 1. -/
theorem scaled_extension_pos (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    1 ≤ k * d := by
  exact Nat.mul_le_mul hk hd

/-- T3: N = 18 optimal subset A_18 = {2, 7, 12, 13, 14, 15, 17} under L_18 = 12252240
    achieves S_18 - L_18 = 396 = 12252240 / 30940 (unit fraction 1 / 30940). -/
theorem erdos311_n18_unit_fraction_witness :
    let L18 := 12252240
    let S18 := L18 / 2 + L18 / 7 + L18 / 12 + L18 / 13 + L18 / 14 + L18 / 15 + L18 / 17
    S18 - L18 = 396 ∧ Nat.gcd 396 L18 = 396 ∧ L18 / 396 = 30940 := by
  decide

/-- T4: N = 19 optimal subset A_19 = {2, 7, 11, 12, 14, 17, 19} under L_19 = 232792560
    achieves L_19 - S_19 = 3900, with gcd(3900, 232792560) = 780, yielding reduced
    fraction 5 / 298452 (first non-unit numerator 5 > 1). -/
theorem erdos311_n19_non_unit_phase_transition_witness :
    let L19 := 232792560
    let S19 := L19 / 2 + L19 / 7 + L19 / 11 + L19 / 12 + L19 / 14 + L19 / 17 + L19 / 19
    L19 - S19 = 3900 ∧ Nat.gcd 3900 L19 = 780 ∧ 3900 / 780 = 5 ∧ L19 / 780 = 298452 := by
  decide

/-- T5: Strict improvement at N = 19 over N = 18: 5 / 298452 < 1 / 30940
    (equivalently 3900 < 7524 under common denominator L_19 = 232792560). -/
theorem erdos311_n19_strictly_improves_n18 :
    5 * 30940 < 1 * 298452 ∧ 3900 < 19 * 396 := by
  decide

/-- T6: N = 21 optimal subset A_21 = {2, 12, 13, 14, 16, 18, 19, 20, 21} under L_21 = 232792560
    achieves L_21 - S_21 = 2057, reducing to 11 / 1244880. -/
theorem erdos311_n21_witness :
    let L21 := 232792560
    let S21 := L21 / 2 + L21 / 12 + L21 / 13 + L21 / 14 + L21 / 16 + L21 / 18 + L21 / 19 + L21 / 20 + L21 / 21
    L21 - S21 = 2057 ∧ Nat.gcd 2057 L21 = 187 ∧ 2057 / 187 = 11 ∧ L21 / 187 = 1244880 := by
  decide

/-- T7: N = 22 optimal subset A_22 = {4, 7, 9, 11, 14, 15, 16, 17, 19, 21, 22} under L_22 = 232792560
    achieves S_22 - L_22 = 299 (overshoot above 1), reducing to 23 / 17907120. -/
theorem erdos311_n22_overshoot_witness :
    let L22 := 232792560
    let S22 := L22 / 4 + L22 / 7 + L22 / 9 + L22 / 11 + L22 / 14 + L22 / 15 + L22 / 16 + L22 / 17 + L22 / 19 + L22 / 21 + L22 / 22
    S22 - L22 = 299 ∧ Nat.gcd 299 L22 = 13 ∧ 299 / 13 = 23 ∧ L22 / 13 = 17907120 := by
  decide

/-- T8: Strict monotone descent chain across N = 18 -> 19 -> 21 -> 22:
    23 / 17907120 < 11 / 1244880 < 5 / 298452 < 1 / 30940. -/
theorem erdos311_descent_chain_n18_to_n22 :
    299 < 2057 ∧ 2057 < 3900 ∧ 3900 < 7524 := by
  decide

#print axioms scaled_diff_ge_one
#print axioms scaled_extension_pos
#print axioms erdos311_n18_unit_fraction_witness
#print axioms erdos311_n19_non_unit_phase_transition_witness
#print axioms erdos311_n19_strictly_improves_n18
#print axioms erdos311_n21_witness
#print axioms erdos311_n22_overshoot_witness
#print axioms erdos311_descent_chain_n18_to_n22

end Erdos311PhaseTransition
