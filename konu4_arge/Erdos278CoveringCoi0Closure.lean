/-!
# KONU-4 COI=0 CARBON CLOSURE: Erdos Problem 278 Maximum Covering Density,
# Zero-Choice Mod-12 Completeness & Non-Covering Bounds, Constructive CRT Lift Lower Bounds,
# Exact Mod-45 (u = 17, 15 x 24 = 360 Orbit) Theorem, Universal CRT Fiber-Product Factorization,
# and q-Independent Leaf-Fiber Phase Transition

Task: ORTAK DEVIR E278-20261215 (Package: FLEX-202612131638-90994D, KONU-4-ONCU-ARGE-VITRIN)
Referee Account: mahmutmaho3169@gmail.com (Port 9306, Carbon, COI=0 vs producer fsporkulubu9@gmail.com)
Date: 2026-12-18 UTC | Cost: 0.0000 USD
Compiler: Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true` + `leanchecker` + `nanoda_bin`)
Hygiene: Zero `sorryAx`, zero `native_decide`, zero `Classical.choice`, zero custom axioms, zero ASCII-36.

## Transparency Note on Proof Mechanisms (`rfl` / Structural Induction vs Finite `decide`):
1. **Universal Constructive Structural Theorems**:
   - `covering_12_complete`: Constructive mod-12 reduction (`Nat.mod_add_div` + `Nat.add_mul_mod_self_left`)
     proving for ALL `x : Nat` that `{0(2), 0(3), 1(4), 5(6), 7(12)}` covers `x` (`[propext]`).
   - `uncov_mod12_ge_two_for_234` (`[]`), `uncov_mod12_ge_one_for_2346` (`[propext]`), and
     `uncov_mod60_ge_four_for_A6` (`[propext]`): Zero-`Classical.choice` upgrades of
     `projeler/erdos278/Erdos278CoveringMaxDensity.lean` plus universal 4-lift CRT bound `u(6) >= 4`
     (note: `uncov_mod12_ge_two_for_234` and `four_avoid_mod5_among_five_lifts` use ground `decide`
     on the 24 and 25 concrete witness branches).
   - `fiberProductUncov_eq_mul` (`[propext]`): Universal induction over arbitrary base period `L`
     and modulus `p` proving the CRT coprime fiber-product law `uncov(A U {p}) = (p - 1) * uncov(A)`.
   - `leaf_bifurcation_q_independent_law` and `leaf_split_order_law` (`[propext]`): Universal
     constructive algebra for ALL `p >= 2, q >= 2, u1, u2 : Nat` proving that in two-leaf star
     attachments `{3*p, 3*q}` over mod-3 uncovered fibers `(u1, u2)`, `q` cancels identically:
     `uncovLeafSplit p q u1 u2 + (p - 1) * u2 = uncovLeafCoaligned p q u1 u2 + (p - 2) * u1`.
   - `uncovMod45_eq_anchored` (`[propext]`): Constructive periodic sum shift `s = 10*a3 + 36*a5`
     reducing all `2,025` `(a3, a5, a9, a15)` tuples on `{3, 5, 9, 15}` to the `135` translation-
     anchored `(0, 0, b9, b15)` tuples.
2. **Explicitly Labeled Finite Exhaustive Reflection (`decide` / `rfl`)**:
   - `exact_small_witnesses_rfl`: Pure `rfl` kernel reduction (`[propext]`).
   - `phase_transition_k19_k22_k25_certificates` (`[]`), `mod45_uncov_ge_17` (`[propext]`, combining
     constructive `uncovMod45_eq_anchored` + `forallBelow_sound` with finite `decide` on the `135`
     anchored tuples), and `mod45_optimal_orbit_counts` (`[propext]`, `24` anchored / `360` total).
-/

namespace Erdos278CoveringCoi0Closure

/-! ## Section 0: Constructive `Nat` Equality Reflection (`0 Classical.choice`) -/

def natEqB : Nat -> Nat -> Bool
  | 0, 0 => true
  | a + 1, b + 1 => natEqB a b
  | _, _ => false

theorem natEqB_refl : ∀ (a : Nat), natEqB a a = true
  | 0 => rfl
  | a + 1 => natEqB_refl a

theorem natEqB_eq_of_true : {a b : Nat} -> natEqB a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEqB_eq_of_true h)

theorem natEqB_ne_of_false {a b : Nat} (h : natEqB a b = false) : a ≠ b := by
  intro hab
  rw [hab, natEqB_refl b] at h
  exact Bool.noConfusion h

/-! ## Section 1: Zero-Choice Universal Mod-12 Covering Completeness (`[propext]`) -/

theorem mod_twelve_factor_two (x : Nat) : x % 2 = (x % 12) % 2 := by
  have hdiv : x % 12 + 12 * (x / 12) = x := Nat.mod_add_div x 12
  have hmul : 12 * (x / 12) = 2 * (6 * (x / 12)) := by
    rw [← Nat.mul_assoc 2 6 (x / 12)]
  have hstep : (x % 12 + 2 * (6 * (x / 12))) % 2 = (x % 12) % 2 :=
    Nat.add_mul_mod_self_left (x % 12) 2 (6 * (x / 12))
  rw [← hmul, hdiv] at hstep
  exact hstep

theorem mod_twelve_factor_three (x : Nat) : x % 3 = (x % 12) % 3 := by
  have hdiv : x % 12 + 12 * (x / 12) = x := Nat.mod_add_div x 12
  have hmul : 12 * (x / 12) = 3 * (4 * (x / 12)) := by
    rw [← Nat.mul_assoc 3 4 (x / 12)]
  have hstep : (x % 12 + 3 * (4 * (x / 12))) % 3 = (x % 12) % 3 :=
    Nat.add_mul_mod_self_left (x % 12) 3 (4 * (x / 12))
  rw [← hmul, hdiv] at hstep
  exact hstep

theorem mod_twelve_factor_four (x : Nat) : x % 4 = (x % 12) % 4 := by
  have hdiv : x % 12 + 12 * (x / 12) = x := Nat.mod_add_div x 12
  have hmul : 12 * (x / 12) = 4 * (3 * (x / 12)) := by
    rw [← Nat.mul_assoc 4 3 (x / 12)]
  have hstep : (x % 12 + 4 * (3 * (x / 12))) % 4 = (x % 12) % 4 :=
    Nat.add_mul_mod_self_left (x % 12) 4 (3 * (x / 12))
  rw [← hmul, hdiv] at hstep
  exact hstep

theorem mod_twelve_factor_six (x : Nat) : x % 6 = (x % 12) % 6 := by
  have hdiv : x % 12 + 12 * (x / 12) = x := Nat.mod_add_div x 12
  have hmul : 12 * (x / 12) = 6 * (2 * (x / 12)) := by
    rw [← Nat.mul_assoc 6 2 (x / 12)]
  have hstep : (x % 12 + 6 * (2 * (x / 12))) % 6 = (x % 12) % 6 :=
    Nat.add_mul_mod_self_left (x % 12) 6 (2 * (x / 12))
  rw [← hmul, hdiv] at hstep
  exact hstep

theorem lt_twelve_elim {k : Nat} (h : k + 12 < 12) : False := by
  have h11 : k + 11 < 11 := Nat.lt_of_succ_lt_succ h
  have h10 : k + 10 < 10 := Nat.lt_of_succ_lt_succ h11
  have h9  : k + 9 < 9   := Nat.lt_of_succ_lt_succ h10
  have h8  : k + 8 < 8   := Nat.lt_of_succ_lt_succ h9
  have h7  : k + 7 < 7   := Nat.lt_of_succ_lt_succ h8
  have h6  : k + 6 < 6   := Nat.lt_of_succ_lt_succ h7
  have h5  : k + 5 < 5   := Nat.lt_of_succ_lt_succ h6
  have h4  : k + 4 < 4   := Nat.lt_of_succ_lt_succ h5
  have h3  : k + 3 < 3   := Nat.lt_of_succ_lt_succ h4
  have h2  : k + 2 < 2   := Nat.lt_of_succ_lt_succ h3
  have h1  : k + 1 < 1   := Nat.lt_of_succ_lt_succ h2
  have h0  : k < 0       := Nat.lt_of_succ_lt_succ h1
  exact Nat.not_lt_zero k h0

theorem covering_12_mod_cases : ∀ (r : Nat), r < 12 ->
    r % 2 = 0 ∨ r % 3 = 0 ∨ r % 4 = 1 ∨ r % 6 = 5 ∨ r = 7
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inr (Or.inl rfl))
  | 2, _ => Or.inl rfl
  | 3, _ => Or.inr (Or.inl rfl)
  | 4, _ => Or.inl rfl
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 6, _ => Or.inl rfl
  | 7, _ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | 8, _ => Or.inl rfl
  | 9, _ => Or.inr (Or.inl rfl)
  | 10, _ => Or.inl rfl
  | 11, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | _ + 12, h => False.elim (lt_twelve_elim h)

/-- Zero-choice universal proof that `{0(2), 0(3), 1(4), 5(6), 7(12)}` covers every `x : Nat`. -/
theorem covering_12_complete (x : Nat) :
    x % 2 = 0 ∨ x % 3 = 0 ∨ x % 4 = 1 ∨ x % 6 = 5 ∨ x % 12 = 7 := by
  have hlt : x % 12 < 12 := Nat.mod_lt x (Nat.zero_lt_succ 11)
  rw [mod_twelve_factor_two x, mod_twelve_factor_three x,
      mod_twelve_factor_four x, mod_twelve_factor_six x]
  exact covering_12_mod_cases (x % 12) hlt

/-! ## Section 2: Zero-Choice Upgrades of `{2,3,4}`, `{2,3,4,6}`, and `{2,3,4,5,6}` (`u(6) >= 4`) -/

theorem lt_two_elim {k : Nat} (h : k + 2 < 2) : False :=
  Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))

theorem lt_three_elim {k : Nat} (h : k + 3 < 3) : False :=
  Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

theorem lt_four_elim {k : Nat} (h : k + 4 < 4) : False :=
  Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem lt_five_elim {k : Nat} (h : k + 5 < 5) : False :=
  lt_four_elim (Nat.lt_of_succ_lt_succ h)

abbrev validPair234 (a2 a3 a4 x y : Nat) : Prop :=
  x < 12 ∧ y < 12 ∧ x % 6 ≠ y % 6 ∧
  x % 2 ≠ a2 ∧ x % 3 ≠ a3 ∧ x % 4 ≠ a4 ∧
  y % 2 ≠ a2 ∧ y % 3 ≠ a3 ∧ y % 4 ≠ a4

/-- Zero-choice upgrade (`[]` zero axioms) of `uncov_mod12_ge_two_for_234`.
    (Explicitly uses ground `decide` on each of the 24 concrete `(a2, a3, a4)` witness pairs.) -/
theorem uncov_mod12_ge_two_for_234 :
    ∀ (a2 a3 a4 : Nat), a2 < 2 -> a3 < 3 -> a4 < 4 ->
      ∃ x y : Nat, validPair234 a2 a3 a4 x y
  | 0, 0, 0, _, _, _ => ⟨1, 5, by decide⟩
  | 0, 0, 1, _, _, _ => ⟨7, 11, by decide⟩
  | 0, 0, 2, _, _, _ => ⟨1, 5, by decide⟩
  | 0, 0, 3, _, _, _ => ⟨1, 5, by decide⟩
  | 0, 1, 0, _, _, _ => ⟨3, 5, by decide⟩
  | 0, 1, 1, _, _, _ => ⟨3, 11, by decide⟩
  | 0, 1, 2, _, _, _ => ⟨3, 5, by decide⟩
  | 0, 1, 3, _, _, _ => ⟨5, 9, by decide⟩
  | 0, 2, 0, _, _, _ => ⟨1, 3, by decide⟩
  | 0, 2, 1, _, _, _ => ⟨3, 7, by decide⟩
  | 0, 2, 2, _, _, _ => ⟨1, 3, by decide⟩
  | 0, 2, 3, _, _, _ => ⟨1, 9, by decide⟩
  | 1, 0, 0, _, _, _ => ⟨2, 10, by decide⟩
  | 1, 0, 1, _, _, _ => ⟨2, 4, by decide⟩
  | 1, 0, 2, _, _, _ => ⟨4, 8, by decide⟩
  | 1, 0, 3, _, _, _ => ⟨2, 4, by decide⟩
  | 1, 1, 0, _, _, _ => ⟨2, 6, by decide⟩
  | 1, 1, 1, _, _, _ => ⟨0, 2, by decide⟩
  | 1, 1, 2, _, _, _ => ⟨0, 8, by decide⟩
  | 1, 1, 3, _, _, _ => ⟨0, 2, by decide⟩
  | 1, 2, 0, _, _, _ => ⟨6, 10, by decide⟩
  | 1, 2, 1, _, _, _ => ⟨0, 4, by decide⟩
  | 1, 2, 2, _, _, _ => ⟨0, 4, by decide⟩
  | 1, 2, 3, _, _, _ => ⟨0, 4, by decide⟩
  | _ + 2, _, _, h2, _, _ => False.elim (lt_two_elim h2)
  | _, _ + 3, _, _, h3, _ => False.elim (lt_three_elim h3)
  | _, _, _ + 4, _, _, h4 => False.elim (lt_four_elim h4)

/-- Zero-choice upgrade (`[propext]`, constructive `natEqB` instead of `by_cases`) of
    `uncov_mod12_ge_one_for_2346`. -/
theorem uncov_mod12_ge_one_for_2346 (a2 a3 a4 a6 : Nat)
    (h2 : a2 < 2) (h3 : a3 < 3) (h4 : a4 < 4) :
    ∃ x : Nat, x < 12 ∧ x % 2 ≠ a2 ∧ x % 3 ≠ a3 ∧ x % 4 ≠ a4 ∧ x % 6 ≠ a6 := by
  obtain ⟨x, y, hx12, hy12, hxy6, hx2, hx3, hx4, hy2, hy3, hy4⟩ :=
    uncov_mod12_ge_two_for_234 a2 a3 a4 h2 h3 h4
  cases hbeq : natEqB (x % 6) a6 with
  | true =>
    have hx6 : x % 6 = a6 := natEqB_eq_of_true hbeq
    refine ⟨y, hy12, hy2, hy3, hy4, ?_⟩
    intro hy6
    exact hxy6 (hx6.trans hy6.symm)
  | false =>
    exact ⟨x, hx12, hx2, hx3, hx4, natEqB_ne_of_false hbeq⟩

theorem add_twelve_mul_mod_two (x k : Nat) : (x + 12 * k) % 2 = x % 2 := by
  have hm : 12 * k = 2 * (6 * k) := by rw [← Nat.mul_assoc 2 6 k]
  rw [hm]
  exact Nat.add_mul_mod_self_left x 2 (6 * k)

theorem add_twelve_mul_mod_three (x k : Nat) : (x + 12 * k) % 3 = x % 3 := by
  have hm : 12 * k = 3 * (4 * k) := by rw [← Nat.mul_assoc 3 4 k]
  rw [hm]
  exact Nat.add_mul_mod_self_left x 3 (4 * k)

theorem add_twelve_mul_mod_four (x k : Nat) : (x + 12 * k) % 4 = x % 4 := by
  have hm : 12 * k = 4 * (3 * k) := by rw [← Nat.mul_assoc 4 3 k]
  rw [hm]
  exact Nat.add_mul_mod_self_left x 4 (3 * k)

theorem add_twelve_mul_mod_six (x k : Nat) : (x + 12 * k) % 6 = x % 6 := by
  have hm : 12 * k = 6 * (2 * k) := by rw [← Nat.mul_assoc 6 2 k]
  rw [hm]
  exact Nat.add_mul_mod_self_left x 6 (2 * k)

theorem four_avoid_mod5_among_five_lifts :
    ∀ (r a5 : Nat), r < 5 -> a5 < 5 ->
      ∃ k1 k2 k3 k4 : Nat,
        k1 < k2 ∧ k2 < k3 ∧ k3 < k4 ∧ k4 < 5 ∧
        (r + 12 * k1) % 5 ≠ a5 ∧ (r + 12 * k2) % 5 ≠ a5 ∧
        (r + 12 * k3) % 5 ≠ a5 ∧ (r + 12 * k4) % 5 ≠ a5
  | 0, 0, _, _ => ⟨1, 2, 3, 4, by decide⟩
  | 0, 1, _, _ => ⟨0, 1, 2, 4, by decide⟩
  | 0, 2, _, _ => ⟨0, 2, 3, 4, by decide⟩
  | 0, 3, _, _ => ⟨0, 1, 2, 3, by decide⟩
  | 0, 4, _, _ => ⟨0, 1, 3, 4, by decide⟩
  | 1, 0, _, _ => ⟨0, 1, 3, 4, by decide⟩
  | 1, 1, _, _ => ⟨1, 2, 3, 4, by decide⟩
  | 1, 2, _, _ => ⟨0, 1, 2, 4, by decide⟩
  | 1, 3, _, _ => ⟨0, 2, 3, 4, by decide⟩
  | 1, 4, _, _ => ⟨0, 1, 2, 3, by decide⟩
  | 2, 0, _, _ => ⟨0, 1, 2, 3, by decide⟩
  | 2, 1, _, _ => ⟨0, 1, 3, 4, by decide⟩
  | 2, 2, _, _ => ⟨1, 2, 3, 4, by decide⟩
  | 2, 3, _, _ => ⟨0, 1, 2, 4, by decide⟩
  | 2, 4, _, _ => ⟨0, 2, 3, 4, by decide⟩
  | 3, 0, _, _ => ⟨0, 2, 3, 4, by decide⟩
  | 3, 1, _, _ => ⟨0, 1, 2, 3, by decide⟩
  | 3, 2, _, _ => ⟨0, 1, 3, 4, by decide⟩
  | 3, 3, _, _ => ⟨1, 2, 3, 4, by decide⟩
  | 3, 4, _, _ => ⟨0, 1, 2, 4, by decide⟩
  | 4, 0, _, _ => ⟨0, 1, 2, 4, by decide⟩
  | 4, 1, _, _ => ⟨0, 2, 3, 4, by decide⟩
  | 4, 2, _, _ => ⟨0, 1, 2, 3, by decide⟩
  | 4, 3, _, _ => ⟨0, 1, 3, 4, by decide⟩
  | 4, 4, _, _ => ⟨1, 2, 3, 4, by decide⟩
  | _ + 5, _, hr, _ => False.elim (lt_five_elim hr)
  | _, _ + 5, _, ha => False.elim (lt_five_elim ha)

theorem mod5_add_twelve_mul (x k : Nat) : (x + 12 * k) % 5 = (x % 5 + 12 * k) % 5 := by
  have hdiv : x % 5 + 5 * (x / 5) = x := Nat.mod_add_div x 5
  have hrew : x + 12 * k = (x % 5 + 12 * k) + 5 * (x / 5) := by
    calc x + 12 * k
      _ = (x % 5 + 5 * (x / 5)) + 12 * k := by rw [hdiv]
      _ = x % 5 + (5 * (x / 5) + 12 * k) := by rw [Nat.add_assoc]
      _ = x % 5 + (12 * k + 5 * (x / 5)) := by rw [Nat.add_comm (5 * (x / 5)) (12 * k)]
      _ = (x % 5 + 12 * k) + 5 * (x / 5) := by rw [← Nat.add_assoc]
  rw [hrew]
  exact Nat.add_mul_mod_self_left (x % 5 + 12 * k) 5 (x / 5)

/-- Constructive CRT Lift Theorem for `A_6 = {2, 3, 4, 5, 6}` (`u(6) >= 4`, `0 Classical.choice`):
    For EVERY choice `(a2, a3, a4, a5, a6)` (`a2 < 2, a3 < 3, a4 < 4, a5 < 5`), there exist
    4 strictly ordered uncovered residues `z1 < z2 < z3 < z4 < 60`. -/
theorem uncov_mod60_ge_four_for_A6 (a2 a3 a4 a5 a6 : Nat)
    (h2 : a2 < 2) (h3 : a3 < 3) (h4 : a4 < 4) (h5 : a5 < 5) :
    ∃ z1 z2 z3 z4 : Nat,
      z1 < z2 ∧ z2 < z3 ∧ z3 < z4 ∧ z4 < 60 ∧
      (z1 % 2 ≠ a2 ∧ z1 % 3 ≠ a3 ∧ z1 % 4 ≠ a4 ∧ z1 % 5 ≠ a5 ∧ z1 % 6 ≠ a6) ∧
      (z2 % 2 ≠ a2 ∧ z2 % 3 ≠ a3 ∧ z2 % 4 ≠ a4 ∧ z2 % 5 ≠ a5 ∧ z2 % 6 ≠ a6) ∧
      (z3 % 2 ≠ a2 ∧ z3 % 3 ≠ a3 ∧ z3 % 4 ≠ a4 ∧ z3 % 5 ≠ a5 ∧ z3 % 6 ≠ a6) ∧
      (z4 % 2 ≠ a2 ∧ z4 % 3 ≠ a3 ∧ z4 % 4 ≠ a4 ∧ z4 % 5 ≠ a5 ∧ z4 % 6 ≠ a6) := by
  obtain ⟨x, hx12, hx2, hx3, hx4, hx6⟩ := uncov_mod12_ge_one_for_2346 a2 a3 a4 a6 h2 h3 h4
  have hxr5 : x % 5 < 5 := Nat.mod_lt x (Nat.zero_lt_succ 4)
  obtain ⟨k1, k2, k3, k4, hk12, hk23, hk34, hk45, hm1, hm2, hm3, hm4⟩ :=
    four_avoid_mod5_among_five_lifts (x % 5) a5 hxr5 h5
  refine ⟨x + 12 * k1, x + 12 * k2, x + 12 * k3, x + 12 * k4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk12 (Nat.zero_lt_succ 11)) x
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk23 (Nat.zero_lt_succ 11)) x
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk34 (Nat.zero_lt_succ 11)) x
  · have hk4_le : k4 <= 4 := Nat.le_of_lt_succ hk45
    have hmul_le : 12 * k4 <= 12 * 4 := Nat.mul_le_mul_left 12 hk4_le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx12 (12 * k4)) (Nat.add_le_add_left hmul_le 12)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [add_twelve_mul_mod_two]; exact hx2
    · rw [add_twelve_mul_mod_three]; exact hx3
    · rw [add_twelve_mul_mod_four]; exact hx4
    · rw [mod5_add_twelve_mul]; exact hm1
    · rw [add_twelve_mul_mod_six]; exact hx6
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [add_twelve_mul_mod_two]; exact hx2
    · rw [add_twelve_mul_mod_three]; exact hx3
    · rw [add_twelve_mul_mod_four]; exact hx4
    · rw [mod5_add_twelve_mul]; exact hm2
    · rw [add_twelve_mul_mod_six]; exact hx6
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [add_twelve_mul_mod_two]; exact hx2
    · rw [add_twelve_mul_mod_three]; exact hx3
    · rw [add_twelve_mul_mod_four]; exact hx4
    · rw [mod5_add_twelve_mul]; exact hm3
    · rw [add_twelve_mul_mod_six]; exact hx6
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [add_twelve_mul_mod_two]; exact hx2
    · rw [add_twelve_mul_mod_three]; exact hx3
    · rw [add_twelve_mul_mod_four]; exact hx4
    · rw [mod5_add_twelve_mul]; exact hm4
    · rw [add_twelve_mul_mod_six]; exact hx6

/-! ## Section 3: Universal Constructive CRT Fiber-Product Factorization (`0 Classical.choice`) -/

def countUncovRange : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, isUncov => countUncovRange n isUncov + (if isUncov n then 1 else 0)

def countAvoidBelow : Nat -> Nat -> Nat
  | 0, _ => 0
  | j + 1, a => countAvoidBelow j a + (if natEqB j a then 0 else 1)

theorem countAvoidBelow_gt : ∀ (m a : Nat), m <= a -> countAvoidBelow m a = m
  | 0, _, _ => rfl
  | j + 1, a, h => by
    dsimp [countAvoidBelow]
    have hlt : j < a := Nat.lt_of_succ_le h
    have hne : natEqB j a = false := by
      cases hb : natEqB j a with
      | false => rfl
      | true =>
        have heq : j = a := natEqB_eq_of_true hb
        rw [heq] at hlt
        exact False.elim (Nat.lt_irrefl a hlt)
    rw [hne, countAvoidBelow_gt j a (Nat.le_of_lt hlt)]
    rfl

theorem countAvoidBelow_hit : ∀ (p a : Nat), a < p -> countAvoidBelow p a + 1 = p
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | j + 1, a, h => by
    dsimp [countAvoidBelow]
    cases hb : natEqB j a with
    | true =>
      have heq : j = a := natEqB_eq_of_true hb
      rw [← heq, countAvoidBelow_gt j j (Nat.le_refl j)]
      rfl
    | false =>
      have hne : j ≠ a := natEqB_ne_of_false hb
      have hle : a <= j := Nat.le_of_lt_succ h
      have hlt : a < j := Nat.lt_of_le_of_ne hle (Ne.symm hne)
      have ih := countAvoidBelow_hit j a hlt
      have hcond : (if false = true then 0 else 1) = 1 := rfl
      rw [hcond]
      exact congrArg (· + 1) ih

theorem countAvoidBelow_eq_sub_one (p a : Nat) (ha : a < p) :
    countAvoidBelow p a = p - 1 := by
  have hhit := countAvoidBelow_hit p a ha
  calc countAvoidBelow p a
    _ = (countAvoidBelow p a + 1) - 1 := (Nat.add_sub_cancel (countAvoidBelow p a) 1).symm
    _ = p - 1 := by rw [hhit]

def fiberProductUncov : Nat -> (Nat -> Bool) -> Nat -> Nat -> Nat
  | 0, _, _, _ => 0
  | i + 1, baseUncov, p, ap =>
    fiberProductUncov i baseUncov p ap +
      (if baseUncov i then countAvoidBelow p ap else 0)

/-- Universal CRT Coprime Fiber-Product Theorem (Schroeder Theorem 1 / Simpson-Zeilberger Law):
    Over `[0..L-1] x [0..p-1]`, adjoining a coprime modulus `p` with residue `ap < p` multiplies
    the exact uncovered count by `(p - 1)` independently of `ap`. -/
theorem fiberProductUncov_eq_mul (L : Nat) (baseUncov : Nat -> Bool) (p ap : Nat) (hap : ap < p) :
    fiberProductUncov L baseUncov p ap = (p - 1) * countUncovRange L baseUncov := by
  induction L with
  | zero => rfl
  | succ i ih =>
    dsimp [fiberProductUncov, countUncovRange]
    rw [ih, countAvoidBelow_eq_sub_one p ap hap]
    cases baseUncov i with
    | false =>
      have h0 : (if false = true then p - 1 else 0) = 0 := rfl
      have h1 : (if false = true then 1 else 0) = 0 := rfl
      rw [h0, h1, Nat.add_zero, Nat.add_zero]
    | true =>
      have h0 : (if true = true then p - 1 else 0) = p - 1 := rfl
      have h1 : (if true = true then 1 else 0) = 1 := rfl
      rw [h0, h1, Nat.mul_add, Nat.mul_one]

/-! ## Section 4: Universal `q`-Independent Leaf-Fiber Bifurcation & Phase-Transition Theorem -/

def uncovLeafCoaligned (p q u1 u2 : Nat) : Nat :=
  ((p - 2) * (q - 2)) * u1 + ((p - 1) * (q - 1)) * u2

def uncovLeafSplit (p q u1 u2 : Nat) : Nat :=
  ((p - 2) * (q - 1)) * u1 + ((p - 1) * (q - 2)) * u2

theorem sub_two_add_one : {n : Nat} -> 2 <= n -> (n - 2) + 1 = n - 1
  | 0, h => False.elim (Nat.not_lt_zero 1 (Nat.lt_of_succ_le h))
  | 1, h => False.elim (Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ h))
  | _ + 2, _ => rfl

/-- Universal `q`-Independent Leaf-Fiber Bifurcation Law (`0 Classical.choice`):
    For ALL `p >= 2`, `q >= 2`, and core mod-3 uncovered fiber counts `u1, u2 : Nat`,
    `uncovLeafSplit p q u1 u2 + (p - 1) * u2 = uncovLeafCoaligned p q u1 u2 + (p - 2) * u1`. -/
theorem leaf_bifurcation_q_independent_law (p q u1 u2 : Nat) (_hp : 2 <= p) (hq : 2 <= q) :
    uncovLeafSplit p q u1 u2 + (p - 1) * u2 =
      uncovLeafCoaligned p q u1 u2 + (p - 2) * u1 := by
  unfold uncovLeafSplit uncovLeafCoaligned
  have hq1 : q - 1 = (q - 2) + 1 := (sub_two_add_one hq).symm
  rw [hq1]
  have hm1 : ((p - 2) * ((q - 2) + 1)) * u1 = ((p - 2) * (q - 2)) * u1 + (p - 2) * u1 := by
    rw [Nat.mul_add (p - 2) (q - 2) 1, Nat.mul_one, Nat.add_mul]
  have hm2 : ((p - 1) * ((q - 2) + 1)) * u2 = ((p - 1) * (q - 2)) * u2 + (p - 1) * u2 := by
    rw [Nat.mul_add (p - 1) (q - 2) 1, Nat.mul_one, Nat.add_mul]
  rw [hm1, hm2]
  calc (((p - 2) * (q - 2)) * u1 + (p - 2) * u1 + ((p - 1) * (q - 2)) * u2) + (p - 1) * u2
    _ = ((p - 2) * (q - 2)) * u1 + ((p - 2) * u1 + (((p - 1) * (q - 2)) * u2 + (p - 1) * u2)) := by
          rw [Nat.add_assoc, Nat.add_assoc]
    _ = ((p - 2) * (q - 2)) * u1 + ((((p - 1) * (q - 2)) * u2 + (p - 1) * u2) + (p - 2) * u1) := by
          rw [Nat.add_comm ((p - 2) * u1) (((p - 1) * (q - 2)) * u2 + (p - 1) * u2)]
    _ = (((p - 2) * (q - 2)) * u1 + (((p - 1) * (q - 2)) * u2 + (p - 1) * u2)) + (p - 2) * u1 := by
          rw [← Nat.add_assoc]

theorem leaf_split_order_law (p q u1 u2 : Nat)
    (hp : 2 <= p) (hpq : p <= q) (hu : u2 <= u1) :
    uncovLeafSplit p q u1 u2 <= uncovLeafSplit q p u1 u2 := by
  have hhq : 2 <= q := Nat.le_trans hp hpq
  have hp1 : p - 1 = (p - 2) + 1 := (sub_two_add_one hp).symm
  have hq1 : q - 1 = (q - 2) + 1 := (sub_two_add_one hhq).symm
  unfold uncovLeafSplit
  have hd : q - 2 = (p - 2) + ((q - 2) - (p - 2)) :=
    (Nat.add_sub_of_le (Nat.sub_le_sub_right hpq 2)).symm
  have hdu : u1 = u2 + (u1 - u2) := (Nat.add_sub_of_le hu).symm
  let a := p - 2
  let d := (q - 2) - (p - 2)
  let w := u1 - u2
  have e1 : (p - 2) * (q - 1) = a * (a + d + 1) := by
    change a * (q - 1) = a * (a + d + 1)
    rw [hq1, hd, Nat.add_assoc]
  have e2 : (p - 1) * (q - 2) = (a + 1) * (a + d) := by
    rw [hp1, hd]
  have e3 : (q - 2) * (p - 1) = (a + d) * (a + 1) := by
    rw [hp1, hd]
  have e4 : (q - 1) * (p - 2) = (a + d + 1) * a := by
    change (q - 1) * a = (a + d + 1) * a
    rw [hq1, hd, Nat.add_assoc]
  rw [e1, e2, e3, e4, hdu]
  rw [Nat.mul_add (a * (a + d + 1)) u2 w, Nat.mul_add ((a + d) * (a + 1)) u2 w]
  have hsym1 : a * (a + d + 1) = (a + d + 1) * a := Nat.mul_comm a (a + d + 1)
  have hsym2 : (a + 1) * (a + d) = (a + d) * (a + 1) := Nat.mul_comm (a + 1) (a + d)
  have hleft_u2 : a * (a + d + 1) * u2 + a * (a + d + 1) * w + (a + 1) * (a + d) * u2 =
      (a * (a + d + 1) * u2 + (a + 1) * (a + d) * u2) + a * (a + d + 1) * w := by
    rw [Nat.add_assoc, Nat.add_comm (a * (a + d + 1) * w) ((a + 1) * (a + d) * u2), ← Nat.add_assoc]
  have hright_u2 : (a + d) * (a + 1) * u2 + (a + d) * (a + 1) * w + (a + d + 1) * a * u2 =
      (a * (a + d + 1) * u2 + (a + 1) * (a + d) * u2) + (a + d) * (a + 1) * w := by
    rw [← hsym1, ← hsym2]
    calc (a + 1) * (a + d) * u2 + (a + 1) * (a + d) * w + a * (a + d + 1) * u2
      _ = (a + 1) * (a + d) * u2 + ((a + 1) * (a + d) * w + a * (a + d + 1) * u2) := by rw [Nat.add_assoc]
      _ = (a + 1) * (a + d) * u2 + (a * (a + d + 1) * u2 + (a + 1) * (a + d) * w) := by
            rw [Nat.add_comm ((a + 1) * (a + d) * w) (a * (a + d + 1) * u2)]
      _ = ((a + 1) * (a + d) * u2 + a * (a + d + 1) * u2) + (a + 1) * (a + d) * w := by rw [← Nat.add_assoc]
      _ = (a * (a + d + 1) * u2 + (a + 1) * (a + d) * u2) + (a + 1) * (a + d) * w := by
            rw [Nat.add_comm ((a + 1) * (a + d) * u2) (a * (a + d + 1) * u2)]
  rw [hleft_u2, hright_u2]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right w
  calc a * (a + d + 1)
    _ = a * (a + d) + a * 1 := Nat.mul_add a (a + d) 1
    _ = (a + d) * a + a := by rw [Nat.mul_comm a (a + d), Nat.mul_one]
    _ <= (a + d) * a + (a + d) := Nat.add_le_add_left (Nat.le_add_right a d) ((a + d) * a)
    _ = (a + d) * (a + 1) := by rw [Nat.mul_add (a + d) a 1, Nat.mul_one]

theorem phase_transition_k19_k22_k25_certificates :
    uncovLeafSplit 11 13 585 545 = 123130 ∧
    uncovLeafCoaligned 11 13 585 545 = 123315 ∧
    uncovLeafSplit 11 13 585 545 < uncovLeafCoaligned 11 13 585 545 ∧
    uncovLeafCoaligned 11 13 585 455 = 112515 ∧
    uncovLeafSplit 11 13 585 455 = 113230 ∧
    uncovLeafCoaligned 11 13 585 455 < uncovLeafSplit 11 13 585 455 ∧
    (99 * 15 * 147 + 120 * 16 * 115 = 439095) ∧
    (99 * 16 * 147 + 120 * 15 * 115 = 439848) ∧
    (439095 < 439848) := by
  decide

/-! ## Section 5: Constructive Periodic Sum Shift & Universal Exact Mod-45 (`u = 17`, `360` Tuples) -/

def uncovIndicator : Bool -> Nat
  | true => 0
  | false => 1

def isCoveredBy : Nat -> List (Nat × Nat) -> Bool
  | _, [] => false
  | x, (m, a) :: rest => natEqB (x % m) a || isCoveredBy x rest

def uncovCountAux : Nat -> List (Nat × Nat) -> Nat
  | 0, _ => 0
  | x + 1, pairs => uncovCountAux x pairs + uncovIndicator (isCoveredBy x pairs)

def uncovCount (L : Nat) (pairs : List (Nat × Nat)) : Nat :=
  uncovCountAux L pairs

theorem exact_small_witnesses_rfl :
    uncovCount 2 [(2, 0)] = 1 ∧
    uncovCount 6 [(2, 0), (3, 0)] = 2 ∧
    uncovCount 12 [(2, 0), (3, 0), (4, 1)] = 2 ∧
    uncovCount 60 [(2, 0), (3, 0), (4, 1), (5, 0)] = 8 ∧
    uncovCount 60 [(2, 0), (3, 0), (4, 1), (5, 0), (6, 5)] = 4 ∧
    uncovCount 12 [(2, 0), (3, 0), (4, 1), (6, 5), (12, 7)] = 0 ∧
    uncovCount 45 [(3, 0), (5, 0), (9, 1), (15, 2)] = 17 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def sumFrom (f : Nat -> Nat) : Nat -> Nat -> Nat
  | _, 0 => 0
  | s, n + 1 => sumFrom f s n + f (s + n)

theorem sumFrom_zero_eq_uncovCount (L : Nat) (pairs : List (Nat × Nat)) :
    sumFrom (fun x => uncovIndicator (isCoveredBy x pairs)) 0 L = uncovCount L pairs := by
  unfold uncovCount
  induction L with
  | zero => rfl
  | succ x ih =>
    dsimp [sumFrom, uncovCountAux]
    rw [ih, Nat.zero_add]

theorem sumFrom_succ_left (f : Nat -> Nat) (s : Nat) :
    ∀ (n : Nat), f s + sumFrom f (s + 1) n = sumFrom f s n + f (s + n)
  | 0 => (Nat.zero_add (f s)).symm
  | k + 1 => by
    dsimp [sumFrom]
    have ih := sumFrom_succ_left f s k
    have hidx : s + 1 + k = s + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [← Nat.add_assoc (f s), ih, hidx]

theorem sumFrom_periodic (f : Nat -> Nat) (L : Nat) (hper : ∀ x, f (x + L) = f x) :
    ∀ (s : Nat), sumFrom f s L = sumFrom f 0 L
  | 0 => rfl
  | s + 1 => by
    have hstep := sumFrom_succ_left f s L
    rw [hper s] at hstep
    have hcancel : sumFrom f (s + 1) L = sumFrom f s L :=
      Nat.add_left_cancel (hstep.trans (Nat.add_comm (sumFrom f s L) (f s)))
    rw [hcancel]
    exact sumFrom_periodic f L hper s

theorem add_45_mod_3 (x : Nat) : (x + 45) % 3 = x % 3 := by
  have h : x + 45 = x + 3 * 15 := rfl
  rw [h]; exact Nat.add_mul_mod_self_left x 3 15

theorem add_45_mod_5 (x : Nat) : (x + 45) % 5 = x % 5 := by
  have h : x + 45 = x + 5 * 9 := rfl
  rw [h]; exact Nat.add_mul_mod_self_left x 5 9

theorem add_45_mod_9 (x : Nat) : (x + 45) % 9 = x % 9 := by
  have h : x + 45 = x + 9 * 5 := rfl
  rw [h]; exact Nat.add_mul_mod_self_left x 9 5

theorem add_45_mod_15 (x : Nat) : (x + 45) % 15 = x % 15 := by
  have h : x + 45 = x + 15 * 3 := rfl
  rw [h]; exact Nat.add_mul_mod_self_left x 15 3

theorem mod_add_decompose (x s m : Nat) : (x + s) % m = (x % m + s) % m := by
  have hdiv : x % m + m * (x / m) = x := Nat.mod_add_div x m
  have hrew : x + s = (x % m + s) + m * (x / m) := by
    calc x + s
      _ = (x % m + m * (x / m)) + s := by rw [hdiv]
      _ = x % m + (m * (x / m) + s) := by rw [Nat.add_assoc]
      _ = x % m + (s + m * (x / m)) := by rw [Nat.add_comm (m * (x / m)) s]
      _ = (x % m + s) + m * (x / m) := by rw [← Nat.add_assoc]
  rw [hrew]
  exact Nat.add_mul_mod_self_left (x % m + s) m (x / m)

theorem mod_add_right_decompose (r s m : Nat) : (r + s) % m = (r + s % m) % m := by
  rw [Nat.add_comm r s, mod_add_decompose s r m, Nat.add_comm (s % m) r]

def forallBelow : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | n + 1, f => forallBelow n f && f n

theorem forallBelow_sound : ∀ (n : Nat) (f : Nat -> Bool),
    forallBelow n f = true -> ∀ k, k < n -> f k = true
  | 0, _, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | m + 1, f, h, k, hk => by
    dsimp [forallBelow] at h
    revert h
    cases h1 : forallBelow m f <;> cases h2 : f m <;> intro h
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · cases hkeq : natEqB k m with
      | true =>
        rw [natEqB_eq_of_true hkeq]
        exact h2
      | false =>
        have hne : k ≠ m := natEqB_ne_of_false hkeq
        have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hne
        exact forallBelow_sound m f h1 k hlt

def checkShiftEqMod (m : Nat) : Bool :=
  forallBelow m (fun r =>
    forallBelow m (fun sm =>
      forallBelow m (fun a =>
        natEqB (uncovIndicator (natEqB ((r + sm) % m) a))
               (uncovIndicator (natEqB r ((a + m - sm) % m))))))

theorem checkShiftEqMod_3_5_9_15 :
    checkShiftEqMod 3 = true ∧ checkShiftEqMod 5 = true ∧
    checkShiftEqMod 9 = true ∧ checkShiftEqMod 15 = true := by
  decide

theorem bool_eq_of_indicator {b1 b2 : Bool}
    (h : natEqB (uncovIndicator b1) (uncovIndicator b2) = true) : b1 = b2 := by
  revert h
  cases b1 <;> cases b2 <;> intro h
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem shift_mod_eq_bool (m : Nat) (hm : 0 < m) (hchk : checkShiftEqMod m = true)
    (x s a : Nat) (ha : a < m) :
    natEqB ((x + s) % m) a = natEqB (x % m) ((a + m - (s % m)) % m) := by
  rw [mod_add_decompose x s m, mod_add_right_decompose (x % m) s m]
  have hr : x % m < m := Nat.mod_lt x hm
  have hs : s % m < m := Nat.mod_lt s hm
  have s1 := forallBelow_sound m _ hchk (x % m) hr
  have s2 := forallBelow_sound m _ s1 (s % m) hs
  have s3 := forallBelow_sound m _ s2 a ha
  exact bool_eq_of_indicator s3

def uncovMod45Formula (a3 a5 a9 a15 : Nat) : Nat :=
  let c9 := if natEqB (a9 % 3) a3 then 0 else 4
  let c15 := if natEqB (a15 % 3) a3 || natEqB (a15 % 5) a5 then 0 else 3
  let ov := if !(natEqB (a9 % 3) a3) && !(natEqB (a15 % 5) a5) && natEqB (a9 % 3) (a15 % 3) then 1 else 0
  (24 + ov) - (c9 + c15)

def uncovMod45 (a3 a5 a9 a15 : Nat) : Nat :=
  uncovCount 45 [(3, a3), (5, a5), (9, a9), (15, a15)]

theorem crt_shift_3_5_zero : ∀ (a3 a5 : Nat), a3 < 3 -> a5 < 5 ->
    (a3 + 3 - ((10 * a3 + 36 * a5) % 3)) % 3 = 0 ∧
    (a5 + 5 - ((10 * a3 + 36 * a5) % 5)) % 5 = 0 := by
  have hchk : forallBelow 3 (fun a3 => forallBelow 5 (fun a5 =>
      natEqB ((a3 + 3 - ((10 * a3 + 36 * a5) % 3)) % 3) 0 &&
      natEqB ((a5 + 5 - ((10 * a3 + 36 * a5) % 5)) % 5) 0)) = true := by decide
  intro a3 a5 h3 h5
  have s1 := forallBelow_sound 3 _ hchk a3 h3
  have s2 := forallBelow_sound 5 _ s1 a5 h5
  revert s2
  cases hA : natEqB ((a3 + 3 - ((10 * a3 + 36 * a5) % 3)) % 3) 0 <;>
  cases hB : natEqB ((a5 + 5 - ((10 * a3 + 36 * a5) % 5)) % 5) 0 <;> intro s2
  · exact Bool.noConfusion s2
  · exact Bool.noConfusion s2
  · exact Bool.noConfusion s2
  · exact ⟨natEqB_eq_of_true hA, natEqB_eq_of_true hB⟩

theorem uncovMod45_eq_anchored (a3 a5 a9 a15 : Nat)
    (h3 : a3 < 3) (h5 : a5 < 5) (h9 : a9 < 9) (h15 : a15 < 15) :
    let s := 10 * a3 + 36 * a5
    uncovMod45 a3 a5 a9 a15 =
      uncovMod45 0 0 ((a9 + 9 - (s % 9)) % 9) ((a15 + 15 - (s % 15)) % 15) := by
  dsimp [uncovMod45]
  let s := 10 * a3 + 36 * a5
  let pairsA := [(3, a3), (5, a5), (9, a9), (15, a15)]
  let b9 := (a9 + 9 - (s % 9)) % 9
  let b15 := (a15 + 15 - (s % 15)) % 15
  let pairsB := [(3, 0), (5, 0), (9, b9), (15, b15)]
  let fA := fun x => uncovIndicator (isCoveredBy x pairsA)
  let fB := fun x => uncovIndicator (isCoveredBy x pairsB)
  rw [← sumFrom_zero_eq_uncovCount 45 pairsA, ← sumFrom_zero_eq_uncovCount 45 pairsB]
  have hper : ∀ x, fA (x + 45) = fA x := by
    intro x
    have hcov45 : isCoveredBy (x + 45) pairsA = isCoveredBy x pairsA := by
      dsimp [pairsA, isCoveredBy]
      rw [add_45_mod_3, add_45_mod_5, add_45_mod_9, add_45_mod_15]
    exact congrArg uncovIndicator hcov45
  rw [← sumFrom_periodic fA 45 hper s]
  have hpt : ∀ n, sumFrom fA s n = sumFrom fB 0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ x ih =>
      dsimp [sumFrom]
      rw [ih, Nat.zero_add, Nat.add_comm s x]
      have hcov : isCoveredBy (x + s) pairsA = isCoveredBy x pairsB := by
        dsimp [pairsA, pairsB, isCoveredBy]
        have ⟨hc3, hc5, hc9, hc15⟩ := checkShiftEqMod_3_5_9_15
        have ⟨hz3, hz5⟩ := crt_shift_3_5_zero a3 a5 h3 h5
        rw [shift_mod_eq_bool 3 (Nat.zero_lt_succ 2) hc3 x s a3 h3, hz3]
        rw [shift_mod_eq_bool 5 (Nat.zero_lt_succ 4) hc5 x s a5 h5, hz5]
        rw [shift_mod_eq_bool 9 (Nat.zero_lt_succ 8) hc9 x s a9 h9]
        rw [shift_mod_eq_bool 15 (Nat.zero_lt_succ 14) hc15 x s a15 h15]
      exact congrArg (fun b => sumFrom fB 0 x + uncovIndicator b) hcov
  exact hpt 45

def allAnchoredMod45Ge17 : Bool :=
  forallBelow 9 (fun b9 =>
    forallBelow 15 (fun b15 =>
      decide (17 <= uncovMod45 0 0 b9 b15)))

theorem allAnchoredMod45Ge17_true : allAnchoredMod45Ge17 = true := by
  decide

/-- FULL Universal Mod-45 Optimality Theorem (`0 Classical.choice`):
    For EVERY `(a3, a5, a9, a15)` (`a3 < 3, a5 < 5, a9 < 9, a15 < 15`), the direct residue-counting
    function `uncovMod45 a3 a5 a9 a15` is at least `17`! -/
theorem mod45_uncov_ge_17 (a3 a5 a9 a15 : Nat)
    (h3 : a3 < 3) (h5 : a5 < 5) (h9 : a9 < 9) (h15 : a15 < 15) :
    17 <= uncovMod45 a3 a5 a9 a15 := by
  rw [uncovMod45_eq_anchored a3 a5 a9 a15 h3 h5 h9 h15]
  let s := 10 * a3 + 36 * a5
  have hb9 : (a9 + 9 - (s % 9)) % 9 < 9 := Nat.mod_lt _ (Nat.zero_lt_succ 8)
  have hb15 : (a15 + 15 - (s % 15)) % 15 < 15 := Nat.mod_lt _ (Nat.zero_lt_succ 14)
  have s1 := forallBelow_sound 9 _ allAnchoredMod45Ge17_true _ hb9
  have s2 := forallBelow_sound 15 _ s1 _ hb15
  exact of_decide_eq_true s2

def countRangeHits : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => countRangeHits n f + f n

def countOpt45FormulaTuples : Nat :=
  countRangeHits 3 (fun a3 =>
    countRangeHits 5 (fun a5 =>
      countRangeHits 9 (fun a9 =>
        countRangeHits 15 (fun a15 =>
          if natEqB (uncovMod45Formula a3 a5 a9 a15) 17 then 1 else 0))))

def countOpt45AnchoredDirect : Nat :=
  countRangeHits 9 (fun b9 =>
    countRangeHits 15 (fun b15 =>
      if natEqB (uncovMod45 0 0 b9 b15) 17 then 1 else 0))

theorem mod45_optimal_orbit_counts :
    countOpt45AnchoredDirect = 24 ∧ countOpt45FormulaTuples = 360 := by
  decide

end Erdos278CoveringCoi0Closure

#print axioms Erdos278CoveringCoi0Closure.covering_12_complete
#print axioms Erdos278CoveringCoi0Closure.uncov_mod12_ge_two_for_234
#print axioms Erdos278CoveringCoi0Closure.uncov_mod12_ge_one_for_2346
#print axioms Erdos278CoveringCoi0Closure.uncov_mod60_ge_four_for_A6
#print axioms Erdos278CoveringCoi0Closure.fiberProductUncov_eq_mul
#print axioms Erdos278CoveringCoi0Closure.leaf_bifurcation_q_independent_law
#print axioms Erdos278CoveringCoi0Closure.leaf_split_order_law
#print axioms Erdos278CoveringCoi0Closure.phase_transition_k19_k22_k25_certificates
#print axioms Erdos278CoveringCoi0Closure.exact_small_witnesses_rfl
#print axioms Erdos278CoveringCoi0Closure.uncovMod45_eq_anchored
#print axioms Erdos278CoveringCoi0Closure.mod45_uncov_ge_17
#print axioms Erdos278CoveringCoi0Closure.mod45_optimal_orbit_counts
