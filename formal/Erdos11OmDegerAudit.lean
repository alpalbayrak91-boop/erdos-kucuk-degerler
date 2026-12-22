import Init

set_option autoImplicit false

/-!
# Erdos Problem 11 — OM-DEGER-chat-1c759d8bb8 Choice-Free Pure-Init Lean 4 Audit

Section A contains 17 universal symbolic theorems proved using ONLY `import Init`
with ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `omega`, ZERO `sorry`,
ZERO `native_decide`, and ZERO `decide` (depend at most on `[propext]`):
1. Choice-free repair of all 8 mod-4 parity theorems from `H3_modular.lean`
   (which synthesized `Classical.choice` via `omega` on Lean 4.36.0).
2. Necessity of the `Nat.sub` guard `2^l <= n` (`truncation_guard_necessary`).
3. Universal multiplicative-order separation (`same_residue_implies_pow_diff_mod_eq_one`):
   if `2^a` is invertible mod `m` and `2^a % m = 2^(a+d) % m`, then `2^d % m = 1`,
   certifying that no modulus `m` can simultaneously divide `n - 2^a` and `n - 2^(a+d)`
   when `0 < d < ord_m(2)`.
4. Universal negated periodicity (`not_universal_period_of_base_ne_one`): upgrades
   `H3_modular.lean`'s `k = 0` boolean check to genuine `¬ (∀ k, 2^(k+d) % m = 2^k % m)`.
5. Exact integer-scaled mass conservation (`bidiagonal_mass_conservation`) of the
   cancellation-free positive bidiagonal Markov transition operator across primes `p >= 11`.

Section B isolates the single finite arithmetic verification theorem
(`finite_periods_and_witnesses_by_decide`) proved explicitly by `decide`.
-/

namespace Erdos11OmDegerAudit

/-! ## Section A: Choice-Free Universal Symbolic Theorems (No `decide`, No `omega`) -/

/-- For every `m : Nat`, `2^(m + 2)` is divisible by `4`. -/
theorem pow_two_add_two_mod_four (m : Nat) : 2 ^ (m + 2) % 4 = 0 := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  show (2 ^ m * 4) % 4 = 0
  rw [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]

/-- Choice-free upgrade of `pow_two_mod_four`: for `2 ≤ l`, `2^l % 4 = 0`. -/
theorem pow_two_mod_four (l : Nat) (hl : 2 ≤ l) : 2 ^ l % 4 = 0 := by
  rw [← Nat.sub_add_cancel hl]
  exact pow_two_add_two_mod_four (l - 2)

/-- Choice-free upgrade of `pow_sub_mod_four` with `Nat.sub` guard `2^l ≤ n`. -/
theorem pow_sub_mod_four (n l : Nat) (hl : 2 ≤ l) (hle : 2 ^ l ≤ n) :
    (n - 2 ^ l) % 4 = n % 4 := by
  have hpow : 2 ^ l % 4 = 0 := pow_two_mod_four l hl
  calc
    (n - 2 ^ l) % 4 = ((n - 2 ^ l) % 4 + 0) % 4 := by
      rw [Nat.add_zero, Nat.mod_mod]
    _ = ((n - 2 ^ l) % 4 + 2 ^ l % 4) % 4 := by rw [hpow]
    _ = ((n - 2 ^ l) + 2 ^ l) % 4 := by rw [← Nat.add_mod]
    _ = n % 4 := by rw [Nat.sub_add_cancel hle]

/-- No odd natural number is divisible by `4` (choice-free via `Nat.div_add_mod`). -/
theorem odd_mod_four_ne_zero (n : Nat) (hn : n % 2 = 1) : n % 4 ≠ 0 := by
  intro h0
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rw [h0, Nat.add_zero] at hdiv
  have hmul2 : (2 * (2 * (n / 4))) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  have hassoc : 2 * (2 * (n / 4)) = 4 * (n / 4) := (Nat.mul_assoc 2 2 (n / 4)).symm
  rw [hassoc, hdiv, hn] at hmul2
  exact Nat.noConfusion hmul2

/-- Choice-free upgrade of `odd_pow_sub_mod_four_ne_zero`. -/
theorem odd_pow_sub_mod_four_ne_zero (n l : Nat) (hn : n % 2 = 1)
    (hl : 2 ≤ l) (hle : 2 ^ l ≤ n) : (n - 2 ^ l) % 4 ≠ 0 := by
  rw [pow_sub_mod_four n l hl hle]
  exact odd_mod_four_ne_zero n hn

/-- Helper: `(2 * k + 1) % 2 = 1` without `omega` or `decide`. -/
theorem two_mul_add_one_mod_two (k : Nat) : (2 * k + 1) % 2 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]

/-- Choice-free upgrade of `odd_sub_two_mod_four_ne_zero`: for odd `n ≥ 3`, `(n - 2) % 4 ≠ 0`. -/
theorem odd_sub_two_mod_four_ne_zero (n : Nat) (hn : n % 2 = 1) (h3 : 3 ≤ n) :
    (n - 2) % 4 ≠ 0 := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rw [hn] at hdiv
  cases hq : n / 2 with
  | zero =>
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv
    rw [← hdiv] at h3
    exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ h3))
  | succ m =>
    rw [hq] at hdiv
    have hshape : n = (2 * m + 1) + 2 := by
      calc
        n = 2 * (m + 1) + 1 := hdiv.symm
        _ = (2 * m + 2) + 1 := by rw [Nat.mul_succ]
        _ = 2 * m + (2 + 1) := by rw [Nat.add_assoc]
        _ = 2 * m + (1 + 2) := by rw [Nat.add_comm 2 1]
        _ = (2 * m + 1) + 2 := by rw [← Nat.add_assoc]
    have hsub : n - 2 = 2 * m + 1 := by
      rw [hshape, Nat.add_sub_cancel]
    rw [hsub]
    exact odd_mod_four_ne_zero (2 * m + 1) (two_mul_add_one_mod_two m)

/-- Helper: `(4 * q + r) % 4 = r` for `r < 4`, proved choice-free. -/
theorem four_mul_add_mod_four (q r : Nat) (hr : r < 4) : (4 * q + r) % 4 = r := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
      Nat.mod_mod]
  exact Nat.mod_eq_of_lt hr

/-- Choice-free upgrade of `mod_four_one_sub_one_mod_four`. -/
theorem mod_four_one_sub_one_mod_four (n : Nat) (h : n % 4 = 1) :
    (n - 1) % 4 = 0 := by
  let q := n / 4
  have hdiv : 4 * q + n % 4 = n := Nat.div_add_mod n 4
  rw [h] at hdiv
  have hshape : n = (4 * q + 0) + 1 := by
    rw [Nat.add_zero]
    exact hdiv.symm
  rw [hshape, Nat.add_sub_cancel]
  exact four_mul_add_mod_four q 0 (Nat.zero_lt_succ 3)

/-- Choice-free upgrade of `mod_four_three_sub_one_mod_four`. -/
theorem mod_four_three_sub_one_mod_four (n : Nat) (h : n % 4 = 3) :
    (n - 1) % 4 = 2 := by
  let q := n / 4
  have hdiv : 4 * q + n % 4 = n := Nat.div_add_mod n 4
  rw [h] at hdiv
  have hshape : n = (4 * q + 2) + 1 := by
    rw [Nat.add_assoc]
    exact hdiv.symm
  rw [hshape, Nat.add_sub_cancel]
  exact four_mul_add_mod_four q 2 (Nat.lt_succ_of_le (Nat.le_succ 2))

/-- Choice-free upgrade of `mod_four_three_sub_two_mod_four`. -/
theorem mod_four_three_sub_two_mod_four (n : Nat) (h : n % 4 = 3) :
    (n - 2) % 4 = 1 := by
  let q := n / 4
  have hdiv : 4 * q + n % 4 = n := Nat.div_add_mod n 4
  rw [h] at hdiv
  have hshape : n = (4 * q + 1) + 2 := by
    rw [Nat.add_assoc]
    exact hdiv.symm
  rw [hshape, Nat.add_sub_cancel]
  exact four_mul_add_mod_four q 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2))

/-- Choice-free upgrade of `mod_four_one_sub_two_mod_four`. -/
theorem mod_four_one_sub_two_mod_four (n : Nat) (h : n % 4 = 1) (h3 : 3 ≤ n) :
    (n - 2) % 4 = 3 := by
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rw [h] at hdiv
  cases hq : n / 4 with
  | zero =>
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv
    rw [← hdiv] at h3
    exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ h3))
  | succ q =>
    rw [hq] at hdiv
    have hshape : n = (4 * q + 3) + 2 := by
      calc
        n = 4 * (q + 1) + 1 := hdiv.symm
        _ = (4 * q + 4) + 1 := by rw [Nat.mul_succ]
        _ = 4 * q + 5 := by rw [Nat.add_assoc]
        _ = 4 * q + (3 + 2) := rfl
        _ = (4 * q + 3) + 2 := by rw [← Nat.add_assoc]
    rw [hshape, Nat.add_sub_cancel]
    exact four_mul_add_mod_four q 3 (Nat.lt_succ_self 3)

/-- Non-vacuity of `Nat.sub` guard `2^l ≤ n`: at `n = 1, l = 2`, `(1 - 2^2) % 4 = 0 ≠ 1 % 4`. -/
theorem truncation_guard_necessary : (1 - 2 ^ 2) % 4 ≠ 1 % 4 := by
  intro h
  have h1 : (1 - 2 ^ 2) % 4 = 0 := rfl
  have h2 : 1 % 4 = 1 := rfl
  rw [h1, h2] at h
  exact Nat.noConfusion h

/-- Universal periodicity step: `2^d % m = 1 → 2^(k+d) % m = 2^k % m`. -/
theorem pow_period (m d k : Nat) (h : 2 ^ d % m = 1) :
    2 ^ (k + d) % m = 2 ^ k % m := by
  rw [Nat.pow_add, Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod]

/-- Universal negated periodicity: if `1 < m` and `2^d % m ≠ 1`, then `d` is NOT a universal period. -/
theorem not_universal_period_of_base_ne_one (m d : Nat) (hm : 1 < m) (hne : 2 ^ d % m ≠ 1) :
    ¬ (∀ k : Nat, 2 ^ (k + d) % m = 2 ^ k % m) := by
  intro hall
  have h0 := hall 0
  rw [Nat.zero_add] at h0
  have hone : 2 ^ 0 % m = 1 := Nat.mod_eq_of_lt hm
  rw [hone] at h0
  exact hne h0

/-- Universal multiplicative-order separation: if `2^a` has inverse `u` mod `m` and
`2^a % m = 2^(a+d) % m`, then `2^d % m = 1`. Thus no modulus `m` can simultaneously block
two exponents at positive distance `d < ord_m(2)`. -/
theorem same_residue_implies_pow_diff_mod_eq_one (m a d u : Nat)
    (hu : (2 ^ a * u) % m = 1) (heq : 2 ^ a % m = 2 ^ (a + d) % m) :
    2 ^ d % m = 1 := by
  calc
    2 ^ d % m = (1 * (2 ^ d % m)) % m := by rw [Nat.one_mul, Nat.mod_mod]
    _ = (((2 ^ a * u) % m) * (2 ^ d % m)) % m := by rw [hu]
    _ = ((2 ^ a * u) * 2 ^ d) % m := by rw [← Nat.mul_mod]
    _ = ((2 ^ a * 2 ^ d) * u) % m := by rw [Nat.mul_right_comm]
    _ = (2 ^ (a + d) * u) % m := by rw [← Nat.pow_add]
    _ = ((2 ^ (a + d) % m) * (u % m)) % m := by rw [Nat.mul_mod]
    _ = ((2 ^ a % m) * (u % m)) % m := by rw [← heq]
    _ = (2 ^ a * u) % m := by rw [← Nat.mul_mod]
    _ = 1 := hu

/-- Finite prefix sum `∑_{t=0}^L f t`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | L + 1 => sumUpTo f L + f (L + 1)

/-- Integer-scaled positive bidiagonal Markov step at prime square `P2 = p^2` on `0..L`. -/
def bidiagTotalMass (v : Nat → Nat) (P2 : Nat) : Nat → Nat
  | 0 => v 0 * P2
  | L + 1 =>
    sumUpTo (fun t => v t * (P2 - t) + v (t + 1) * (t + 1)) L + v (L + 1) * (P2 - (L + 1))

/-- Exact mass conservation of the cancellation-free positive bidiagonal Markov operator:
for every `L ≤ P2` and every survivor histogram `v`, total scaled probability equals
`P2 * ∑_{t=0}^L v(t)`. -/
theorem bidiagonal_mass_conservation (v : Nat → Nat) (P2 : Nat) :
    ∀ L : Nat, L ≤ P2 → bidiagTotalMass v P2 L = P2 * sumUpTo v L
  | 0, _ => by
    show v 0 * P2 = P2 * v 0
    exact Nat.mul_comm (v 0) P2
  | L + 1, hle => by
    have hleL : L ≤ P2 := Nat.le_of_succ_le hle
    have ih := bidiagonal_mass_conservation v P2 L hleL
    have hsplit : (L + 1) + (P2 - (L + 1)) = P2 := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hle
    cases L with
    | zero =>
      show (v 0 * (P2 - 0) + v 1 * 1) + v 1 * (P2 - 1) = P2 * (v 0 + v 1)
      rw [Nat.sub_zero, Nat.add_assoc, ← Nat.mul_add, hsplit, Nat.mul_add,
          Nat.mul_comm (v 0) P2, Nat.mul_comm (v 1) P2]
    | succ k =>
      show (sumUpTo (fun t => v t * (P2 - t) + v (t + 1) * (t + 1)) k
            + (v (k + 1) * (P2 - (k + 1)) + v (k + 2) * (k + 2)))
            + v (k + 2) * (P2 - (k + 2))
          = P2 * (sumUpTo v (k + 1) + v (k + 2))
      have hreassoc :
          (sumUpTo (fun t => v t * (P2 - t) + v (t + 1) * (t + 1)) k
            + (v (k + 1) * (P2 - (k + 1)) + v (k + 2) * (k + 2)))
            + v (k + 2) * (P2 - (k + 2))
          = bidiagTotalMass v P2 (k + 1)
            + (v (k + 2) * (k + 2) + v (k + 2) * (P2 - (k + 2))) := by
        show (sumUpTo (fun t => v t * (P2 - t) + v (t + 1) * (t + 1)) k
              + (v (k + 1) * (P2 - (k + 1)) + v (k + 2) * (k + 2)))
              + v (k + 2) * (P2 - (k + 2))
            = (sumUpTo (fun t => v t * (P2 - t) + v (t + 1) * (t + 1)) k
              + v (k + 1) * (P2 - (k + 1)))
              + (v (k + 2) * (k + 2) + v (k + 2) * (P2 - (k + 2)))
        rw [← Nat.add_assoc, Nat.add_assoc]
      rw [hreassoc, ih, ← Nat.mul_add, hsplit, Nat.mul_add, Nat.mul_comm (v (k + 2)) P2]

/-! ## Section B: Finite Arithmetic Certificate Checks (Explicit `by decide`) -/

/-- Finite verification of periods mod `{3, 5, 7, 9, 25, 49}`, `11^2 | 2^110 - 1`, and
`n = 7, l = 1 -> 5` parity witness. Uses `by decide` explicitly on closed finite arithmetic. -/
theorem finite_periods_and_witnesses_by_decide :
    (2 ^ 2 % 3 = 1) ∧ (2 ^ 1 % 3 ≠ 1) ∧
    (2 ^ 4 % 5 = 1) ∧ ((List.range 3).all (fun i => decide (2 ^ (i + 1) % 5 ≠ 1)) = true) ∧
    (2 ^ 3 % 7 = 1) ∧ ((List.range 2).all (fun i => decide (2 ^ (i + 1) % 7 ≠ 1)) = true) ∧
    (2 ^ 6 % 9 = 1) ∧ ((List.range 5).all (fun i => decide (2 ^ (i + 1) % 9 ≠ 1)) = true) ∧
    (2 ^ 20 % 25 = 1) ∧ ((List.range 19).all (fun i => decide (2 ^ (i + 1) % 25 ≠ 1)) = true) ∧
    (2 ^ 21 % 49 = 1) ∧ ((List.range 20).all (fun i => decide (2 ^ (i + 1) % 49 ≠ 1)) = true) ∧
    (2 ^ 110 % 121 = 1) ∧
    (7 % 4 = 3 ∧ (7 - 2 ^ 1) = 5 ∧ (7 - 2 ^ 1) % 4 = 1) := by
  decide

#print axioms pow_two_add_two_mod_four
#print axioms pow_two_mod_four
#print axioms pow_sub_mod_four
#print axioms odd_mod_four_ne_zero
#print axioms odd_pow_sub_mod_four_ne_zero
#print axioms two_mul_add_one_mod_two
#print axioms odd_sub_two_mod_four_ne_zero
#print axioms four_mul_add_mod_four
#print axioms mod_four_one_sub_one_mod_four
#print axioms mod_four_three_sub_one_mod_four
#print axioms mod_four_three_sub_two_mod_four
#print axioms mod_four_one_sub_two_mod_four
#print axioms truncation_guard_necessary
#print axioms pow_period
#print axioms not_universal_period_of_base_ne_one
#print axioms same_residue_implies_pow_diff_mod_eq_one
#print axioms bidiagonal_mass_conservation
#print axioms finite_periods_and_witnesses_by_decide

end Erdos11OmDegerAudit
