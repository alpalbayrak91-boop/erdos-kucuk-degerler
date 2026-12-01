/-!
# Erdos #282 & #929: Greedy Egyptian Numerator Dynamics, Primorial Palindromic Parity & KONU-4 6-Ring Gate Soundness

Package: KOTA-K4-keremp309-202612010050 (KONU-4-ONCU-ARGE-VITRIN)
Pure-Init Lean 4.36.0 (zero imports, zero sorryAx, 14/14 theorem == #print axioms parity).
Theorems 1..8 are universal symbolic proofs over all natural numbers (no decide).
Theorems 9..14 are finite kernel computations (rfl / decide), explicitly marked.
-/

namespace Erdos282_929Soundness

def nextOddGe (start : Nat) (used : List Nat) : Nat -> Nat
  | 0 => start
  | fuel + 1 =>
    if used.contains start then nextOddGe (start + 2) used fuel
    else start

def oddGreedyAux (a b : Nat) (used : List Nat) : Nat -> List Nat
  | 0 => []
  | fuel + 1 =>
    if a == 0 then []
    else
      let q := (b + a - 1) / a
      let odd0 := if q % 2 == 0 then q + 1 else q
      let n := nextOddGe odd0 used (used.length + 2)
      let c := a * n - b
      if c == 0 then [n]
      else
        let g := Nat.gcd c (b * n)
        n :: oddGreedyAux (c / g) ((b * n) / g) (n :: used) fuel

def oddGreedySteps (a b fuel : Nat) : List Nat :=
  let g := Nat.gcd a b
  oddGreedyAux (a / g) (b / g) [] fuel

def oddGreedyNums (a b : Nat) (used : List Nat) : Nat -> List Nat
  | 0 => [a]
  | fuel + 1 =>
    if a == 0 then [0]
    else
      let q := (b + a - 1) / a
      let odd0 := if q % 2 == 0 then q + 1 else q
      let n := nextOddGe odd0 used (used.length + 2)
      let c := a * n - b
      if c == 0 then [a, 0]
      else
        let g := Nat.gcd c (b * n)
        a :: oddGreedyNums (c / g) ((b * n) / g) (n :: used) fuel

def blockHasFactor (P k n : Nat) : Bool :=
  (List.range k).all (fun idx => Nat.gcd (n + idx + 1) P > 1)

def countAdmissibleResidues (P k : Nat) : Nat :=
  ((List.range P).filter (fun n => blockHasFactor P k n)).length

def gate6RingCore (s0 s1 s2 s3 s4 s5 : Nat) : Nat :=
  34200 + 380 * (s0 + s1 + s2 + s3 + s4 + s5) +
    2 * (s0 * s1 + s1 * s2 + s2 * s3 + s3 * s4 + s4 * s5 + s5 * s0)

def gate6RingBps (x0 x1 x2 x3 x4 x5 : Nat) : Int :=
  if x0 < 60 || x0 > 100 || x1 < 60 || x1 > 100 || x2 < 60 || x2 > 100 ||
     x3 < 60 || x3 > 100 || x4 < 60 || x4 > 100 || x5 < 60 || x5 > 100 then
    -30000
  else
    Int.ofNat (gate6RingCore (x0 - 60) (x1 - 60) (x2 - 60) (x3 - 60) (x4 - 60) (x5 - 60))

-- ============================================================================
-- Part 1: Universal Symbolic Theorems (1..8) — General over all Nat (no decide)
-- ============================================================================

theorem fibonacci_greedy_unreduced_num_step (p q u : Nat)
    (hgt : q < p * u) (hlt : p * u < q + p) :
    0 < p * u - q ∧ p * u - q < p := by
  omega

#print axioms fibonacci_greedy_unreduced_num_step

theorem fibonacci_greedy_next_bound (p q B u : Nat)
    (hB : 2 ≤ B) (hpB : p * B ≤ q) (hgt : q < p * u) (hlt : p * u < q + p) :
    (p * u - q) * (u + 1) ≤ q * u := by
  have h2p : 2 * p ≤ q := by
    have h1 : p * 2 ≤ p * B := Nat.mul_le_mul_left p hB
    omega
  have hp1 : p * u - q ≤ p - 1 := by omega
  have hmul1 : (p * u - q) * (u + 1) ≤ (p - 1) * (u + 1) :=
    Nat.mul_le_mul_right (u + 1) hp1
  have hmul2 : (p - 1) * (u + 1) ≤ (2 * p) * u := by
    cases p with
    | zero =>
      have h0 : 0 * u = 0 := Nat.zero_mul u
      omega
    | succ p' =>
      cases u with
      | zero =>
        have h0 : (p' + 1) * 0 = 0 := Nat.mul_zero (p' + 1)
        omega
      | succ u' =>
        have hl : (p' + 1 - 1) * (u' + 1 + 1) = p' * (u' + 1) + p' := by
          have hsub : p' + 1 - 1 = p' := by omega
          rw [hsub, Nat.mul_succ]
        have hr : (2 * (p' + 1)) * (u' + 1) = p' * (u' + 1) + p' * (u' + 1) + 2 * (u' + 1) := by
          have htwo : 2 * (p' + 1) = p' + p' + 2 := by omega
          rw [htwo, Nat.add_mul, Nat.add_mul]
        have hp'_le : p' ≤ p' * (u' + 1) := Nat.le_mul_of_pos_right p' (Nat.succ_pos u')
        omega
  have hmul3 : (2 * p) * u ≤ q * u := Nat.mul_le_mul_right u h2p
  exact Nat.le_trans hmul1 (Nat.le_trans hmul2 hmul3)

#print axioms fibonacci_greedy_next_bound

theorem odd_greedy_num_upper_twice (a b n : Nat)
    (hgt : b < a * n) (hlt : a * n < b + 2 * a) :
    0 < a * n - b ∧ a * n - b < 2 * a := by
  omega

#print axioms odd_greedy_num_upper_twice

theorem odd_greedy_below_two_thirds_monotone (a b n : Nat)
    (hn5 : 5 ≤ n) (hprev : a * (n - 2) < b) :
    a * n - b < b := by
  have hsub : a * n - a * 2 = a * (n - 2) := (Nat.mul_sub_left_distrib a n 2).symm
  have h2le : a * 2 ≤ a * (n - 2) := Nat.mul_le_mul_left a (by omega)
  omega

#print axioms odd_greedy_below_two_thirds_monotone

theorem palindromic_reflect_involutive (P k n : Nat) (h : n + k + 1 ≤ P) :
    P - k - 1 - (P - k - 1 - n) = n ∧ (P - k - 1 - n) + k + 1 ≤ P := by
  omega

#print axioms palindromic_reflect_involutive

theorem palindromic_no_fixed_point_even_k (Q m n : Nat) :
    2 * n + 2 * m + 1 ≠ 2 * Q := by
  omega

#print axioms palindromic_no_fixed_point_even_k

theorem palindromic_midpoint_escape_ge5 (Q m n : Nat)
    (hm : 3 ≤ m) (hmid : n + m = Q) :
    1 ≤ m - 2 ∧ m + 2 ≤ 2 * m - 1 ∧ n + (m + 2) = Q + 2 := by
  omega

#print axioms palindromic_midpoint_escape_ge5

theorem gate6_core_cyclic_adj_supermodular (s0 s1 s2 s3 s4 s5 : Nat) :
    gate6RingCore (s0 + 1) (s1 + 1) s2 s3 s4 s5 + gate6RingCore s0 s1 s2 s3 s4 s5 =
      gate6RingCore (s0 + 1) s1 s2 s3 s4 s5 + gate6RingCore s0 (s1 + 1) s2 s3 s4 s5 + 2 := by
  unfold gate6RingCore
  have e01 : (s0 + 1) * (s1 + 1) = s0 * s1 + s0 + s1 + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  have e0 : (s0 + 1) * s1 = s0 * s1 + s1 := by
    rw [Nat.add_mul, Nat.one_mul]
  have e1 : s0 * (s1 + 1) = s0 * s1 + s0 := by
    rw [Nat.mul_add, Nat.mul_one]
  have e12 : (s1 + 1) * s2 = s1 * s2 + s2 := by
    rw [Nat.add_mul, Nat.one_mul]
  have e50 : s5 * (s0 + 1) = s5 * s0 + s5 := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

#print axioms gate6_core_cyclic_adj_supermodular

-- ============================================================================
-- Part 2: Finite Kernel Computations (9..14) — Explicitly checked via decide/rfl
-- ============================================================================

theorem erdos282_two_thirds_four_step_collision :
    oddGreedySteps 2 3 10 = [3, 5, 9, 45] ∧
      15 + 9 + 5 + 1 = 30 ∧ 30 * 3 = 2 * 45 := by
  decide

#print axioms erdos282_two_thirds_four_step_collision

theorem erdos282_three_fifths_numerator_climb :
    oddGreedyNums 3 5 [] 10 = [3, 4, 1, 0] ∧
      oddGreedySteps 3 5 10 = [3, 5, 15] := by
  decide

#print axioms erdos282_three_fifths_numerator_climb

theorem erdos929_c_values_1_to_9 :
    countAdmissibleResidues 2 1 = 1 ∧
    countAdmissibleResidues 6 2 = 2 ∧
    countAdmissibleResidues 6 3 = 1 ∧
    countAdmissibleResidues 30 4 = 4 ∧
    countAdmissibleResidues 30 5 = 2 ∧
    countAdmissibleResidues 210 6 = 12 ∧
    countAdmissibleResidues 210 7 = 8 ∧
    countAdmissibleResidues 210 8 = 4 ∧
    countAdmissibleResidues 210 9 = 2 := by
  decide

#print axioms erdos929_c_values_1_to_9

theorem erdos929_k3_unique_midpoint_fixed_point :
    blockHasFactor 6 3 1 = true ∧
    2 * 1 + 3 + 1 = 6 ∧
    ((List.range 6).filter (fun n => blockHasFactor 6 3 n)) = [1] := by
  decide

#print axioms erdos929_k3_unique_midpoint_fixed_point

theorem erdos929_k33_palindromic_twin_witnesses :
    60043 + 9639613 + 34 = 9699690 ∧
    blockHasFactor 9699690 33 60043 = true ∧
    blockHasFactor 9699690 33 9639613 = true ∧
    Nat.gcd 60043 9699690 = 1 ∧
    Nat.gcd (60043 + 34) 9699690 = 1 := by
  decide

#print axioms erdos929_k33_palindromic_twin_witnesses

theorem gate6_lock80_and_cliff_bounds :
    gate6RingBps 80 80 80 80 80 80 = 84600 ∧
    gate6RingBps 60 60 60 60 60 60 = 34200 ∧
    gate6RingBps 100 100 100 100 100 100 = 144600 ∧
    gate6RingBps 59 100 100 100 100 100 = -30000 := by
  decide

#print axioms gate6_lock80_and_cliff_bounds

end Erdos282_929Soundness
