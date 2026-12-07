/-!
# Universal Parity-Balance Theorem for XOR-Prime Hamiltonian Cycles on {1, ..., n}

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Package: KOMUTAN-DALGA-20261207-04-taylanyaylan | KONU-10-DISIPLINLERARASI-BILIM

## Neyi Kanitlar (What This File Proves)
Pure-Init Lean 4 (zero imports, zero sorry, zero finite decide-only checks; universally quantified
over all `n, m : Nat` and arbitrary cyclic permutations `xs : List Nat`):
1. `isOdd_xor` & `xor_prime_same_parity_iff_eq_two`: Bitwise XOR parity homomorphism and prime
   parity dichotomy (for prime `x ^^^ y`, `x` and `y` have equal parity iff `x ^^^ y = 2`).
2. `bool_cycle_parity_balance_nat` & `bool_cycle_parity_balance_int`: On every circular Boolean
   cycle `L : List Bool`, same-parity `true-true` transitions minus `false-false` transitions
   equal `countTrue L - countFalse L`.
3. `hamiltonian_xor_prime_parity_mod2`: For every `n : Nat` and every permutation `xs` of
   `{1, ..., n}` whose cyclic adjacent XORs are prime, `e_odd(C) - e_even(C) = n mod 2`, where
   `e_odd` and `e_even` count odd-odd and even-even XOR-2 twin edges `{k, k ^^^ 2}`.
4. `odd_hamiltonian_xor_prime_forced_xor2`: Every odd-order (`n = 2m + 1`) XOR-prime Hamiltonian
   cycle satisfies `e_odd = e_even + 1 >= 1` and `(e_odd + e_even) mod 2 = 1`.
5. `c_odd_odd_order_eq_zero`: Universal vanishing `c_odd(2m + 1) = 0` for all `m : Nat` (no
   Hamiltonian cycle on `{1, ..., 2m + 1}` can use only odd-prime XOR transitions `p >= 3`).

## Neyi Kanitlamaz (What This File Does NOT Prove)
- It does not compute finite Hamiltonian path/cycle counts `a(1..20)`, `c(3..20)`, `a_odd(1..20)`,
  or `c_odd(3..20)` inside Lean; those exact enumerations and the exhaustive 252,498-cycle check
  for `n = 3..16` are verified by three independent Python engines in
  `tools/k10_xor_prime_hamiltonian_carbon_coi0.py`.
-/

namespace Konu10XorPrimeCycleParityBalance

def isOdd (x : Nat) : Bool :=
  x % 2 == 1

theorem testBit_zero_eq_isOdd (x : Nat) : x.testBit 0 = isOdd x := by
  rw [Nat.testBit_zero, isOdd]
  cases h : x % 2 with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
      omega

theorem isOdd_xor (x y : Nat) : isOdd (x ^^^ y) = bne (isOdd x) (isOdd y) := by
  rw [← testBit_zero_eq_isOdd, ← testBit_zero_eq_isOdd, ← testBit_zero_eq_isOdd]
  exact Nat.testBit_xor x y 0

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, a * b = p → a = 1 ∨ b = 1

theorem prime_eq_two_or_odd {p : Nat} (hp : IsPrime p) :
    p = 2 ∨ (3 ≤ p ∧ isOdd p = true) := by
  rcases hp with ⟨hge2, hmul⟩
  have hmod : p % 2 = 0 ∨ p % 2 = 1 := by omega
  cases hmod with
  | inl heven =>
    have hdiv : 2 * (p / 2) = p := by omega
    have hfac := hmul 2 (p / 2) hdiv
    cases hfac with
    | inl h21 => omega
    | inr hq1 =>
      left
      omega
  | inr hodd =>
    right
    refine ⟨?_, ?_⟩
    · omega
    · simp [isOdd, hodd]

theorem isOdd_two : isOdd 2 = false := rfl

theorem bne_eq_false_imp_eq : ∀ (a b : Bool), bne a b = false → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem bne_eq_true_imp_not : ∀ (a b : Bool), bne a b = true → b = !a
  | false, true, _ => rfl
  | true, false, _ => rfl
  | false, false, h => Bool.noConfusion h
  | true, true, h => Bool.noConfusion h

theorem xor_eq_two_same_parity {x y : Nat} (h : x ^^^ y = 2) :
    isOdd x = isOdd y := by
  have hx := isOdd_xor x y
  rw [h, isOdd_two] at hx
  exact bne_eq_false_imp_eq (isOdd x) (isOdd y) hx.symm

theorem xor_prime_ne_two_opposite_parity {x y : Nat}
    (hp : IsPrime (x ^^^ y)) (hne : x ^^^ y ≠ 2) :
    3 ≤ (x ^^^ y) ∧ isOdd y = !(isOdd x) := by
  rcases prime_eq_two_or_odd hp with h2 | ⟨hge3, hodd⟩
  · exact False.elim (hne h2)
  · refine ⟨hge3, ?_⟩
    have hx := isOdd_xor x y
    rw [hodd] at hx
    exact bne_eq_true_imp_not (isOdd x) (isOdd y) hx.symm

theorem xor_prime_same_parity_iff_eq_two {x y : Nat} (hp : IsPrime (x ^^^ y)) :
    (isOdd x = isOdd y) ↔ (x ^^^ y = 2) := by
  constructor
  · intro hsame
    rcases prime_eq_two_or_odd hp with h2 | ⟨_, hodd⟩
    · exact h2
    · have hx := isOdd_xor x y
      rw [hodd, hsame, bne_self_eq_false] at hx
      exact Bool.noConfusion hx
  · exact xor_eq_two_same_parity

def indBool (target : Bool) (b : Bool) : Nat :=
  if b == target then 1 else 0

def countBool (target : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => indBool target b + countBool target bs

def countTrue (L : List Bool) : Nat := countBool true L
def countFalse (L : List Bool) : Nat := countBool false L

def indSamePair (target : Bool) (p : Bool × Bool) : Nat :=
  if p.1 == target && p.2 == target then 1 else 0

def countSamePair (target : Bool) : List (Bool × Bool) → Nat
  | [] => 0
  | p :: ps => indSamePair target p + countSamePair target ps

def pathPairs {α : Type} : α → List α → α → List (α × α)
  | curr, [], first => [(curr, first)]
  | curr, next :: rest, first => (curr, next) :: pathPairs next rest first

def cyclicPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => pathPairs x xs x

def eTrue (L : List Bool) : Nat := countSamePair true (cyclicPairs L)
def eFalse (L : List Bool) : Nat := countSamePair false (cyclicPairs L)

theorem pointwise_pair_balance (u v : Bool) :
    2 * indSamePair true (u, v) + indBool false u + indBool false v =
    2 * indSamePair false (u, v) + indBool true u + indBool true v := by
  cases u <;> cases v <;> rfl

theorem pathPairs_double_balance (curr : Bool) (rest : List Bool) (first : Bool) :
    2 * countSamePair true (pathPairs curr rest first) +
      indBool false curr + 2 * countBool false rest + indBool false first =
    2 * countSamePair false (pathPairs curr rest first) +
      indBool true curr + 2 * countBool true rest + indBool true first := by
  induction rest generalizing curr with
  | nil =>
    simp only [pathPairs, countSamePair, countBool]
    have hp := pointwise_pair_balance curr first
    omega
  | cons next tail ih =>
    simp only [pathPairs, countSamePair, countBool]
    have hp := pointwise_pair_balance curr next
    have hrec := ih next
    omega

theorem bool_cycle_parity_balance_nat (L : List Bool) :
    eTrue L + countFalse L = eFalse L + countTrue L := by
  cases L with
  | nil =>
    rfl
  | cons b0 bs =>
    simp only [eTrue, eFalse, cyclicPairs, countFalse, countTrue, countBool]
    have h := pathPairs_double_balance b0 bs b0
    omega

theorem bool_cycle_parity_balance_int (L : List Bool) :
    (eTrue L : Int) - (eFalse L : Int) = (countTrue L : Int) - (countFalse L : Int) := by
  have h := bool_cycle_parity_balance_nat L
  omega

theorem odd_bool_cycle_forced_true_edge (L : List Bool) (m : Nat)
    (hT : countTrue L = m + 1) (hF : countFalse L = m) :
    eTrue L = eFalse L + 1 ∧ 1 ≤ eTrue L ∧ (eTrue L + eFalse L) % 2 = 1 := by
  have h := bool_cycle_parity_balance_nat L
  omega

def AllPairsXorPrime : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => IsPrime (p.1 ^^^ p.2) ∧ AllPairsXorPrime ps

def AllCyclicXorPrime (xs : List Nat) : Prop :=
  AllPairsXorPrime (cyclicPairs xs)

def AllPairsOddXorPrime : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => IsPrime (p.1 ^^^ p.2) ∧ (p.1 ^^^ p.2) ≠ 2 ∧ AllPairsOddXorPrime ps

def AllCyclicOddXorPrime (xs : List Nat) : Prop :=
  AllPairsOddXorPrime (cyclicPairs xs)

def indXor2Parity (target : Bool) (p : Nat × Nat) : Nat :=
  if (p.1 ^^^ p.2) == 2 && isOdd p.1 == target && isOdd p.2 == target then 1 else 0

def countXor2Parity (target : Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => indXor2Parity target p + countXor2Parity target ps

def eOddXor2 (xs : List Nat) : Nat := countXor2Parity true (cyclicPairs xs)
def eEvenXor2 (xs : List Nat) : Nat := countXor2Parity false (cyclicPairs xs)

def countOddNat (xs : List Nat) : Nat := countTrue (xs.map isOdd)
def countEvenNat (xs : List Nat) : Nat := countFalse (xs.map isOdd)

theorem pathPairs_map {α β : Type} (f : α → β) (curr : α) (rest : List α) (first : α) :
    pathPairs (f curr) (rest.map f) (f first) =
      (pathPairs curr rest first).map (fun p => (f p.1, f p.2)) := by
  induction rest generalizing curr with
  | nil => rfl
  | cons next tail ih =>
    simp only [List.map, pathPairs]
    rw [ih next]

theorem cyclicPairs_map {α β : Type} (f : α → β) (xs : List α) :
    cyclicPairs (xs.map f) = (cyclicPairs xs).map (fun p => (f p.1, f p.2)) := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [List.map, cyclicPairs]
    exact pathPairs_map f x rest x

theorem indXor2Parity_eq_indSamePair (target : Bool) {x y : Nat}
    (hp : IsPrime (x ^^^ y)) :
    indXor2Parity target (x, y) = indSamePair target (isOdd x, isOdd y) := by
  unfold indXor2Parity indSamePair
  cases hq : ((x ^^^ y) == 2) with
  | true =>
    have h2 : x ^^^ y = 2 := by simpa using hq
    have hsame := xor_eq_two_same_parity h2
    rw [hsame]
    cases isOdd y <;> cases target <;> rfl
  | false =>
    have hne : x ^^^ y ≠ 2 := by
      intro h2
      rw [h2] at hq
      exact Bool.noConfusion hq
    have hopp := (xor_prime_ne_two_opposite_parity hp hne).2
    rw [hopp]
    cases isOdd x <;> cases target <;> rfl

theorem countXor2Parity_eq_countSamePair (target : Bool) :
    ∀ (ps : List (Nat × Nat)), AllPairsXorPrime ps →
      countXor2Parity target ps =
        countSamePair target (ps.map (fun p => (isOdd p.1, isOdd p.2)))
  | [], _ => rfl
  | (x, y) :: rest, ⟨hp, hrest⟩ => by
    simp only [countXor2Parity, List.map, countSamePair]
    rw [indXor2Parity_eq_indSamePair target hp]
    rw [countXor2Parity_eq_countSamePair target rest hrest]

theorem eOddXor2_eq_eTrue (xs : List Nat) (h : AllCyclicXorPrime xs) :
    eOddXor2 xs = eTrue (xs.map isOdd) := by
  unfold eOddXor2 eTrue
  rw [cyclicPairs_map]
  exact countXor2Parity_eq_countSamePair true (cyclicPairs xs) h

theorem eEvenXor2_eq_eFalse (xs : List Nat) (h : AllCyclicXorPrime xs) :
    eEvenXor2 xs = eFalse (xs.map isOdd) := by
  unfold eEvenXor2 eFalse
  rw [cyclicPairs_map]
  exact countXor2Parity_eq_countSamePair false (cyclicPairs xs) h

theorem xor_prime_cycle_parity_balance_nat (xs : List Nat) (h : AllCyclicXorPrime xs) :
    eOddXor2 xs + countEvenNat xs = eEvenXor2 xs + countOddNat xs := by
  rw [eOddXor2_eq_eTrue xs h, eEvenXor2_eq_eFalse xs h]
  exact bool_cycle_parity_balance_nat (xs.map isOdd)

theorem xor_prime_cycle_parity_balance_int (xs : List Nat) (h : AllCyclicXorPrime xs) :
    (eOddXor2 xs : Int) - (eEvenXor2 xs : Int) =
      (countOddNat xs : Int) - (countEvenNat xs : Int) := by
  have hnat := xor_prime_cycle_parity_balance_nat xs h
  omega

inductive Perm {α : Type} : List α → List α → Prop where
  | nil : Perm [] []
  | cons (x : α) {l₁ l₂ : List α} : Perm l₁ l₂ → Perm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : Perm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : Perm l₁ l₂ → Perm l₂ l₃ → Perm l₁ l₃

theorem perm_countBool_eq (target : Bool) {xs ys : List Nat} (hp : Perm xs ys) :
    countBool target (xs.map isOdd) = countBool target (ys.map isOdd) := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map, countBool]
    omega
  | swap x y l =>
    simp only [List.map, countBool]
    omega
  | trans _ _ ih1 ih2 =>
    omega

theorem perm_countOdd_eq {xs ys : List Nat} (hp : Perm xs ys) :
    countOddNat xs = countOddNat ys :=
  perm_countBool_eq true hp

theorem perm_countEven_eq {xs ys : List Nat} (hp : Perm xs ys) :
    countEvenNat xs = countEvenNat ys :=
  perm_countBool_eq false hp

def range1 : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: range1 n

theorem isOdd_double_add_one (m : Nat) : isOdd (2 * m + 1) = true := by
  unfold isOdd
  have h : (2 * m + 1) % 2 = 1 := by omega
  simp [h]

theorem isOdd_double_add_two (m : Nat) : isOdd (2 * m + 2) = false := by
  unfold isOdd
  have h : (2 * m + 2) % 2 = 0 := by omega
  simp [h]

theorem indBool_true_true : indBool true true = 1 := rfl
theorem indBool_true_false : indBool true false = 0 := rfl
theorem indBool_false_true : indBool false true = 0 := rfl
theorem indBool_false_false : indBool false false = 1 := rfl

theorem range1_even_counts (m : Nat) :
    countOddNat (range1 (2 * m)) = m ∧ countEvenNat (range1 (2 * m)) = m := by
  induction m with
  | zero =>
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep]
    simp only [range1, countOddNat, countEvenNat, countTrue, countFalse, List.map, countBool]
    have ho1 : isOdd ((2 * k + 1) + 1) = false := isOdd_double_add_two k
    have ho2 : isOdd (2 * k + 1) = true := isOdd_double_add_one k
    rw [ho1, ho2, indBool_true_false, indBool_true_true, indBool_false_false, indBool_false_true]
    simp only [countOddNat, countEvenNat, countTrue, countFalse] at ih
    rcases ih with ⟨ihO, ihE⟩
    constructor <;> omega

theorem range1_odd_counts (m : Nat) :
    countOddNat (range1 (2 * m + 1)) = m + 1 ∧ countEvenNat (range1 (2 * m + 1)) = m := by
  simp only [range1, countOddNat, countEvenNat, countTrue, countFalse, List.map, countBool]
  have ho : isOdd (2 * m + 1) = true := isOdd_double_add_one m
  rw [ho, indBool_true_true, indBool_false_true]
  have hev := range1_even_counts m
  simp only [countOddNat, countEvenNat, countTrue, countFalse] at hev
  rcases hev with ⟨hO, hE⟩
  constructor <;> omega

theorem range1_count_diff_mod2 (n : Nat) :
    (countOddNat (range1 n) : Int) - (countEvenNat (range1 n) : Int) =
      ((n % 2 : Nat) : Int) := by
  have hdiv : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  cases hdiv with
  | inl hev =>
    let m := n / 2
    have hm : n = 2 * m := hev
    rw [hm]
    rcases range1_even_counts m with ⟨hO, hE⟩
    rw [hO, hE]
    omega
  | inr hod =>
    let m := n / 2
    have hm : n = 2 * m + 1 := hod
    rw [hm]
    rcases range1_odd_counts m with ⟨hO, hE⟩
    rw [hO, hE]
    omega

/-- Universal Hamiltonian Cycle Parity-Balance Theorem on {1, ..., n}:
    e_odd - e_even = n mod 2 for every XOR-prime cyclic permutation of {1, ..., n}. -/
theorem hamiltonian_xor_prime_parity_mod2 (n : Nat) (xs : List Nat)
    (hperm : Perm xs (range1 n)) (hcyc : AllCyclicXorPrime xs) :
    (eOddXor2 xs : Int) - (eEvenXor2 xs : Int) = ((n % 2 : Nat) : Int) := by
  rw [xor_prime_cycle_parity_balance_int xs hcyc]
  rw [perm_countOdd_eq hperm, perm_countEven_eq hperm]
  exact range1_count_diff_mod2 n

/-- Odd-Order Forced XOR-2 Twin Edge Theorem (n = 2m + 1). -/
theorem odd_hamiltonian_xor_prime_forced_xor2 (m : Nat) (xs : List Nat)
    (hperm : Perm xs (range1 (2 * m + 1))) (hcyc : AllCyclicXorPrime xs) :
    eOddXor2 xs = eEvenXor2 xs + 1 ∧
    1 ≤ eOddXor2 xs ∧
    (eOddXor2 xs + eEvenXor2 xs) % 2 = 1 := by
  have hbal := xor_prime_cycle_parity_balance_nat xs hcyc
  rw [perm_countOdd_eq hperm, perm_countEven_eq hperm] at hbal
  rcases range1_odd_counts m with ⟨hO, hE⟩
  rw [hO, hE] at hbal
  omega

theorem oddPrimePairs_implies_xorPrimePairs :
    ∀ (ps : List (Nat × Nat)), AllPairsOddXorPrime ps → AllPairsXorPrime ps
  | [], _ => trivial
  | _ :: rest, ⟨hp, _, hrest⟩ => ⟨hp, oddPrimePairs_implies_xorPrimePairs rest hrest⟩

theorem oddPrimePairs_zero_xor2 (target : Bool) :
    ∀ (ps : List (Nat × Nat)), AllPairsOddXorPrime ps → countXor2Parity target ps = 0
  | [], _ => rfl
  | (x, y) :: rest, ⟨_, hne2, hrest⟩ => by
    simp only [countXor2Parity]
    have hzero : indXor2Parity target (x, y) = 0 := by
      unfold indXor2Parity
      have hbeq : ((x ^^^ y) == 2) = false := by
        cases hq : (x ^^^ y == 2) with
        | false => rfl
        | true =>
          have heq : x ^^^ y = 2 := by simpa using hq
          exact False.elim (hne2 heq)
      rw [hbeq]
      rfl
    rw [hzero, oddPrimePairs_zero_xor2 target rest hrest]

/-- Universal Vanishing of c_odd(2m + 1) for ALL m : Nat. -/
theorem c_odd_odd_order_eq_zero (m : Nat) (xs : List Nat)
    (hperm : Perm xs (range1 (2 * m + 1))) (hoddcyc : AllCyclicOddXorPrime xs) :
    False := by
  have hcyc : AllCyclicXorPrime xs :=
    oddPrimePairs_implies_xorPrimePairs (cyclicPairs xs) hoddcyc
  have hforced := (odd_hamiltonian_xor_prime_forced_xor2 m xs hperm hcyc).2.1
  have hzero : eOddXor2 xs = 0 :=
    oddPrimePairs_zero_xor2 true (cyclicPairs xs) hoddcyc
  omega

end Konu10XorPrimeCycleParityBalance

#print axioms Konu10XorPrimeCycleParityBalance.isOdd_xor
#print axioms Konu10XorPrimeCycleParityBalance.xor_prime_same_parity_iff_eq_two
#print axioms Konu10XorPrimeCycleParityBalance.bool_cycle_parity_balance_nat
#print axioms Konu10XorPrimeCycleParityBalance.bool_cycle_parity_balance_int
#print axioms Konu10XorPrimeCycleParityBalance.odd_bool_cycle_forced_true_edge
#print axioms Konu10XorPrimeCycleParityBalance.hamiltonian_xor_prime_parity_mod2
#print axioms Konu10XorPrimeCycleParityBalance.odd_hamiltonian_xor_prime_forced_xor2
#print axioms Konu10XorPrimeCycleParityBalance.c_odd_odd_order_eq_zero
