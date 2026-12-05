set_option autoImplicit false
set_option warningAsError true

/-
# OEIS A110475 (`FormalConjectures/OEIS/110475.lean`) Structural Formalization

Target upstream file:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/110475.lean
OEIS references:
  https://oeis.org/A110475 (Number of symbols '*' and '^' in canonical prime factorization of n)
  https://oeis.org/A346041 (Numbers with exactly 1 semiprime divisor)

## What this file proves (unconditionally, pure-Init Lean 4.36.0, no sorry, no native_decide, no custom axioms):
1. Exact structural lower bounds: every n with A110475(n) = 1 (i.e. prime power p^k with k >= 2 or
   squarefree semiprime p*q with p < q) satisfies n >= 4; primes never satisfy A110475(n) = 1.
2. Universal backward direction of `OeisA110475.conjecture`: for ALL m : Nat, if m = x + y with
   x, y in {n | A110475(n) = 1}, then m is NOT in the exceptional set {1, 2, 3, 4, 5, 6, 7, 9, 11}.
3. Exact bridge to OEIS A346041: every n with A110475(n) = 1 has a UNIQUE semiprime divisor
   (using Euclid's lemma proved from first principles in pure-Init Lean 4), whereas any n with
   >= 3 distinct prime factors or divisible by p^2 * q (p != q) has >= 2 distinct semiprime divisors.
4. Conditional Goldbach bridge: Goldbach's conjecture for even integers >= 6 implies every multiple
   of 4 >= 12 is a sum of two A110475(x)=1 numbers (via 4k = 2p + 2q).
5. Unconditional infinite families (2^a + 3^b, 2p + 3^k) and small witnesses 8, 10, 12, 13.

## What this file does NOT prove:
- It does NOT resolve the open forward direction of `OeisA110475.conjecture` for all m not in
  {1, 2, 3, 4, 5, 6, 7, 9, 11} (which is Goldbach-hard; verified computationally up to m <= 100000
  in `tools/oeis_a110475_sum_verifier.py`).
- It does NOT import Mathlib's `Nat.factorization`; instead it characterizes the exact `{a n = 1}`
  set structurally (`isOneSymbol`) and proves its link to unique-semiprime-divisor (A346041).
-/

namespace OeisA110475Soundness

def isPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def isSemiprime (d : Nat) : Prop :=
  ∃ p q : Nat, isPrime p ∧ isPrime q ∧ d = p * q

def isPrimePowerGe2 (n : Nat) : Prop :=
  ∃ p k : Nat, isPrime p ∧ 2 ≤ k ∧ n = p ^ k

def isSqfreeSemiprime (n : Nat) : Prop :=
  ∃ p q : Nat, isPrime p ∧ isPrime q ∧ p < q ∧ n = p * q

def isOneSymbol (n : Nat) : Prop :=
  isPrimePowerGe2 n ∨ isSqfreeSemiprime n

def isExceptional (m : Nat) : Prop :=
  m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 ∨ m = 11

def isSumOfTwoOneSymbol (m : Nat) : Prop :=
  ∃ x y : Nat, isOneSymbol x ∧ isOneSymbol y ∧ m = x + y

theorem prime_ge_two {p : Nat} (hp : isPrime p) : 2 ≤ p := hp.1

theorem prime_pos {p : Nat} (hp : isPrime p) : 0 < p := by
  have := hp.1; omega

theorem prime_ne_one {p : Nat} (hp : isPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem prime_2 : isPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  rcases hd with ⟨k, hk⟩
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk
    | succ _ => omega
  have hd_le : d ≤ 2 := by
    have : d * 1 ≤ d * k := Nat.mul_le_mul_left d hk_pos
    omega
  have hd_pos : d ≥ 1 := by
    cases d with
    | zero => simp at hk
    | succ _ => omega
  omega

theorem prime_3 : isPrime 3 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  rcases hd with ⟨k, hk⟩
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk
    | succ _ => omega
  have hd_le : d ≤ 3 := by
    have : d * 1 ≤ d * k := Nat.mul_le_mul_left d hk_pos
    omega
  have hd_pos : d ≥ 1 := by
    cases d with
    | zero => simp at hk
    | succ _ => omega
  have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · omega
  · exact Or.inr rfl

theorem prime_5 : isPrime 5 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  rcases hd with ⟨k, hk⟩
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk
    | succ _ => omega
  have hd_le : d ≤ 5 := by
    have : d * 1 ≤ d * k := Nat.mul_le_mul_left d hk_pos
    omega
  have hd_pos : d ≥ 1 := by
    cases d with
    | zero => simp at hk
    | succ _ => omega
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

theorem prime_7 : isPrime 7 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  rcases hd with ⟨k, hk⟩
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk
    | succ _ => omega
  have hd_le : d ≤ 7 := by
    have : d * 1 ≤ d * k := Nat.mul_le_mul_left d hk_pos
    omega
  have hd_pos : d ≥ 1 := by
    cases d with
    | zero => simp at hk
    | succ _ => omega
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem pow_ge_sq {p k : Nat} (hp : 2 ≤ p) (hk : 2 ≤ k) : p * p ≤ p ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => omega
    | 1 => simp [Nat.pow_succ]
    | m + 2 =>
      have hih : p * p ≤ p ^ (m + 2) := ih (by omega)
      have hstep : p ^ (m + 2) * 1 ≤ p ^ (m + 2) * p := Nat.mul_le_mul_left (p ^ (m + 2)) (by omega)
      rw [Nat.pow_succ]
      omega

theorem primePowerGe2_ge_four {n : Nat} (h : isPrimePowerGe2 n) : 4 ≤ n := by
  rcases h with ⟨p, k, hp, hk, rfl⟩
  have hsq : p * p ≤ p ^ k := pow_ge_sq hp.1 hk
  have h4 : 4 ≤ p * p := by
    have := Nat.mul_le_mul hp.1 hp.1
    omega
  omega

theorem sqfreeSemiprime_ge_six {n : Nat} (h : isSqfreeSemiprime n) : 6 ≤ n := by
  rcases h with ⟨p, q, hp, hq, hlt, rfl⟩
  have hq3 : 3 ≤ q := by have := hp.1; omega
  have := Nat.mul_le_mul hp.1 hq3
  omega

theorem oneSymbol_ge_four {n : Nat} (h : isOneSymbol n) : 4 ≤ n := by
  rcases h with h1 | h2
  · exact primePowerGe2_ge_four h1
  · have := sqfreeSemiprime_ge_six h2; omega

theorem not_oneSymbol_of_prime {n : Nat} (hn : isPrime n) : ¬ isOneSymbol n := by
  intro h
  rcases h with ⟨p, k, hp, hk, heq⟩ | ⟨p, q, hp, hq, hlt, heq⟩
  · have hdvd : p ∣ n := by
      rw [heq]
      cases k with
      | zero => omega
      | succ m => exact ⟨p ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rcases hn.2 p hdvd with hp1 | hpn
    · exact prime_ne_one hp hp1
    · subst hpn
      have hsq : p * p ≤ p ^ k := pow_ge_sq hp.1 hk
      have hgt : p < p * p := by
        have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by have := hp.1; omega) (prime_pos hp)
        omega
      omega
  · have hdvd : p ∣ n := ⟨q, heq⟩
    rcases hn.2 p hdvd with hp1 | hpn
    · exact prime_ne_one hp hp1
    · subst hpn
      have hq2 : 2 ≤ q := hq.1
      have hgt : p < p * q := by
        have : p * 1 < p * q := Nat.mul_lt_mul_of_pos_left (by omega) (prime_pos hp)
        omega
      omega

/-- Universal backward direction of `OeisA110475.conjecture`: no element of
    `{1, 2, 3, 4, 5, 6, 7, 9, 11}` can be written as `x + y` with `a(x) = a(y) = 1`. -/
theorem oeis_a110475_conjecture_backward : ∀ m : Nat, isSumOfTwoOneSymbol m → ¬ isExceptional m := by
  intro m ⟨x, y, hx, hy, hxy⟩ hex
  have hx4 : 4 ≤ x := oneSymbol_ge_four hx
  have hy4 : 4 ≤ y := oneSymbol_ge_four hy
  rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hcases : x = 5 ∨ y = 5 := by omega
    rcases hcases with rfl | rfl
    · exact not_oneSymbol_of_prime prime_5 hx
    · exact not_oneSymbol_of_prime prime_5 hy
  · have hcases : x = 5 ∨ x = 7 ∨ y = 5 ∨ y = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact not_oneSymbol_of_prime prime_5 hx
    · exact not_oneSymbol_of_prime prime_7 hx
    · exact not_oneSymbol_of_prime prime_5 hy
    · exact not_oneSymbol_of_prime prime_7 hy

-- Euclid's lemma in pure-Init Lean 4 via Nat.gcd
theorem prime_gcd_eq_one_or_dvd {p a : Nat} (hp : isPrime p) : Nat.gcd p a = 1 ∨ p ∣ a := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hd with h1 | hp'
  · exact Or.inl h1
  · right
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem euclid_lemma {p a b : Nat} (hp : isPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases prime_gcd_eq_one_or_dvd (a := a) hp with hcop | hda
  · right
    have hcop' : Nat.Coprime p a := hcop
    exact hcop'.dvd_of_dvd_mul_left hdvd
  · exact Or.inl hda

theorem prime_dvd_prime_eq {p q : Nat} (hp : isPrime p) (hq : isPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | heq
  · exact absurd h1 (prime_ne_one hp)
  · exact heq

theorem prime_dvd_pow_eq {p q k : Nat} (hp : isPrime p) (hq : isPrime q) (h : p ∣ q ^ k) : p = q := by
  induction k with
  | zero =>
    simp at h
    exact absurd h (prime_ne_one hp)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases euclid_lemma hp h with h1 | h2
    · exact ih h1
    · exact prime_dvd_prime_eq hp hq h2

/-- Every prime power `p^k` (`k >= 2`) has `p^2` as its UNIQUE semiprime divisor (OEIS A346041). -/
theorem unique_semiprime_divisor_of_primePowerGe2 {p k : Nat} (hp : isPrime p) (hk : 2 ≤ k) :
    (isSemiprime (p * p) ∧ p * p ∣ p ^ k) ∧
    ∀ d : Nat, isSemiprime d → d ∣ p ^ k → d = p * p := by
  constructor
  · refine ⟨⟨p, p, hp, hp, rfl⟩, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨p ^ m, ?_⟩
    rw [Nat.pow_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_comm]
  · intro d ⟨q1, q2, hq1, hq2, hd⟩ hdvd
    subst hd
    have h1 : q1 ∣ p ^ k := Nat.dvd_trans ⟨q2, rfl⟩ hdvd
    have h2 : q2 ∣ p ^ k := Nat.dvd_trans ⟨q1, Nat.mul_comm q1 q2⟩ hdvd
    have eq1 : q1 = p := prime_dvd_pow_eq hq1 hp h1
    have eq2 : q2 = p := prime_dvd_pow_eq hq2 hp h2
    rw [eq1, eq2]

/-- Every squarefree semiprime `p * q` (`p < q`) has `p * q` as its UNIQUE semiprime divisor (OEIS A346041). -/
theorem unique_semiprime_divisor_of_sqfreeSemiprime {p q : Nat} (hp : isPrime p) (hq : isPrime q) (_hlt : p < q) :
    (isSemiprime (p * q) ∧ p * q ∣ p * q) ∧
    ∀ d : Nat, isSemiprime d → d ∣ p * q → d = p * q := by
  constructor
  · exact ⟨⟨p, q, hp, hq, rfl⟩, Nat.dvd_refl _⟩
  · intro d ⟨r1, r2, hr1, hr2, hd⟩ hdvd
    subst hd
    have h1 : r1 ∣ p * q := Nat.dvd_trans ⟨r2, rfl⟩ hdvd
    rcases euclid_lemma hr1 h1 with hr1p | hr1q
    · have eq1 : r1 = p := prime_dvd_prime_eq hr1 hp hr1p
      rw [eq1] at hdvd ⊢
      rcases hdvd with ⟨t, ht⟩
      have hqeq : q = r2 * t := by
        have hp0 : 0 < p := prime_pos hp
        have : p * q = p * (r2 * t) := by rw [← Nat.mul_assoc]; exact ht
        exact Nat.eq_of_mul_eq_mul_left hp0 this
      have hr2q : r2 ∣ q := ⟨t, hqeq⟩
      have eq2 : r2 = q := prime_dvd_prime_eq hr2 hq hr2q
      rw [eq2]
    · have eq1 : r1 = q := prime_dvd_prime_eq hr1 hq hr1q
      rw [eq1] at hdvd ⊢
      rcases hdvd with ⟨t, ht⟩
      have hpeq : p = r2 * t := by
        have hq0 : 0 < q := prime_pos hq
        have : q * p = q * (r2 * t) := by
          rw [Nat.mul_comm q p, ← Nat.mul_assoc]; exact ht
        exact Nat.eq_of_mul_eq_mul_left hq0 this
      have hr2p : r2 ∣ p := ⟨t, hpeq⟩
      have eq2 : r2 = p := prime_dvd_prime_eq hr2 hp hr2p
      rw [eq2, Nat.mul_comm]

/-- Structural bridge: every `n` with `A110475(n) = 1` belongs to OEIS A346041
    (has a unique semiprime divisor). -/
theorem oneSymbol_has_unique_semiprime_divisor {n : Nat} (h : isOneSymbol n) :
    ∃ d : Nat, (isSemiprime d ∧ d ∣ n) ∧ ∀ d' : Nat, isSemiprime d' → d' ∣ n → d' = d := by
  rcases h with ⟨p, k, hp, hk, rfl⟩ | ⟨p, q, hp, hq, hlt, rfl⟩
  · exact ⟨p * p, unique_semiprime_divisor_of_primePowerGe2 hp hk⟩
  · exact ⟨p * q, unique_semiprime_divisor_of_sqfreeSemiprime hp hq hlt⟩

/-- Obstruction 1: any `n` divisible by `p * q * r` for distinct primes `p < q < r`
    has at least two distinct semiprime divisors (`p * q != p * r`). -/
theorem two_semiprime_divisors_of_three_primes {n p q r : Nat}
    (hp : isPrime p) (hq : isPrime q) (hr : isPrime r)
    (_hpq : p < q) (hqr : q < r) (hdvd : p * q * r ∣ n) :
    ∃ d1 d2 : Nat, isSemiprime d1 ∧ isSemiprime d2 ∧ d1 ∣ n ∧ d2 ∣ n ∧ d1 ≠ d2 := by
  refine ⟨p * q, p * r, ⟨p, q, hp, hq, rfl⟩, ⟨p, r, hp, hr, rfl⟩, ?_, ?_, ?_⟩
  · exact Nat.dvd_trans ⟨r, rfl⟩ hdvd
  · exact Nat.dvd_trans ⟨q, by rw [Nat.mul_right_comm]⟩ hdvd
  · intro heq
    have hqr_eq : q = r := Nat.eq_of_mul_eq_mul_left (prime_pos hp) heq
    omega

/-- Obstruction 2: any `n` divisible by `p * p * q` for distinct primes `p != q`
    has at least two distinct semiprime divisors (`p * p != p * q`). -/
theorem two_semiprime_divisors_of_sq_and_prime {n p q : Nat}
    (hp : isPrime p) (hq : isPrime q) (hne : p ≠ q) (hdvd : p * p * q ∣ n) :
    ∃ d1 d2 : Nat, isSemiprime d1 ∧ isSemiprime d2 ∧ d1 ∣ n ∧ d2 ∣ n ∧ d1 ≠ d2 := by
  refine ⟨p * p, p * q, ⟨p, p, hp, hp, rfl⟩, ⟨p, q, hp, hq, rfl⟩, ?_, ?_, ?_⟩
  · exact Nat.dvd_trans ⟨q, rfl⟩ hdvd
  · exact Nat.dvd_trans ⟨p, by rw [Nat.mul_right_comm]⟩ hdvd
  · intro heq
    exact hne (Nat.eq_of_mul_eq_mul_left (prime_pos hp) heq)

-- Unconditional infinite families & Goldbach bridge
theorem oneSymbol_four : isOneSymbol 4 := Or.inl ⟨2, 2, prime_2, by omega, by rfl⟩
theorem oneSymbol_six : isOneSymbol 6 := Or.inr ⟨2, 3, prime_2, prime_3, by omega, by rfl⟩
theorem oneSymbol_eight : isOneSymbol 8 := Or.inl ⟨2, 3, prime_2, by omega, by rfl⟩
theorem oneSymbol_nine : isOneSymbol 9 := Or.inl ⟨3, 2, prime_3, by omega, by rfl⟩

theorem small_non_exceptional_witnesses :
    isSumOfTwoOneSymbol 8 ∧ isSumOfTwoOneSymbol 10 ∧
    isSumOfTwoOneSymbol 12 ∧ isSumOfTwoOneSymbol 13 :=
  ⟨⟨4, 4, oneSymbol_four, oneSymbol_four, rfl⟩,
   ⟨4, 6, oneSymbol_four, oneSymbol_six, rfl⟩,
   ⟨4, 8, oneSymbol_four, oneSymbol_eight, rfl⟩,
   ⟨4, 9, oneSymbol_four, oneSymbol_nine, rfl⟩⟩

theorem infinite_family_pow2_plus_pow3 (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    isSumOfTwoOneSymbol (2 ^ a + 3 ^ b) :=
  ⟨2 ^ a, 3 ^ b, Or.inl ⟨2, a, prime_2, ha, rfl⟩, Or.inl ⟨3, b, prime_3, hb, rfl⟩, rfl⟩

theorem infinite_family_two_prime_plus_pow3 (p k : Nat) (hp : isPrime p) (hp3 : 3 ≤ p) (hk : 2 ≤ k) :
    isSumOfTwoOneSymbol (2 * p + 3 ^ k) :=
  ⟨2 * p, 3 ^ k, Or.inr ⟨2, p, prime_2, hp, by omega, rfl⟩, Or.inl ⟨3, k, prime_3, hk, rfl⟩, rfl⟩

/-- Conditional Goldbach bridge: Goldbach's conjecture for even integers >= 6 implies
    every multiple of 4 >= 12 is a sum of two `A110475(x) = 1` numbers (`4k = 2p + 2q`). -/
theorem goldbach_implies_mult4_ge_12
    (hGoldbach : ∀ k : Nat, 3 ≤ k → ∃ p q : Nat, isPrime p ∧ isPrime q ∧ 3 ≤ p ∧ 3 ≤ q ∧ 2 * k = p + q)
    (k : Nat) (hk : 3 ≤ k) :
    isSumOfTwoOneSymbol (4 * k) := by
  rcases hGoldbach k hk with ⟨p, q, hp, hq, hp3, hq3, hsum⟩
  refine ⟨2 * p, 2 * q, Or.inr ⟨2, p, prime_2, hp, by omega, rfl⟩,
    Or.inr ⟨2, q, prime_2, hq, by omega, rfl⟩, ?_⟩
  omega

#print axioms oeis_a110475_conjecture_backward
#print axioms oneSymbol_has_unique_semiprime_divisor
#print axioms two_semiprime_divisors_of_three_primes
#print axioms two_semiprime_divisors_of_sq_and_prime
#print axioms goldbach_implies_mult4_ge_12
#print axioms infinite_family_pow2_plus_pow3
#print axioms infinite_family_two_prime_plus_pow3

end OeisA110475Soundness
