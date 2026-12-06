/-!
# OEIS A113258 Universal Prime-Power Obstruction Theorem (Pure-Init Lean 4.36.0)

Target upstream statement: `google-deepmind/formal-conjectures` `FormalConjectures/OEIS/113258.lean`
(`a n = ∑ i ∈ Finset.range n, (i + 1)! ^ (n - i)!`; open question:
`∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b ^ e`).

## What IS proved in this file (Pure-Init Lean 4.36.0, no Mathlib, standard axioms only, zero sorryAx):
1. **Term agreement** (`a_1..a_4`, `a_4_cube`): finite `rfl` checks verifying `a 1 = 1`,
   `a 2 = 3`, `a 3 = 11`, `a 4 = 125 = 5 ^ 3`.
2. **Universal even-exponent elimination** (`a_mod_3`, `a_not_even_power`):
   For ALL `n ≥ 3`, `a n % 3 = 2`, hence for ALL `b` and `k`, `a n ≠ b ^ (2 * k)`.
3. **Universal prime-power tail obstruction** (`a_mod_prime_sq`, `a_not_prime_power_of_ge_two_mul`):
   For EVERY odd prime `p` and EVERY `n ≥ 2 * p`, `a n % (p * p) = p - 1`, and `p - 1` is
   never a `p`-th power modulo `p * p`; hence for ALL `b` and `m`, `a n ≠ b ^ (p * m)`.
4. **Complete elimination of prime exponents `p ∈ {3, 5, 7, 11}` for ALL `n > 4`**
   (`a_not_cube_of_gt_four`, `a_not_fifth_power_of_gt_four`, `a_not_seventh_power_of_gt_four`,
   `a_not_eleventh_power_of_gt_four`):
   Combines the universal tail `n ≥ 2 * p` with Pure-Init Euler/Fermat exponent-reduced
   modular obstruction certificates (`aModPrime`, `aModPrimeSq`, default recursion depth) for the
   finite prefix `5 ≤ n < 2 * p` (including `n = 8` mod 11 for `p = 5`, `n = 12` mod 29 for
   `p = 7`, and `n = 5` mod 67, `n ∈ {10, 14, 20}` mod 23 for `p = 11`).

## What is NOT proved in this file:
- The full open conjecture `¬ ∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b ^ e` remains open for
  arbitrary prime exponents `p > n / 2` (and for `p ≥ 13` in this Lean file; primes `13..23`
  are additionally certificate-checked in `a113258_power_obstruction.py`).
- Finite prefix checks (`n = 5..21`) use `decide` on Euler-reduced bounded residues modulo
  `m ∈ {9, 11, 23, 25, 29, 49, 67, 121}` (default recursion depth without compiler option overrides);
  all infinite families (`∀ n ≥ 3`, `∀ odd prime p, ∀ n ≥ 2 * p`) are proved universally.
-/

namespace OEIS113258PowerObstruction

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

def a (n : Nat) : Nat :=
  sumRange (fun i => (fact (i + 1)) ^ (fact (n - i))) n

-- Finite term checks (rfl) matching FormalConjectures/OEIS/113258.lean
theorem a_1 : a 1 = 1 := rfl
theorem a_2 : a 2 = 3 := rfl
theorem a_3 : a 3 = 11 := rfl
theorem a_4 : a 4 = 125 := rfl
theorem a_4_cube : a 4 = 5 ^ 3 := rfl

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! ### Part 1: Pure-Init Euclid's Lemma & Factorial Divisibility -/

private theorem prime_not_dvd_mul_small (p b : Nat) (hp : IsPrime p) (hb : ¬ p ∣ b) :
    ∀ k : Nat, 0 < k → k < p → ¬ p ∣ k * b := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk0 hkp hdiv
    by_cases hk1 : k = 1
    · subst hk1
      simp at hdiv
      exact hb hdiv
    · have hr_lt : p % k < k := Nat.mod_lt p hk0
      have hr_ne0 : p % k ≠ 0 := by
        intro hr0
        have hkdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hr0
        rcases hp.2 k hkdvd with h1 | h2 <;> omega
      have hr_pos : 0 < p % k := by omega
      have hdiv_r : p ∣ (p % k) * b := by
        have hq : k * (p / k) + p % k = p := Nat.div_add_mod p k
        have hmul : k * b * (p / k) + (p % k) * b = p * b := by
          calc k * b * (p / k) + (p % k) * b
              = (k * (p / k) + p % k) * b := by
                  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b (p / k), ← Nat.mul_assoc]
            _ = p * b := by rw [hq]
        have h1 : p ∣ p * b := Nat.dvd_mul_right p b
        have h2 : p ∣ k * b * (p / k) := Nat.dvd_trans hdiv (Nat.dvd_mul_right (k * b) (p / k))
        rw [← hmul] at h1
        exact (Nat.dvd_add_right h2).mp h1
      exact ih (p % k) hr_lt hr_pos (Nat.lt_trans hr_lt hkp) hdiv_r

theorem prime_dvd_mul {p x y : Nat} (hp : IsPrime p) (h : p ∣ x * y) : p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  · by_cases hy : p ∣ y
    · exact Or.inr hy
    · exfalso
      have hp0 : 0 < p := by have := hp.1; omega
      have hr_lt : x % p < p := Nat.mod_lt x hp0
      have hr_ne0 : x % p ≠ 0 := fun hr0 => hx (Nat.dvd_of_mod_eq_zero hr0)
      have hdiv_r : p ∣ (x % p) * y := by
        have hq : p * (x / p) + x % p = x := Nat.div_add_mod x p
        have hmul : p * ((x / p) * y) + (x % p) * y = x * y := by
          calc p * ((x / p) * y) + (x % p) * y
              = (p * (x / p) + x % p) * y := by rw [Nat.add_mul, Nat.mul_assoc]
            _ = x * y := by rw [hq]
        rw [← hmul] at h
        exact (Nat.dvd_add_right (Nat.dvd_mul_right p ((x / p) * y))).mp h
      exact prime_not_dvd_mul_small p y hp hy (x % p) (by omega) hr_lt hdiv_r

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_dvd_fact {m n : Nat} (h : m ≤ n) : fact m ∣ fact n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact Nat.dvd_refl 1
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; exact Nat.dvd_refl _
    · have hle : m ≤ n := by omega
      exact Nat.dvd_trans (ih hle) (Nat.dvd_mul_left (fact n) (n + 1))

theorem dvd_fact {k n : Nat} (hk : 0 < k) (hkn : k ≤ n) : k ∣ fact n := by
  cases k with
  | zero => omega
  | succ m =>
    have h1 : m + 1 ∣ fact (m + 1) := Nat.dvd_mul_right (m + 1) (fact m)
    exact Nat.dvd_trans h1 (fact_dvd_fact hkn)

theorem prime_not_dvd_fact {p m : Nat} (hp : IsPrime p) (hm : m < p) : ¬ p ∣ fact m := by
  induction m with
  | zero =>
    intro h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    have := hp.1; omega
  | succ m ih =>
    intro h
    simp only [fact] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos m) h1
      omega
    · exact ih (by omega) h2

theorem prime_sq_dvd_fact_two_mul {p : Nat} (hp : 2 ≤ p) : p * p ∣ fact (2 * p) := by
  have h2p : 2 * p = (2 * p - 1) + 1 := by omega
  rw [h2p, fact]
  have h1 : p ∣ 2 * p := ⟨2, by omega⟩
  have h2 : p ∣ fact (2 * p - 1) := dvd_fact (by omega) (by omega)
  rw [← h2p]
  exact Nat.mul_dvd_mul h1 h2

theorem mul_pred_dvd_fact {p : Nat} (hp : 2 ≤ p) : p * (p - 1) ∣ fact p := by
  cases p with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [fact, Nat.add_sub_cancel]
      exact ⟨fact k, by rw [Nat.mul_assoc]⟩

/-! ### Part 2: Pure-Init Binomial Theorem, Freshman's Dream & Fermat's Little Theorem -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_one (n : Nat) : choose (n + 1) 1 = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change choose (m + 1) 0 + choose (m + 1) 1 = m + 2
    rw [ih]
    change 1 + (m + 1) = m + 2
    omega

private theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change choose n k + choose n (k + 1) = 0
      rw [ih (k := k) (by omega), ih (k := k + 1) (by omega)]

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change choose m m + choose m (m + 1) = 1
    rw [ih, choose_gt (by omega)]

theorem mul_choose_succ (n k : Nat) : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose_one (n + 1)]
      simp [choose]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hsplit : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      rw [hsplit, Nat.mul_add, h2]
      have h3 : (k + 2) * choose (n + 1) (k + 1) = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        have : k + 2 = (k + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [h3, h1]
      have h4 : (n + 1) * choose n k + choose (n + 1) (k + 1) + (n + 1) * choose n (k + 1)
          = (n + 1) * (choose n k + choose n (k + 1)) + choose (n + 1) (k + 1) := by
        rw [Nat.mul_add]; omega
      rw [h4]
      have h5 : choose n k + choose n (k + 1) = choose (n + 1) (k + 1) := rfl
      rw [h5]
      rw [show (n + 1 + 1) * choose (n + 1) (k + 1) = (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) by
        rw [Nat.add_mul, Nat.one_mul]]

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) : p ∣ choose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      have hmul := mul_choose_succ m j
      have hdvd : m + 1 ∣ (j + 1) * choose (m + 1) (j + 1) := ⟨choose m j, hmul⟩
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · have := Nat.le_of_dvd (Nat.succ_pos j) h1; omega
      · exact h2

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * sumRange f n = sumRange (fun k => c * f k) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_succ_shift (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun k => f (k + 1)) n + f (n + 1))
    rw [ih]; omega

theorem add_one_pow_eq_sumRange (x n : Nat) :
    (x + 1) ^ n = sumRange (fun k => choose n k * x ^ k) (n + 1) := by
  induction n with
  | zero => simp [sumRange, choose]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hmulx : sumRange (fun k => choose n k * x ^ k) (n + 1) * x
        = sumRange (fun k => choose n k * x ^ (k + 1)) (n + 1) := by
      rw [Nat.mul_comm, sumRange_mul_left]
      congr 1; funext k
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm x (choose n k), Nat.mul_assoc, Nat.mul_comm x (x ^ k)]
    rw [hmulx]
    have hrhs : sumRange (fun k => choose (n + 1) k * x ^ k) (n + 2)
        = 1 + sumRange (fun k => choose (n + 1) (k + 1) * x ^ (k + 1)) (n + 1) := by
      rw [sumRange_succ_shift]
      simp only [choose, Nat.pow_zero, Nat.mul_one]
    have hlhs2 : sumRange (fun k => choose n k * x ^ k) (n + 1)
        = 1 + sumRange (fun k => choose n (k + 1) * x ^ (k + 1)) n := by
      rw [sumRange_succ_shift]
      simp only [choose, Nat.pow_zero, Nat.mul_one]
    have htail : sumRange (fun k => choose (n + 1) (k + 1) * x ^ (k + 1)) (n + 1)
        = sumRange (fun k => choose n k * x ^ (k + 1)) (n + 1)
          + sumRange (fun k => choose n (k + 1) * x ^ (k + 1)) n := by
      have hsplit : sumRange (fun k => choose (n + 1) (k + 1) * x ^ (k + 1)) (n + 1)
          = sumRange (fun k => choose n k * x ^ (k + 1)) (n + 1)
            + sumRange (fun k => choose n (k + 1) * x ^ (k + 1)) (n + 1) := by
        rw [← sumRange_add]
        congr 1; funext k
        simp only [choose, Nat.add_mul]
      rw [hsplit]
      have hzero : choose n (n + 1) = 0 := choose_gt (by omega)
      simp only [sumRange, hzero, Nat.zero_mul, Nat.add_zero]
    rw [hrhs, hlhs2, htail]; omega

private theorem sumRange_dvd {p : Nat} {f : Nat → Nat} {n : Nat}
    (h : ∀ k, k < n → p ∣ f k) : p ∣ sumRange f n := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih (fun k hk => h k (by omega))) (h n (by omega))

theorem freshmans_dream {p : Nat} (hp : IsPrime p) (x : Nat) :
    (x + 1) ^ p % p = (x ^ p + 1) % p := by
  rw [add_one_pow_eq_sumRange]
  rw [sumRange_succ_shift _ p]
  simp only [choose, Nat.pow_zero, Nat.mul_one]
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    simp only [sumRange]
    rw [choose_self (m + 1), Nat.one_mul]
    have hmid : (m + 1) ∣ sumRange (fun k => choose (m + 1) (k + 1) * x ^ (k + 1)) m := by
      apply sumRange_dvd
      intro k hk
      exact Nat.dvd_trans (prime_dvd_choose hp (by omega) (by omega)) (Nat.dvd_mul_right _ _)
    rcases hmid with ⟨q, hq⟩
    rw [hq]
    have hre : 1 + ((m + 1) * q + x ^ (m + 1)) = (x ^ (m + 1) + 1) + (m + 1) * q := by omega
    rw [hre, Nat.add_mul_mod_self_left]

theorem fermat_little {p : Nat} (hp : IsPrime p) (x : Nat) : x ^ p % p = x % p := by
  induction x with
  | zero =>
    have hp0 : 0 < p := by have := hp.1; omega
    rw [Nat.zero_pow hp0]
  | succ x ih =>
    rw [freshmans_dream hp x, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little_one {p x : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ x) :
    x ^ (p - 1) % p = 1 := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hfl := fermat_little hp x
  have hpow : x ^ p = x * x ^ (p - 1) := by
    conv => lhs; rw [show p = (p - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hfl
  have hxpos : 0 < x := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hnd (Nat.dvd_zero p)
  have hpow_pos : 1 ≤ x ^ (p - 1) := Nat.one_le_pow (p - 1) x hxpos
  have hdvd : p ∣ x * (x ^ (p - 1) - 1) := by
    have hsub : x * (x ^ (p - 1) - 1) + x = x * x ^ (p - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : x ≤ x * x ^ (p - 1) := Nat.le_mul_of_pos_right x hpow_pos
      omega
    have hmod : (x * (x ^ (p - 1) - 1) + x) % p = x % p := by rw [hsub, hfl]
    apply Nat.dvd_of_mod_eq_zero
    have h1 := Nat.add_mod (x * (x ^ (p - 1) - 1)) x p
    rw [h1] at hmod
    have hlt1 : x * (x ^ (p - 1) - 1) % p < p := Nat.mod_lt _ (by omega)
    have hlt2 : x % p < p := Nat.mod_lt _ (by omega)
    by_cases hsum : x * (x ^ (p - 1) - 1) % p + x % p < p
    · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
    · have hsub2 : (x * (x ^ (p - 1) - 1) % p + x % p) % p
          = x * (x ^ (p - 1) - 1) % p + x % p - p := by
        have hge : p ≤ x * (x ^ (p - 1) - 1) % p + x % p := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hsub2] at hmod; omega
  rcases prime_dvd_mul hp hdvd with h1 | h2
  · exact absurd h1 hnd
  · rcases h2 with ⟨k, hk⟩
    have hval : x ^ (p - 1) = 1 + p * k := by omega
    rw [hval, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := hp.1; omega)

/-! ### Part 3: Pure-Init Hensel Lifting to `p^2` and Impossibility of `b^p ≡ p - 1 (mod p^2)` -/

theorem one_add_mul_pow_mod_sq (p k m : Nat) :
    (1 + k * p) ^ m % (p * p) = (1 + m * k * p) % (p * p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have hexp : (1 + m * k * p) * (1 + k * p) = (1 + (m + 1) * k * p) + (p * p) * (m * k * k) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have h1 : m * k * p * (k * p) = p * p * (m * k * k) := by
        calc m * k * p * (k * p)
            = (m * k) * (p * (k * p)) := by rw [Nat.mul_assoc]
          _ = (m * k) * (p * (p * k)) := by rw [Nat.mul_comm k p]
          _ = (m * k) * ((p * p) * k) := by rw [← Nat.mul_assoc p p k]
          _ = (m * k) * (k * (p * p)) := by rw [Nat.mul_comm (p * p) k]
          _ = (m * k * k) * (p * p) := by rw [← Nat.mul_assoc]
          _ = (p * p) * (m * k * k) := by rw [Nat.mul_comm]
      have h2 : (m + 1) * k * p = m * k * p + k * p := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [h1, h2]; omega
    rw [hexp, Nat.add_mul_mod_self_left]

theorem euler_prime_sq {p x : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ x) :
    x ^ (p * (p - 1)) % (p * p) = 1 := by
  have hfl1 := fermat_little_one hp hnd
  have hxp : x ^ (p - 1) = 1 + (x ^ (p - 1) / p) * p := by
    have hdiv := Nat.div_add_mod (x ^ (p - 1)) p
    rw [hfl1] at hdiv
    rw [Nat.mul_comm p (x ^ (p - 1) / p)] at hdiv
    omega
  have hpow : x ^ (p * (p - 1)) = (x ^ (p - 1)) ^ p := by
    rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow, hxp, one_add_mul_pow_mod_sq]
  have hre : 1 + p * (x ^ (p - 1) / p) * p = 1 + (p * p) * (x ^ (p - 1) / p) := by
    have h1 : p * (x ^ (p - 1) / p) * p = (p * p) * (x ^ (p - 1) / p) := by
      rw [Nat.mul_assoc, Nat.mul_comm (x ^ (p - 1) / p) p, ← Nat.mul_assoc]
    omega
  rw [hre, Nat.add_mul_mod_self_left]
  have hp2 : 1 < p * p := Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul hp.1 hp.1)
  exact Nat.mod_eq_of_lt hp2

private theorem odd_pow_add_one_mod_sq {p b k : Nat} (hb : b + 1 = k * p) (m : Nat) :
    (b ^ (2 * m + 1) + 1) % (p * p) = ((2 * m + 1) * (k * p)) % (p * p) := by
  induction m with
  | zero => simp [hb]
  | succ m ih =>
    have hid : (b ^ (2 * (m + 1) + 1) + 1) + 2 * (b + 1) * (b ^ (2 * m + 1) + 1)
        = (b + 1) * (b + 1) * b ^ (2 * m + 1) + (b ^ (2 * m + 1) + 1) + 2 * (b + 1) := by
      have hp2 : b ^ (2 * (m + 1) + 1) = b * b * b ^ (2 * m + 1) := by
        have he : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [he, Nat.pow_add, Nat.pow_two, Nat.mul_comm]
      rw [hp2]
      have h1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      rw [h1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2 : 2 * (b + 1) * (b ^ (2 * m + 1) + 1) = 2 * b * b ^ (2 * m + 1) + 2 * b ^ (2 * m + 1) + 2 * (b + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul]
      rw [h2]; omega
    have hdvd_ih : p ∣ b ^ (2 * m + 1) + 1 := by
      have hmod_p : (b ^ (2 * m + 1) + 1) % p = 0 := by
        have hmod_sq := ih
        have h1 : (b ^ (2 * m + 1) + 1) % p = ((b ^ (2 * m + 1) + 1) % (p * p)) % p := by
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p)]
        rw [h1, hmod_sq, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p)]
        rw [← Nat.mul_assoc]
        exact Nat.mul_mod_left _ p
      exact Nat.dvd_of_mod_eq_zero hmod_p
    rcases hdvd_ih with ⟨t, ht⟩
    have hterm1 : 2 * (b + 1) * (b ^ (2 * m + 1) + 1) = (p * p) * (2 * k * t) := by
      rw [hb, ht]
      calc 2 * (k * p) * (p * t)
          = (2 * k * p) * (p * t) := by rw [← Nat.mul_assoc 2 k p]
        _ = (2 * k) * (p * (p * t)) := by rw [Nat.mul_assoc]
        _ = (2 * k) * ((p * p) * t) := by rw [← Nat.mul_assoc p p t]
        _ = (2 * k) * (t * (p * p)) := by rw [Nat.mul_comm (p * p) t]
        _ = (2 * k * t) * (p * p) := by rw [← Nat.mul_assoc]
        _ = (p * p) * (2 * k * t) := by rw [Nat.mul_comm]
    have hterm2 : (b + 1) * (b + 1) * b ^ (2 * m + 1) = (p * p) * (k * k * b ^ (2 * m + 1)) := by
      rw [hb]
      calc k * p * (k * p) * b ^ (2 * m + 1)
          = (p * p) * (k * k) * b ^ (2 * m + 1) := by
              congr 1
              calc k * p * (k * p) = k * (p * (k * p)) := by rw [Nat.mul_assoc]
                _ = k * (p * (p * k)) := by rw [Nat.mul_comm k p]
                _ = k * ((p * p) * k) := by rw [← Nat.mul_assoc p p k]
                _ = k * (k * (p * p)) := by rw [Nat.mul_comm (p * p) k]
                _ = (k * k) * (p * p) := by rw [← Nat.mul_assoc]
                _ = (p * p) * (k * k) := by rw [Nat.mul_comm]
        _ = (p * p) * (k * k * b ^ (2 * m + 1)) := by rw [Nat.mul_assoc]
    have hmod_eq : (b ^ (2 * (m + 1) + 1) + 1) % (p * p)
        = ((b ^ (2 * m + 1) + 1) + 2 * (b + 1)) % (p * p) := by
      have hl : ((b ^ (2 * (m + 1) + 1) + 1) + 2 * (b + 1) * (b ^ (2 * m + 1) + 1)) % (p * p)
          = (b ^ (2 * (m + 1) + 1) + 1) % (p * p) := by
        rw [hterm1, Nat.add_mul_mod_self_left]
      have hr : ((b + 1) * (b + 1) * b ^ (2 * m + 1) + (b ^ (2 * m + 1) + 1) + 2 * (b + 1)) % (p * p)
          = ((b ^ (2 * m + 1) + 1) + 2 * (b + 1)) % (p * p) := by
        rw [hterm2, Nat.add_assoc, Nat.mul_add_mod_self_left]
      rw [← hl, hid, hr]
    rw [hmod_eq, Nat.add_mod, ih, hb, ← Nat.add_mod]
    have hcoeff : (2 * m + 1) * (k * p) + 2 * (k * p) = (2 * (m + 1) + 1) * (k * p) := by
      rw [← Nat.add_mul, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
    rw [hcoeff]

theorem no_prime_power_eq_pred_mod_sq {p b : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    b ^ p % (p * p) ≠ p - 1 := by
  intro h
  have hp2 : 2 ≤ p := hp.1
  have hmod_p : b ^ p % p = p - 1 := by
    have h1 : b ^ p % p = (b ^ p % (p * p)) % p := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p)]
    rw [h1, h]
    exact Nat.mod_eq_of_lt (by omega)
  have hb_mod_p : b % p = p - 1 := by
    rw [← fermat_little hp b, hmod_p]
  have hdvd_b1 : p ∣ b + 1 := by
    exact Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, hb_mod_p]
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show p - 1 + 1 = p by omega, Nat.mod_self])
  rcases hdvd_b1 with ⟨k, hk⟩
  have hbk : b + 1 = k * p := by rw [hk, Nat.mul_comm]
  have hm_eq : 2 * (p / 2) + 1 = p := by omega
  have hbp1 : (b ^ p + 1) % (p * p) = 0 := by
    have h0 := odd_pow_add_one_mod_sq hbk (p / 2)
    rw [hm_eq] at h0
    rw [h0]
    have hre : p * (k * p) = (p * p) * k := by
      rw [Nat.mul_comm k p, ← Nat.mul_assoc]
    rw [hre, Nat.mul_mod_right]
  have hbp2 : (b ^ p + 1) % (p * p) = p := by
    rw [Nat.add_mod, h]
    have h1 : 1 % (p * p) = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul hp2 hp2))
    rw [h1, show p - 1 + 1 = p by omega]
    exact Nat.mod_eq_of_lt (by
      have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa using this)
  omega

/-! ### Part 4: Universal Congruence Theorems for OEIS A113258 -/

private theorem sumRange_split (f : Nat → Nat) {k n : Nat} (h : k ≤ n) :
    sumRange f n = sumRange f k + sumRange (fun j => f (k + j)) (n - k) := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; simp [sumRange]
    · have hle : k ≤ n := by omega
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      simp only [sumRange]
      rw [ih hle]
      have hadd : k + (n - k) = n := by omega
      rw [hadd]; omega

private theorem sumRange_mod_eq {m : Nat} {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i % m = g i % m) : sumRange f n % m = sumRange g n % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [Nat.add_mod, ih (fun i hi => h i (by omega)), h n (by omega), ← Nat.add_mod]

private theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.add_mul, Nat.one_mul]

private theorem pow_mod_eq_one_of_dvd {x d e m : Nat} (hx : x ^ d % m = 1) (hd : d ∣ e) (hm : 1 < m) :
    x ^ e % m = 1 := by
  rcases hd with ⟨q, rfl⟩
  induction q with
  | zero => simp [Nat.mod_eq_of_lt hm]
  | succ q ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hx, Nat.one_mul, Nat.mod_eq_of_lt hm]

theorem a_mod_prime_sq {p n : Nat} (hp : IsPrime p) (hn : 2 * p ≤ n) :
    a n % (p * p) = p - 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hpp : 1 < p * p := Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul hp2 hp2)
  unfold a
  rw [sumRange_split _ (show p - 1 ≤ n by omega)]
  have hleft : sumRange (fun i => fact (i + 1) ^ fact (n - i)) (p - 1) % (p * p) = p - 1 := by
    have h1 : sumRange (fun i => fact (i + 1) ^ fact (n - i)) (p - 1) % (p * p)
        = sumRange (fun _ => 1) (p - 1) % (p * p) := by
      apply sumRange_mod_eq
      intro i hi
      have hnd : ¬ p ∣ fact (i + 1) := prime_not_dvd_fact hp (by omega)
      have heuler : fact (i + 1) ^ (p * (p - 1)) % (p * p) = 1 := euler_prime_sq hp hnd
      have hdvd : p * (p - 1) ∣ fact (n - i) :=
        Nat.dvd_trans (mul_pred_dvd_fact hp2) (fact_dvd_fact (by omega))
      rw [pow_mod_eq_one_of_dvd heuler hdvd hpp, Nat.mod_eq_of_lt hpp]
    rw [h1, sumRange_const, Nat.mul_one]
    exact Nat.mod_eq_of_lt (by
      have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      omega)
  have hright : (p * p) ∣ sumRange (fun j => fact (p - 1 + j + 1) ^ fact (n - (p - 1 + j))) (n - (p - 1)) := by
    apply sumRange_dvd
    intro j hj
    by_cases hlast : p - 1 + j = n - 1
    · have heq : p - 1 + j + 1 = n := by omega
      have hexp : n - (p - 1 + j) = 1 := by omega
      rw [heq, hexp]
      simp only [fact, Nat.mul_one, Nat.zero_add, Nat.pow_one]
      exact Nat.dvd_trans (prime_sq_dvd_fact_two_mul hp2) (fact_dvd_fact hn)
    · have hp_dvd : p ∣ fact (p - 1 + j + 1) := dvd_fact (by omega) (by omega)
      have hexp2 : 2 ≤ fact (n - (p - 1 + j)) := by
        have h2le : 2 ≤ n - (p - 1 + j) := by omega
        have hd : 2 ∣ fact (n - (p - 1 + j)) := dvd_fact (by omega) h2le
        exact Nat.le_of_dvd (fact_pos _) hd
      have hsq : p * p ∣ fact (p - 1 + j + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_dvd_mul hp_dvd hp_dvd
      have hpow : fact (p - 1 + j + 1) ^ 2 ∣ fact (p - 1 + j + 1) ^ fact (n - (p - 1 + j)) := by
        rw [show fact (n - (p - 1 + j)) = 2 + (fact (n - (p - 1 + j)) - 2) by omega, Nat.pow_add]
        exact Nat.dvd_mul_right _ _
      exact Nat.dvd_trans hsq hpow
  rcases hright with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left, hleft]

theorem a_not_prime_power_of_ge_two_mul {p n b m : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hn : 2 * p ≤ n) :
    a n ≠ b ^ (p * m) := by
  intro heq
  have hpow : b ^ (p * m) = (b ^ m) ^ p := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow] at heq
  have hmod := a_mod_prime_sq hp hn
  rw [heq] at hmod
  exact no_prime_power_eq_pred_mod_sq hp hodd hmod

/-! ### Part 5: Universal Even-Power Elimination (`a n % 3 = 2` for ALL `n ≥ 3`) -/

theorem a_mod_3 {n : Nat} (hn : 3 ≤ n) : a n % 3 = 2 := by
  unfold a
  rw [sumRange_split _ (show 2 ≤ n by omega)]
  have hleft : sumRange (fun i => fact (i + 1) ^ fact (n - i)) 2 % 3 = 2 := by
    simp only [sumRange, Nat.zero_add]
    have h0 : fact 1 ^ fact (n - 0) = 1 := by simp [fact]
    have h2dvd : 2 ∣ fact (n - 1) := dvd_fact (by omega) (by omega)
    have h1 : fact 2 ^ fact (n - 1) % 3 = 1 := by
      have hf2 : fact 2 = 2 := rfl
      rw [hf2]
      exact pow_mod_eq_one_of_dvd (by decide : 2 ^ 2 % 3 = 1) h2dvd (by omega)
    rw [h0, Nat.add_mod, h1]
  have hright : 3 ∣ sumRange (fun j => fact (2 + j + 1) ^ fact (n - (2 + j))) (n - 2) := by
    apply sumRange_dvd
    intro j _
    have h3 : 3 ∣ fact (2 + j + 1) := dvd_fact (by omega) (by omega)
    have hpos : 1 ≤ fact (n - (2 + j)) := fact_pos _
    rw [show fact (n - (2 + j)) = 1 + (fact (n - (2 + j)) - 1) by omega, Nat.pow_add, Nat.pow_one]
    exact Nat.dvd_trans h3 (Nat.dvd_mul_right _ _)
  rcases hright with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left, hleft]

theorem a_not_even_power {n b k : Nat} (hn : 3 ≤ n) : a n ≠ b ^ (2 * k) := by
  intro heq
  have hpow : b ^ (2 * k) = (b ^ k) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow] at heq
  have hmod := a_mod_3 hn
  rw [heq] at hmod
  have hsq : ((b ^ k) ^ 2) % 3 = ((b ^ k % 3) * (b ^ k % 3)) % 3 := by
    rw [Nat.pow_two, Nat.mul_mod]
  rw [hsq] at hmod
  have hlt : b ^ k % 3 < 3 := Nat.mod_lt _ (by omega)
  have hcases : b ^ k % 3 = 0 ∨ b ^ k % 3 = 1 ∨ b ^ k % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] at hmod <;> omega

/-! ### Part 6: Pure-Init Euler/Fermat Modular Evaluator & Complete Elimination for `p ∈ {3, 5, 7, 11}` -/

def factMod : Nat → Nat → Nat
  | 0, m => 1 % m
  | n + 1, m => ((n + 1) * factMod n m) % m

theorem factMod_eq (n m : Nat) : factMod n m = fact n % m := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [factMod, fact, ih, Nat.mul_mod_mod]

def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := powModFuel fuel base (exp / 2) m
      let sq := (half * half) % m
      if exp % 2 = 0 then sq else (sq * (base % m)) % m

theorem powModFuel_eq (fuel base exp m : Nat) (h : exp < 2 ^ fuel) :
    powModFuel fuel base exp m = (base ^ exp) % m := by
  induction fuel generalizing exp with
  | zero =>
    have hexp : exp = 0 := by simp at h; omega
    subst hexp; rfl
  | succ fuel ih =>
    unfold powModFuel
    split
    · rename_i h0; subst h0; simp
    · rename_i hne
      have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at h; omega
      have hrec := ih (exp / 2) hhalf
      dsimp only
      rw [hrec]
      have hsq : ((base ^ (exp / 2) % m) * (base ^ (exp / 2) % m)) % m = base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, show exp / 2 + exp / 2 = 2 * (exp / 2) by omega]
      split
      · rename_i heven
        rw [hsq, show 2 * (exp / 2) = exp by omega]
      · rename_i hodd
        rw [hsq, ← Nat.mul_mod, ← Nat.pow_succ, show (2 * (exp / 2)).succ = exp by omega]

private theorem pow_mod_eq_mod_pow (b e m : Nat) : (b ^ e) % m = ((b % m) ^ e) % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod ((b % m) ^ e) (b % m) m, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m)]

private theorem pow_mod_reduce_exp {x phi e m : Nat}
    (hphi : x ^ phi % m = 1) (hm : 1 < m) :
    x ^ e % m = x ^ (e % phi) % m := by
  have hdiv : e = phi * (e / phi) + e % phi := (Nat.div_add_mod e phi).symm
  conv => lhs; rw [hdiv]
  rw [Nat.pow_add, Nat.mul_mod]
  have h1 : x ^ (phi * (e / phi)) % m = 1 :=
    pow_mod_eq_one_of_dvd hphi (Nat.dvd_mul_right phi (e / phi)) hm
  rw [h1, Nat.one_mul, Nat.mod_mod]

def noDivisorUpTo (q : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => (q % (k + 1) != 0) && noDivisorUpTo q k

private theorem noDivisorUpTo_sound {q k : Nat} (h : noDivisorUpTo q k = true) :
    ∀ d : Nat, 2 ≤ d → d ≤ k → q % d ≠ 0 := by
  induction k with
  | zero => intro d hd1 hd2; omega
  | succ k ih =>
    cases k with
    | zero => intro d hd1 hd2; omega
    | succ m =>
      unfold noDivisorUpTo at h
      have hboth : (q % (m + 2) != 0) = true ∧ noDivisorUpTo q (m + 1) = true := by
        cases h1 : (q % (m + 2) != 0) <;> cases h2 : noDivisorUpTo q (m + 1) <;> simp_all
      intro d hd1 hd2
      by_cases hdm : d = m + 2
      · subst hdm
        intro hzero
        rw [hzero] at hboth
        exact Bool.noConfusion hboth.1
      · exact ih hboth.2 d hd1 (by omega)

def isPrimeCheck (q : Nat) : Bool :=
  decide (2 ≤ q) && noDivisorUpTo q (q - 1)

theorem isPrime_of_check {q : Nat} (h : isPrimeCheck q = true) : IsPrime q := by
  unfold isPrimeCheck at h
  have hboth : decide (2 ≤ q) = true ∧ noDivisorUpTo q (q - 1) = true := by
    cases h1 : decide (2 ≤ q) <;> cases h2 : noDivisorUpTo q (q - 1) <;> simp_all
  have hq2 : 2 ≤ q := of_decide_eq_true hboth.1
  refine ⟨hq2, fun d hd => ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd_le : d ≤ q := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = q
    · exact Or.inr h2
    · exfalso
      have hmod0 : q % d = 0 := Nat.mod_eq_zero_of_dvd hd
      exact noDivisorUpTo_sound hboth.2 d (by omega) (by omega) hmod0

def termModPrime (fuel q n i : Nat) : Nat :=
  let base := factMod (i + 1) q
  if base = 0 then 0
  else powModFuel fuel base (factMod (n - i) (q - 1)) q

theorem termModPrime_eq {fuel q n i : Nat}
    (hq : IsPrime q) (hfuel : q - 1 ≤ 2 ^ fuel) :
    termModPrime fuel q n i = (fact (i + 1) ^ fact (n - i)) % q := by
  unfold termModPrime
  have hq2 : 2 ≤ q := hq.1
  have hq1 : 1 < q := by omega
  dsimp only
  split
  · rename_i hbase0
    rw [factMod_eq] at hbase0
    have hdvd : q ∣ fact (i + 1) := Nat.dvd_of_mod_eq_zero hbase0
    have hpos : 1 ≤ fact (n - i) := fact_pos (n - i)
    have hpow : q ∣ fact (i + 1) ^ fact (n - i) := by
      rw [show fact (n - i) = 1 + (fact (n - i) - 1) by omega, Nat.pow_add, Nat.pow_one]
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _)
    exact (Nat.mod_eq_zero_of_dvd hpow).symm
  · rename_i hbasene
    have hnd : ¬ q ∣ fact (i + 1) := by
      intro hdvd
      apply hbasene
      rw [factMod_eq]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hflt : fact (i + 1) ^ (q - 1) % q = 1 := fermat_little_one hq hnd
    have hexp_lt : factMod (n - i) (q - 1) < 2 ^ fuel := by
      rw [factMod_eq]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hfuel
    rw [powModFuel_eq fuel _ _ _ hexp_lt, factMod_eq, factMod_eq, ← pow_mod_eq_mod_pow]
    exact (pow_mod_reduce_exp hflt hq1).symm

def aModPrime (fuel q n : Nat) : Nat :=
  sumRange (fun i => termModPrime fuel q n i) n % q

theorem aModPrime_eq {fuel q n : Nat} (hq : IsPrime q) (hfuel : q - 1 ≤ 2 ^ fuel) :
    aModPrime fuel q n = a n % q := by
  unfold aModPrime a
  apply sumRange_mod_eq
  intro i hi
  rw [termModPrime_eq hq hfuel, Nat.mod_mod]

def termModPrimeSq (fuel p n i : Nat) : Nat :=
  if factMod (i + 1) p = 0 then
    if n - i = 1 then factMod (i + 1) (p * p) else 0
  else
    powModFuel fuel (factMod (i + 1) (p * p)) (factMod (n - i) (p * (p - 1))) (p * p)

theorem termModPrimeSq_eq {fuel p n i : Nat}
    (hp : IsPrime p) (hfuel : p * (p - 1) ≤ 2 ^ fuel) (hi : i < n) :
    termModPrimeSq fuel p n i = (fact (i + 1) ^ fact (n - i)) % (p * p) := by
  unfold termModPrimeSq
  have hp2 : 2 ≤ p := hp.1
  have hpp : 1 < p * p := Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul hp2 hp2)
  split
  · rename_i hbase0
    rw [factMod_eq] at hbase0
    have hdvd : p ∣ fact (i + 1) := Nat.dvd_of_mod_eq_zero hbase0
    split
    · rename_i h1
      rw [h1, factMod_eq]
      simp [fact]
    · rename_i hne1
      have h2le : 2 ≤ n - i := by omega
      have hexp2 : 2 ≤ fact (n - i) := Nat.le_of_dvd (fact_pos _) (dvd_fact (by omega) h2le)
      have hsq : p * p ∣ fact (i + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_dvd_mul hdvd hdvd
      have hpow : p * p ∣ fact (i + 1) ^ fact (n - i) := by
        rw [show fact (n - i) = 2 + (fact (n - i) - 2) by omega, Nat.pow_add]
        exact Nat.dvd_trans hsq (Nat.dvd_mul_right _ _)
      exact (Nat.mod_eq_zero_of_dvd hpow).symm
  · rename_i hbasene
    have hnd : ¬ p ∣ fact (i + 1) := by
      intro hdvd
      apply hbasene
      rw [factMod_eq]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have heuler : fact (i + 1) ^ (p * (p - 1)) % (p * p) = 1 := euler_prime_sq hp hnd
    have hphi_pos : 0 < p * (p - 1) := Nat.mul_pos (by omega) (by omega)
    have hexp_lt : factMod (n - i) (p * (p - 1)) < 2 ^ fuel := by
      rw [factMod_eq]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hphi_pos) hfuel
    rw [powModFuel_eq fuel _ _ _ hexp_lt, factMod_eq, factMod_eq, ← pow_mod_eq_mod_pow]
    exact (pow_mod_reduce_exp heuler hpp).symm

def aModPrimeSq (fuel p n : Nat) : Nat :=
  sumRange (fun i => termModPrimeSq fuel p n i) n % (p * p)

theorem aModPrimeSq_eq {fuel p n : Nat} (hp : IsPrime p) (hfuel : p * (p - 1) ≤ 2 ^ fuel) :
    aModPrimeSq fuel p n = a n % (p * p) := by
  unfold aModPrimeSq a
  apply sumRange_mod_eq
  intro i hi
  rw [termModPrimeSq_eq hp hfuel hi, Nat.mod_mod]

private theorem isPrime_3 : IsPrime 3 := isPrime_of_check (by decide)
private theorem isPrime_5 : IsPrime 5 := isPrime_of_check (by decide)
private theorem isPrime_7 : IsPrime 7 := isPrime_of_check (by decide)
private theorem isPrime_11 : IsPrime 11 := isPrime_of_check (by decide)
private theorem isPrime_23 : IsPrime 23 := isPrime_of_check (by decide)
private theorem isPrime_29 : IsPrime 29 := isPrime_of_check (by decide)
private theorem isPrime_67 : IsPrime 67 := isPrime_of_check (by decide)

private theorem not_pow_of_prime_cert {fuel efuel q n b e c : Nat}
    (hq : IsPrime q)
    (hfuel : q - 1 ≤ 2 ^ fuel)
    (hefuel : e < 2 ^ efuel)
    (hres : aModPrime fuel q n = c)
    (hobs : ∀ r : Fin q, powModFuel efuel r.val e q ≠ c) : a n ≠ b ^ e := by
  intro heq
  have hq0 : 0 < q := by have := hq.1; omega
  have h1 : c = (b ^ e) % q := by rw [← hres, aModPrime_eq hq hfuel, heq]
  rw [pow_mod_eq_mod_pow, ← powModFuel_eq efuel (b % q) e q hefuel] at h1
  exact hobs ⟨b % q, Nat.mod_lt b hq0⟩ h1.symm

private theorem not_pow_of_prime_sq_cert {fuel efuel p n b e c : Nat}
    (hp : IsPrime p)
    (hfuel : p * (p - 1) ≤ 2 ^ fuel)
    (hefuel : e < 2 ^ efuel)
    (hres : aModPrimeSq fuel p n = c)
    (hobs : ∀ r : Fin (p * p), powModFuel efuel r.val e (p * p) ≠ c) : a n ≠ b ^ e := by
  intro heq
  have hp0 : 0 < p * p := Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)
  have h1 : c = (b ^ e) % (p * p) := by rw [← hres, aModPrimeSq_eq hp hfuel, heq]
  rw [pow_mod_eq_mod_pow, ← powModFuel_eq efuel (b % (p * p)) e (p * p) hefuel] at h1
  exact hobs ⟨b % (p * p), Nat.mod_lt b hp0⟩ h1.symm

theorem a_not_cube_of_gt_four {n b : Nat} (hn : 4 < n) : a n ≠ b ^ 3 := by
  by_cases h6 : 6 ≤ n
  · simpa using a_not_prime_power_of_ge_two_mul isPrime_3 rfl h6 (b := b) (m := 1)
  · have h5 : n = 5 := by omega
    subst h5
    exact not_pow_of_prime_sq_cert (fuel := 3) (efuel := 2) (c := 5) isPrime_3 (by decide) (by decide) (by decide) (by decide)

theorem a_not_fifth_power_of_gt_four {n b : Nat} (hn : 4 < n) : a n ≠ b ^ 5 := by
  by_cases h10 : 10 ≤ n
  · simpa using a_not_prime_power_of_ge_two_mul isPrime_5 rfl h10 (b := b) (m := 1)
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact not_pow_of_prime_sq_cert (fuel := 5) (efuel := 3) (c := 19) isPrime_5 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 5) (efuel := 3) (c := 19) isPrime_5 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 5) (efuel := 3) (c := 19) isPrime_5 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_cert (fuel := 4) (efuel := 3) (c := 8) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 5) (efuel := 3) (c := 9) isPrime_5 (by decide) (by decide) (by decide) (by decide)

theorem a_not_seventh_power_of_gt_four {n b : Nat} (hn : 4 < n) : a n ≠ b ^ 7 := by
  by_cases h14 : 14 ≤ n
  · simpa using a_not_prime_power_of_ge_two_mul isPrime_7 rfl h14 (b := b) (m := 1)
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 27) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 32) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 6) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 20) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 41) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 6) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 20) isPrime_7 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_cert (fuel := 5) (efuel := 3) (c := 14) isPrime_29 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 6) (efuel := 3) (c := 13) isPrime_7 (by decide) (by decide) (by decide) (by decide)

theorem a_not_eleventh_power_of_gt_four {n b : Nat} (hn : 4 < n) : a n ≠ b ^ 11 := by
  by_cases h22 : 22 ≤ n
  · simpa using a_not_prime_power_of_ge_two_mul isPrime_11 rfl h22 (b := b) (m := 1)
  · have hcases :
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_pow_of_prime_cert (fuel := 7) (efuel := 4) (c := 65) isPrime_67 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 92) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 91) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 74) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 82) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_cert (fuel := 5) (efuel := 4) (c := 19) isPrime_23 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 51) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 54) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 65) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_cert (fuel := 5) (efuel := 4) (c := 5) isPrime_23 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 32) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 76) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 21) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 98) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 87) isPrime_11 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_cert (fuel := 5) (efuel := 4) (c := 7) isPrime_23 (by decide) (by decide) (by decide) (by decide)
    · exact not_pow_of_prime_sq_cert (fuel := 7) (efuel := 4) (c := 21) isPrime_11 (by decide) (by decide) (by decide) (by decide)

#print axioms a_mod_3
#print axioms a_not_even_power
#print axioms a_mod_prime_sq
#print axioms a_not_prime_power_of_ge_two_mul
#print axioms a_not_cube_of_gt_four
#print axioms a_not_fifth_power_of_gt_four
#print axioms a_not_seventh_power_of_gt_four
#print axioms a_not_eleventh_power_of_gt_four

end OEIS113258PowerObstruction
