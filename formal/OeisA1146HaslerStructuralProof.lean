/- 
  formal/OeisA1146HaslerStructuralProof.lean
  External target: google-deepmind/formal-conjectures
  File: FormalConjectures/OEIS/1146.lean (blob SHA 9ea46279114b0c2bbdd80133baaaef184c0a9e2f)
  OEIS A001146: a(n) = 2^(2^n), Hasler's 2015 conjecture:
    forall k > 1, (k^4 - 1) | (2^k - 1) -> exists n >= 2, k = 2^(2^n).

  WHAT THIS FILE PROVES (universally, Pure-Init Lean 4, zero sorry, zero Mathlib):
    1. dvd_implies_even: forall k > 1, (k^4 - 1) | (2^k - 1) -> 2 | k.
    2. dvd_implies_ge_16: forall k > 1, (k^4 - 1) | (2^k - 1) -> 16 <= k.
    3. not_five_dvd_implies_four_dvd: forall k > 1, (k^4 - 1) | (2^k - 1) -> ~(5 | k) -> 4 | k.
    4. fermat_little: forall p a, IsPrime p -> (a^p) % p = a % p.
    5. prime_dvd_sq_add_one_mod4: forall p k, IsPrime p -> p != 2 -> p | (k^2 + 1) -> p % 4 = 1.
    6. gauss_lemma_two_mod8_5: forall p q, IsPrime p -> p = 8*q + 5 -> p | (2^(4*q + 2) + 1).
    7. dvd_implies_four_dvd: forall k > 1, (k^4 - 1) | (2^k - 1) -> 4 | k (unconditional).
    8. pow_two_sub_one_dvd_iff: forall a b, 0 < a -> ((2^a - 1) | (2^b - 1) <-> a | b).
    9. pow_two_iff_fermat_tower: forall r >= 1,
       (((2^r)^4 - 1) | (2^(2^r) - 1) <-> exists n >= 2, r = 2^n).
   10. fermat_tower_divides: forall n >= 2, ((a n)^4 - 1) | (2^(a n) - 1).

  WHAT THIS FILE DOES NOT PROVE:
    - The full reverse direction of OeisA1146.conjecture for arbitrary composite k = 2^r * u
      with odd u > 1 remains open.
-/

namespace OeisA1146Structural

def a (n : Nat) : Nat := 2 ^ (2 ^ n)

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! ### Part 1: Parity and minimum threshold k >= 16 -/

theorem two_pow_even (k : Nat) (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Nat.pow_succ]
    omega

theorem two_pow_sub_one_odd (k : Nat) (hk : 1 ≤ k) : (2 ^ k - 1) % 2 = 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2 := two_pow_even k hk
  omega

theorem dvd_implies_even (k : Nat) (hk : 1 < k) (hd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) :
    2 ∣ k := by
  rcases hd with ⟨q, hq⟩
  have hodd : (2 ^ k - 1) % 2 = 1 := two_pow_sub_one_odd k (by omega)
  have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
  have hpar : (k ^ 4 - 1) % 2 = 1 := by
    have hmul : ((k ^ 4 - 1) % 2 * (q % 2)) % 2 = 1 := by
      rw [← Nat.mul_mod, ← hq]; exact hodd
    have h1 : (k ^ 4 - 1) % 2 = 0 ∨ (k ^ 4 - 1) % 2 = 1 := by omega
    rcases h1 with h0 | h1'
    · rw [h0] at hmul; simp at hmul
    · exact h1'
  have hk4_even : (k ^ 4) % 2 = 0 := by omega
  have hmod : (k % 2) ^ 4 % 2 = 0 := by
    rw [← Nat.pow_mod]; exact hk4_even
  have hk2 : k % 2 = 0 := by
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases this with h0 | h1
    · exact h0
    · rw [h1] at hmod; simp at hmod
  exact Nat.dvd_of_mod_eq_zero hk2

theorem two_pow_lt_pow_four_le_15 (k : Nat) (hk1 : 2 ≤ k) (hk2 : k ≤ 15) :
    2 ^ k < k ^ 4 := by
  match k with
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide

theorem dvd_implies_ge_16 (k : Nat) (hk : 1 < k) (hd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) :
    16 ≤ k := by
  by_cases h16 : 16 ≤ k
  · exact h16
  · exfalso
    have hle15 : k ≤ 15 := by omega
    have hlt : 2 ^ k < k ^ 4 := two_pow_lt_pow_four_le_15 k (by omega) hle15
    have hpos : 0 < 2 ^ k - 1 := by
      have h2 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hle : k ^ 4 - 1 ≤ 2 ^ k - 1 := Nat.le_of_dvd hpos hd
    have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
    omega

/-! ### Part 2: Fermat mod-5 criterion -/

theorem pow_two_mod_five_eq_one (k : Nat) (h : (2 ^ k) % 5 = 1) : 4 ∣ k := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have h1 : (2 ^ (4 * (k / 4))) % 5 = 1 := by
    rw [Nat.pow_mul]
    have h16 : (2 ^ 4) % 5 = 1 := by decide
    induction (k / 4) with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, h16]
  have h2 : (2 ^ k) % 5 = (2 ^ (k % 4)) % 5 := by
    conv => lhs; rw [hdiv, Nat.pow_add, Nat.mul_mod, h1]
    simp
  rw [h2] at h
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  have h0 : k % 4 = 0 := by
    match hm : k % 4 with
    | 0 => rfl
    | 1 => rw [hm] at h; contradiction
    | 2 => rw [hm] at h; contradiction
    | 3 => rw [hm] at h; contradiction
    | _ + 4 => omega
  exact Nat.dvd_of_mod_eq_zero h0

theorem not_five_dvd_implies_four_dvd (k : Nat) (hk : 1 < k)
    (hd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) (h5 : ¬(5 ∣ k)) : 4 ∣ k := by
  have h5mod : k % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  have hk4_mod5 : (k ^ 4) % 5 = 1 := by
    rw [Nat.pow_mod]
    have hlt : k % 5 < 5 := Nat.mod_lt k (by omega)
    match hm : k % 5 with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 => omega
  have h5_dvd_k4 : 5 ∣ (k ^ 4 - 1) := by
    have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
    apply Nat.dvd_of_mod_eq_zero
    omega
  have h5_dvd_2k : 5 ∣ (2 ^ k - 1) := Nat.dvd_trans h5_dvd_k4 hd
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2k_mod5 : (2 ^ k) % 5 = 1 := by
    have : (2 ^ k - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5_dvd_2k
    omega
  exact pow_two_mod_five_eq_one k h2k_mod5

/-! ### Part 3: Prime arithmetic, Fermat's Little Theorem, and Gauss's Lemma for 2 -/

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | hp'
      · exact h1
      · exfalso
        have : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_right p a
        exact ha this
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) h

theorem exists_min_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · simp only [IsPrime] at hp
      have hsearch : ∀ k, (∃ d, 2 ≤ d ∧ d < k ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < k → ¬(d ∣ n)) := by
        intro k
        induction k with
        | zero => right; intro d _ hlt; omega
        | succ m ihm =>
          rcases ihm with ⟨d, hd2, hdm, hdn⟩ | hnone
          · exact Or.inl ⟨d, hd2, by omega, hdn⟩
          · by_cases hm2 : 2 ≤ m
            · by_cases hdiv : m ∣ n
              · exact Or.inl ⟨m, hm2, by omega, hdiv⟩
              · right; intro d hd2 hlt
                by_cases hdm : d = m
                · rw [hdm]; exact hdiv
                · exact hnone d hd2 (by omega)
            · right; intro d hd2 hlt; omega
      rcases hsearch n with ⟨d, hd2, hdn, hdvd⟩ | hnone
      · rcases ih d hdn hd2 with ⟨p, hpp, hpd⟩
        exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩
      · exfalso; apply hp; refine ⟨hn, ?_⟩
        intro d hdvd
        have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        by_cases hd0 : d = 0
        · rw [hd0] at hdvd; rcases hdvd with ⟨q, hq⟩; omega
        · by_cases hd1 : d = 1
          · exact Or.inl hd1
          · by_cases hdeq : d = n
            · exact Or.inr hdeq
            · exfalso; exact hnone d (by omega) (by omega) hdvd

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ r ihr =>
    cases k with
    | zero => omega
    | succ s =>
      simp only [choose]
      rw [ihr (by omega), ihr (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, ih, choose_gt (by omega : m < m + 1)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [choose, ih]; omega

theorem choose_mul_eq (n k : Nat) : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ m => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      rw [choose_one (m + 2)]
      simp only [choose]
      omega
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      have hdef : choose (m + 2) (r + 2) = choose (m + 1) (r + 1) + choose (m + 1) (r + 2) := rfl
      have hdef2 : choose (m + 1) (r + 1) = choose m r + choose m (r + 1) := rfl
      rw [hdef]
      have hleft : (r + 2) * (choose (m + 1) (r + 1) + choose (m + 1) (r + 2))
          = (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) + (r + 2) * choose (m + 1) (r + 2) := by
        rw [Nat.mul_add, Nat.succ_mul (r + 1)]
      rw [hleft, h1, h2, hdef2]
      have hring : ∀ x y z : Nat, (x + 1) * y + (y + z) + (x + 1) * z = (x + 2) * (y + z) := by
        intro x y z
        rw [Nat.mul_add]
        have hxa : (x + 2) * y = (x + 1) * y + y := by rw [Nat.succ_mul]
        have hxb : (x + 2) * z = (x + 1) * z + z := by rw [Nat.succ_mul]
        rw [hxa, hxb]; omega
      exact hring m (choose m r) (choose m (r + 1))

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ n =>
    cases k with
    | zero => omega
    | succ r =>
      have h := choose_mul_eq n r
      have hdvd : (n + 1) ∣ (r + 1) * choose (n + 1) (r + 1) := ⟨choose n r, h⟩
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · exfalso
        have hle := Nat.le_of_dvd (by omega) h1
        omega
      · exact h2

def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => sumUpTo f k + f (k + 1)

theorem sumUpTo_add (f g : Nat → Nat) (n : Nat) :
    sumUpTo (fun k => f k + g k) n = sumUpTo f n + sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumUpTo, ih]; omega

theorem sumUpTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumUpTo (fun k => c * f k) n = c * sumUpTo f n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumUpTo, ih, Nat.mul_add]

theorem sumUpTo_shift (f : Nat → Nat) (n : Nat) :
    sumUpTo f (n + 1) = f 0 + sumUpTo (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change sumUpTo f (m + 1) + f (m + 2) = f 0 + (sumUpTo (fun k => f (k + 1)) m + f (m + 2))
    rw [ih]; omega

theorem pow_succ_binom (a n : Nat) :
    (a + 1) ^ n = sumUpTo (fun k => choose n k * a ^ k) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have h1 : sumUpTo (fun k => choose m k * a ^ k) m * a
        = sumUpTo (fun k => choose m k * a ^ (k + 1)) m := by
      rw [Nat.mul_comm, ← sumUpTo_mul_left]
      have heq : ∀ r, sumUpTo (fun k => a * (choose m k * a ^ k)) r
          = sumUpTo (fun k => choose m k * a ^ (k + 1)) r := by
        intro r; induction r with
        | zero => simp [sumUpTo, Nat.pow_succ, Nat.mul_comm]
        | succ j ihj =>
          simp only [sumUpTo, ihj]
          have hterm : a * (choose m (j + 1) * a ^ (j + 1)) = choose m (j + 1) * a ^ (j + 2) := by
            rw [Nat.pow_succ a (j + 1), ← Nat.mul_assoc, Nat.mul_comm a (choose m (j + 1)),
                Nat.mul_assoc, Nat.mul_comm a (a ^ (j + 1))]
          rw [hterm]
      exact heq m
    rw [h1, sumUpTo_shift]
    have h0 : choose (m + 1) 0 * a ^ 0 = 1 := by simp [choose]
    rw [h0]
    have hsplit : sumUpTo (fun k => choose (m + 1) (k + 1) * a ^ (k + 1)) m
        = sumUpTo (fun k => choose m k * a ^ (k + 1)) m
          + sumUpTo (fun k => choose m (k + 1) * a ^ (k + 1)) m := by
      rw [← sumUpTo_add]
      have heq : ∀ r, sumUpTo (fun k => choose (m + 1) (k + 1) * a ^ (k + 1)) r
          = sumUpTo (fun k => choose m k * a ^ (k + 1) + choose m (k + 1) * a ^ (k + 1)) r := by
        intro r; induction r with
        | zero => simp [sumUpTo, choose, Nat.add_mul]
        | succ j ihj =>
          change sumUpTo (fun k => choose (m + 1) (k + 1) * a ^ (k + 1)) j +
              choose (m + 1) (j + 2) * a ^ (j + 2) =
            sumUpTo (fun k => choose m k * a ^ (k + 1) + choose m (k + 1) * a ^ (k + 1)) j +
              (choose m (j + 1) * a ^ (j + 2) + choose m (j + 2) * a ^ (j + 2))
          rw [ihj, choose, Nat.add_mul]
      exact heq m
    rw [hsplit]
    have htail : 1 + sumUpTo (fun k => choose m (k + 1) * a ^ (k + 1)) m
        = sumUpTo (fun k => choose m k * a ^ k) m := by
      have hlast : choose m (m + 1) = 0 := choose_gt (by omega)
      cases m with
      | zero => simp [sumUpTo, choose]
      | succ r =>
        rw [sumUpTo, hlast]; simp only [Nat.zero_mul, Nat.add_zero]
        rw [sumUpTo_shift (fun k => choose (r + 1) k * a ^ k) r]
        simp [choose]
    omega

theorem sumUpTo_dvd {p : Nat} (f : Nat → Nat) (n : Nat) (h : ∀ k, k ≤ n → p ∣ f k) :
    p ∣ sumUpTo f n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumUpTo]
    exact Nat.dvd_add (ih (fun k hk => h k (by omega))) (h (m + 1) (Nat.le_refl _))

theorem freshman_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp2 := hp.1
  cases p with
  | zero => omega
  | succ q =>
    cases q with
    | zero => omega
    | succ r =>
      rw [pow_succ_binom a (r + 2), sumUpTo_shift]
      have h0 : choose (r + 2) 0 * a ^ 0 = 1 := by simp [choose]
      rw [h0]
      change (1 + (sumUpTo (fun k => choose (r + 2) (k + 1) * a ^ (k + 1)) r +
          choose (r + 2) (r + 2) * a ^ (r + 2))) % (r + 2) = (a ^ (r + 2) + 1) % (r + 2)
      rw [choose_self (r + 2), Nat.one_mul]
      have hmid : (r + 2) ∣ sumUpTo (fun k => choose (r + 2) (k + 1) * a ^ (k + 1)) r := by
        apply sumUpTo_dvd
        intro k hk
        exact Nat.dvd_mul_right_of_dvd (prime_dvd_choose hp (by omega) (by omega)) _
      rcases hmid with ⟨t, ht⟩
      rw [ht]
      have hrearr : 1 + ((r + 2) * t + a ^ (r + 2)) = (a ^ (r + 2) + 1) + (r + 2) * t := by omega
      rw [hrearr, Nat.add_mul_mod_self_left]

theorem fermat_little {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a ^ p) % p = a % p := by
  induction a with
  | zero =>
    have hp2 := hp.1
    cases p with
    | zero => omega
    | succ m => simp [Nat.zero_pow (by omega : 0 < m + 1)]
  | succ m ih =>
    rw [freshman_dream hp m, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little_pred {p a : Nat} (hp : IsPrime p) (hna : ¬(p ∣ a)) :
    (a ^ (p - 1)) % p = 1 := by
  have hp2 := hp.1
  have hflt := fermat_little hp a
  have hsplit : a ^ p = a ^ (p - 1) * a := by
    have : p = (p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
  rw [hsplit] at hflt
  have ha1 : 1 ≤ a := by
    cases a with
    | zero => exfalso; exact hna (Nat.dvd_zero p)
    | succ _ => omega
  have hpos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha1
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hsub : a * (a ^ (p - 1) - 1) = a ^ (p - 1) * a - a := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
    rw [hsub]
    apply Nat.dvd_of_mod_eq_zero
    have hle : a ≤ a ^ (p - 1) * a := by
      have := Nat.mul_le_mul_right a hpos
      omega
    have h2 : a ^ (p - 1) * a = p * (a ^ (p - 1) * a / p) + (a ^ (p - 1) * a) % p :=
      (Nat.div_add_mod _ p).symm
    have h3 : a = p * (a / p) + a % p := (Nat.div_add_mod _ p).symm
    have hdiv_le : a / p ≤ a ^ (p - 1) * a / p := Nat.div_le_div_right hle
    have hdiff : a ^ (p - 1) * a - a = p * (a ^ (p - 1) * a / p - a / p) := by
      rw [Nat.mul_sub_left_distrib]; omega
    rw [hdiff, Nat.mul_mod_right]
  rcases prime_dvd_mul hp hdvd with h1 | h2
  · exfalso; exact hna h1
  · have h0 : (a ^ (p - 1) - 1) % p = 0 := Nat.mod_eq_zero_of_dvd h2
    have hmod_lt : 1 < p := by omega
    have hsub_add : a ^ (p - 1) = (a ^ (p - 1) - 1) + 1 := by omega
    rw [hsub_add, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hmod_lt]

theorem neg_one_pow_odd_mod {p x m : Nat} (hx : p ∣ (x + 1)) (hm : m % 2 = 1) :
    p ∣ (x ^ m + 1) := by
  have hbase : ∀ t : Nat, p ∣ (x ^ (2 * t + 1) + 1) := by
    intro t
    induction t with
    | zero => simpa using hx
    | succ s ih =>
      have hid : (x ^ (2 * (s + 1) + 1) + 1) + (x + 1) * x = x ^ 2 * (x ^ (2 * s + 1) + 1) + (x + 1) := by
        have hpow : x ^ (2 * (s + 1) + 1) = x ^ 2 * x ^ (2 * s + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.pow_two]
        omega
      have hrhs : p ∣ x ^ 2 * (x ^ (2 * s + 1) + 1) + (x + 1) :=
        Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih _) hx
      rw [← hid] at hrhs
      have hterm : p ∣ (x + 1) * x := Nat.dvd_mul_right_of_dvd hx x
      exact (Nat.dvd_add_left hterm).mp hrhs
  have hmeq : m = 2 * (m / 2) + 1 := by omega
  rw [hmeq]
  exact hbase (m / 2)

theorem prime_dvd_sq_add_one_mod4 {p k : Nat} (hp : IsPrime p) (hp2 : p ≠ 2)
    (hd : p ∣ (k ^ 2 + 1)) : p % 4 = 1 := by
  have hp_gt2 : 2 < p := by have := hp.1; omega
  have hp_odd : p % 2 = 1 := by
    by_cases hev : p % 2 = 0
    · exfalso
      have h2d : 2 ∣ p := Nat.dvd_of_mod_eq_zero hev
      rcases hp.2 2 h2d with h1 | h2
      · omega
      · exact hp2 h2.symm
    · omega
  by_cases hmod4 : p % 4 = 1
  · exact hmod4
  · exfalso
    have hmod3 : p % 4 = 3 := by omega
    have hnak : ¬(p ∣ k) := by
      intro hpk
      have hpk2 : p ∣ k ^ 2 := by rw [Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd hpk k
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hpk2).mp hd
      have := Nat.le_of_dvd (by omega) hp1
      omega
    have hflt := fermat_little_pred hp hnak
    have hhalf_odd : ((p - 1) / 2) % 2 = 1 := by omega
    have hneg : p ∣ ((k ^ 2) ^ ((p - 1) / 2) + 1) :=
      neg_one_pow_odd_mod hd hhalf_odd
    have hexp : (k ^ 2) ^ ((p - 1) / 2) = k ^ (p - 1) := by
      rw [← Nat.pow_mul]; congr 1; omega
    rw [hexp] at hneg
    have h0 : (k ^ (p - 1) + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hneg
    have h2mod : 2 % p = 0 := by
      rw [Nat.add_mod, hflt] at h0
      simpa using h0
    have h2lt : 2 % p = 2 := Nat.mod_eq_of_lt hp_gt2
    omega

/-! ### Part 4: Gauss's Lemma for 2 mod p (p = 8*q + 5) -/

def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodRange f n * f (n + 1)

def fact (n : Nat) : Nat := prodRange id n

theorem prodRange_congr {f g : Nat → Nat} (n : Nat) (h : ∀ j, 1 ≤ j → j ≤ n → f j = g j) :
    prodRange f n = prodRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodRange]
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (m + 1) (by omega) (Nat.le_refl _)]

theorem prodRange_mul (f g : Nat → Nat) (n : Nat) :
    prodRange (fun j => f j * g j) n = prodRange f n * prodRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [prodRange, ih]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (prodRange g m) (f (m + 1)),
        Nat.mul_comm (prodRange g m) (f (m + 1)), Nat.mul_assoc, Nat.mul_assoc]

theorem prodRange_const (c n : Nat) : prodRange (fun _ => c) n = c ^ n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [prodRange, ih, Nat.pow_succ]

theorem prodRange_two_mul (n : Nat) :
    prodRange (fun j => 2 * j) n = 2 ^ n * fact n := by
  have h := prodRange_mul (fun _ => 2) id n
  rw [prodRange_const] at h
  exact h

theorem prodRange_split (f : Nat → Nat) (a b : Nat) :
    prodRange f (a + b) = prodRange f a * prodRange (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [prodRange]
  | succ m ih =>
    have hadd : a + (m + 1) = (a + m) + 1 := by omega
    rw [hadd, prodRange, ih, prodRange, Nat.mul_assoc, ← hadd]

theorem even_mul_odd_eq_fact (m : Nat) :
    prodRange (fun j => 2 * j) m * prodRange (fun j => 2 * j - 1) m = fact (2 * m) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    have h2 : 2 * (r + 1) = (2 * r) + 2 := by omega
    rw [h2, fact, prodRange, prodRange, prodRange, prodRange]
    have hb : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    rw [h2, hb]
    have h1 : prodRange (fun j => 2 * j) r * (2 * r + 2) *
        (prodRange (fun j => 2 * j - 1) r * (2 * r + 1))
        = (prodRange (fun j => 2 * j) r * prodRange (fun j => 2 * j - 1) r) *
          (2 * r + 1) * (2 * r + 2) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc (2 * r + 2),
          Nat.mul_comm (2 * r + 2) (prodRange (fun j => 2 * j - 1) r),
          Nat.mul_assoc (prodRange (fun j => 2 * j - 1) r),
          Nat.mul_comm (2 * r + 2) (2 * r + 1),
          ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [h1, ih]
    rfl

theorem prodRange_shift (f : Nat → Nat) (n : Nat) :
    prodRange f (n + 1) = f 1 * prodRange (fun j => f (j + 1)) n := by
  induction n with
  | zero => simp [prodRange]
  | succ m ih =>
    change prodRange f (m + 1) * f (m + 2) = f 1 * (prodRange (fun j => f (j + 1)) m * f (m + 2))
    rw [ih, Nat.mul_assoc]

theorem prodRange_rev (n : Nat) (f : Nat → Nat) :
    prodRange (fun j => f (n + 1 - j)) n = prodRange f n := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [prodRange]
    have hlast : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hlast]
    have hshift : prodRange (fun j => f (m + 1 + 1 - j)) m
        = prodRange (fun j => (fun k => f (k + 1)) (m + 1 - j)) m := by
      apply prodRange_congr
      intro j h1 h2; dsimp; congr 1; omega
    rw [hshift, ih (fun k => f (k + 1)), Nat.mul_comm, ← prodRange_shift]

theorem sum_mod_zero_cases {p a b : Nat} (ha : a < p) (hb : b < p) (h : (a + b) % p = 0) :
    a + b = 0 ∨ a + b = p := by
  rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
  cases q with
  | zero => left; omega
  | succ q' =>
    cases q' with
    | zero => right; omega
    | succ q'' =>
      have hge : p * (q'' + 2) = p * q'' + 2 * p := by
        rw [Nat.mul_add, Nat.mul_comm p 2]
      rw [hge] at hq
      omega

theorem mod_eq_of_add_mod_zero {p x y z : Nat} (hp : 0 < p)
    (h1 : (x + y) % p = 0) (h2 : (y + z) % p = 0) : x % p = z % p := by
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  have hz := Nat.mod_lt z hp
  rw [Nat.add_mod] at h1 h2
  have h1' := sum_mod_zero_cases hx hy h1
  have h2' := sum_mod_zero_cases hy hz h2
  omega

theorem prodRange_neg_mod (p : Nat) (hp0 : 0 < p) (f g : Nat → Nat) (n : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ n → f j + g j = p) :
    (if n % 2 = 0 then prodRange f n % p = prodRange g n % p
     else p ∣ (prodRange f n + prodRange g n)) := by
  induction n with
  | zero => simp [prodRange]
  | succ m ih =>
    have ihm := ih (fun j h1 h2 => h j h1 (by omega))
    have hlast := h (m + 1) (by omega) (Nat.le_refl _)
    simp only [prodRange]
    by_cases hm : m % 2 = 0
    · have hodd : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte] at ihm
      simp only [hodd, ↓reduceIte]
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, ihm, ← Nat.mul_mod, ← Nat.add_mod,
          ← Nat.mul_add, hlast, Nat.mul_mod_left]
    · have heven : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte] at ihm
      simp only [heven, ↓reduceIte]
      rcases ihm with ⟨t, ht⟩
      have h1 : prodRange f m * f (m + 1) + prodRange g m * f (m + 1) = p * (t * f (m + 1)) := by
        rw [← Nat.add_mul, ht, Nat.mul_assoc]
      have h2 : prodRange g m * f (m + 1) + prodRange g m * g (m + 1) = p * prodRange g m := by
        rw [← Nat.mul_add, hlast, Nat.mul_comm]
      have hmod1 : (prodRange f m * f (m + 1) + prodRange g m * f (m + 1)) % p = 0 := by
        rw [h1, Nat.mul_mod_right]
      have hmod2 : (prodRange g m * f (m + 1) + prodRange g m * g (m + 1)) % p = 0 := by
        rw [h2, Nat.mul_mod_right]
      exact mod_eq_of_add_mod_zero hp0 hmod1 hmod2

theorem prime_not_dvd_fact {p n : Nat} (hp : IsPrime p) (hn : n < p) : ¬(p ∣ fact n) := by
  induction n with
  | zero =>
    intro h
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have hp2 := hp.1
    omega
  | succ m ih =>
    intro h
    change p ∣ fact m * (m + 1) at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih (by omega) h1
    · have := Nat.le_of_dvd (by omega) h2
      omega

theorem gauss_lemma_two_mod8_5 {p q : Nat} (hp : IsPrime p) (hpq : p = 8 * q + 5) :
    p ∣ (2 ^ (4 * q + 2) + 1) := by
  let m := 2 * q + 1
  have h2m : 2 * m = 4 * q + 2 := by omega
  have hsplit := prodRange_split (fun j => 2 * j) m m
  have hmm : m + m = 2 * m := by omega
  rw [hmm] at hsplit
  have hneg := prodRange_neg_mod p (by omega) (fun j => 2 * (m + j)) (fun j => 2 * (m + 1 - j) - 1) m
    (fun j h1 h2 => by omega)
  have hmodm : m % 2 = 1 := by omega
  simp only [hmodm, Nat.one_ne_zero, ↓reduceIte] at hneg
  have hrev : prodRange (fun j => 2 * (m + 1 - j) - 1) m = prodRange (fun j => 2 * j - 1) m :=
    prodRange_rev m (fun j => 2 * j - 1)
  rw [hrev] at hneg
  have hmul : p ∣ prodRange (fun j => 2 * j) m *
      (prodRange (fun j => 2 * (m + j)) m + prodRange (fun j => 2 * j - 1) m) :=
    Nat.dvd_mul_left_of_dvd hneg _
  rw [Nat.mul_add, ← hsplit, even_mul_odd_eq_fact m, prodRange_two_mul (2 * m)] at hmul
  have hfac : 2 ^ (2 * m) * fact (2 * m) + fact (2 * m) = (2 ^ (2 * m) + 1) * fact (2 * m) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hfac] at hmul
  rcases prime_dvd_mul hp hmul with h1 | h2
  · rw [h2m] at h1; exact h1
  · exfalso
    exact prime_not_dvd_fact hp (by omega) h2

theorem exists_prime_mod8_5_dvd (m : Nat) (hm : m % 8 = 5)
    (hall : ∀ p, IsPrime p → p ∣ m → p % 4 = 1) :
    ∃ p, IsPrime p ∧ p ∣ m ∧ p % 8 = 5 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hm2 : 2 ≤ m := by omega
    rcases exists_min_prime_dvd m hm2 with ⟨p, hp, hpm⟩
    have hp4 : p % 4 = 1 := hall p hp hpm
    by_cases hp8 : p % 8 = 5
    · exact ⟨p, hp, hpm, hp8⟩
    · have hp8_1 : p % 8 = 1 := by omega
      rcases hpm with ⟨r, hr⟩
      have hr_lt : r < m := by
        have hp_ge2 : 2 ≤ p := hp.1
        have hr_pos : 0 < r := by
          cases r with
          | zero => omega
          | succ _ => omega
        have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp_ge2
        omega
      have hr8 : r % 8 = 5 := by
        have hmul : (p % 8 * (r % 8)) % 8 = 5 := by
          rw [← Nat.mul_mod, ← hr]; exact hm
        rw [hp8_1, Nat.one_mul] at hmul
        have := Nat.mod_lt r (by omega : 0 < 8)
        omega
      have hall_r : ∀ q, IsPrime q → q ∣ r → q % 4 = 1 := by
        intro q hq hqr
        exact hall q hq (Nat.dvd_trans hqr ⟨p, by rw [hr, Nat.mul_comm]⟩)
      rcases ih r hr_lt hr8 hall_r with ⟨q, hq, hqr, hq8⟩
      exact ⟨q, hq, Nat.dvd_trans hqr ⟨p, by rw [hr, Nat.mul_comm]⟩, hq8⟩

theorem dvd_implies_four_dvd (k : Nat) (hk : 1 < k) (hd : (k ^ 4 - 1) ∣ (2 ^ k - 1)) :
    4 ∣ k := by
  have heven : 2 ∣ k := dvd_implies_even k hk hd
  by_cases h4 : 4 ∣ k
  · exact h4
  · exfalso
    rcases heven with ⟨u, hu⟩
    have hu_odd : u % 2 = 1 := by
      by_cases hue : u % 2 = 0
      · exfalso; apply h4; exact ⟨u / 2, by omega⟩
      · omega
    have hk2_dvd_k4 : (k ^ 2 + 1) ∣ (k ^ 4 - 1) := by
      refine ⟨k ^ 2 - 1, ?_⟩
      have hk2_ge1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
      have hk4_eq : k ^ 4 = k ^ 2 * k ^ 2 := by rw [← Nat.pow_add]
      have hdiff : (k ^ 2 + 1) * (k ^ 2 - 1) = k ^ 2 * k ^ 2 - 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
        have : k ^ 2 ≤ k ^ 2 * k ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hdiff, hk4_eq]
    have hm8 : (k ^ 2 + 1) % 8 = 5 := by
      have hk_mod8 : k % 8 = 2 ∨ k % 8 = 6 := by omega
      have hpow_mod : (k ^ 2) % 8 = (k % 8) ^ 2 % 8 := Nat.pow_mod k 2 8
      have hsq4 : (k ^ 2) % 8 = 4 := by
        rcases hk_mod8 with h2 | h6
        · rw [hpow_mod, h2]
        · rw [hpow_mod, h6]
      omega
    have hall : ∀ p, IsPrime p → p ∣ (k ^ 2 + 1) → p % 4 = 1 := by
      intro p hp hpk
      have hpne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpk
        have : (k ^ 2 + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hpk
        omega
      exact prime_dvd_sq_add_one_mod4 hp hpne2 hpk
    rcases exists_prime_mod8_5_dvd (k ^ 2 + 1) hm8 hall with ⟨p, hp, hpm, hp8⟩
    let q := p / 8
    have hpq : p = 8 * q + 5 := by omega
    have hgauss : p ∣ (2 ^ (4 * q + 2) + 1) := gauss_lemma_two_mod8_5 hp hpq
    have hneg : p ∣ ((2 ^ (4 * q + 2)) ^ u + 1) := neg_one_pow_odd_mod hgauss hu_odd
    have hp_dvd_2k : p ∣ (2 ^ k - 1) := Nat.dvd_trans hpm (Nat.dvd_trans hk2_dvd_k4 hd)
    have h2k_mod : (2 ^ k) % p = 1 := by
      have h0 : (2 ^ k - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_2k
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hsub : 2 ^ k = (2 ^ k - 1) + 1 := by omega
      rw [hsub, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hpow_one : ((2 ^ k) ^ (2 * q + 1)) % p = 1 := by
      rw [Nat.pow_mod, h2k_mod, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hexp_eq : (2 ^ (4 * q + 2)) ^ u = (2 ^ k) ^ (2 * q + 1) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, hu]
      congr 1
      have h42 : 4 * q + 2 = 2 * (2 * q + 1) := by omega
      rw [h42, Nat.mul_comm (2 * (2 * q + 1)) u, ← Nat.mul_assoc,
          Nat.mul_comm u 2, Nat.mul_assoc]
    rw [hexp_eq] at hneg
    have h0 : ((2 ^ k) ^ (2 * q + 1) + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hneg
    rw [Nat.add_mod, hpow_one] at h0
    have h2mod : 2 % p = 2 := Nat.mod_eq_of_lt (by omega : 2 < p)
    simp [Nat.mod_eq_of_lt (by omega : 1 < p), h2mod] at h0

/-! ### Part 5: Complete classification of pure powers of 2 -/

theorem pow_two_sub_one_dvd_of_dvd {a b : Nat} (h : a ∣ b) :
    (2 ^ a - 1) ∣ (2 ^ b - 1) := by
  rcases h with ⟨q, rfl⟩
  induction q with
  | zero => simp
  | succ m ih =>
    have hmul : a * (m + 1) = a * m + a := Nat.mul_succ a m
    rw [hmul, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ (a * m) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by omega)
    have hid : 2 ^ (a * m) * 2 ^ a - 1 = (2 ^ (a * m) - 1) * 2 ^ a + (2 ^ a - 1) := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : 2 ^ a ≤ 2 ^ (a * m) * 2 ^ a := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hid]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih _) (Nat.dvd_refl _)

theorem pow_two_sub_one_dvd_iff (a b : Nat) (ha : 0 < a) :
    ((2 ^ a - 1) ∣ (2 ^ b - 1)) ↔ (a ∣ b) := by
  constructor
  · intro hd
    have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hq_dvd : (2 ^ a - 1) ∣ (2 ^ (a * (b / a)) - 1) :=
      pow_two_sub_one_dvd_of_dvd ⟨b / a, rfl⟩
    have h1 : 1 ≤ 2 ^ (a * (b / a)) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 1 ≤ 2 ^ (b % a) := Nat.one_le_pow _ 2 (by omega)
    have hid : 2 ^ b - 1 = (2 ^ (a * (b / a)) - 1) * 2 ^ (b % a) + (2 ^ (b % a) - 1) := by
      conv => lhs; rw [hdiv, Nat.pow_add]
      rw [Nat.sub_mul, Nat.one_mul]
      have : 2 ^ (b % a) ≤ 2 ^ (a * (b / a)) * 2 ^ (b % a) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hid] at hd
    have hrem_dvd : (2 ^ a - 1) ∣ (2 ^ (b % a) - 1) :=
      (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hq_dvd _)).mp hd
    have hrem_lt : b % a < a := Nat.mod_lt b ha
    have hpow_lt : 2 ^ (b % a) < 2 ^ a := Nat.pow_lt_pow_right (by omega) hrem_lt
    have hrem0 : 2 ^ (b % a) - 1 = 0 := by
      by_cases hz : 2 ^ (b % a) - 1 = 0
      · exact hz
      · exfalso
        have hle := Nat.le_of_dvd (by omega) hrem_dvd
        omega
    have hba0 : b % a = 0 := by
      cases hrem : b % a with
      | zero => rfl
      | succ s =>
        rw [hrem] at hrem0
        have : 2 ≤ 2 ^ (s + 1) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ s + 1)
          simpa using this
        omega
    exact Nat.dvd_of_mod_eq_zero hba0
  · exact pow_two_sub_one_dvd_of_dvd

theorem prime_dvd_pow_two_eq_two {p r : Nat} (hp : IsPrime p) (h : p ∣ 2 ^ r) : p = 2 := by
  have hp2 : p ∣ 2 := by
    induction r with
    | zero => simp at h; have := hp.1; omega
    | succ m ih =>
      rw [Nat.pow_succ] at h
      rcases prime_dvd_mul hp h with h1 | h2
      · exact ih h1
      · exact h2
  have := Nat.le_of_dvd (by omega) hp2
  have := hp.1
  omega

theorem dvd_pow_two_eq_pow_two {d r : Nat} (hd : d ∣ 2 ^ r) (hpos : 0 < d) :
    ∃ n : Nat, d = 2 ^ n := by
  induction d using Nat.strongRecOn generalizing r with
  | ind d ih =>
    by_cases hd1 : d = 1
    · exact ⟨0, hd1⟩
    · have hd2 : 2 ≤ d := by omega
      have h2d : 2 ∣ d := by
        rcases exists_min_prime_dvd d hd2 with ⟨p, hp, hpd⟩
        have hpeq : p = 2 := prime_dvd_pow_two_eq_two hp (Nat.dvd_trans hpd hd)
        rw [hpeq] at hpd
        exact hpd
      rcases h2d with ⟨m, hm⟩
      cases r with
      | zero => simp at hd; omega
      | succ s =>
        have hm_dvd : m ∣ 2 ^ s := by
          rcases hd with ⟨q, hq⟩
          rw [hm, Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc] at hq
          exact ⟨q, Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hq⟩
        rcases ih m (by omega) hm_dvd (by omega) with ⟨n, hn⟩
        exact ⟨n + 1, by rw [hm, hn, Nat.pow_succ, Nat.mul_comm]⟩

theorem add_two_le_two_pow_iff (n : Nat) : (n + 2 ≤ 2 ^ n) ↔ (2 ≤ n) := by
  constructor
  · intro h
    match n with
    | 0 => simp at h
    | 1 => simp at h
    | _ + 2 => omega
  · intro h
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : 2 ≤ m
      · have ihm := ih hm
        rw [Nat.pow_succ]
        omega
      · have hm1 : m = 1 := by omega
        rw [hm1]; decide

theorem pow_two_iff_fermat_tower (r : Nat) (hr : 1 ≤ r) :
    (((2 ^ r) ^ 4 - 1) ∣ (2 ^ (2 ^ r) - 1)) ↔ (∃ n : Nat, 2 ≤ n ∧ r = 2 ^ n) := by
  have h4r : (2 ^ r) ^ 4 = 2 ^ (4 * r) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h4r, pow_two_sub_one_dvd_iff (4 * r) (2 ^ r) (by omega)]
  constructor
  · intro hdiv
    have hr_dvd : r ∣ 2 ^ r := Nat.dvd_trans ⟨4, Nat.mul_comm 4 r⟩ hdiv
    rcases dvd_pow_two_eq_pow_two hr_dvd (by omega) with ⟨n, rfl⟩
    have h4eq : 4 * 2 ^ n = 2 ^ (n + 2) := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [h4eq] at hdiv
    have hle : 2 ^ (n + 2) ≤ 2 ^ (2 ^ n) := Nat.le_of_dvd (Nat.one_le_pow _ 2 (by omega)) hdiv
    have hexp : n + 2 ≤ 2 ^ n := by
      by_cases h : n + 2 ≤ 2 ^ n
      · exact h
      · exfalso
        have hlt : 2 ^ (2 ^ n) < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
    exact ⟨n, (add_two_le_two_pow_iff n).mp hexp, rfl⟩
  · rintro ⟨n, hn2, rfl⟩
    have hexp : n + 2 ≤ 2 ^ n := (add_two_le_two_pow_iff n).mpr hn2
    have h4eq : 4 * 2 ^ n = 2 ^ (n + 2) := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [h4eq]
    refine ⟨2 ^ (2 ^ n - (n + 2)), ?_⟩
    rw [← Nat.pow_add]
    congr 1
    omega

theorem fermat_tower_divides (n : Nat) (hn : 2 ≤ n) :
    ((a n) ^ 4 - 1) ∣ (2 ^ (a n) - 1) := by
  unfold a
  have hr : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  exact (pow_two_iff_fermat_tower (2 ^ n) hr).mpr ⟨n, hn, rfl⟩

#print axioms dvd_implies_even
#print axioms dvd_implies_ge_16
#print axioms not_five_dvd_implies_four_dvd
#print axioms fermat_little
#print axioms prime_dvd_sq_add_one_mod4
#print axioms gauss_lemma_two_mod8_5
#print axioms dvd_implies_four_dvd
#print axioms pow_two_sub_one_dvd_iff
#print axioms pow_two_iff_fermat_tower
#print axioms fermat_tower_divides

end OeisA1146Structural
