-- SPDX-License-Identifier: MIT
/-!
# OEIS A113010 (`FormalConjectures/OEIS/113010.lean`) Pure-Init Structural & `n < 10^250` Classification

Target upstream file:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/113010.lean
OEIS references:
  https://oeis.org/A113010 (number of decimal digits of n raised to the sum of decimal digits of n)
  https://oeis.org/A014950 (positive integers k dividing 10^k - 1)

## Main certified results (Pure-Init Lean 4, zero Mathlib imports, zero sorry, zero native_decide):
1. Exact base-10 formulation audit (`a_eq_aMath`, `fixed_point_pos`, `fixed_point_log_sandwich`):
   `0 ^ 0 = 1` and `1 ^ 0 = 1` coincide across all `n : Nat`, and `n = 0` is not a fixed point.
2. Referee audit of the `d = 1` boundary (`d1_infinite_log_sandwich`, `d1_defect_strict_neg`):
   at `d = 1`, `10^0 <= 1^s < 10^1` holds for all `s : Nat` and every `s >= 2` has strictly negative
   defect `digSum(1^s) - s = 1 - s < 0`.
3. Exact unit digit-sum & power-of-10 prime-factorization law (`digits10_sum_eq_one_iff_ten_pow`,
   `digits10_pow_sum_eq_one_iff`, `digits10_pow_sum_ge_two_of_not_ten_pow`):
   for `d >= 2` and `s >= 1`, `digSum(d^s) = 1` holds if and only if `d = 10^k` for some `k >= 1`;
   hence every non-power-of-10 digit length `d >= 2` satisfies `digSum(d^s) >= 2` for all `s >= 1`.
4. OEIS A014950 characterization & universal elimination of `d = 10^k` (`pow10_log_sandwich_iff`,
   `no_pow10_log_sandwich_of_even`, `no_fixed_point_ten_pow`, `no_fixed_point_pow10_digits`):
   `(10^k)^s` has `10^k` digits iff `k * s + 1 = 10^k` (never for even `k = 2m >= 2`), and no `n`
   with `10^k` digits (`k >= 1`) is a fixed point of `a`.
5. Universal modulo-9 fixed-point obstruction (`digits10_sum_mod_nine`, `fixed_point_mod_nine`,
   `fixed_point_nine_dvd_of_three_dvd_length`):
   every fixed point satisfies `s % 9 = (d ^ s) % 9`, and `3 | d(n)` forces `9 | s(n)` and `9 | n`.
6. Kernel-certified complete classification below `10^250` (`fixed_point_lt_ten_pow_250_iff`,
   `fixed_point_lt_googol_iff`):
   for all `n < 10^250`, `a n = n <-> n = 1 \/ n = 32` via depth-8 `O(log d)` divide-and-conquer
   digit-sum reflection (`2^8 = 256 >= 250`).
-/

namespace OeisA113010PureInit

/-- Fuel-bounded base-10 least-significant-first digit extraction (`Nat.rec` only). -/
def digits10Aux : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, k + 1 => ((k + 1) % 10) :: digits10Aux fuel ((k + 1) / 10)

/-- Base-10 least-significant-first digit list matching Mathlib `Nat.digits 10 n`. -/
def digits10 (n : Nat) : List Nat :=
  digits10Aux n n

private theorem digits10Aux_eq : ∀ (fuel1 fuel2 n : Nat),
    n ≤ fuel1 → n ≤ fuel2 → digits10Aux fuel1 n = digits10Aux fuel2 n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h1, _ => by
    cases n with
    | zero => rfl
    | succ _ => omega
  | _ + 1, 0, n, _, h2 => by
    cases n with
    | zero => rfl
    | succ _ => omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, k + 1, h1, h2 => by
    simp only [digits10Aux]
    have _ : (k + 1) / 10 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
    rw [digits10Aux_eq f1 f2 ((k + 1) / 10) (by omega) (by omega)]

/-- Explicit list sum on `List Nat` (version-independent across Lean 4.33..4.37 Pure-Init). -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append : ∀ (xs ys : List Nat), listSum (xs ++ ys) = listSum xs + listSum ys
  | [], _ => by simp [listSum]
  | x :: xs, ys => by simp [listSum, listSum_append xs ys, Nat.add_assoc]

theorem listSum_replicate_zero : ∀ k : Nat, listSum (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, listSum, listSum_replicate_zero k]

theorem digits10_zero : digits10 0 = [] := rfl

theorem digits10_pos {n : Nat} (h : 0 < n) :
    digits10 n = (n % 10) :: digits10 (n / 10) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [digits10, digits10Aux]
    have _ : (m + 1) / 10 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
    rw [digits10Aux_eq m ((m + 1) / 10) ((m + 1) / 10) (by omega) (Nat.le_refl _)]

theorem digits10_of_lt_ten {n : Nat} (hpos : 0 < n) (hlt : n < 10) :
    digits10 n = [n] := by
  rw [digits10_pos hpos, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, digits10_zero]

/-- Canonical sequence `a(n)` from `FormalConjectures/OEIS/113010.lean`. -/
def a (n : Nat) : Nat :=
  (digits10 n).length ^ listSum (digits10 n)

/-- Mathematical 1-digit-zero convention (`0` has 1 decimal digit `"0"` and digit sum `0`). -/
def aMath (n : Nat) : Nat :=
  (digits10 (if n = 0 then 1 else n)).length ^ listSum (digits10 n)

theorem a_0 : a 0 = 1 := rfl
theorem a_1 : a 1 = 1 := rfl
theorem a_2 : a 2 = 1 := rfl
theorem a_3 : a 3 = 1 := rfl
theorem a_4 : a 4 = 1 := rfl
theorem a_10 : a 10 = 2 := rfl
theorem a_14 : a 14 = 32 := rfl
theorem a_32 : a 32 = 32 := rfl

/-- Zero misformalization across all `Nat`: `0^0 = 1` and `1^0 = 1` agree identically. -/
theorem a_eq_aMath (n : Nat) : a n = aMath n := by
  cases n with
  | zero => rfl
  | succ _ => simp [a, aMath]

/-- `n = 0` is not a fixed point, certifying PR 5522's removal of `n > 0`. -/
theorem fixed_point_pos {n : Nat} (h : a n = n) : 0 < n := by
  cases n with
  | zero =>
    have h0 : a 0 = 1 := a_0
    omega
  | succ m => exact Nat.succ_pos m

/-- Referee Finding 1a: at `d = 1`, the pure log-sandwich holds for every `s : Nat`. -/
theorem d1_infinite_log_sandwich (s : Nat) :
    10 ^ (1 - 1) ≤ 1 ^ s ∧ 1 ^ s < 10 ^ 1 := by
  rw [Nat.one_pow]
  decide

/-- Referee Finding 1b: at `d = 1`, every exponent `s >= 2` has strictly negative defect `1 - s < 0`. -/
theorem d1_defect_strict_neg (s : Nat) (hs : 2 ≤ s) :
    listSum (digits10 (1 ^ s)) < s := by
  rw [Nat.one_pow]
  have h1 : listSum (digits10 1) = 1 := rfl
  omega

theorem digits10_ne_nil_of_pos {n : Nat} (h : 0 < n) : digits10 n ≠ [] := by
  rw [digits10_pos h]
  simp

theorem digits10_length_pos {n : Nat} (h : 0 < n) : 1 ≤ (digits10 n).length := by
  rw [digits10_pos h]
  simp

theorem digits10_bounds : ∀ {n : Nat}, 0 < n →
    10 ^ ((digits10 n).length - 1) ≤ n ∧ n < 10 ^ (digits10 n).length := by
  intro n hpos
  rw [digits10_pos hpos]
  rcases Nat.eq_zero_or_pos (n / 10) with hdiv0 | hdiv_pos
  · have _ : n < 10 := by
      have _ : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
      have _ : n % 10 < 10 := Nat.mod_lt n (by decide)
      omega
    rw [hdiv0, digits10_zero]
    simp only [List.length_cons, List.length_nil]
    omega
  · have _ : n / 10 < n := Nat.div_lt_self hpos (by decide)
    obtain ⟨ih_lo, ih_hi⟩ := digits10_bounds hdiv_pos
    have _ : 1 ≤ (digits10 (n / 10)).length := digits10_length_pos hdiv_pos
    simp only [List.length_cons, Nat.add_sub_cancel]
    have _ : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
    have _ : n % 10 < 10 := Nat.mod_lt n (by decide)
    have hpow_lo : 10 ^ (digits10 (n / 10)).length = 10 * 10 ^ ((digits10 (n / 10)).length - 1) := by
      have hk : (digits10 (n / 10)).length = ((digits10 (n / 10)).length - 1) + 1 := by omega
      conv => lhs; rw [hk]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow_hi : 10 ^ ((digits10 (n / 10)).length + 1) = 10 * 10 ^ (digits10 (n / 10)).length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    constructor
    · rw [hpow_lo]
      have _ : 10 * 10 ^ ((digits10 (n / 10)).length - 1) ≤ 10 * (n / 10) :=
        Nat.mul_le_mul_left 10 ih_lo
      omega
    · rw [hpow_hi]
      have _ : 10 * (n / 10 + 1) ≤ 10 * 10 ^ (digits10 (n / 10)).length :=
        Nat.mul_le_mul_left 10 ih_hi
      omega
termination_by n => n

theorem pow10_pos (k : Nat) : 0 < 10 ^ k := by
  induction k with
  | zero => decide
  | succ _ ih =>
    rw [Nat.pow_succ]
    omega

theorem pow10_strictMono {a b : Nat} (h : a < b) : 10 ^ a < 10 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
    · have _ : 0 < 10 ^ a := pow10_pos a
      rw [Nat.pow_succ]
      omega
    · have _ : 10 ^ a < 10 ^ b := ih hlt
      have _ : 0 < 10 ^ b := pow10_pos b
      rw [Nat.pow_succ]
      omega

theorem pow10_mono {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (pow10_strictMono hlt)

theorem le_of_pow10_le {a b : Nat} (h : 10 ^ a ≤ 10 ^ b) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hgt | hle
  · have _ : 10 ^ b < 10 ^ a := pow10_strictMono hgt
    omega
  · exact hle

theorem digits10_length_le_of_lt_pow10 (k n : Nat) (hn : n < 10 ^ k) :
    (digits10 n).length ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [digits10_zero]; simp
  · obtain ⟨hlo, _⟩ := digits10_bounds hpos
    have _ : 10 ^ ((digits10 n).length - 1) < 10 ^ k := Nat.lt_of_le_of_lt hlo hn
    have _ : ¬ (k ≤ (digits10 n).length - 1) := by
      intro hge
      have := pow10_mono hge
      omega
    have _ : 1 ≤ (digits10 n).length := digits10_length_pos hpos
    omega

theorem lt_pow10_of_digits10_length_le (k n : Nat) (h : (digits10 n).length ≤ k) :
    n < 10 ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact pow10_pos k
  · obtain ⟨_, hhi⟩ := digits10_bounds hpos
    exact Nat.lt_of_lt_of_le hhi (pow10_mono h)

/-- Universal log-sandwich necessary condition for every fixed point `a n = n`. -/
theorem fixed_point_log_sandwich {n : Nat} (h : a n = n) :
    1 ≤ (digits10 n).length ∧
    10 ^ ((digits10 n).length - 1) ≤ (digits10 n).length ^ listSum (digits10 n) ∧
    (digits10 n).length ^ listSum (digits10 n) < 10 ^ (digits10 n).length := by
  have hpos : 0 < n := fixed_point_pos h
  have hd_pos : 1 ≤ (digits10 n).length := digits10_length_pos hpos
  obtain ⟨hlo, hhi⟩ := digits10_bounds hpos
  have ha : (digits10 n).length ^ listSum (digits10 n) = n := h
  refine ⟨hd_pos, ?_, ?_⟩
  · rw [ha]; exact hlo
  · rw [ha]; exact hhi

/-- Exact fixed-point classification below 10 (`0 <= n < 10`). -/
theorem fixed_point_lt_ten_iff (n : Nat) (hn : n < 10) : a n = n ↔ n = 1 := by
  constructor
  · intro h
    have _ : (digits10 n).length ≤ 1 := digits10_length_le_of_lt_pow10 1 n (by simpa using hn)
    have _ : 1 ≤ (digits10 n).length := (fixed_point_log_sandwich h).1
    have hd_eq : (digits10 n).length = 1 := by omega
    have _ : a n = 1 := by
      unfold a
      rw [hd_eq, Nat.one_pow]
    omega
  · rintro rfl
    exact a_1

theorem digits10_mul_ten {m : Nat} (hm : 0 < m) :
    digits10 (10 * m) = 0 :: digits10 m := by
  have hpos : 0 < 10 * m := by omega
  rw [digits10_pos hpos]
  have hmod : (10 * m) % 10 = 0 := Nat.mul_mod_right 10 m
  have hdiv : (10 * m) / 10 = m := Nat.mul_div_right m (by decide)
  rw [hmod, hdiv]

theorem digits10_ten_pow_mul : ∀ (k : Nat) {m : Nat}, 0 < m →
    digits10 (10 ^ k * m) = List.replicate k 0 ++ digits10 m
  | 0, _, _ => by simp
  | k + 1, m, hm => by
    have hpow : 10 ^ (k + 1) * m = 10 * (10 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc]
    have hkm_pos : 0 < 10 ^ k * m := Nat.mul_pos (pow10_pos k) hm
    rw [hpow, digits10_mul_ten hkm_pos, digits10_ten_pow_mul k hm, List.replicate_succ]
    rfl

theorem digits10_ten_pow (m : Nat) :
    digits10 (10 ^ m) = List.replicate m 0 ++ [1] := by
  have h1 : digits10 1 = [1] := rfl
  have hm : 0 < 1 := by decide
  simpa [Nat.mul_one, h1] using digits10_ten_pow_mul m hm

theorem digits10_ten_pow_length (m : Nat) : (digits10 (10 ^ m)).length = m + 1 := by
  rw [digits10_ten_pow]
  simp

theorem digits10_ten_pow_sum (m : Nat) : listSum (digits10 (10 ^ m)) = 1 := by
  rw [digits10_ten_pow, listSum_append, listSum_replicate_zero]
  rfl

private theorem mul_pow_nat (x y : Nat) : ∀ s : Nat, (x * y) ^ s = x ^ s * y ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      (x * y) ^ (s + 1) = (x * y) ^ s * (x * y) := Nat.pow_succ (x * y) s
      _ = (x ^ s * y ^ s) * (x * y) := by rw [ih]
      _ = x ^ s * (y ^ s * (x * y)) := Nat.mul_assoc _ _ _
      _ = x ^ s * (x * (y ^ s * y)) := by
        rw [← Nat.mul_assoc (y ^ s) x y, Nat.mul_comm (y ^ s) x, Nat.mul_assoc x (y ^ s) y]
      _ = (x ^ s * x) * (y ^ s * y) := (Nat.mul_assoc (x ^ s) x (y ^ s * y)).symm
      _ = x ^ (s + 1) * y ^ (s + 1) := by rw [← Nat.pow_succ, ← Nat.pow_succ]

private theorem pow_mul_nat (x a : Nat) : ∀ b : Nat, (x ^ a) ^ b = x ^ (a * b) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one, Nat.pow_add]

theorem pow_pos_of_pos {c : Nat} (hc : 0 < c) (s : Nat) : 0 < c ^ s := by
  induction s with
  | zero =>
    rw [Nat.pow_zero]
    decide
  | succ _ ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hc

/-- Universal trailing-zero collapse identity for powers of `c * 10^k`. -/
theorem digits10_mul_ten_pow_sum {c : Nat} (hc : 0 < c) (k s : Nat) :
    listSum (digits10 ((c * 10 ^ k) ^ s)) = listSum (digits10 (c ^ s)) := by
  have hcs : 0 < c ^ s := pow_pos_of_pos hc s
  have hpow : (c * 10 ^ k) ^ s = 10 ^ (k * s) * c ^ s := by
    rw [mul_pow_nat, pow_mul_nat, Nat.mul_comm]
  rw [hpow, digits10_ten_pow_mul (k * s) hcs, listSum_append, listSum_replicate_zero, Nat.zero_add]

theorem digits10_sum_eq_zero_iff : ∀ n : Nat, listSum (digits10 n) = 0 ↔ n = 0 := by
  intro n
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rfl
    · rw [digits10_pos hpos, listSum] at h
      have _ : n % 10 = 0 := by omega
      have hsum0 : listSum (digits10 (n / 10)) = 0 := by omega
      have _ : n / 10 < n := Nat.div_lt_self hpos (by decide)
      have _ : n / 10 = 0 := (digits10_sum_eq_zero_iff (n / 10)).mp hsum0
      have _ : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
      omega
  · rintro rfl
    rfl
termination_by n => n

/-- Exact Unit Digit-Sum Theorem: `digSum_10(n) = 1` iff `n = 10^r` for some `r : Nat`. -/
theorem digits10_sum_eq_one_iff_ten_pow : ∀ n : Nat,
    listSum (digits10 n) = 1 ↔ ∃ r : Nat, n = 10 ^ r := by
  intro n
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [digits10_zero, listSum] at h; omega
    · rw [digits10_pos hpos, listSum] at h
      have hcases : (n % 10 = 1 ∧ listSum (digits10 (n / 10)) = 0) ∨
          (n % 10 = 0 ∧ listSum (digits10 (n / 10)) = 1) := by omega
      rcases hcases with ⟨_, hs0⟩ | ⟨_, hs1⟩
      · have _ : n / 10 = 0 := (digits10_sum_eq_zero_iff (n / 10)).mp hs0
        have _ : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
        exact ⟨0, by omega⟩
      · have _ : n / 10 < n := Nat.div_lt_self hpos (by decide)
        obtain ⟨r, _⟩ := (digits10_sum_eq_one_iff_ten_pow (n / 10)).mp hs1
        have _ : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
        refine ⟨r + 1, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm]
        omega
  · rintro ⟨r, rfl⟩
    exact digits10_ten_pow_sum r
termination_by n => n

private theorem mod_two_pow_ne_zero (d s : Nat) (hd : d % 2 ≠ 0) : (d ^ s) % 2 ≠ 0 := by
  induction s with
  | zero =>
    rw [Nat.pow_zero]
    decide
  | succ s ih =>
    have hm : (d ^ s * d) % 2 = ((d ^ s % 2) * (d % 2)) % 2 := Nat.mul_mod (d ^ s) d 2
    have ha : d ^ s % 2 = 1 := by omega
    have hb : d % 2 = 1 := by omega
    rw [Nat.pow_succ, hm, ha, hb]
    decide

private theorem mod_five_pow_ne_zero (d s : Nat) (hd : d % 5 ≠ 0) : (d ^ s) % 5 ≠ 0 := by
  induction s with
  | zero =>
    rw [Nat.pow_zero]
    decide
  | succ s ih =>
    have hm : (d ^ s * d) % 5 = ((d ^ s % 5) * (d % 5)) % 5 := Nat.mul_mod (d ^ s) d 5
    rw [Nat.pow_succ, hm]
    have ha : d ^ s % 5 = 1 ∨ d ^ s % 5 = 2 ∨ d ^ s % 5 = 3 ∨ d ^ s % 5 = 4 := by omega
    have hb : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    rcases ha with h | h | h | h <;> rcases hb with g | g | g | g <;> rw [h, g] <;> decide

private theorem ten_dvd_of_pow_eq_ten_pow {d s r : Nat} (hr : 1 ≤ r) (heq : d ^ s = 10 ^ r) :
    10 ∣ d := by
  have h10 : 10 ∣ 10 ^ r := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    exact ⟨10 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have _ : 10 ∣ d ^ s := heq ▸ h10
  have h2_pow : (d ^ s) % 2 = 0 := by omega
  have h5_pow : (d ^ s) % 5 = 0 := by omega
  have _ : d % 2 = 0 := by
    rcases Nat.eq_zero_or_pos (d % 2) with h0 | _
    · exact h0
    · exact absurd h2_pow (mod_two_pow_ne_zero d s (by omega))
  have _ : d % 5 = 0 := by
    rcases Nat.eq_zero_or_pos (d % 5) with h0 | _
    · exact h0
    · exact absurd h5_pow (mod_five_pow_ne_zero d s (by omega))
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem self_le_pow_of_pos (d : Nat) {s : Nat} (hs : 1 ≤ s) : d ≤ d ^ s := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [Nat.pow_succ]
    have hpm : 1 ≤ d ^ m := pow_pos_of_pos hd_pos m
    have _ : 1 * d ≤ d ^ m * d := Nat.mul_le_mul_right d hpm
    omega

theorem pow_eq_ten_pow_implies_base_ten_pow : ∀ (d s r : Nat),
    1 ≤ s → d ^ s = 10 ^ r → ∃ k : Nat, d = 10 ^ k := by
  intro d s r hs heq
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.pow_succ, Nat.mul_zero] at heq
    have _ : 0 < 10 ^ r := pow10_pos r
    omega
  · rcases Nat.eq_or_lt_of_le hd_pos with hd1 | _
    · exact ⟨0, hd1.symm⟩
    · have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have _ : d ≤ d ^ s := self_le_pow_of_pos d hs
          omega
        · exact hr_pos
      have h10d : 10 ∣ d := ten_dvd_of_pow_eq_ten_pow hr1 heq
      rcases h10d with ⟨d', hd'⟩
      have hd'_pos : 0 < d' := by omega
      have _ : d' < d := by omega
      have hmul_eq : 10 ^ s * d' ^ s = 10 ^ r := by
        rw [← mul_pow_nat 10 d' s, ← hd']
        exact heq
      have hd's_pos : 1 ≤ d' ^ s := pow_pos_of_pos hd'_pos s
      have h10s_le : 10 ^ s ≤ 10 ^ r := by
        have : 10 ^ s * 1 ≤ 10 ^ s * d' ^ s := Nat.mul_le_mul_left (10 ^ s) hd's_pos
        omega
      have _ : s ≤ r := le_of_pow10_le h10s_le
      have hr_split : 10 ^ r = 10 ^ s * 10 ^ (r - s) := by
        have hadd : r = s + (r - s) := by omega
        conv => lhs; rw [hadd]
        exact Nat.pow_add 10 s (r - s)
      rw [hr_split] at hmul_eq
      have hd'_pow : d' ^ s = 10 ^ (r - s) :=
        Nat.eq_of_mul_eq_mul_left (pow10_pos s) hmul_eq
      obtain ⟨k', hk'⟩ := pow_eq_ten_pow_implies_base_ten_pow d' s (r - s) hs hd'_pow
      refine ⟨k' + 1, ?_⟩
      rw [hd', hk', Nat.pow_succ, Nat.mul_comm]
termination_by d _ _ => d

/-- Exact Prime-Power Characterization: for `d >= 2, s >= 1`, `digSum_10(d^s) = 1` iff `d = 10^k` (`k >= 1`). -/
theorem digits10_pow_sum_eq_one_iff {d s : Nat} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    listSum (digits10 (d ^ s)) = 1 ↔ ∃ k : Nat, 1 ≤ k ∧ d = 10 ^ k := by
  constructor
  · intro h1
    obtain ⟨r, hr⟩ := (digits10_sum_eq_one_iff_ten_pow (d ^ s)).mp h1
    obtain ⟨k, hk⟩ := pow_eq_ten_pow_implies_base_ten_pow d s r hs hr
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · omega
      · exact hpos
    exact ⟨k, hk1, hk⟩
  · rintro ⟨k, _, rfl⟩
    rw [pow_mul_nat]
    exact digits10_ten_pow_sum (k * s)

/-- Universal Lower Bound: every non-power-of-10 base `d >= 2` satisfies `digSum_10(d^s) >= 2` for all `s >= 1`. -/
theorem digits10_pow_sum_ge_two_of_not_ten_pow {d s : Nat}
    (hd : 2 ≤ d) (hs : 1 ≤ s) (hnot : ∀ k : Nat, 1 ≤ k → d ≠ 10 ^ k) :
    2 ≤ listSum (digits10 (d ^ s)) := by
  have _ : 0 < d ^ s := pow_pos_of_pos (by omega) s
  have _ : listSum (digits10 (d ^ s)) ≠ 0 := by
    intro h0
    have := (digits10_sum_eq_zero_iff (d ^ s)).mp h0
    omega
  have _ : listSum (digits10 (d ^ s)) ≠ 1 := by
    intro h1
    obtain ⟨k, hk1, hdk⟩ := (digits10_pow_sum_eq_one_iff hd hs).mp h1
    exact hnot k hk1 hdk
  omega

/-- Exact OEIS A014950 Log-Sandwich Law: `(10^k)^s` has `10^k` decimal digits iff `k * s + 1 = 10^k`. -/
theorem pow10_log_sandwich_iff {k s : Nat} (_ : 1 ≤ k) :
    (10 ^ (10 ^ k - 1) ≤ (10 ^ k) ^ s ∧ (10 ^ k) ^ s < 10 ^ (10 ^ k)) ↔ k * s + 1 = 10 ^ k := by
  rw [pow_mul_nat]
  have _ : 1 ≤ 10 ^ k := pow10_pos k
  constructor
  · rintro ⟨hlo, hhi⟩
    have _ : 10 ^ k - 1 ≤ k * s := le_of_pow10_le hlo
    have _ : k * s < 10 ^ k := by
      rcases Nat.lt_or_ge (k * s) (10 ^ k) with h1 | h2
      · exact h1
      · have := pow10_mono h2
        omega
    omega
  · intro _
    have h1 : 10 ^ k - 1 = k * s := by omega
    have h2 : k * s < 10 ^ k := by omega
    exact ⟨h1 ▸ Nat.le_refl _, pow10_strictMono h2⟩

/-- No even power of ten `d = 10^(2m)` (`m >= 1`) ever produces a `d`-digit power `d^s`. -/
theorem no_pow10_log_sandwich_of_even (m s : Nat) (hm : 1 ≤ m) :
    ¬ (10 ^ (10 ^ (2 * m) - 1) ≤ (10 ^ (2 * m)) ^ s ∧ (10 ^ (2 * m)) ^ s < 10 ^ (10 ^ (2 * m))) := by
  rw [pow10_log_sandwich_iff (by omega)]
  intro heq
  have hodd : (2 * m * s + 1) % 2 = 1 := by
    rw [Nat.mul_assoc]
    omega
  have heven : 10 ^ (2 * m) % 2 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, 2 * m = t + 1 := ⟨2 * m - 1, by omega⟩
    rw [ht, Nat.pow_succ, Nat.mul_mod]
    simp
  rw [heq] at hodd
  omega

private theorem lt_ten_pow_of_pos (k : Nat) (hk : 1 ≤ k) : k + 1 < 10 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have _ : 10 ^ (m + 1 + 1) = 10 ^ (m + 1) * 10 := Nat.pow_succ 10 (m + 1)
    omega

/-- No positive power of 10 (`10^m`, `m >= 1`) is a fixed point of `a`. -/
theorem no_fixed_point_ten_pow (m : Nat) (hm : 1 ≤ m) : a (10 ^ m) ≠ 10 ^ m := by
  intro _
  have hl : (digits10 (10 ^ m)).length = m + 1 := digits10_ten_pow_length m
  have hs : listSum (digits10 (10 ^ m)) = 1 := digits10_ten_pow_sum m
  have _ : a (10 ^ m) = m + 1 := by
    unfold a
    rw [hl, hs, Nat.pow_one]
  have _ : m + 1 < 10 ^ m := lt_ten_pow_of_pos m hm
  omega

/-- Infinite Negative-Defect Family Theorem: no integer with `10^k` digits (`k >= 1`) is a fixed point. -/
theorem no_fixed_point_pow10_digits (k : Nat) (hk : 1 ≤ k) (n : Nat)
    (hd : (digits10 n).length = 10 ^ k) : a n ≠ n := by
  intro h
  have hn : n = 10 ^ (k * listSum (digits10 n)) := by
    calc
      n = a n := h.symm
      _ = (10 ^ k) ^ listSum (digits10 n) := by unfold a; rw [hd]
      _ = 10 ^ (k * listSum (digits10 n)) := pow_mul_nat 10 k (listSum (digits10 n))
  have hs1 : listSum (digits10 n) = 1 := by
    have hsum : listSum (digits10 n) = listSum (digits10 (10 ^ (k * listSum (digits10 n)))) := by
      rw [← hn]
    rw [digits10_ten_pow_sum] at hsum
    exact hsum
  have hn1 : n = 10 ^ k := by rw [hn, hs1, Nat.mul_one]
  rw [hn1, digits10_ten_pow_length] at hd
  have _ : k + 1 < 10 ^ k := lt_ten_pow_of_pos k hk
  omega

/-- Casting out nines in Pure-Init: `listSum (digits10 n) % 9 = n % 9` for all `n : Nat`. -/
theorem digits10_sum_mod_nine : ∀ n : Nat, listSum (digits10 n) % 9 = n % 9 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rfl
  · rw [digits10_pos hpos, listSum]
    have _ : n / 10 < n := Nat.div_lt_self hpos (by decide)
    have _ : listSum (digits10 (n / 10)) % 9 = (n / 10) % 9 := digits10_sum_mod_nine (n / 10)
    have _ : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
    omega
termination_by n => n

/-- Universal Mod-9 Congruence Condition for Fixed Points of `a`. -/
theorem fixed_point_mod_nine {n : Nat} (h : a n = n) :
    listSum (digits10 n) % 9 = ((digits10 n).length ^ listSum (digits10 n)) % 9 := by
  rw [digits10_sum_mod_nine]
  have ha : (digits10 n).length ^ listSum (digits10 n) = n := h
  rw [ha]

private theorem self_lt_pow10_pred (d : Nat) (hd : 3 ≤ d) : d < 10 ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  change k + 3 < 10 ^ (k + 2)
  induction k with
  | zero => decide
  | succ k ih =>
    have _ : 10 ^ (k + 1 + 2) = 10 ^ (k + 2) * 10 := Nat.pow_succ 10 (k + 2)
    omega

/-- Universal 3-Divisible Digit-Length Obstruction: if `a n = n` and `3 | d(n)`, then `9 | s(n)` and `9 | n`. -/
theorem fixed_point_nine_dvd_of_three_dvd_length {n : Nat}
    (h : a n = n) (h3 : 3 ∣ (digits10 n).length) :
    9 ∣ listSum (digits10 n) ∧ 9 ∣ n := by
  obtain ⟨_, hlo, _⟩ := fixed_point_log_sandwich h
  have hd3 : 3 ≤ (digits10 n).length := by
    have _ := (fixed_point_log_sandwich h).1
    rcases h3 with ⟨_, _⟩
    omega
  have _ : 2 ≤ listSum (digits10 n) := by
    rcases Nat.lt_or_ge (listSum (digits10 n)) 2 with _ | hge2
    · have hs01 : listSum (digits10 n) = 0 ∨ listSum (digits10 n) = 1 := by omega
      rcases hs01 with hs0 | hs1
      · rw [hs0, Nat.pow_zero] at hlo
        have _ : 10 ^ 2 ≤ 10 ^ ((digits10 n).length - 1) := pow10_mono (by omega)
        omega
      · rw [hs1, Nat.pow_one] at hlo
        have _ : (digits10 n).length < 10 ^ ((digits10 n).length - 1) := self_lt_pow10_pred _ hd3
        omega
    · exact hge2
  obtain ⟨m, hm⟩ : ∃ m, listSum (digits10 n) = m + 2 := ⟨listSum (digits10 n) - 2, by omega⟩
  rcases h3 with ⟨q, hq⟩
  have h9n : 9 ∣ n := by
    have hn : n = (digits10 n).length ^ listSum (digits10 n) := h.symm
    rw [hn, hm, Nat.pow_succ, Nat.pow_succ, hq]
    refine ⟨(3 * q) ^ m * (q * q), ?_⟩
    have hsq : (3 * q) * (3 * q) = 9 * (q * q) := by
      calc
        (3 * q) * (3 * q) = (3 * 3) * (q * q) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc q 3 q, Nat.mul_comm q 3, Nat.mul_assoc, ← Nat.mul_assoc]
        _ = 9 * (q * q) := rfl
    rw [Nat.mul_assoc, hsq, ← Nat.mul_assoc, Nat.mul_comm ((3 * q) ^ m) 9, Nat.mul_assoc]
  have h9s : 9 ∣ listSum (digits10 n) := by
    have hmod0 : n % 9 = 0 := Nat.mod_eq_zero_of_dvd h9n
    have hsmod : listSum (digits10 n) % 9 = 0 := by
      rw [digits10_sum_mod_nine, hmod0]
    exact Nat.dvd_of_mod_eq_zero hsmod
  exact ⟨h9s, h9n⟩

/-- Digit-sum split across `10^m`: `digSum(n) = digSum(n % 10^m) + digSum(n / 10^m)`. -/
theorem digits10_sum_mod_add_div : ∀ (m n : Nat),
    listSum (digits10 n) =
      listSum (digits10 (n % 10 ^ m)) + listSum (digits10 (n / 10 ^ m))
  | 0, n => by
    have h1 : 10 ^ 0 = 1 := rfl
    rw [h1, Nat.mod_one, Nat.div_one, digits10_zero, listSum, Nat.zero_add]
  | m + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [digits10_zero, listSum]
    · have hpow : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hdiv_div : n / (10 * 10 ^ m) = (n / 10) / 10 ^ m := (Nat.div_div_eq_div_mul n 10 (10 ^ m)).symm
      rw [hdiv_div, digits10_pos hpos, listSum, digits10_sum_mod_add_div m (n / 10)]
      rcases Nat.eq_zero_or_pos (n % (10 * 10 ^ m)) with hmod0 | hmod_pos
      · have h10 : n % 10 = 0 := by
          have : (n % (10 * 10 ^ m)) % 10 = n % 10 := Nat.mod_mul_right_mod n 10 (10 ^ m)
          omega
        have hq0 : (n / 10) % 10 ^ m = 0 := by
          have : (n % (10 * 10 ^ m)) / 10 = (n / 10) % 10 ^ m :=
            Nat.mod_mul_right_div_self n 10 (10 ^ m)
          omega
        simp [hmod0, h10, hq0, digits10_zero, listSum]
      · rw [digits10_pos hmod_pos, listSum,
          Nat.mod_mul_right_mod n 10 (10 ^ m),
          Nat.mod_mul_right_div_self n 10 (10 ^ m),
          Nat.add_assoc]

private theorem digits10_sum_of_lt_ten {n : Nat} (h : n < 10) : listSum (digits10 n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rfl
  · rw [digits10_of_lt_ten hpos h, listSum, listSum, Nat.add_zero]

/-- Short-circuiting `O(log d)`-depth divide-and-conquer digit sum (`k = 8` covers `2^8 = 256` digits). -/
def decSumTree : Nat → Nat → Nat
  | 0, n => n % 10
  | k + 1, n =>
    if Nat.ble n 9 then n
    else decSumTree k (n % 10 ^ (2 ^ k)) + decSumTree k (n / 10 ^ (2 ^ k))

theorem decSumTree_eq_digits10_sum : ∀ (k n : Nat), n < 10 ^ (2 ^ k) →
    decSumTree k n = listSum (digits10 n)
  | 0, n, hn => by
    have h10 : n < 10 := by simpa using hn
    rw [decSumTree, Nat.mod_eq_of_lt h10, digits10_sum_of_lt_ten h10]
  | k + 1, n, hn => by
    unfold decSumTree
    split
    · next h9 =>
      have _ : n ≤ 9 := Nat.ble_eq.mp h9
      exact (digits10_sum_of_lt_ten (by omega)).symm
    · next _ =>
      have hlt_mod : n % 10 ^ (2 ^ k) < 10 ^ (2 ^ k) :=
        Nat.mod_lt n (pow10_pos (2 ^ k))
      have hlt_div : n / 10 ^ (2 ^ k) < 10 ^ (2 ^ k) := by
        have _ : 0 < 10 ^ (2 ^ k) := pow10_pos (2 ^ k)
        have _ : 10 ^ (2 ^ k) * (n / 10 ^ (2 ^ k)) + n % 10 ^ (2 ^ k) = n :=
          Nat.div_add_mod n (10 ^ (2 ^ k))
        have _ : 10 ^ (2 ^ (k + 1)) = 10 ^ (2 ^ k) * 10 ^ (2 ^ k) := by
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_two]
          rw [h2, Nat.pow_add]
        have _ : 10 ^ (2 ^ k) * (n / 10 ^ (2 ^ k)) < 10 ^ (2 ^ k) * 10 ^ (2 ^ k) := by omega
        rcases Nat.lt_or_ge (n / 10 ^ (2 ^ k)) (10 ^ (2 ^ k)) with hok | hge
        · exact hok
        · have := Nat.mul_le_mul_left (10 ^ (2 ^ k)) hge
          omega
      rw [decSumTree_eq_digits10_sum k _ hlt_mod,
        decSumTree_eq_digits10_sum k _ hlt_div, ← digits10_sum_mod_add_div]

/-- Pure-Bool reflective exponent-window checker using depth-8 `decSumTree` (`2^8 = 256` digits). -/
def validExps (d : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | s, k + 1 =>
    ((d == 2 && s == 5) || (decSumTree 8 (d ^ s) != s)) &&
      validExps d (s + 1) k

def validBracket (d sLo k : Nat) : Bool :=
  Nat.ble 2 d &&
  Nat.ble d 256 &&
  Nat.ble 1 sLo &&
  Nat.ble (d ^ (sLo - 1) + 1) (10 ^ (d - 1)) &&
  Nat.ble (10 ^ d) (d ^ (sLo + k)) &&
  validExps d sLo k

private theorem pow_mono_right_of_gt_one {d a b : Nat} (hd : 1 < d) (h : a ≤ b) : d ^ a ≤ d ^ b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
    exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | _
    · exact Nat.le_refl _
    · have _ : d ^ a ≤ d ^ b := ih (by omega)
      have _ : 0 < d ^ b := pow_pos_of_pos (by omega) b
      have _ : d ^ b * 1 ≤ d ^ b * d := Nat.mul_le_mul_left (d ^ b) (by omega)
      rw [Nat.pow_succ]
      omega

private theorem lt_of_pow_lt_pow {d a b : Nat} (hd : 1 < d) (h : d ^ a < d ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have := pow_mono_right_of_gt_one hd hge
    omega

theorem validExps_sound {d sLo k s : Nat}
    (hv : validExps d sLo k = true) (hlo : sLo ≤ s) (hhi : s < sLo + k)
    (hlen : d ^ s < 10 ^ 256)
    (hsum : listSum (digits10 (d ^ s)) = s) : d = 2 ∧ s = 5 := by
  induction k generalizing sLo with
  | zero => omega
  | succ _ ih =>
    simp only [validExps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne] at hv
    rcases Nat.eq_or_lt_of_le hlo with rfl | _
    · rcases hv.1 with h25 | hne
      · exact h25
      · have hlen8 : d ^ sLo < 10 ^ (2 ^ 8) := by simpa using hlen
        rw [decSumTree_eq_digits10_sum 8 (d ^ sLo) hlen8] at hne
        exact absurd hsum hne
    · exact ih hv.2 (by omega) (by omega)

theorem validBracket_sound {d sLo k n : Nat}
    (hv : validBracket d sLo k = true)
    (hd : (digits10 n).length = d)
    (hfix : a n = n) : n = 32 := by
  simp only [validBracket, Bool.and_eq_true, Nat.ble_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨_, hd256⟩, _⟩, _⟩, h_above⟩, hexps⟩
  have hd1 : 1 < d := by omega
  have h_below : d ^ (sLo - 1) < 10 ^ (d - 1) := by omega
  obtain ⟨_, h_lo_n, h_hi_n⟩ := fixed_point_log_sandwich hfix
  rw [hd] at h_lo_n h_hi_n
  have hn : n = d ^ listSum (digits10 n) := by
    calc
      n = a n := hfix.symm
      _ = d ^ listSum (digits10 n) := by unfold a; rw [hd]
  have hlt1 : d ^ (sLo - 1) < d ^ listSum (digits10 n) := Nat.lt_of_lt_of_le h_below h_lo_n
  have hlt2 : d ^ listSum (digits10 n) < d ^ (sLo + k) := Nat.lt_of_lt_of_le h_hi_n h_above
  have _ : sLo - 1 < listSum (digits10 n) := lt_of_pow_lt_pow hd1 hlt1
  have hs_lt : listSum (digits10 n) < sLo + k := lt_of_pow_lt_pow hd1 hlt2
  have hsum : listSum (digits10 (d ^ listSum (digits10 n))) = listSum (digits10 n) := by
    rw [← hn]
  have hpow256 : 10 ^ d ≤ 10 ^ 256 := pow10_mono hd256
  have hlen256 : d ^ listSum (digits10 n) < 10 ^ 256 := Nat.lt_of_lt_of_le h_hi_n hpow256
  obtain ⟨rfl, h5⟩ := validExps_sound hexps (by omega) hs_lt hlen256 hsum
  rw [hn, h5]

def checkBrackets : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | expectedD, (d, sLo, k) :: rest =>
    (d == expectedD) && validBracket d sLo k && checkBrackets (expectedD + 1) rest

theorem checkBrackets_sound :
    ∀ (startD : Nat) (L : List (Nat × Nat × Nat)) {n : Nat},
      checkBrackets startD L = true →
      startD ≤ (digits10 n).length →
      (digits10 n).length < startD + L.length →
      a n = n → n = 32
  | _, [], _, _, _, hhi, _ => by simp at hhi; omega
  | _, (d, _, _) :: rest, _, hchk, hlo, hhi, hfix => by
    simp only [checkBrackets, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨rfl, hv⟩, hrest⟩
    rcases Nat.eq_or_lt_of_le hlo with hd_eq | _
    · exact validBracket_sound hv hd_eq.symm hfix
    · apply checkBrackets_sound (d + 1) rest hrest (by omega)
      simp only [List.length_cons] at hhi
      omega
      exact hfix

def brackets_2_26 : List (Nat × Nat × Nat) := [(2, 4, 3), (3, 5, 2), (4, 5, 2), (5, 6, 2), (6, 7, 1), (7, 8, 1), (8, 8, 1), (9, 9, 1), (10, 9, 1), (11, 10, 1), (12, 11, 1), (13, 11, 1), (14, 12, 1), (15, 12, 1), (16, 13, 1), (17, 14, 0), (18, 14, 1), (19, 15, 0), (20, 15, 1), (21, 16, 0), (22, 16, 1), (23, 17, 0), (24, 17, 1), (25, 18, 0), (26, 18, 1)]
theorem brackets_2_26_ok : checkBrackets 2 brackets_2_26 = true := rfl
def brackets_27_51 : List (Nat × Nat × Nat) := [(27, 19, 0), (28, 19, 1), (29, 20, 0), (30, 20, 1), (31, 21, 0), (32, 21, 1), (33, 22, 0), (34, 22, 1), (35, 23, 0), (36, 23, 1), (37, 23, 1), (38, 24, 1), (39, 24, 1), (40, 25, 0), (41, 25, 1), (42, 26, 0), (43, 26, 1), (44, 27, 0), (45, 27, 1), (46, 28, 0), (47, 28, 1), (48, 28, 1), (49, 29, 0), (50, 29, 1), (51, 30, 0)]
theorem brackets_27_51_ok : checkBrackets 27 brackets_27_51 = true := rfl
def brackets_52_76 : List (Nat × Nat × Nat) := [(52, 30, 1), (53, 31, 0), (54, 31, 1), (55, 32, 0), (56, 32, 1), (57, 32, 1), (58, 33, 0), (59, 33, 1), (60, 34, 0), (61, 34, 1), (62, 35, 0), (63, 35, 1), (64, 35, 1), (65, 36, 0), (66, 36, 1), (67, 37, 0), (68, 37, 1), (69, 37, 1), (70, 38, 0), (71, 38, 1), (72, 39, 0), (73, 39, 1), (74, 40, 0), (75, 40, 0), (76, 40, 1)]
theorem brackets_52_76_ok : checkBrackets 52 brackets_52_76 = true := rfl
def brackets_77_101 : List (Nat × Nat × Nat) := [(77, 41, 0), (78, 41, 1), (79, 42, 0), (80, 42, 1), (81, 42, 1), (82, 43, 0), (83, 43, 1), (84, 44, 0), (85, 44, 1), (86, 44, 1), (87, 45, 0), (88, 45, 1), (89, 46, 0), (90, 46, 1), (91, 46, 1), (92, 47, 0), (93, 47, 1), (94, 48, 0), (95, 48, 1), (96, 48, 1), (97, 49, 0), (98, 49, 1), (99, 50, 0), (100, 50, 0), (101, 50, 1)]
theorem brackets_77_101_ok : checkBrackets 77 brackets_77_101 = true := rfl
def brackets_102_126 : List (Nat × Nat × Nat) := [(102, 51, 0), (103, 51, 1), (104, 52, 0), (105, 52, 0), (106, 52, 1), (107, 53, 0), (108, 53, 1), (109, 54, 0), (110, 54, 0), (111, 54, 1), (112, 55, 0), (113, 55, 1), (114, 55, 1), (115, 56, 0), (116, 56, 1), (117, 57, 0), (118, 57, 0), (119, 57, 1), (120, 58, 0), (121, 58, 1), (122, 58, 1), (123, 59, 0), (124, 59, 1), (125, 60, 0), (126, 60, 0)]
theorem brackets_102_126_ok : checkBrackets 102 brackets_102_126 = true := rfl
def brackets_127_151 : List (Nat × Nat × Nat) := [(127, 60, 1), (128, 61, 0), (129, 61, 1), (130, 62, 0), (131, 62, 0), (132, 62, 1), (133, 63, 0), (134, 63, 0), (135, 63, 1), (136, 64, 0), (137, 64, 1), (138, 65, 0), (139, 65, 0), (140, 65, 1), (141, 66, 0), (142, 66, 0), (143, 66, 1), (144, 67, 0), (145, 67, 1), (146, 67, 1), (147, 68, 0), (148, 68, 1), (149, 69, 0), (150, 69, 0), (151, 69, 1)]
theorem brackets_127_151_ok : checkBrackets 127 brackets_127_151 = true := rfl
def brackets_152_176 : List (Nat × Nat × Nat) := [(152, 70, 0), (153, 70, 1), (154, 70, 1), (155, 71, 0), (156, 71, 1), (157, 72, 0), (158, 72, 0), (159, 72, 1), (160, 73, 0), (161, 73, 0), (162, 73, 1), (163, 74, 0), (164, 74, 1), (165, 74, 1), (166, 75, 0), (167, 75, 1), (168, 76, 0), (169, 76, 0), (170, 76, 1), (171, 77, 0), (172, 77, 0), (173, 77, 1), (174, 78, 0), (175, 78, 1), (176, 78, 1)]
theorem brackets_152_176_ok : checkBrackets 152 brackets_152_176 = true := rfl
def brackets_177_201 : List (Nat × Nat × Nat) := [(177, 79, 0), (178, 79, 1), (179, 80, 0), (180, 80, 0), (181, 80, 1), (182, 81, 0), (183, 81, 0), (184, 81, 1), (185, 82, 0), (186, 82, 0), (187, 82, 1), (188, 83, 0), (189, 83, 1), (190, 83, 1), (191, 84, 0), (192, 84, 1), (193, 85, 0), (194, 85, 0), (195, 85, 1), (196, 86, 0), (197, 86, 0), (198, 86, 1), (199, 87, 0), (200, 87, 0), (201, 87, 1)]
theorem brackets_177_201_ok : checkBrackets 177 brackets_177_201 = true := rfl
def brackets_202_226 : List (Nat × Nat × Nat) := [(202, 88, 0), (203, 88, 0), (204, 88, 1), (205, 89, 0), (206, 89, 1), (207, 89, 1), (208, 90, 0), (209, 90, 1), (210, 91, 0), (211, 91, 0), (212, 91, 1), (213, 92, 0), (214, 92, 0), (215, 92, 1), (216, 93, 0), (217, 93, 0), (218, 93, 1), (219, 94, 0), (220, 94, 0), (221, 94, 1), (222, 95, 0), (223, 95, 0), (224, 95, 1), (225, 96, 0), (226, 96, 1)]
theorem brackets_202_226_ok : checkBrackets 202 brackets_202_226 = true := rfl
def brackets_227_250 : List (Nat × Nat × Nat) := [(227, 96, 1), (228, 97, 0), (229, 97, 1), (230, 97, 1), (231, 98, 0), (232, 98, 1), (233, 98, 1), (234, 99, 0), (235, 99, 1), (236, 100, 0), (237, 100, 0), (238, 100, 1), (239, 101, 0), (240, 101, 0), (241, 101, 1), (242, 102, 0), (243, 102, 0), (244, 102, 1), (245, 103, 0), (246, 103, 0), (247, 103, 1), (248, 104, 0), (249, 104, 0), (250, 104, 1)]
theorem brackets_227_250_ok : checkBrackets 227 brackets_227_250 = true := rfl

/-- Complete Pure-Init kernel-verified classification of all fixed points of OEIS A113010
    below `10^250` (`0 <= n < 10^250`), with zero Mathlib, zero sorry, zero native_decide. -/
theorem fixed_point_lt_ten_pow_250_iff (n : Nat) (hn : n < 10 ^ 250) :
    a n = n ↔ n = 1 ∨ n = 32 := by
  constructor
  · intro hfix
    have _ : (digits10 n).length ≤ 250 := digits10_length_le_of_lt_pow10 250 n hn
    rcases Nat.lt_or_ge ((digits10 n).length) 2 with _ | hd2
    · have hlt10 : n < 10 := by
        have : (digits10 n).length ≤ 1 := by omega
        simpa using lt_pow10_of_digits10_length_le 1 n this
      exact Or.inl ((fixed_point_lt_ten_iff n hlt10).mp hfix)
    · if h27 : (digits10 n).length < 27 then
        exact Or.inr (checkBrackets_sound 2 brackets_2_26 brackets_2_26_ok hd2 h27 hfix)
      else if h52 : (digits10 n).length < 52 then
        exact Or.inr (checkBrackets_sound 27 brackets_27_51 brackets_27_51_ok (by omega) h52 hfix)
      else if h77 : (digits10 n).length < 77 then
        exact Or.inr (checkBrackets_sound 52 brackets_52_76 brackets_52_76_ok (by omega) h77 hfix)
      else if h102 : (digits10 n).length < 102 then
        exact Or.inr (checkBrackets_sound 77 brackets_77_101 brackets_77_101_ok (by omega) h102 hfix)
      else if h127 : (digits10 n).length < 127 then
        exact Or.inr (checkBrackets_sound 102 brackets_102_126 brackets_102_126_ok (by omega) h127 hfix)
      else if h152 : (digits10 n).length < 152 then
        exact Or.inr (checkBrackets_sound 127 brackets_127_151 brackets_127_151_ok (by omega) h152 hfix)
      else if h177 : (digits10 n).length < 177 then
        exact Or.inr (checkBrackets_sound 152 brackets_152_176 brackets_152_176_ok (by omega) h177 hfix)
      else if h202 : (digits10 n).length < 202 then
        exact Or.inr (checkBrackets_sound 177 brackets_177_201 brackets_177_201_ok (by omega) h202 hfix)
      else if h227 : (digits10 n).length < 227 then
        exact Or.inr (checkBrackets_sound 202 brackets_202_226 brackets_202_226_ok (by omega) h227 hfix)
      else
        have h251 : (digits10 n).length < 227 + brackets_227_250.length := by
          change (digits10 n).length < 251
          omega
        exact Or.inr (checkBrackets_sound 227 brackets_227_250 brackets_227_250_ok (by omega) h251 hfix)
  · rintro (rfl | rfl)
    · exact a_1
    · exact a_32

/-- Immediate corollary recovering the googol (`10^100`) classification. -/
theorem fixed_point_lt_googol_iff (n : Nat) (hn : n < 10 ^ 100) :
    a n = n ↔ n = 1 ∨ n = 32 :=
  fixed_point_lt_ten_pow_250_iff n (Nat.lt_of_lt_of_le hn (pow10_mono (by decide)))

end OeisA113010PureInit
