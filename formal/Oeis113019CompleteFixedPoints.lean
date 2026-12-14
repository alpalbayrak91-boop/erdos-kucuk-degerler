import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas

namespace OeisA113019Complete

open Nat

/-- Canonical definition from FormalConjectures/OEIS/113019.lean. -/
def a (n : ℕ) : ℕ :=
  let numDigits : ℕ := (Nat.digits 10 (max 1 n)).length
  let digitalRoot : ℕ := if n = 0 then 0 else (n - 1) % 9 + 1
  numDigits ^ digitalRoot

theorem a_0 : a 0 = 1 := by decide
theorem a_1 : a 1 = 1 := by decide
theorem a_32 : a 32 = 32 := by decide
theorem a_387420489 : a 387420489 = 387420489 := by decide

private theorem pow9_step {d : ℕ} (hd : 4 ≤ d) : (d + 1) ^ 9 < 10 * d ^ 9 := by
  have h45 : 4 * (d + 1) ≤ 5 * d := by omega
  have hpow : (4 * (d + 1)) ^ 9 ≤ (5 * d) ^ 9 := Nat.pow_le_pow_left h45 9
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 5 ^ 9 < 10 * 4 ^ 9 := by decide
  have hd9_pos : 0 < d ^ 9 := Nat.pow_pos (by omega)
  have hstrict : 5 ^ 9 * d ^ 9 < (10 * 4 ^ 9) * d ^ 9 :=
    Nat.mul_lt_mul_of_pos_right hconst hd9_pos
  have hcomb : 4 ^ 9 * (d + 1) ^ 9 < 4 ^ 9 * (10 * d ^ 9) := by
    have h1 : (10 * 4 ^ 9) * d ^ 9 = 4 ^ 9 * (10 * d ^ 9) := by
      rw [Nat.mul_comm 10 (4 ^ 9), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- For every d >= 11, d^9 < 10^(d - 1), so no integer with >= 11 digits can be a fixed point. -/
theorem pow9_lt_ten_pow_pred : ∀ d : ℕ, 11 ≤ d → d ^ 9 < 10 ^ (d - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, h => by omega
  | 8, h => by omega
  | 9, h => by omega
  | 10, h => by omega
  | 11, _ => by decide
  | d + 12, _ => by
    have ih : (d + 11) ^ 9 < 10 ^ (d + 10) := pow9_lt_ten_pow_pred (d + 11) (by omega)
    have hstep : (d + 12) ^ 9 < 10 * (d + 11) ^ 9 := pow9_step (by omega)
    have hmul : 10 * (d + 11) ^ 9 < 10 * 10 ^ (d + 10) :=
      Nat.mul_lt_mul_of_pos_left ih (by decide)
    have hpow : 10 ^ (d + 11) = 10 * 10 ^ (d + 10) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simpa [hpow] using Nat.lt_trans hstep hmul

/-- Pure-Bool reflective checker for all 90 candidate pairs (d, r) with 1 <= d <= 10, 1 <= r <= 9. -/
def checkPair113019 (d r : ℕ) : Bool :=
  let v := d ^ r
  (v == 1) || (v == 32) || (v == 387420489) ||
  !(Nat.ble (10 ^ (d - 1)) v && Nat.ble v (10 ^ d - 1) && ((v - 1) % 9 + 1 == r))

def checkAllR (d : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => checkPair113019 d (r + 1) && checkAllR d r

def checkAllD : ℕ → Bool
  | 0 => true
  | d + 1 => checkAllR (d + 1) 9 && checkAllD d

theorem checkAllD_10_ok : checkAllD 10 = true := rfl

private theorem checkAllR_sound {d : ℕ} : ∀ {R r : ℕ},
    checkAllR d R = true → 1 ≤ r → r ≤ R → checkPair113019 d r = true
  | 0, _, _, hr1, hr0 => by omega
  | R + 1, r, h, hr1, hrle => by
    simp only [checkAllR, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hrle with rfl | hlt
    · exact h.1
    · exact checkAllR_sound h.2 hr1 (by omega)

private theorem checkAllD_sound : ∀ {D d r : ℕ},
    checkAllD D = true → 1 ≤ d → d ≤ D → 1 ≤ r → r ≤ 9 → checkPair113019 d r = true
  | 0, _, _, _, hd1, hd0, _, _ => by omega
  | D + 1, d, r, h, hd1, hdle, hr1, hr9 => by
    simp only [checkAllD, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hdle with rfl | hlt
    · exact checkAllR_sound h.1 hr1 hr9
    · exact checkAllD_sound h.2 hd1 (by omega) hr1 hr9

/-- Complete unconditional classification of ALL fixed points of OEIS A113019 across all n : ℕ,
    with zero sorry, zero set_option, zero native_decide (--trust=0). -/
theorem fixed_point_iff (n : ℕ) :
    a n = n ↔ n = 1 ∨ n = 32 ∨ n = 387420489 := by
  constructor
  · intro hfix
    cases n with
    | zero =>
      have h0 : a 0 = 1 := a_0
      omega
    | succ m =>
      set n := m + 1
      have hn_pos : 0 < n := Nat.succ_pos m
      have hne : n ≠ 0 := Nat.ne_of_gt hn_pos
      have hmax : max 1 n = n := Nat.max_eq_right hn_pos
      have hb : 1 < (10 : ℕ) := by decide
      set d := (Nat.digits 10 n).length
      set r := (n - 1) % 9 + 1
      have ha_eq : d ^ r = n := by
        simpa [a, hmax, hne, d, r] using hfix
      have hd_ne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
      have hd_pos : 1 ≤ d := List.length_pos_iff.mpr hd_ne
      have h_lo : 10 ^ (d - 1) ≤ n :=
        (Nat.lt_digits_length_iff hb n).mp (by omega)
      have h_hi : n < 10 ^ d :=
        Nat.lt_base_pow_length_digits hb
      have hr1 : 1 ≤ r := by omega
      have hr9 : r ≤ 9 := by
        have : (n - 1) % 9 < 9 := Nat.mod_lt (n - 1) (by decide)
        omega
      have hd_le_10 : d ≤ 10 := by
        by_contra hgt
        have hd11 : 11 ≤ d := by omega
        have hpow_le : d ^ r ≤ d ^ 9 := Nat.pow_le_pow_right hd_pos hr9
        have hlt : d ^ 9 < 10 ^ (d - 1) := pow9_lt_ten_pow_pred d hd11
        omega
      have hpair : checkPair113019 d r = true :=
        checkAllD_sound checkAllD_10_ok hd_pos hd_le_10 hr1 hr9
      simp only [checkPair113019, ha_eq, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_iff_eq, Nat.ble_eq] at hpair
      rcases hpair with ((h1 | h32) | h99) | hbad
      · exact Or.inl h1
      · exact Or.inr (Or.inl h32)
      · exact Or.inr (Or.inr h99)
      · exfalso
        have hhi_le : n ≤ 10 ^ d - 1 := by omega
        have hble1 : Nat.ble (10 ^ (d - 1)) n = true := Nat.ble_eq.mpr h_lo
        have hble2 : Nat.ble n (10 ^ d - 1) = true := Nat.ble_eq.mpr hhi_le
        have hbeq : ((n - 1) % 9 + 1 == r) = true := beq_iff_eq.mpr rfl
        simp [hble1, hble2, hbeq] at hbad
  · rintro (rfl | rfl | rfl)
    · exact a_1
    · exact a_32
    · exact a_387420489

end OeisA113019Complete
