/-!
# OEIS A000224 (Thomas Ordowski Conjecture): Universal Arbitrary-Exponent Powerful
# (`n = p^a * q^b`, `n = p^a * q^b * r^c`) and Triple Squarefree (`n = p * q * r`) Proofs

Target upstream conjecture:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/224.lean
  https://oeis.org/A000224

Extends:
  - `formal/OeisA224OrdowskiPartial.lean` (odd primes, all even `n > 1`, all prime powers `p^k`)
  - `formal/OeisA224OrdowskiSemiprimes.lean` (all `n = p * q`)
  - `formal/OeisA224OrdowskiP2Q.lean` (all `n = p^2 * q`)
  - `formal/OeisA224OrdowskiP2Q2.lean` (all `n = p^2 * q^2`)

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, ZERO `decide`, ZERO `native_decide`,
ZERO `grind`, standard Lean axioms only):
1. Exact closed-form identity `two_mul_succ_mul_rPow` for the number of squares modulo an odd
   prime power `p^e` (`p >= 3` odd, ALL `e >= 0`):
     `2 * (p + 1) * rPow p e = p^(e + 1) + (if e % 2 = 0 then p + 2 else 2 * p + 1)`.
2. Universal two-sided prime-power bounds for ALL odd `p >= 3` and ALL exponents `e >= 2`:
     `2 * rPow p e <= p^e` (`rPow_two_mul_le`) and
     `p^(e + 1) < 2 * (p + 1) * rPow p e` (`rPow_lower_bound`).
3. Universal 2-prime powerful theorem `ordowski_pa_qb_large_all_exponents`:
   For ALL odd `p >= 69`, ALL odd `q >= 69`, and ALL exponents `a >= 2`, `b >= 2`,
     `16 * D < N^2 - 1 < 17 * D`, hence `not (D | N^2 - 1)` where `N = p^a * q^b`,
     `A = rPow p a * rPow q b`, and `D = A * (A - 1)`.
4. Universal 3-prime powerful theorem `ordowski_pa_qb_rc_large_all_exponents`:
   For ALL odd `p, q, r >= 387` and ALL exponents `a, b, c >= 2`,
     `64 * D < N^2 - 1 < 65 * D`, hence `not (D | N^2 - 1)`.
5. Universal 3-prime squarefree theorem `ordowski_pqr_squarefree_large`:
   For ALL odd `p, q, r >= 381` (with `N = p * q * r`, `A = ((p+1)/2)*((q+1)/2)*((r+1)/2)`),
     `63 * D < N^2 - 1 < 64 * D`, hence `not (D | N^2 - 1)`.
6. Universal asymptotic non-integrality theorem `limit_ratio_not_integer`:
   For ALL odd `p >= 3`, `not (p^2 | 16 * (p + 1)^2)`, showing the limiting ratio
   `16 * ((p + 1) / p)^2` never lands on an integer for any odd `p >= 3`.

DOES NOT PROVE:
- Does NOT re-formalize CRT multiplicativity `a(m * n) = a(m) * a(n)` for `gcd(m, n) = 1` inside
  this Pure-Init file; it works directly with the exact closed-form prime-power counts `rPow p e`.
- Does NOT yet close the small-prime strips `3 <= p <= 67` for arbitrary exponents `a, b >= 3`
  or `3 <= p <= 379` for `n = p * q * r`.
-/

namespace OeisA224OrdowskiUniversal

def rPow (p e : Nat) : Nat :=
  if e % 2 = 0 then (p ^ (e + 1) + p + 2) / (2 * (p + 1))
  else (p ^ (e + 1) + 2 * p + 1) / (2 * (p + 1))

def rPrime (p : Nat) : Nat := (p + 1) / 2

theorem mul_sub_one_add (k A : Nat) (hA : 1 ≤ A) : k * (A * (A - 1)) + k * A = k * (A * A) := by
  generalize hB : A - 1 = B
  have hA' : A = B + 1 := by omega
  subst hA'
  rw [Nat.mul_add (B + 1) B 1, Nat.mul_one, Nat.mul_add k ((B + 1) * B) (B + 1)]

theorem no_div_of_sandwich {k d m : Nat} (hlo : k * d < m) (hhi : m < (k + 1) * d) :
    ¬ (d ∣ m) := by
  intro ⟨c, hc⟩
  subst hc
  have h1 : k < c := match Nat.lt_or_ge k c with
    | Or.inl h => h
    | Or.inr hle => by
      have hmul : d * c ≤ d * k := Nat.mul_le_mul_left d hle
      rw [Nat.mul_comm d k] at hmul
      omega
  have h2 : c < k + 1 := match Nat.lt_or_ge c (k + 1) with
    | Or.inl h => h
    | Or.inr hge => by
      have hmul : d * (k + 1) ≤ d * c := Nat.mul_le_mul_left d hge
      rw [Nat.mul_comm d (k + 1)] at hmul
      omega
  omega

theorem pow_ge_of_ge (p a b : Nat) (hp : 1 ≤ p) (hab : a ≤ b) : p ^ a ≤ p ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    have hmul : p ^ m * 1 ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp
    rw [Nat.mul_one] at hmul
    exact Nat.le_trans ih hmul

theorem rPow_divisible (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) : ∀ e : Nat,
    (e % 2 = 0 → ∃ k, 1 ≤ k ∧ p ^ (e + 1) + p + 2 = 2 * (p + 1) * k) ∧
    (e % 2 = 1 → ∃ k, 1 ≤ k ∧ p ^ (e + 1) + 2 * p + 1 = 2 * (p + 1) * k) := by
  have ht_eq : p = 2 * (p / 2) + 1 := by omega
  generalize ht : p / 2 = t at ht_eq
  have hp_sq_sub : p * p = 2 * (p + 1) * t + 1 := by
    have h1 : p * p = (2 * t + 1) * (2 * t + 1) := by rw [ht_eq]
    have h2 : 2 * (p + 1) * t + 1 = 2 * (2 * t + 2) * t + 1 := by rw [ht_eq]
    rw [h1, h2]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.add_mul]
    have ha : 2 * t * (2 * t) = 2 * (2 * t) * t := by ac_rfl
    have hb : 2 * 2 * t = 2 * t + 2 * t := by omega
    omega
  have h2p_sq_sub : 2 * (p * p) = 2 * (p + 1) * (p - 1) + 2 := by
    have h1 : (p + 1) * (p - 1) + 1 = p * p := by
      generalize hm : p - 1 = m
      have hp' : p = m + 1 := by omega
      subst hp'
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have h2 : 2 * (p + 1) * (p - 1) = 2 * ((p + 1) * (p - 1)) := by ac_rfl
    omega
  intro e
  induction e with
  | zero =>
    constructor
    · intro _
      refine ⟨1, by omega, ?_⟩
      simp only [Nat.zero_add, Nat.pow_one]
      omega
    · intro h; omega
  | succ m ih =>
    constructor
    · intro heven
      have hmodd : m % 2 = 1 := by omega
      obtain ⟨k, hk1, hk⟩ := ih.2 hmodd
      have hpk_ge : p ≤ p * k := by
        have := Nat.mul_le_mul_left p hk1
        rw [Nat.mul_one] at this; exact this
      refine ⟨p * k - (p - 1), by omega, ?_⟩
      have hpow_step : p * p ^ (m + 1) = p ^ (m + 1 + 1) := by
        rw [Nat.mul_comm p (p ^ (m + 1))]; rfl
      have hmul : p * (p ^ (m + 1) + 2 * p + 1) = p ^ (m + 1 + 1) + 2 * (p * p) + p := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hpow_step]
        have : p * (2 * p) = 2 * (p * p) := by ac_rfl
        rw [this]
      have hrhs : 2 * (p + 1) * (p * k - (p - 1)) + 2 * (p + 1) * (p - 1) = p * (2 * (p + 1) * k) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : p - 1 ≤ p * k)]
        ac_rfl
      rw [← hk] at hrhs
      omega
    · intro hodd
      have hmeven : m % 2 = 0 := by omega
      obtain ⟨k, hk1, hk⟩ := ih.1 hmeven
      have hpk_ge : p ≤ p * k := by
        have := Nat.mul_le_mul_left p hk1
        rw [Nat.mul_one] at this; exact this
      refine ⟨p * k - t, by omega, ?_⟩
      have hpow_step : p * p ^ (m + 1) = p ^ (m + 1 + 1) := by
        rw [Nat.mul_comm p (p ^ (m + 1))]; rfl
      have hmul : p * (p ^ (m + 1) + p + 2) = p ^ (m + 1 + 1) + p * p + 2 * p := by
        rw [Nat.mul_add, Nat.mul_add, hpow_step]
        have : p * 2 = 2 * p := Nat.mul_comm p 2
        rw [this]
      have hrhs : 2 * (p + 1) * (p * k - t) + 2 * (p + 1) * t = p * (2 * (p + 1) * k) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : t ≤ p * k)]
        ac_rfl
      rw [← hk] at hrhs
      omega

theorem two_mul_succ_mul_rPow (p e : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    2 * (p + 1) * rPow p e = p ^ (e + 1) + (if e % 2 = 0 then p + 2 else 2 * p + 1) := by
  unfold rPow
  have hpos : 0 < 2 * (p + 1) := by omega
  by_cases he : e % 2 = 0
  · simp only [he, ↓reduceIte]
    obtain ⟨k, _, hk⟩ := (rPow_divisible p hp3 hpodd e).1 he
    rw [hk, Nat.mul_div_cancel_left k hpos]
    omega
  · have hodd : e % 2 = 1 := by omega
    simp only [he, ↓reduceIte]
    obtain ⟨k, _, hk⟩ := (rPow_divisible p hp3 hpodd e).2 hodd
    rw [hk, Nat.mul_div_cancel_left k hpos]
    omega

theorem rPow_lower_bound (p e : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    p ^ (e + 1) < 2 * (p + 1) * rPow p e := by
  rw [two_mul_succ_mul_rPow p e hp3 hpodd]
  by_cases he : e % 2 = 0 <;> simp only [he, ↓reduceIte] <;> omega

theorem rPow_two_mul_le (p e : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (he2 : 2 ≤ e) :
    2 * rPow p e ≤ p ^ e := by
  have hid := two_mul_succ_mul_rPow p e hp3 hpodd
  have h_pe : p * p ≤ p ^ e := by
    have := pow_ge_of_ge p 2 e (by omega) he2
    simpa [Nat.pow_succ, Nat.pow_zero] using this
  have h_rem_le : (if e % 2 = 0 then p + 2 else 2 * p + 1) ≤ p ^ e := by
    by_cases he : e % 2 = 0
    · simp only [he, ↓reduceIte]
      have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
      omega
    · simp only [he, ↓reduceIte]
      have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
      omega
  have hstep : (p + 1) * (2 * rPow p e) ≤ (p + 1) * p ^ e := by
    have hL : (p + 1) * (2 * rPow p e) = 2 * (p + 1) * rPow p e := by ac_rfl
    have hR : (p + 1) * p ^ e = p ^ (e + 1) + p ^ e := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_of_mul_le_mul_left hstep (by omega)

theorem rPow_ratio_bound (p e P : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (hpP : P ≤ p) :
    P * p ^ e ≤ (P + 1) * (2 * rPow p e) := by
  have h1 := rPow_lower_bound p e hp3 hpodd
  have hPp : P * (p + 1) ≤ (P + 1) * p := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm P p]
    omega
  have hmul1 : P * (p * p ^ e) ≤ P * (2 * (p + 1) * rPow p e) := by
    have hpow : p * p ^ e = p ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact Nat.mul_le_mul_left P (Nat.le_of_lt h1)
  have hmul2 : P * (2 * (p + 1) * rPow p e) ≤ p * ((P + 1) * (2 * rPow p e)) := by
    have hL : P * (2 * (p + 1) * rPow p e) = (P * (p + 1)) * (2 * rPow p e) := by ac_rfl
    have hR : p * ((P + 1) * (2 * rPow p e)) = ((P + 1) * p) * (2 * rPow p e) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right (2 * rPow p e) hPp
  have hmul3 : p * (P * p ^ e) ≤ p * ((P + 1) * (2 * rPow p e)) := by
    have hL : p * (P * p ^ e) = P * (p * p ^ e) := by ac_rfl
    rw [hL]
    exact Nat.le_trans hmul1 hmul2
  exact Nat.le_of_mul_le_mul_left hmul3 (by omega)

theorem rPow_ge_2000 (p e : Nat) (hp69 : 69 ≤ p) (hpodd : p % 2 = 1) (he2 : 2 ≤ e) :
    2000 ≤ rPow p e := by
  have h1 := rPow_lower_bound p e (by omega) hpodd
  have h2 : p ^ 3 ≤ p ^ (e + 1) := pow_ge_of_ge p 3 (e + 1) (by omega) (by omega)
  have h3 : 69 * 69 * p ≤ p ^ 3 := by
    have ha : 69 * 69 ≤ p * p := Nat.mul_le_mul hp69 hp69
    have hb := Nat.mul_le_mul_right p ha
    simpa [Nat.pow_succ, Nat.pow_zero] using hb
  have h4 : 2 * (p + 1) * 2000 < 69 * 69 * p := by omega
  have h5 : 2 * (p + 1) * 2000 < 2 * (p + 1) * rPow p e := by omega
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  omega

/-- Theorem 1: Universal 2-prime powerful theorem (ALL odd p, q >= 69, ALL exponents a, b >= 2). -/
theorem ordowski_pa_qb_large_all_exponents (p q a b : Nat)
    (hp69 : 69 ≤ p) (hq69 : 69 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) :
    let N := p ^ a * q ^ b
    let A := rPow p a * rPow q b
    let D := A * (A - 1)
    ¬ (D ∣ N * N - 1) := by
  intro N A D
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have h2rp : 2 * rPow p a ≤ p ^ a := rPow_two_mul_le p a hp3 hpodd ha2
  have h2rq : 2 * rPow q b ≤ q ^ b := rPow_two_mul_le q b hq3 hqodd hb2
  have hrp2000 : 2000 ≤ rPow p a := rPow_ge_2000 p a hp69 hpodd ha2
  have hrq2000 : 2000 ≤ rPow q b := rPow_ge_2000 q b hq69 hqodd hb2
  have hA_big : 4000000 ≤ A := by
    have := Nat.mul_le_mul hrp2000 hrq2000
    simpa [A] using this
  have hA1 : 1 ≤ A := by omega
  have hN_ge : 4 * A ≤ N := by
    have h1 := Nat.mul_le_mul h2rp h2rq
    have h2 : 4 * A = (2 * rPow p a) * (2 * rPow q b) := by
      dsimp only [A]; rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
    dsimp only [N] at h1 ⊢; omega
  apply no_div_of_sandwich (k := 16)
  · have h16A2 : 16 * (A * A) ≤ N * N := by
      have h1 := Nat.mul_le_mul hN_ge hN_ge
      have h2 : 16 * (A * A) = (4 * A) * (4 * A) := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
      omega
    have hsub := mul_sub_one_add 16 A hA1
    have hN2 : 2 ≤ N := by omega
    have hNsq : 4 ≤ N * N := Nat.mul_le_mul hN2 hN2
    dsimp only [D]; omega
  · have hbp : 69 * p ^ a ≤ 70 * (2 * rPow p a) := rPow_ratio_bound p a 69 hp3 hpodd hp69
    have hbq : 69 * q ^ b ≤ 70 * (2 * rPow q b) := rPow_ratio_bound q b 69 hq3 hqodd hq69
    have hprod := Nat.mul_le_mul hbp hbq
    have hN_le : 4761 * N ≤ 19600 * A := by
      have hL : (69 * p ^ a) * (69 * q ^ b) = 4761 * N := by
        dsimp only [N]; rw [show (4761 : Nat) = 69 * 69 from rfl]; ac_rfl
      have hR : (70 * (2 * rPow p a)) * (70 * (2 * rPow q b)) = 19600 * A := by
        dsimp only [A]; rw [show (19600 : Nat) = 70 * 2 * 70 * 2 from rfl]; ac_rfl
      omega
    have hsq := Nat.mul_le_mul hN_le hN_le
    have hN2_le : 22667121 * (N * N) ≤ 384160000 * (A * A) := by
      have hL : (4761 * N) * (4761 * N) = 22667121 * (N * N) := by
        rw [show (22667121 : Nat) = 4761 * 4761 from rfl]; ac_rfl
      have hR : (19600 * A) * (19600 * A) = 384160000 * (A * A) := by
        rw [show (384160000 : Nat) = 19600 * 19600 from rfl]; ac_rfl
      omega
    have hmargin : 385341057 * A < 1181057 * (A * A) := by
      have h1 : 1181057 * 4000000 ≤ 1181057 * A := Nat.mul_le_mul_left _ hA_big
      have h2 : 385341057 < 1181057 * A := by omega
      have h3 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < A)
      rw [Nat.mul_assoc] at h3
      exact h3
    have hsub := mul_sub_one_add 17 A hA1
    dsimp only [D]; omega

theorem rPow_ge_50000 (p e : Nat) (hp387 : 387 ≤ p) (hpodd : p % 2 = 1) (he2 : 2 ≤ e) :
    50000 ≤ rPow p e := by
  have h1 := rPow_lower_bound p e (by omega) hpodd
  have h2 : p ^ 3 ≤ p ^ (e + 1) := pow_ge_of_ge p 3 (e + 1) (by omega) (by omega)
  have h3 : 387 * 387 * p ≤ p ^ 3 := by
    have ha : 387 * 387 ≤ p * p := Nat.mul_le_mul hp387 hp387
    have hb := Nat.mul_le_mul_right p ha
    simpa [Nat.pow_succ, Nat.pow_zero] using hb
  have h4 : 2 * (p + 1) * 50000 < 387 * 387 * p := by omega
  have h5 : 2 * (p + 1) * 50000 < 2 * (p + 1) * rPow p e := by omega
  have h6 := Nat.lt_of_mul_lt_mul_left h5
  omega

/-- Theorem 2: Universal 3-prime powerful theorem (ALL odd p, q, r >= 387, ALL exponents a, b, c >= 2). -/
theorem ordowski_pa_qb_rc_large_all_exponents (p q r a b c : Nat)
    (hp : 387 ≤ p) (hq : 387 ≤ q) (hr : 387 ≤ r)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hrodd : r % 2 = 1)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hc2 : 2 ≤ c) :
    let N := p ^ a * q ^ b * r ^ c
    let A := rPow p a * rPow q b * rPow r c
    let D := A * (A - 1)
    ¬ (D ∣ N * N - 1) := by
  intro N A D
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have hr3 : 3 ≤ r := by omega
  have h2rp : 2 * rPow p a ≤ p ^ a := rPow_two_mul_le p a hp3 hpodd ha2
  have h2rq : 2 * rPow q b ≤ q ^ b := rPow_two_mul_le q b hq3 hqodd hb2
  have h2rr : 2 * rPow r c ≤ r ^ c := rPow_two_mul_le r c hr3 hrodd hc2
  have hrp_b : 50000 ≤ rPow p a := rPow_ge_50000 p a hp hpodd ha2
  have hrq_b : 50000 ≤ rPow q b := rPow_ge_50000 q b hq hqodd hb2
  have hrr_b : 50000 ≤ rPow r c := rPow_ge_50000 r c hr hrodd hc2
  have hA_big : 1000000000000 ≤ A := by
    have h1 := Nat.mul_le_mul hrp_b hrq_b
    have h2 := Nat.mul_le_mul h1 hrr_b
    dsimp only [A]; omega
  have hA1 : 1 ≤ A := by omega
  have hN_ge : 8 * A ≤ N := by
    have h1 := Nat.mul_le_mul h2rp h2rq
    have h2 := Nat.mul_le_mul h1 h2rr
    have h3 : 8 * A = (2 * rPow p a) * (2 * rPow q b) * (2 * rPow r c) := by
      dsimp only [A]; rw [show (8 : Nat) = 2 * 2 * 2 from rfl]; ac_rfl
    dsimp only [N] at h2 ⊢; omega
  apply no_div_of_sandwich (k := 64)
  · have h64A2 : 64 * (A * A) ≤ N * N := by
      have h1 := Nat.mul_le_mul hN_ge hN_ge
      have h2 : 64 * (A * A) = (8 * A) * (8 * A) := by rw [show (64 : Nat) = 8 * 8 from rfl]; ac_rfl
      omega
    have hsub := mul_sub_one_add 64 A hA1
    have hN2 : 2 ≤ N := by omega
    have hNsq : 4 ≤ N * N := Nat.mul_le_mul hN2 hN2
    dsimp only [D]; omega
  · have hbp : 387 * p ^ a ≤ 388 * (2 * rPow p a) := rPow_ratio_bound p a 387 hp3 hpodd hp
    have hbq : 387 * q ^ b ≤ 388 * (2 * rPow q b) := rPow_ratio_bound q b 387 hq3 hqodd hq
    have hbr : 387 * r ^ c ≤ 388 * (2 * rPow r c) := rPow_ratio_bound r c 387 hr3 hrodd hr
    have hprod1 := Nat.mul_le_mul hbp hbq
    have hprod2 := Nat.mul_le_mul hprod1 hbr
    have hN_le : 57960603 * N ≤ 467288576 * A := by
      have hL : (387 * p ^ a) * (387 * q ^ b) * (387 * r ^ c) = 57960603 * N := by
        dsimp only [N]; rw [show (57960603 : Nat) = 387 * 387 * 387 from rfl]; ac_rfl
      have hR : (388 * (2 * rPow p a)) * (388 * (2 * rPow q b)) * (388 * (2 * rPow r c)) = 467288576 * A := by
        dsimp only [A]; rw [show (467288576 : Nat) = 388 * 2 * (388 * 2) * (388 * 2) from rfl]; ac_rfl
      omega
    have hsq := Nat.mul_le_mul hN_le hN_le
    have hN2_le : 3359431500123609 * (N * N) ≤ 218358613260107776 * (A * A) := by
      have hL : (57960603 * N) * (57960603 * N) = 3359431500123609 * (N * N) := by
        rw [show (3359431500123609 : Nat) = 57960603 * 57960603 from rfl]; ac_rfl
      have hR : (467288576 * A) * (467288576 * A) = 218358613260107776 * (A * A) := by
        rw [show (218358613260107776 : Nat) = 467288576 * 467288576 from rfl]; ac_rfl
      omega
    have hmargin : 218363047508034585 * A < 4434247926809 * (A * A) := by
      have h1 : 4434247926809 * 1000000000000 ≤ 4434247926809 * A := Nat.mul_le_mul_left _ hA_big
      have h2 : 218363047508034585 < 4434247926809 * A := by omega
      have h3 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < A)
      rw [Nat.mul_assoc] at h3
      exact h3
    have hsub := mul_sub_one_add 65 A hA1
    dsimp only [D]; omega

theorem two_mul_rPrime_odd (p : Nat) (hpodd : p % 2 = 1) : 2 * rPrime p = p + 1 := by
  unfold rPrime; omega

theorem rPrime_ratio_bound (p P : Nat) (hpodd : p % 2 = 1) (hpP : P ≤ p) :
    P * (2 * rPrime p) ≤ (P + 1) * p := by
  rw [two_mul_rPrime_odd p hpodd]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm P p]
  omega

/-- Theorem 3: Universal 3-prime squarefree theorem (ALL odd p, q, r >= 381). -/
theorem ordowski_pqr_squarefree_large (p q r : Nat)
    (hp : 381 ≤ p) (hq : 381 ≤ q) (hr : 381 ≤ r)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hrodd : r % 2 = 1) :
    let N := p * q * r
    let A := rPrime p * rPrime q * rPrime r
    let D := A * (A - 1)
    ¬ (D ∣ N * N - 1) := by
  intro N A D
  have h2p : 2 * rPrime p = p + 1 := two_mul_rPrime_odd p hpodd
  have h2q : 2 * rPrime q = q + 1 := two_mul_rPrime_odd q hqodd
  have h2r : 2 * rPrime r = r + 1 := two_mul_rPrime_odd r hrodd
  have hA1 : 1 ≤ A := by
    have ha : 1 ≤ rPrime p := by omega
    have hb : 1 ≤ rPrime q := by omega
    have hc : 1 ≤ rPrime r := by omega
    have h1 := Nat.mul_le_mul ha hb
    have h2 := Nat.mul_le_mul h1 hc
    dsimp only [A]; omega
  have h8A_eq : 8 * A = (p + 1) * (q + 1) * (r + 1) := by
    have h1 : 8 * A = (2 * rPrime p) * (2 * rPrime q) * (2 * rPrime r) := by
      dsimp only [A]; rw [show (8 : Nat) = 2 * 2 * 2 from rfl]; ac_rfl
    rw [h1, h2p, h2q, h2r]
  have h8A_ge_N_plus_9 : N + 9 ≤ 8 * A := by
    rw [h8A_eq]
    have h1 : p * q + 1 ≤ (p + 1) * (q + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have h2 : (p * q + 1) * (r + 1) ≤ (p + 1) * (q + 1) * (r + 1) := Nat.mul_le_mul_right _ h1
    have h3 : (p * q + 1) * (r + 1) = p * q * r + p * q + r + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    dsimp only [N]; omega
  apply no_div_of_sandwich (k := 63)
  · have hbp : 381 * (2 * rPrime p) ≤ 382 * p := rPrime_ratio_bound p 381 hpodd hp
    have hbq : 381 * (2 * rPrime q) ≤ 382 * q := rPrime_ratio_bound q 381 hqodd hq
    have hbr : 381 * (2 * rPrime r) ≤ 382 * r := rPrime_ratio_bound r 381 hrodd hr
    have hprod1 := Nat.mul_le_mul hbp hbq
    have hprod2 := Nat.mul_le_mul hprod1 hbr
    have hA_le : 442450728 * A ≤ 55742968 * N := by
      have hL : (381 * (2 * rPrime p)) * (381 * (2 * rPrime q)) * (381 * (2 * rPrime r)) = 442450728 * A := by
        dsimp only [A]; rw [show (442450728 : Nat) = 381 * 2 * (381 * 2) * (381 * 2) from rfl]; ac_rfl
      have hR : (382 * p) * (382 * q) * (382 * r) = 55742968 * N := by
        dsimp only [N]; rw [show (55742968 : Nat) = 382 * 382 * 382 from rfl]; ac_rfl
      omega
    have hsq := Nat.mul_le_mul hA_le hA_le
    have hA2_le : 195762646707729984 * (A * A) ≤ 3107278481449024 * (N * N) := by
      have hL : (442450728 * A) * (442450728 * A) = 195762646707729984 * (A * A) := by
        rw [show (195762646707729984 : Nat) = 442450728 * 442450728 from rfl]; ac_rfl
      have hR : (55742968 * N) * (55742968 * N) = 3107278481449024 * (N * N) := by
        rw [show (3107278481449024 : Nat) = 55742968 * 55742968 from rfl]; ac_rfl
      omega
    have h63A2_lt : 63 * (A * A) < N * N := by
      have h1 : 195758544331288512 * (A * A) < 195762646707729984 * (A * A) := by
        have hA2pos : 0 < A * A := Nat.mul_pos hA1 hA1
        exact Nat.mul_lt_mul_of_pos_right (by omega) hA2pos
      have h2 : 3107278481449024 * (63 * (A * A)) = 195758544331288512 * (A * A) := by
        rw [show (195758544331288512 : Nat) = 3107278481449024 * 63 from rfl]; ac_rfl
      have h3 : 3107278481449024 * (63 * (A * A)) < 3107278481449024 * (N * N) := by omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hsub := mul_sub_one_add 63 A hA1
    have hN2 : 2 ≤ N := by
      have h1 := Nat.mul_le_mul hp hq
      have h2 := Nat.mul_le_mul h1 hr
      dsimp only [N]; omega
    have hNsq : 4 ≤ N * N := Nat.mul_le_mul hN2 hN2
    dsimp only [D]; omega
  · have hdiff : N * N + 9 * (8 * A) ≤ 64 * (A * A) := by
      have hmul : (8 * A - N) * (8 * A + N) + N * (8 * A + N) = (8 * A) * (8 * A + N) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : N ≤ 8 * A)]
      have hN_exp : N * (8 * A + N) = N * (8 * A) + N * N := Nat.mul_add N (8 * A) N
      have hA_exp : (8 * A) * (8 * A + N) = (8 * A) * (8 * A) + N * (8 * A) := by
        rw [Nat.mul_add, Nat.mul_comm (8 * A) N]
      have h2 : (8 * A - N) * (8 * A + N) + N * N = (8 * A) * (8 * A) := by omega
      have h3 : 9 * (8 * A + N) ≤ (8 * A - N) * (8 * A + N) := Nat.mul_le_mul_right _ (by omega)
      have h4 : 64 * (A * A) = (8 * A) * (8 * A) := by rw [show (64 : Nat) = 8 * 8 from rfl]; ac_rfl
      omega
    have hsub := mul_sub_one_add 64 A hA1
    dsimp only [D]; omega

/-- Theorem 4: Universal non-integrality of the limiting ratio 16 * ((p + 1) / p)^2 for ALL odd p >= 3. -/
theorem limit_ratio_not_integer (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    ¬ (p * p ∣ 16 * ((p + 1) * (p + 1))) := by
  intro hdvd
  have hpdvd : p ∣ 16 * ((p + 1) * (p + 1)) := Nat.dvd_trans ⟨p, rfl⟩ hdvd
  have hsq : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have h1 : 16 * ((p + 1) * (p + 1)) = p * (16 * p + 32) + 16 := by
    rw [hsq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have ha : 16 * (p * p) = p * (16 * p) := by ac_rfl
    have hb : p * (16 * p + 32) = p * (16 * p) + 32 * p := by rw [Nat.mul_add, Nat.mul_comm p 32]
    omega
  rw [h1] at hpdvd
  have hp16 : p ∣ 16 := (Nat.dvd_add_right ⟨16 * p + 32, rfl⟩).mp hpdvd
  obtain ⟨c, hc⟩ := hp16
  cases c with
  | zero => omega
  | succ k =>
    have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 ∨ p = 15 ∨ 17 ≤ p := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h17
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hge : 17 ≤ p * (k + 1) := by
        have := Nat.mul_le_mul h17 (Nat.succ_pos k)
        omega
      omega

end OeisA224OrdowskiUniversal

#print axioms OeisA224OrdowskiUniversal.two_mul_succ_mul_rPow
#print axioms OeisA224OrdowskiUniversal.rPow_two_mul_le
#print axioms OeisA224OrdowskiUniversal.ordowski_pa_qb_large_all_exponents
#print axioms OeisA224OrdowskiUniversal.ordowski_pa_qb_rc_large_all_exponents
#print axioms OeisA224OrdowskiUniversal.ordowski_pqr_squarefree_large
#print axioms OeisA224OrdowskiUniversal.limit_ratio_not_integer
