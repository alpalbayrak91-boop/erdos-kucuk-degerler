/-!
# OEIS A000224 (Thomas Ordowski Conjecture): Unconditional Proof for ALL `n = p^2 * q^2`

Target upstream conjecture:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/224.lean
  https://oeis.org/A000224

Extends:
  - `formal/OeisA224OrdowskiPartial.lean` (odd primes, all even `n > 1`, all prime powers `p^k`, `k >= 2`)
  - `formal/OeisA224OrdowskiSemiprimes.lean` (all products of two distinct odd primes `n = p * q`)

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, ZERO `grind`, standard Lean axioms only (`[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`)):
1. Universal large-regime theorem (pure degree-2 `Nat` proof, NO `decide`):
   - `ordowski_p2q2_large`: For ALL odd `p >= 69` and ALL odd `q >= 69`,
     `16 * A * (A - 1) < N^2 - 1 < 17 * A * (A - 1)` where `A = rP2 p * rP2 q` and `N = p^2 * q^2`,
     hence `not (A * (A - 1) | N^2 - 1)`.
2. Universal fixed-`p` tail theorem `ordowski_p2q2_fixed_p_tail` (symbolic `Nat` proof, NO `decide`)
   instantiated for ALL 33 odd `p in {3, 5, ..., 67}` with `q >= q0(p)`, plus bounded finite prefixes
   `3 <= q < q0(p)` verified via chunked `decide` (max chunk size 150).
3. Symmetry reduction `ordowski_p2q2_symm` and main unconditional theorem `ordowski_p2q2_no_solution`:
   For ALL odd `p >= 3` and ALL odd `q >= 3` (including `p = q`),
   `not (Dp2q2 p q | Np2q2 p q * Np2q2 p q - 1)`.
   In particular, since CRT gives `a(p^2 * q^2) = a(p^2) * a(q^2)` for any two distinct odd primes `p != q`,
   Thomas Ordowski's conjecture holds unconditionally for ALL `n = p^2 * q^2`.

DOES NOT PROVE:
- Does NOT re-formalize CRT (`a(p^2 * q^2) = a(p^2) * a(q^2)`) inside this Pure-Init file.
- Uses `decide` ONLY for the bounded finite prefix checks `3 <= q < q0(p)` (`p <= 67`);
  all infinite regimes (`p, q >= 69` and `q >= q0(p)` for each `p <= 67`) are universal symbolic `Nat` proofs.
-/

namespace OeisA224OrdowskiP2Q2

def rP2 (p : Nat) : Nat := (p * p - p + 2) / 2
def Ap2q2 (p q : Nat) : Nat := rP2 p * rP2 q
def Dp2q2 (p q : Nat) : Nat := Ap2q2 p q * (Ap2q2 p q - 1)
def Np2q2 (p q : Nat) : Nat := p * p * (q * q)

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

theorem two_mul_rP2_odd (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    2 * rP2 p = p * p - p + 2 := by
  unfold rP2
  have hk : p = 2 * (p / 2) + 1 := by omega
  generalize hq : p / 2 = k at hk
  subst hk
  have h1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + k) + (2 * k + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h4 : 2 * k * (2 * k) = 2 * (2 * k * k) := by ac_rfl
    rw [Nat.mul_add 2 (2 * k * k) k, ← h4]
  rw [h1, Nat.add_sub_cancel]
  omega

theorem two_mul_rP2_le_sq (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    2 * rP2 p ≤ p * p := by
  rw [two_mul_rP2_odd p hp3 hpodd]
  have : p ≤ p * p := by
    have := Nat.mul_le_mul_right p hp3
    omega
  omega

theorem rP2_ge_four (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) : 4 ≤ rP2 p := by
  have h := two_mul_rP2_odd p hp3 hpodd
  have hsq : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  omega

theorem quad_ratio_bound (den num q : Nat) (hden : den < num)
    (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (hq0 : num ≤ (num - den) * q) :
    den * (q * q) ≤ num * (2 * rP2 q) := by
  rw [two_mul_rP2_odd q hq3 hqodd]
  have hq_le : q ≤ q * q := by
    have := Nat.mul_le_mul_right q hq3
    omega
  have h1 : num * q ≤ (num - den) * (q * q) := by
    have := Nat.mul_le_mul_right q hq0
    rw [Nat.mul_assoc] at this
    exact this
  have h2 : (num - den) * (q * q) + den * (q * q) = num * (q * q) := by
    rw [← Nat.add_mul]
    have : (num - den) + den = num := by omega
    rw [this]
  have h3 : num * (q * q - q + 2) + num * q = num * (q * q) + 2 * num := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (num * 2) (num * q), ← Nat.add_assoc, ← Nat.mul_add]
    rw [Nat.sub_add_cancel hq_le, Nat.mul_comm num 2]
  omega

theorem ordowski_p2q2_large (p q : Nat)
    (hp69 : 69 ≤ p) (hq69 : 69 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) :
    ¬ (Dp2q2 p q ∣ Np2q2 p q * Np2q2 p q - 1) := by
  unfold Dp2q2 Ap2q2 Np2q2
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have h2rp : 2 * rP2 p ≤ p * p := two_mul_rP2_le_sq p hp3 hpodd
  have h2rq : 2 * rP2 q ≤ q * q := two_mul_rP2_le_sq q hq3 hqodd
  have hrp4 : 4 ≤ rP2 p := rP2_ge_four p hp3 hpodd
  have hrq4 : 4 ≤ rP2 q := rP2_ge_four q hq3 hqodd
  have hA1 : 1 ≤ rP2 p * rP2 q := by
    have := Nat.mul_le_mul hrp4 hrq4; omega
  have hN2 : 2 ≤ p * p * (q * q) := by
    have h1 := Nat.mul_le_mul hp3 hp3
    have h2 := Nat.mul_le_mul hq3 hq3
    have := Nat.mul_le_mul h1 h2; omega
  apply no_div_of_sandwich (k := 16)
  · have h4A : 4 * (rP2 p * rP2 q) ≤ p * p * (q * q) := by
      have h1 := Nat.mul_le_mul h2rp h2rq
      have h2 : 4 * (rP2 p * rP2 q) = (2 * rP2 p) * (2 * rP2 q) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      omega
    have h16A2 : 16 * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) ≤ (p * p * (q * q)) * (p * p * (q * q)) := by
      have h1 := Nat.mul_le_mul h4A h4A
      have h2 : 16 * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) = (4 * (rP2 p * rP2 q)) * (4 * (rP2 p * rP2 q)) := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
      omega
    have hsub := mul_sub_one_add 16 (rP2 p * rP2 q) hA1
    have hN2sq : 4 ≤ (p * p * (q * q)) * (p * p * (q * q)) := Nat.mul_le_mul hN2 hN2
    omega
  · have hbp : 1000 * (p * p) ≤ 1015 * (2 * rP2 p) := quad_ratio_bound 1000 1015 p (by omega) hp3 hpodd (by omega)
    have hbq : 1000 * (q * q) ≤ 1015 * (2 * rP2 q) := quad_ratio_bound 1000 1015 q (by omega) hq3 hqodd (by omega)
    have hprod : (1000 * (p * p)) * (1000 * (q * q)) ≤ (1015 * (2 * rP2 p)) * (1015 * (2 * rP2 q)) :=
      Nat.mul_le_mul hbp hbq
    have hN_le : 1000000 * (p * p * (q * q)) ≤ 4120900 * (rP2 p * rP2 q) := by
      have hL : (1000 * (p * p)) * (1000 * (q * q)) = 1000000 * (p * p * (q * q)) := by rw [show (1000000 : Nat) = 1000 * 1000 from rfl]; ac_rfl
      have hR : (1015 * (2 * rP2 p)) * (1015 * (2 * rP2 q)) = 4120900 * (rP2 p * rP2 q) := by rw [show (4120900 : Nat) = 1015 * 2 * 1015 * 2 from rfl]; ac_rfl
      omega
    have hsq := Nat.mul_le_mul hN_le hN_le
    have hN2_le : 1000000000000 * ((p * p * (q * q)) * (p * p * (q * q))) ≤
        16981816810000 * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) := by
      have hL : (1000000 * (p * p * (q * q))) * (1000000 * (p * p * (q * q))) =
          1000000000000 * ((p * p * (q * q)) * (p * p * (q * q))) := by rw [show (1000000000000 : Nat) = 1000000 * 1000000 from rfl]; ac_rfl
      have hR : (4120900 * (rP2 p * rP2 q)) * (4120900 * (rP2 p * rP2 q)) =
          16981816810000 * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) := by rw [show (16981816810000 : Nat) = 4120900 * 4120900 from rfl]; ac_rfl
      omega
    have hA_big : 1000 ≤ rP2 p * rP2 q := by
      have h1 : 2 * rP2 p = p * p - p + 2 := two_mul_rP2_odd p hp3 hpodd
      have h2 : 2 * rP2 q = q * q - q + 2 := two_mul_rP2_odd q hq3 hqodd
      have h3 : 69 * p ≤ p * p := Nat.mul_le_mul_right p hp69
      have h4 : 69 * q ≤ q * q := Nat.mul_le_mul_right q hq69
      have hrp_b : 100 ≤ rP2 p := by omega
      have hrq_b : 100 ≤ rP2 q := by omega
      have := Nat.mul_le_mul hrp_b hrq_b; omega
    have hmargin : 17000000000000 * (rP2 p * rP2 q) < 18183190000 * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) := by
      have h1 : 18183190000 * 1000 ≤ 18183190000 * (rP2 p * rP2 q) := Nat.mul_le_mul_left _ hA_big
      have h2 : 17000000000000 < 18183190000 * (rP2 p * rP2 q) := by omega
      have h3 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < rP2 p * rP2 q)
      rw [Nat.mul_assoc] at h3
      exact h3
    have hsub := mul_sub_one_add 17 (rP2 p * rP2 q) hA1
    omega

theorem ordowski_p2q2_fixed_p_tail (p lo den num q0 q : Nat)
    (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    (hlo_pos : 1 ≤ lo) (hden : den < num) (hq0_ge3 : 3 ≤ q0) (hq_ge : q0 ≤ q)
    (hq0_cond : num ≤ (num - den) * q0)
    (hlo_const : lo * ((2 * rP2 p) * (2 * rP2 p)) < 16 * (p * p * (p * p)))
    (hhi_const : 16 * (p * p * (p * p)) * (num * num) < (lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den))
    (hmargin_const : 4 * (den * den) * (lo + 1) * (2 * rP2 p) <
      ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) - 16 * (p * p * (p * p)) * (num * num)) * (q0 * q0 - q0 + 2)) :
    ¬ (Dp2q2 p q ∣ Np2q2 p q * Np2q2 p q - 1) := by
  unfold Dp2q2 Ap2q2 Np2q2
  have hrp4 : 4 ≤ rP2 p := rP2_ge_four p hp3 hpodd
  have hrq4 : 4 ≤ rP2 q := rP2_ge_four q hq3 hqodd
  have hA1 : 1 ≤ rP2 p * rP2 q := by have := Nat.mul_le_mul hrp4 hrq4; omega
  have hN2 : 2 ≤ p * p * (q * q) := by
    have h1 := Nat.mul_le_mul hp3 hp3
    have h2 := Nat.mul_le_mul hq3 hq3
    have := Nat.mul_le_mul h1 h2; omega
  apply no_div_of_sandwich (k := lo)
  · have h2rq : 2 * rP2 q ≤ q * q := two_mul_rP2_le_sq q hq3 hqodd
    have h2rq2 : (2 * rP2 q) * (2 * rP2 q) ≤ (q * q) * (q * q) := Nat.mul_le_mul h2rq h2rq
    have hq4_pos : 0 < (q * q) * (q * q) := by
      have h1 := Nat.mul_le_mul hq3 hq3
      have := Nat.mul_le_mul h1 h1; omega
    have h1 : lo * ((2 * rP2 p) * (2 * rP2 p)) * ((2 * rP2 q) * (2 * rP2 q)) ≤
        lo * ((2 * rP2 p) * (2 * rP2 p)) * ((q * q) * (q * q)) :=
      Nat.mul_le_mul_left _ h2rq2
    have h2 : lo * ((2 * rP2 p) * (2 * rP2 p)) * ((q * q) * (q * q)) <
        16 * (p * p * (p * p)) * ((q * q) * (q * q)) :=
      Nat.mul_lt_mul_of_pos_right hlo_const hq4_pos
    have hL : 16 * (lo * ((rP2 p * rP2 q) * (rP2 p * rP2 q))) =
        lo * ((2 * rP2 p) * (2 * rP2 p)) * ((2 * rP2 q) * (2 * rP2 q)) := by rw [show (16 : Nat) = 2 * 2 * 2 * 2 from rfl]; ac_rfl
    have hR : 16 * ((p * p * (q * q)) * (p * p * (q * q))) =
        16 * (p * p * (p * p)) * ((q * q) * (q * q)) := by ac_rfl
    have hlt16 : 16 * (lo * ((rP2 p * rP2 q) * (rP2 p * rP2 q))) < 16 * ((p * p * (q * q)) * (p * p * (q * q))) := by
      rw [hL, hR]; exact Nat.lt_of_le_of_lt h1 h2
    have hlt : lo * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) < (p * p * (q * q)) * (p * p * (q * q)) :=
      Nat.lt_of_mul_lt_mul_left (a := 16) hlt16
    have hsub := mul_sub_one_add lo (rP2 p * rP2 q) hA1
    have hloA : 1 ≤ lo * (rP2 p * rP2 q) := Nat.mul_le_mul hlo_pos hA1
    have hN2sq : 4 ≤ (p * p * (q * q)) * (p * p * (q * q)) := Nat.mul_le_mul hN2 hN2
    omega
  · have hq_cond : num ≤ (num - den) * q := Nat.le_trans hq0_cond (Nat.mul_le_mul_left _ hq_ge)
    have hbq : den * (q * q) ≤ num * (2 * rP2 q) := quad_ratio_bound den num q hden hq3 hqodd hq_cond
    have hbq2 : (den * (q * q)) * (den * (q * q)) ≤ (num * (2 * rP2 q)) * (num * (2 * rP2 q)) :=
      Nat.mul_le_mul hbq hbq
    have hbq2' : (den * den) * ((q * q) * (q * q)) ≤ (num * num) * ((2 * rP2 q) * (2 * rP2 q)) := by
      have h1 : (den * (q * q)) * (den * (q * q)) = (den * den) * ((q * q) * (q * q)) := by ac_rfl
      have h2 : (num * (2 * rP2 q)) * (num * (2 * rP2 q)) = (num * num) * ((2 * rP2 q) * (2 * rP2 q)) := by ac_rfl
      omega
    have hN_mul : 16 * (den * den) * ((p * p * (q * q)) * (p * p * (q * q))) ≤
        16 * (p * p * (p * p)) * (num * num) * ((2 * rP2 q) * (2 * rP2 q)) := by
      have h1 := Nat.mul_le_mul_left (16 * (p * p * (p * p))) hbq2'
      have hL : 16 * (den * den) * ((p * p * (q * q)) * (p * p * (q * q))) =
          16 * (p * p * (p * p)) * ((den * den) * ((q * q) * (q * q))) := by ac_rfl
      have hR : 16 * (p * p * (p * p)) * ((num * num) * ((2 * rP2 q) * (2 * rP2 q))) =
          16 * (p * p * (p * p)) * (num * num) * ((2 * rP2 q) * (2 * rP2 q)) := by ac_rfl
      omega
    have hrq_mono : q0 * q0 - q0 + 2 ≤ 2 * rP2 q := by
      rw [two_mul_rP2_odd q hq3 hqodd]
      have hmul : q0 * (q0 - 1) ≤ q * (q - 1) := Nat.mul_le_mul hq_ge (by omega)
      have ha : q0 * (q0 - 1) + q0 = q0 * q0 := by
        cases q0 with | zero => omega | succ m => simp [Nat.mul_succ]
      have hb : q * (q - 1) + q = q * q := by
        cases q with | zero => omega | succ m => simp [Nat.mul_succ]
      omega
    have hgap_pos : 0 < 2 * rP2 q := by omega
    have hm1 : 4 * (den * den) * (lo + 1) * (2 * rP2 p) <
        ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) - 16 * (p * p * (p * p)) * (num * num)) * (2 * rP2 q) :=
      Nat.lt_of_lt_of_le hmargin_const (Nat.mul_le_mul_left _ hrq_mono)
    have hm2 : 4 * (den * den) * (lo + 1) * (2 * rP2 p) * (2 * rP2 q) <
        ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) - 16 * (p * p * (p * p)) * (num * num)) * ((2 * rP2 q) * (2 * rP2 q)) := by
      have := Nat.mul_lt_mul_of_pos_right hm1 hgap_pos
      rw [Nat.mul_assoc _ (2 * rP2 q) (2 * rP2 q)] at this
      exact this
    have hA_term : 16 * (den * den) * ((lo + 1) * (rP2 p * rP2 q)) =
        4 * (den * den) * (lo + 1) * (2 * rP2 p) * (2 * rP2 q) := by rw [show (16 : Nat) = 4 * 2 * 2 from rfl]; ac_rfl
    have hA2_term : 16 * (den * den) * ((lo + 1) * ((rP2 p * rP2 q) * (rP2 p * rP2 q))) =
        (lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) * ((2 * rP2 q) * (2 * rP2 q)) := by rw [show (16 : Nat) = 2 * 2 * 2 * 2 from rfl]; ac_rfl
    have hdiff_add : ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) - 16 * (p * p * (p * p)) * (num * num)) *
        ((2 * rP2 q) * (2 * rP2 q)) + 16 * (p * p * (p * p)) * (num * num) * ((2 * rP2 q) * (2 * rP2 q)) =
        (lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) * ((2 * rP2 q) * (2 * rP2 q)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hhi_const)]
    have hlt_scaled : 16 * (den * den) * ((p * p * (q * q)) * (p * p * (q * q)) + (lo + 1) * (rP2 p * rP2 q)) <
        16 * (den * den) * ((lo + 1) * ((rP2 p * rP2 q) * (rP2 p * rP2 q))) := by
      rw [Nat.mul_add, hA_term, hA2_term]
      omega
    have hlt : (p * p * (q * q)) * (p * p * (q * q)) + (lo + 1) * (rP2 p * rP2 q) <
        (lo + 1) * ((rP2 p * rP2 q) * (rP2 p * rP2 q)) :=
      Nat.lt_of_mul_lt_mul_left hlt_scaled
    have hsub := mul_sub_one_add (lo + 1) (rP2 p * rP2 q) hA1
    omega

def checkOddQ2From (p start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let q := 2 * (start + n) + 3
    ((Np2q2 p q * Np2q2 p q - 1) % Dp2q2 p q != 0) && checkOddQ2From p start n

theorem checkOddQ2From_sound (p start len : Nat) (h : checkOddQ2From p start len = true)
    (j : Nat) (hlo : start ≤ j) (hhi : j < start + len) :
    ¬ (Dp2q2 p (2 * j + 3) ∣ Np2q2 p (2 * j + 3) * Np2q2 p (2 * j + 3) - 1) := by
  induction len with
  | zero => omega
  | succ n ih =>
    unfold checkOddQ2From at h
    simp only [Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with
    | inl hlt => exact ih h.2 hlt
    | inr heq =>
      have hj : j = start + n := by omega
      subst hj
      have h1 := h.1
      simp only [bne_iff_ne, ne_eq] at h1
      intro hdvd
      exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

theorem ordowski_p2q2_symm (p q : Nat)
    (h : ¬ (Dp2q2 p q ∣ Np2q2 p q * Np2q2 p q - 1)) :
    ¬ (Dp2q2 q p ∣ Np2q2 q p * Np2q2 q p - 1) := by
  unfold Dp2q2 Ap2q2 Np2q2 at h ⊢
  rw [Nat.mul_comm (rP2 q) (rP2 p), Nat.mul_comm (q * q) (p * p)]
  exact h


theorem ordowski_p2q2_p3 (j : Nat) :
    ¬ (Dp2q2 3 (2 * j + 3) ∣ Np2q2 3 (2 * j + 3) * Np2q2 3 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 27
  · exact checkOddQ2From_sound 3 0 27 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 3 20 500 509 57 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p5 (j : Nat) :
    ¬ (Dp2q2 5 (2 * j + 3) ∣ Np2q2 5 (2 * j + 3) * Np2q2 5 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 61
  · exact checkOddQ2From_sound 5 0 61 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 5 20 10000 10081 125 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p7 (j : Nat) :
    ¬ (Dp2q2 7 (2 * j + 3) ∣ Np2q2 7 (2 * j + 3) * Np2q2 7 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 120
  · exact checkOddQ2From_sound 7 0 120 (by decide) j (by omega) hc0
  ·
    by_cases hc1 : j < 128
    · exact checkOddQ2From_sound 7 120 8 (by decide) j (by omega) hc1
    ·
      exact ordowski_p2q2_fixed_p_tail 7 19 10000 10039 259 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p9 (j : Nat) :
    ¬ (Dp2q2 9 (2 * j + 3) ∣ Np2q2 9 (2 * j + 3) * Np2q2 9 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 23
  · exact checkOddQ2From_sound 9 0 23 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 9 19 1000 1021 49 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p11 (j : Nat) :
    ¬ (Dp2q2 11 (2 * j + 3) ∣ Np2q2 11 (2 * j + 3) * Np2q2 11 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 58
  · exact checkOddQ2From_sound 11 0 58 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 11 18 2000 2017 119 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p13 (j : Nat) :
    ¬ (Dp2q2 13 (2 * j + 3) ∣ Np2q2 13 (2 * j + 3) * Np2q2 13 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 26
  · exact checkOddQ2From_sound 13 0 26 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 13 18 5000 5093 55 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p15 (j : Nat) :
    ¬ (Dp2q2 15 (2 * j + 3) ∣ Np2q2 15 (2 * j + 3) * Np2q2 15 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 18
  · exact checkOddQ2From_sound 15 0 18 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 15 18 2000 2053 39 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p17 (j : Nat) :
    ¬ (Dp2q2 17 (2 * j + 3) ∣ Np2q2 17 (2 * j + 3) * Np2q2 17 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 89
  · exact checkOddQ2From_sound 17 0 89 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 17 17 5000 5028 181 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p19 (j : Nat) :
    ¬ (Dp2q2 19 (2 * j + 3) ∣ Np2q2 19 (2 * j + 3) * Np2q2 19 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 46
  · exact checkOddQ2From_sound 19 0 46 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 19 17 10000 10107 95 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p21 (j : Nat) :
    ¬ (Dp2q2 21 (2 * j + 3) ∣ Np2q2 21 (2 * j + 3) * Np2q2 21 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 33
  · exact checkOddQ2From_sound 21 0 33 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 21 17 5000 5074 69 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p23 (j : Nat) :
    ¬ (Dp2q2 23 (2 * j + 3) ∣ Np2q2 23 (2 * j + 3) * Np2q2 23 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 27
  · exact checkOddQ2From_sound 23 0 27 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 23 17 500 509 57 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p25 (j : Nat) :
    ¬ (Dp2q2 25 (2 * j + 3) ∣ Np2q2 25 (2 * j + 3) * Np2q2 25 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 23
  · exact checkOddQ2From_sound 25 0 23 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 25 17 1000 1021 49 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p27 (j : Nat) :
    ¬ (Dp2q2 27 (2 * j + 3) ∣ Np2q2 27 (2 * j + 3) * Np2q2 27 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 20
  · exact checkOddQ2From_sound 27 0 20 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 27 17 500 512 43 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p29 (j : Nat) :
    ¬ (Dp2q2 29 (2 * j + 3) ∣ Np2q2 29 (2 * j + 3) * Np2q2 29 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 18
  · exact checkOddQ2From_sound 29 0 18 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 29 17 2000 2053 39 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p31 (j : Nat) :
    ¬ (Dp2q2 31 (2 * j + 3) ∣ Np2q2 31 (2 * j + 3) * Np2q2 31 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 17
  · exact checkOddQ2From_sound 31 0 17 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 31 17 500 514 37 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p33 (j : Nat) :
    ¬ (Dp2q2 33 (2 * j + 3) ∣ Np2q2 33 (2 * j + 3) * Np2q2 33 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 120
  · exact checkOddQ2From_sound 33 0 120 (by decide) j (by omega) hc0
  ·
    by_cases hc1 : j < 240
    · exact checkOddQ2From_sound 33 120 120 (by decide) j (by omega) hc1
    ·
      by_cases hc2 : j < 357
      · exact checkOddQ2From_sound 33 240 117 (by decide) j (by omega) hc2
      ·
        exact ordowski_p2q2_fixed_p_tail 33 16 5000 5007 717 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p35 (j : Nat) :
    ¬ (Dp2q2 35 (2 * j + 3) ∣ Np2q2 35 (2 * j + 3) * Np2q2 35 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 120
  · exact checkOddQ2From_sound 35 0 120 (by decide) j (by omega) hc0
  ·
    by_cases hc1 : j < 166
    · exact checkOddQ2From_sound 35 120 46 (by decide) j (by omega) hc1
    ·
      exact ordowski_p2q2_fixed_p_tail 35 16 1000 1003 335 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p37 (j : Nat) :
    ¬ (Dp2q2 37 (2 * j + 3) ∣ Np2q2 37 (2 * j + 3) * Np2q2 37 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 113
  · exact checkOddQ2From_sound 37 0 113 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 37 16 5000 5022 229 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p39 (j : Nat) :
    ¬ (Dp2q2 39 (2 * j + 3) ∣ Np2q2 39 (2 * j + 3) * Np2q2 39 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 87
  · exact checkOddQ2From_sound 39 0 87 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 39 16 10000 10057 177 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p41 (j : Nat) :
    ¬ (Dp2q2 41 (2 * j + 3) ∣ Np2q2 41 (2 * j + 3) * Np2q2 41 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 73
  · exact checkOddQ2From_sound 41 0 73 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 41 16 5000 5034 149 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p43 (j : Nat) :
    ¬ (Dp2q2 43 (2 * j + 3) ∣ Np2q2 43 (2 * j + 3) * Np2q2 43 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 63
  · exact checkOddQ2From_sound 43 0 63 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 43 16 10000 10079 129 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p45 (j : Nat) :
    ¬ (Dp2q2 45 (2 * j + 3) ∣ Np2q2 45 (2 * j + 3) * Np2q2 45 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 56
  · exact checkOddQ2From_sound 45 0 56 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 45 16 5000 5044 115 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p47 (j : Nat) :
    ¬ (Dp2q2 47 (2 * j + 3) ∣ Np2q2 47 (2 * j + 3) * Np2q2 47 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 51
  · exact checkOddQ2From_sound 47 0 51 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 47 16 10000 10097 105 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p49 (j : Nat) :
    ¬ (Dp2q2 49 (2 * j + 3) ∣ Np2q2 49 (2 * j + 3) * Np2q2 49 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 47
  · exact checkOddQ2From_sound 49 0 47 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 49 16 2000 2021 97 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p51 (j : Nat) :
    ¬ (Dp2q2 51 (2 * j + 3) ∣ Np2q2 51 (2 * j + 3) * Np2q2 51 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 44
  · exact checkOddQ2From_sound 51 0 44 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 51 16 5000 5056 91 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p53 (j : Nat) :
    ¬ (Dp2q2 53 (2 * j + 3) ∣ Np2q2 53 (2 * j + 3) * Np2q2 53 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 41
  · exact checkOddQ2From_sound 53 0 41 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 53 16 500 506 85 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p55 (j : Nat) :
    ¬ (Dp2q2 55 (2 * j + 3) ∣ Np2q2 55 (2 * j + 3) * Np2q2 55 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 39
  · exact checkOddQ2From_sound 55 0 39 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 55 16 2000 2025 81 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p57 (j : Nat) :
    ¬ (Dp2q2 57 (2 * j + 3) ∣ Np2q2 57 (2 * j + 3) * Np2q2 57 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 37
  · exact checkOddQ2From_sound 57 0 37 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 57 16 5000 5066 77 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p59 (j : Nat) :
    ¬ (Dp2q2 59 (2 * j + 3) ∣ Np2q2 59 (2 * j + 3) * Np2q2 59 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 36
  · exact checkOddQ2From_sound 59 0 36 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 59 16 5000 5069 75 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p61 (j : Nat) :
    ¬ (Dp2q2 61 (2 * j + 3) ∣ Np2q2 61 (2 * j + 3) * Np2q2 61 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 34
  · exact checkOddQ2From_sound 61 0 34 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 61 16 5000 5072 71 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p63 (j : Nat) :
    ¬ (Dp2q2 63 (2 * j + 3) ∣ Np2q2 63 (2 * j + 3) * Np2q2 63 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 33
  · exact checkOddQ2From_sound 63 0 33 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 63 16 5000 5074 69 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p65 (j : Nat) :
    ¬ (Dp2q2 65 (2 * j + 3) ∣ Np2q2 65 (2 * j + 3) * Np2q2 65 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 32
  · exact checkOddQ2From_sound 65 0 32 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 65 16 5000 5077 67 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_p67 (j : Nat) :
    ¬ (Dp2q2 67 (2 * j + 3) ∣ Np2q2 67 (2 * j + 3) * Np2q2 67 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 32
  · exact checkOddQ2From_sound 67 0 32 (by decide) j (by omega) hc0
  ·
    exact ordowski_p2q2_fixed_p_tail 67 16 2000 2031 67 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q2_le (p q : Nat)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hle : p ≤ q) :
    ¬ (Dp2q2 p q ∣ Np2q2 p q * Np2q2 p q - 1) := by
  have hi_eq : p = 2 * ((p - 3) / 2) + 3 := by omega
  have hj_eq : q = 2 * ((q - 3) / 2) + 3 := by omega
  generalize hi : (p - 3) / 2 = i at hi_eq
  generalize hj : (q - 3) / 2 = j at hj_eq
  subst hi_eq; subst hj_eq
  by_cases hip : i < 33
  · match h : i with
    | 0 => exact ordowski_p2q2_p3 j
    | 1 => exact ordowski_p2q2_p5 j
    | 2 => exact ordowski_p2q2_p7 j
    | 3 => exact ordowski_p2q2_p9 j
    | 4 => exact ordowski_p2q2_p11 j
    | 5 => exact ordowski_p2q2_p13 j
    | 6 => exact ordowski_p2q2_p15 j
    | 7 => exact ordowski_p2q2_p17 j
    | 8 => exact ordowski_p2q2_p19 j
    | 9 => exact ordowski_p2q2_p21 j
    | 10 => exact ordowski_p2q2_p23 j
    | 11 => exact ordowski_p2q2_p25 j
    | 12 => exact ordowski_p2q2_p27 j
    | 13 => exact ordowski_p2q2_p29 j
    | 14 => exact ordowski_p2q2_p31 j
    | 15 => exact ordowski_p2q2_p33 j
    | 16 => exact ordowski_p2q2_p35 j
    | 17 => exact ordowski_p2q2_p37 j
    | 18 => exact ordowski_p2q2_p39 j
    | 19 => exact ordowski_p2q2_p41 j
    | 20 => exact ordowski_p2q2_p43 j
    | 21 => exact ordowski_p2q2_p45 j
    | 22 => exact ordowski_p2q2_p47 j
    | 23 => exact ordowski_p2q2_p49 j
    | 24 => exact ordowski_p2q2_p51 j
    | 25 => exact ordowski_p2q2_p53 j
    | 26 => exact ordowski_p2q2_p55 j
    | 27 => exact ordowski_p2q2_p57 j
    | 28 => exact ordowski_p2q2_p59 j
    | 29 => exact ordowski_p2q2_p61 j
    | 30 => exact ordowski_p2q2_p63 j
    | 31 => exact ordowski_p2q2_p65 j
    | 32 => exact ordowski_p2q2_p67 j
    | n + 33 => omega
  · exact ordowski_p2q2_large (2 * i + 3) (2 * j + 3) (by omega) (by omega) (by omega) (by omega)

theorem ordowski_p2q2_no_solution (p q : Nat)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) :
    ¬ (Dp2q2 p q ∣ Np2q2 p q * Np2q2 p q - 1) := by
  cases Nat.le_total p q with
  | inl hle => exact ordowski_p2q2_le p q hp3 hq3 hpodd hqodd hle
  | inr hge => exact ordowski_p2q2_symm q p (ordowski_p2q2_le q p hq3 hp3 hqodd hpodd hge)

end OeisA224OrdowskiP2Q2

#print axioms OeisA224OrdowskiP2Q2.ordowski_p2q2_large
#print axioms OeisA224OrdowskiP2Q2.ordowski_p2q2_fixed_p_tail
#print axioms OeisA224OrdowskiP2Q2.ordowski_p2q2_no_solution
