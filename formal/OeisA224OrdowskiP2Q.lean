/-!
# OEIS A000224 (Thomas Ordowski Conjecture): Unconditional Proof for ALL `n = p^2 * q`

Target upstream conjecture:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/224.lean
  https://oeis.org/A000224

Extends:
  - `formal/OeisA224OrdowskiPartial.lean` (odd primes, all even `n > 1`, all prime powers `p^k`, `k >= 2`)
  - `formal/OeisA224OrdowskiSemiprimes.lean` (all products of two distinct odd primes `n = p * q`)

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, ZERO `grind`, standard Lean axioms only):
1. Universal square-quotient barriers (symbolic `Nat` proofs, NO `decide`):
   - `no_eq_k16`: For ALL `n >= 2` and `A >= 1`, `n^2 - 1 != 16 * A * (A - 1)`.
   - `no_eq_k9`: For ALL `n >= 2` and `A >= 1`, `n^2 - 1 != 9 * A * (A - 1)`.
2. Universal large-regime theorem (symbolic `Nat` proof, NO `decide`):
   - `ordowski_p2q_large`: For ALL odd `p >= 35` and ALL odd `q >= 31`,
     `15 * A * (A - 1) < N^2 - 1 < 17 * A * (A - 1)`, hence `not (A * (A - 1) | N^2 - 1)`.
3. Universal fixed-`p` tail theorem `ordowski_p2q_fixed_p_tail` (all 16 odd `p in {3..33}`) and
   universal fixed-`q` tail theorem `ordowski_p2q_fixed_q_tail` / `ordowski_p2q_q3_tail`
   (all 14 odd `q in {3..29}`), with bounded small prefixes verified via chunked `decide`.
4. Main unconditional theorem `ordowski_p2q_no_solution` & corollary `ordowski_p2q_distinct_odd`:
   For ALL odd `p >= 3, q >= 3` with `(p, q) != (3, 3)` (hence ALL distinct odd primes `p != q`),
   `not (Dp2q p q | Np2q p q * Np2q p q - 1)`.

DOES NOT PROVE:
- Does NOT re-formalize CRT (`a(p^2 * q) = a(p^2) * a(q)`) inside this Pure-Init file.
- Uses `decide` ONLY for the bounded finite prefix checks (`q < q0(p)` for `p <= 33`,
  `p < p0(q)` for `q <= 29`); all infinite regimes are universal symbolic `Nat` proofs.
-/

namespace OeisA224OrdowskiP2Q

def rP2 (p : Nat) : Nat := (p * p - p + 2) / 2
def sQ (q : Nat) : Nat := (q + 1) / 2
def Ap2q (p q : Nat) : Nat := rP2 p * sQ q
def Dp2q (p q : Nat) : Nat := Ap2q p q * (Ap2q p q - 1)
def Np2q (p q : Nat) : Nat := p * p * q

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

theorem no_eq_k16 {n A : Nat} (hn : 2 ≤ n) (hA : 1 ≤ A) :
    n * n - 1 ≠ 16 * (A * (A - 1)) := by
  intro h
  have h1 : 1 ≤ n * n := by have := Nat.mul_le_mul hn hn; omega
  have h16 : 16 * (A * (A - 1)) + 4 = (4 * A - 2) * (4 * A - 2) := by
    generalize hB : A - 1 = B
    have hA' : A = B + 1 := by omega
    subst hA'
    have hsub : 4 * (B + 1) - 2 = 4 * B + 2 := by omega
    rw [hsub]
    have hL : 16 * ((B + 1) * B) + 4 = 16 * (B * B) + 16 * B + 4 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have hR : (4 * B + 2) * (4 * B + 2) = 16 * (B * B) + 16 * B + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have ha : 4 * B * (4 * B) = 16 * (B * B) := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
      have hb : 4 * B * 2 = 8 * B := by rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
      have hc : 2 * (4 * B) = 8 * B := by rw [show (8 : Nat) = 2 * 4 from rfl]; ac_rfl
      omega
    omega
  have h2 : n * n + 3 = (4 * A - 2) * (4 * A - 2) := by omega
  have hlt : n < 4 * A - 2 := match Nat.lt_or_ge n (4 * A - 2) with
    | Or.inl h => h
    | Or.inr hge => by have := Nat.mul_le_mul hge hge; omega
  have hsq : (n + 1) * (n + 1) ≤ (4 * A - 2) * (4 * A - 2) := Nat.mul_le_mul hlt hlt
  have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

theorem no_div_15_17 {n A : Nat} (hn : 2 ≤ n) (hA : 1 ≤ A)
    (hlo : 15 * (A * (A - 1)) < n * n - 1)
    (hhi : n * n - 1 < 17 * (A * (A - 1))) :
    ¬ (A * (A - 1) ∣ n * n - 1) := by
  intro ⟨c, hc⟩
  have h15 : 15 < c := match Nat.lt_or_ge 15 c with
    | Or.inl h => h
    | Or.inr hle => by
      have hmul := Nat.mul_le_mul_left (A * (A - 1)) hle
      rw [Nat.mul_comm _ 15] at hmul; omega
  have h17 : c < 17 := match Nat.lt_or_ge c 17 with
    | Or.inl h => h
    | Or.inr hge => by
      have hmul := Nat.mul_le_mul_left (A * (A - 1)) hge
      rw [Nat.mul_comm _ 17] at hmul; omega
  have hc16 : c = 16 := by omega
  subst hc16
  rw [Nat.mul_comm (A * (A - 1)) 16] at hc
  exact no_eq_k16 hn hA hc

theorem no_eq_k9 {n A : Nat} (hn : 2 ≤ n) (hA : 1 ≤ A) :
    n * n - 1 ≠ 9 * (A * (A - 1)) := by
  intro h
  have h1 : 1 ≤ n * n := by have := Nat.mul_le_mul hn hn; omega
  have h9 : 4 * (9 * (A * (A - 1))) + 9 = (6 * A - 3) * (6 * A - 3) := by
    generalize hB : A - 1 = B
    have hA' : A = B + 1 := by omega
    subst hA'
    have hsub : 6 * (B + 1) - 3 = 6 * B + 3 := by omega
    rw [hsub]
    have hL : 4 * (9 * ((B + 1) * B)) + 9 = 36 * (B * B) + 36 * B + 9 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
      have ha : 4 * (9 * (B * B)) = 36 * (B * B) := by rw [show (36 : Nat) = 4 * 9 from rfl]; ac_rfl
      have hb : 4 * (9 * B) = 36 * B := by rw [show (36 : Nat) = 4 * 9 from rfl]; ac_rfl
      omega
    have hR : (6 * B + 3) * (6 * B + 3) = 36 * (B * B) + 36 * B + 9 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have ha : 6 * B * (6 * B) = 36 * (B * B) := by rw [show (36 : Nat) = 6 * 6 from rfl]; ac_rfl
      have hb : 6 * B * 3 = 18 * B := by rw [show (18 : Nat) = 6 * 3 from rfl]; ac_rfl
      have hc : 3 * (6 * B) = 18 * B := by rw [show (18 : Nat) = 3 * 6 from rfl]; ac_rfl
      omega
    omega
  have h4 : 4 * (n * n) = (2 * n) * (2 * n) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  have h2 : (2 * n) * (2 * n) + 5 = (6 * A - 3) * (6 * A - 3) := by omega
  have hlt : 2 * n < 6 * A - 3 := match Nat.lt_or_ge (2 * n) (6 * A - 3) with
    | Or.inl h => h
    | Or.inr hge => by have := Nat.mul_le_mul hge hge; omega
  have hsq : (2 * n + 1) * (2 * n + 1) ≤ (6 * A - 3) * (6 * A - 3) := Nat.mul_le_mul hlt hlt
  have hexp : (2 * n + 1) * (2 * n + 1) = (2 * n) * (2 * n) + 4 * n + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

theorem no_div_8_10 {n A : Nat} (hn : 2 ≤ n) (hA : 1 ≤ A)
    (hlo : 8 * (A * (A - 1)) < n * n - 1)
    (hhi : n * n - 1 < 10 * (A * (A - 1))) :
    ¬ (A * (A - 1) ∣ n * n - 1) := by
  intro ⟨c, hc⟩
  have h8 : 8 < c := match Nat.lt_or_ge 8 c with
    | Or.inl h => h
    | Or.inr hle => by
      have hmul := Nat.mul_le_mul_left (A * (A - 1)) hle
      rw [Nat.mul_comm _ 8] at hmul; omega
  have h10 : c < 10 := match Nat.lt_or_ge c 10 with
    | Or.inl h => h
    | Or.inr hge => by
      have hmul := Nat.mul_le_mul_left (A * (A - 1)) hge
      rw [Nat.mul_comm _ 10] at hmul; omega
  have hc9 : c = 9 := by omega
  subst hc9
  rw [Nat.mul_comm (A * (A - 1)) 9] at hc
  exact no_eq_k9 hn hA hc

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

theorem two_mul_sQ_odd (q : Nat) (hqodd : q % 2 = 1) : 2 * sQ q = q + 1 := by
  unfold sQ; omega

theorem two_mul_rP2_le_sq (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    2 * rP2 p ≤ p * p := by
  rw [two_mul_rP2_odd p hp3 hpodd]
  have : p ≤ p * p := by have := Nat.mul_le_mul_right p hp3; omega
  omega

theorem rP2_ge_four (p : Nat) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) : 4 ≤ rP2 p := by
  have h := two_mul_rP2_odd p hp3 hpodd
  have hsq : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  omega

theorem quad_ratio_bound (den num p : Nat) (hden : den < num)
    (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (hp0 : num ≤ (num - den) * p) :
    den * (p * p) ≤ num * (2 * rP2 p) := by
  rw [two_mul_rP2_odd p hp3 hpodd]
  have hp_le : p ≤ p * p := by have := Nat.mul_le_mul_right p hp3; omega
  have h1 : num * p ≤ (num - den) * (p * p) := by
    have := Nat.mul_le_mul_right p hp0
    rw [Nat.mul_assoc] at this; exact this
  have h2 : (num - den) * (p * p) + den * (p * p) = num * (p * p) := by
    rw [← Nat.add_mul, show (num - den) + den = num by omega]
  have h3 : num * (p * p - p + 2) + num * p = num * (p * p) + 2 * num := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (num * 2) (num * p), ← Nat.add_assoc, ← Nat.mul_add]
    rw [Nat.sub_add_cancel hp_le, Nat.mul_comm num 2]
  omega

/-- Universal large regime: for ALL odd `p >= 35` and ALL odd `q >= 31`,
    `15 * A * (A - 1) < N^2 - 1 < 17 * A * (A - 1)`, hence `not (Dp2q p q | N^2 - 1)`. -/
theorem ordowski_p2q_large (p q : Nat)
    (hp35 : 35 ≤ p) (hq31 : 31 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) :
    ¬ (Dp2q p q ∣ Np2q p q * Np2q p q - 1) := by
  unfold Dp2q Ap2q Np2q
  have hp3 : 3 ≤ p := by omega
  have h2rp : 2 * rP2 p ≤ p * p := two_mul_rP2_le_sq p hp3 hpodd
  have h2sq : 2 * sQ q = q + 1 := two_mul_sQ_odd q hqodd
  have hrp4 : 4 ≤ rP2 p := rP2_ge_four p hp3 hpodd
  have hsq2 : 2 ≤ sQ q := by omega
  have hA1 : 1 ≤ rP2 p * sQ q := by have := Nat.mul_le_mul hrp4 hsq2; omega
  have hN2 : 2 ≤ p * p * q := by
    have h1 := Nat.mul_le_mul hp3 hp3
    have := Nat.mul_le_mul h1 (by omega : 3 ≤ q); omega
  apply no_div_15_17 hN2 hA1
  · -- Lower bound: 15 * A * (A - 1) < N^2 - 1
    have hq_sq : 15 * ((q + 1) * (q + 1)) < 16 * (q * q) := by
      have h1 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have h2 : 31 * q ≤ q * q := Nat.mul_le_mul_right q hq31
      omega
    have hq' : 15 * ((2 * sQ q) * (2 * sQ q)) < 16 * (q * q) := by rw [h2sq]; exact hq_sq
    have hp4_pos : 0 < (p * p) * (p * p) := by
      have h1 := Nat.mul_le_mul hp3 hp3
      have := Nat.mul_le_mul h1 h1; omega
    have hmul := Nat.mul_lt_mul_of_pos_right hq' hp4_pos
    have h4A : 4 * (rP2 p * sQ q) ≤ p * p * (2 * sQ q) := by
      have h1 := Nat.mul_le_mul_right (2 * sQ q) h2rp
      have h2 : 4 * (rP2 p * sQ q) = (2 * rP2 p) * (2 * sQ q) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      omega
    have h4A2 := Nat.mul_le_mul h4A h4A
    have h15L : 16 * (15 * ((rP2 p * sQ q) * (rP2 p * sQ q))) ≤ 15 * ((2 * sQ q) * (2 * sQ q)) * ((p * p) * (p * p)) := by
      have h1 : 16 * (15 * ((rP2 p * sQ q) * (rP2 p * sQ q))) = 15 * ((4 * (rP2 p * sQ q)) * (4 * (rP2 p * sQ q))) := by
        rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
      have h2 : 15 * ((2 * sQ q) * (2 * sQ q)) * ((p * p) * (p * p)) = 15 * ((p * p * (2 * sQ q)) * (p * p * (2 * sQ q))) := by ac_rfl
      rw [h1, h2]; exact Nat.mul_le_mul_left 15 h4A2
    have h16R : 16 * (q * q) * ((p * p) * (p * p)) = 16 * ((p * p * q) * (p * p * q)) := by ac_rfl
    have h15lt : 15 * ((rP2 p * sQ q) * (rP2 p * sQ q)) < (p * p * q) * (p * p * q) :=
      Nat.lt_of_mul_lt_mul_left (a := 16) (h16R ▸ Nat.lt_of_le_of_lt h15L hmul)
    have hsub := mul_sub_one_add 15 (rP2 p * sQ q) hA1
    have hN2sq : 4 ≤ (p * p * q) * (p * p * q) := Nat.mul_le_mul hN2 hN2
    omega
  · -- Upper bound: N^2 - 1 < 17 * A * (A - 1) via 1000 * p^2 <= 1030 * (2 * rP2 p)
    have hbp : 1000 * (p * p) ≤ 1030 * (2 * rP2 p) := quad_ratio_bound 1000 1030 p (by omega) hp3 hpodd (by omega)
    have hq_le : q ≤ 2 * sQ q := by omega
    have hN_le : 1000 * (p * p * q) ≤ 4120 * (rP2 p * sQ q) := by
      have h1 := Nat.mul_le_mul hbp hq_le
      have hL : (1000 * (p * p)) * q = 1000 * (p * p * q) := by ac_rfl
      have hR : (1030 * (2 * rP2 p)) * (2 * sQ q) = 4120 * (rP2 p * sQ q) := by
        rw [show (4120 : Nat) = 1030 * 2 * 2 from rfl]; ac_rfl
      omega
    have hsq := Nat.mul_le_mul hN_le hN_le
    have hN2_le : 1000000 * ((p * p * q) * (p * p * q)) ≤ 16974400 * ((rP2 p * sQ q) * (rP2 p * sQ q)) := by
      have hL : (1000 * (p * p * q)) * (1000 * (p * p * q)) = 1000000 * ((p * p * q) * (p * p * q)) := by
        rw [show (1000000 : Nat) = 1000 * 1000 from rfl]; ac_rfl
      have hR : (4120 * (rP2 p * sQ q)) * (4120 * (rP2 p * sQ q)) = 16974400 * ((rP2 p * sQ q) * (rP2 p * sQ q)) := by
        rw [show (16974400 : Nat) = 4120 * 4120 from rfl]; ac_rfl
      omega
    have hA_big : 1000 ≤ rP2 p * sQ q := by
      have h1 := two_mul_rP2_odd p hp3 hpodd
      have h2 : 35 * p ≤ p * p := Nat.mul_le_mul_right p hp35
      have hrp_b : 100 ≤ rP2 p := by omega
      have hsq_b : 10 ≤ sQ q := by omega
      have := Nat.mul_le_mul hrp_b hsq_b; omega
    have hmargin : 17000000 * (rP2 p * sQ q) < 25600 * ((rP2 p * sQ q) * (rP2 p * sQ q)) := by
      have h1 : 25600 * 1000 ≤ 25600 * (rP2 p * sQ q) := Nat.mul_le_mul_left _ hA_big
      have h2 : 17000000 < 25600 * (rP2 p * sQ q) := by omega
      have h3 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < rP2 p * sQ q)
      rw [Nat.mul_assoc] at h3; exact h3
    have hsub := mul_sub_one_add 17 (rP2 p * sQ q) hA1
    omega

/-- Universal fixed-`p` tail theorem (linear bound in `q`, zero `grind`). -/
theorem ordowski_p2q_fixed_p_tail (p lo den num q0 q : Nat)
    (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    (hlo_pos : 1 ≤ lo) (hnum : num < den) (hq_ge : q0 ≤ q)
    (hq0_cond : num ≤ (den - num) * q0)
    (hlo_const : lo * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) < 16 * (p * p * (p * p)) * (num * num))
    (hhi_const : 16 * (p * p * (p * p)) < (lo + 1) * ((2 * rP2 p) * (2 * rP2 p)))
    (hmargin_const : 4 * (lo + 1) * (2 * rP2 p) < ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) - 16 * (p * p * (p * p))) * (q0 + 1)) :
    ¬ (Dp2q p q ∣ Np2q p q * Np2q p q - 1) := by
  unfold Dp2q Ap2q Np2q
  have hrp4 : 4 ≤ rP2 p := rP2_ge_four p hp3 hpodd
  have h2sq : 2 * sQ q = q + 1 := two_mul_sQ_odd q hqodd
  have hsq2 : 2 ≤ sQ q := by omega
  have hA1 : 1 ≤ rP2 p * sQ q := by have := Nat.mul_le_mul hrp4 hsq2; omega
  have hN2 : 2 ≤ p * p * q := by
    have h1 := Nat.mul_le_mul hp3 hp3
    have := Nat.mul_le_mul h1 hq3; omega
  apply no_div_of_sandwich (k := lo)
  · -- Lower bound: lo * A * (A - 1) < N^2 - 1
    have hq_cond : num ≤ (den - num) * q := Nat.le_trans hq0_cond (Nat.mul_le_mul_left _ hq_ge)
    have hlin : num * (2 * sQ q) ≤ den * q := by
      rw [h2sq, Nat.mul_add, Nat.mul_one]
      have h1 : (den - num) * q + num * q = den * q := by
        rw [← Nat.add_mul, show (den - num) + num = den by omega]
      omega
    have hlin2 : (num * num) * ((2 * sQ q) * (2 * sQ q)) ≤ (den * den) * (q * q) := by
      have h1 := Nat.mul_le_mul hlin hlin
      have hL : (num * (2 * sQ q)) * (num * (2 * sQ q)) = (num * num) * ((2 * sQ q) * (2 * sQ q)) := by ac_rfl
      have hR : (den * q) * (den * q) = (den * den) * (q * q) := by ac_rfl
      omega
    have h2sq2_pos : 0 < (2 * sQ q) * (2 * sQ q) := by
      have := Nat.mul_le_mul (by omega : 4 ≤ 2 * sQ q) (by omega : 4 ≤ 2 * sQ q); omega
    have h1 : lo * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) * ((2 * sQ q) * (2 * sQ q)) <
        16 * (p * p * (p * p)) * (num * num) * ((2 * sQ q) * (2 * sQ q)) :=
      Nat.mul_lt_mul_of_pos_right hlo_const h2sq2_pos
    have h2 : 16 * (p * p * (p * p)) * (num * num) * ((2 * sQ q) * (2 * sQ q)) ≤
        16 * (p * p * (p * p)) * ((den * den) * (q * q)) := by
      rw [Nat.mul_assoc (16 * (p * p * (p * p)))] ; exact Nat.mul_le_mul_left _ hlin2
    have hL : 16 * (den * den) * (lo * ((rP2 p * sQ q) * (rP2 p * sQ q))) =
        lo * ((2 * rP2 p) * (2 * rP2 p)) * (den * den) * ((2 * sQ q) * (2 * sQ q)) := by
      rw [show (16 : Nat) = 2 * 2 * 2 * 2 from rfl]; ac_rfl
    have hR : 16 * (den * den) * ((p * p * q) * (p * p * q)) =
        16 * (p * p * (p * p)) * ((den * den) * (q * q)) := by ac_rfl
    have hlt_s : 16 * (den * den) * (lo * ((rP2 p * sQ q) * (rP2 p * sQ q))) <
        16 * (den * den) * ((p * p * q) * (p * p * q)) := by
      rw [hL, hR]; exact Nat.lt_of_lt_of_le h1 h2
    have hlt : lo * ((rP2 p * sQ q) * (rP2 p * sQ q)) < (p * p * q) * (p * p * q) :=
      Nat.lt_of_mul_lt_mul_left hlt_s
    have hsub := mul_sub_one_add lo (rP2 p * sQ q) hA1
    have hloA : 1 ≤ lo * (rP2 p * sQ q) := Nat.mul_le_mul hlo_pos hA1
    have hN2sq : 4 ≤ (p * p * q) * (p * p * q) := Nat.mul_le_mul hN2 hN2
    omega
  · -- Upper bound: N^2 - 1 < (lo + 1) * A * (A - 1)
    have hq_le : q * q ≤ (2 * sQ q) * (2 * sQ q) := by rw [h2sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hN_le : 16 * ((p * p * q) * (p * p * q)) ≤ 16 * (p * p * (p * p)) * ((2 * sQ q) * (2 * sQ q)) := by
      have h1 : 16 * ((p * p * q) * (p * p * q)) = 16 * (p * p * (p * p)) * (q * q) := by ac_rfl
      rw [h1]; exact Nat.mul_le_mul_left _ hq_le
    have hm1 : 4 * (lo + 1) * (2 * rP2 p) < ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) - 16 * (p * p * (p * p))) * (2 * sQ q) :=
      Nat.lt_of_lt_of_le hmargin_const (Nat.mul_le_mul_left _ (by omega))
    have hm2 : 4 * (lo + 1) * (2 * rP2 p) * (2 * sQ q) <
        ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) - 16 * (p * p * (p * p))) * ((2 * sQ q) * (2 * sQ q)) := by
      have := Nat.mul_lt_mul_of_pos_right hm1 (by omega : 0 < 2 * sQ q)
      rw [Nat.mul_assoc _ (2 * sQ q) (2 * sQ q)] at this; exact this
    have hA_term : 16 * ((lo + 1) * (rP2 p * sQ q)) = 4 * (lo + 1) * (2 * rP2 p) * (2 * sQ q) := by
      rw [show (16 : Nat) = 4 * 2 * 2 from rfl]; ac_rfl
    have hA2_term : 16 * ((lo + 1) * ((rP2 p * sQ q) * (rP2 p * sQ q))) =
        (lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * ((2 * sQ q) * (2 * sQ q)) := by
      rw [show (16 : Nat) = 2 * 2 * 2 * 2 from rfl]; ac_rfl
    have hdiff : ((lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) - 16 * (p * p * (p * p))) * ((2 * sQ q) * (2 * sQ q)) +
        16 * (p * p * (p * p)) * ((2 * sQ q) * (2 * sQ q)) =
        (lo + 1) * ((2 * rP2 p) * (2 * rP2 p)) * ((2 * sQ q) * (2 * sQ q)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hhi_const)]
    have hlt16 : 16 * ((p * p * q) * (p * p * q) + (lo + 1) * (rP2 p * sQ q)) <
        16 * ((lo + 1) * ((rP2 p * sQ q) * (rP2 p * sQ q))) := by
      rw [Nat.mul_add, hA_term, hA2_term]; omega
    have hlt : (p * p * q) * (p * p * q) + (lo + 1) * (rP2 p * sQ q) <
        (lo + 1) * ((rP2 p * sQ q) * (rP2 p * sQ q)) :=
      Nat.lt_of_mul_lt_mul_left (a := 16) hlt16
    have hsub := mul_sub_one_add (lo + 1) (rP2 p * sQ q) hA1
    omega

/-- Universal fixed-`q` tail sandwich bounds (shared by `q = 3` and `q >= 5`). -/
theorem ordowski_p2q_fixed_q_bounds (q lo hi den num p0 p : Nat)
    (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1)
    (hlo_pos : 1 ≤ lo) (hden : den < num) (hp0_ge3 : 3 ≤ p0) (hp_ge : p0 ≤ p)
    (hp0_cond : num ≤ (num - den) * p0)
    (hlo_const : lo * ((q + 1) * (q + 1)) < 16 * (q * q))
    (hhi_const : 16 * (q * q) * (num * num) < hi * ((q + 1) * (q + 1)) * (den * den))
    (hmargin_const : 4 * (den * den) * hi * (q + 1) <
      (hi * ((q + 1) * (q + 1)) * (den * den) - 16 * (q * q) * (num * num)) * (p0 * p0 - p0 + 2)) :
    lo * Dp2q p q < Np2q p q * Np2q p q - 1 ∧ Np2q p q * Np2q p q - 1 < hi * Dp2q p q := by
  unfold Dp2q Ap2q Np2q
  have hrp4 : 4 ≤ rP2 p := rP2_ge_four p hp3 hpodd
  have h2sq : 2 * sQ q = q + 1 := two_mul_sQ_odd q hqodd
  have hsq2 : 2 ≤ sQ q := by omega
  have hA1 : 1 ≤ rP2 p * sQ q := by have := Nat.mul_le_mul hrp4 hsq2; omega
  have hN2 : 2 ≤ p * p * q := by
    have h1 := Nat.mul_le_mul hp3 hp3
    have := Nat.mul_le_mul h1 hq3; omega
  constructor
  · have h2rp : 2 * rP2 p ≤ p * p := two_mul_rP2_le_sq p hp3 hpodd
    have h2rp2 : (2 * rP2 p) * (2 * rP2 p) ≤ (p * p) * (p * p) := Nat.mul_le_mul h2rp h2rp
    have hp4_pos : 0 < (p * p) * (p * p) := by
      have h1 := Nat.mul_le_mul hp3 hp3
      have := Nat.mul_le_mul h1 h1; omega
    have hlo' : lo * ((2 * sQ q) * (2 * sQ q)) < 16 * (q * q) := by rw [h2sq]; exact hlo_const
    have h1 := Nat.mul_le_mul_left (lo * ((2 * sQ q) * (2 * sQ q))) h2rp2
    have h2 := Nat.mul_lt_mul_of_pos_right hlo' hp4_pos
    have hL : 16 * (lo * ((rP2 p * sQ q) * (rP2 p * sQ q))) = lo * ((2 * sQ q) * (2 * sQ q)) * ((2 * rP2 p) * (2 * rP2 p)) := by
      rw [show (16 : Nat) = 2 * 2 * 2 * 2 from rfl]; ac_rfl
    have hR : 16 * ((p * p * q) * (p * p * q)) = 16 * (q * q) * ((p * p) * (p * p)) := by ac_rfl
    have hlt : lo * ((rP2 p * sQ q) * (rP2 p * sQ q)) < (p * p * q) * (p * p * q) :=
      Nat.lt_of_mul_lt_mul_left (a := 16) (by rw [hL, hR]; exact Nat.lt_of_le_of_lt h1 h2)
    have hsub := mul_sub_one_add lo (rP2 p * sQ q) hA1
    have hloA : 1 ≤ lo * (rP2 p * sQ q) := Nat.mul_le_mul hlo_pos hA1
    have hN2sq : 4 ≤ (p * p * q) * (p * p * q) := Nat.mul_le_mul hN2 hN2
    omega
  · have hp_cond : num ≤ (num - den) * p := Nat.le_trans hp0_cond (Nat.mul_le_mul_left _ hp_ge)
    have hbp : den * (p * p) ≤ num * (2 * rP2 p) := quad_ratio_bound den num p hden hp3 hpodd hp_cond
    have hbp2 : (den * den) * ((p * p) * (p * p)) ≤ (num * num) * ((2 * rP2 p) * (2 * rP2 p)) := by
      have h1 := Nat.mul_le_mul hbp hbp
      have hL : (den * (p * p)) * (den * (p * p)) = (den * den) * ((p * p) * (p * p)) := by ac_rfl
      have hR : (num * (2 * rP2 p)) * (num * (2 * rP2 p)) = (num * num) * ((2 * rP2 p) * (2 * rP2 p)) := by ac_rfl
      omega
    have hN_mul : 16 * (den * den) * ((p * p * q) * (p * p * q)) ≤
        16 * (q * q) * (num * num) * ((2 * rP2 p) * (2 * rP2 p)) := by
      have h1 := Nat.mul_le_mul_left (16 * (q * q)) hbp2
      have hL : 16 * (den * den) * ((p * p * q) * (p * p * q)) = 16 * (q * q) * ((den * den) * ((p * p) * (p * p))) := by ac_rfl
      have hR : 16 * (q * q) * ((num * num) * ((2 * rP2 p) * (2 * rP2 p))) = 16 * (q * q) * (num * num) * ((2 * rP2 p) * (2 * rP2 p)) := by ac_rfl
      omega
    have hrp_mono : p0 * p0 - p0 + 2 ≤ 2 * rP2 p := by
      rw [two_mul_rP2_odd p hp3 hpodd]
      have hmul : p0 * (p0 - 1) ≤ p * (p - 1) := Nat.mul_le_mul hp_ge (by omega)
      have ha : p0 * (p0 - 1) + p0 = p0 * p0 := by
        cases p0 with | zero => omega | succ m => simp [Nat.mul_succ]
      have hb : p * (p - 1) + p = p * p := by
        cases p with | zero => omega | succ m => simp [Nat.mul_succ]
      omega
    have hm1 : 4 * (den * den) * hi * (2 * sQ q) <
        (hi * ((2 * sQ q) * (2 * sQ q)) * (den * den) - 16 * (q * q) * (num * num)) * (2 * rP2 p) := by
      rw [h2sq]; exact Nat.lt_of_lt_of_le hmargin_const (Nat.mul_le_mul_left _ hrp_mono)
    have hm2 : 4 * (den * den) * hi * (2 * sQ q) * (2 * rP2 p) <
        (hi * ((2 * sQ q) * (2 * sQ q)) * (den * den) - 16 * (q * q) * (num * num)) * ((2 * rP2 p) * (2 * rP2 p)) := by
      have := Nat.mul_lt_mul_of_pos_right hm1 (by omega : 0 < 2 * rP2 p)
      rw [Nat.mul_assoc _ (2 * rP2 p) (2 * rP2 p)] at this; exact this
    have hA_term : 16 * (den * den) * (hi * (rP2 p * sQ q)) = 4 * (den * den) * hi * (2 * sQ q) * (2 * rP2 p) := by
      rw [show (16 : Nat) = 4 * 2 * 2 from rfl]; ac_rfl
    have hA2_term : 16 * (den * den) * (hi * ((rP2 p * sQ q) * (rP2 p * sQ q))) =
        hi * ((2 * sQ q) * (2 * sQ q)) * (den * den) * ((2 * rP2 p) * (2 * rP2 p)) := by
      rw [show (16 : Nat) = 2 * 2 * 2 * 2 from rfl]; ac_rfl
    have hhi' : 16 * (q * q) * (num * num) ≤ hi * ((2 * sQ q) * (2 * sQ q)) * (den * den) := by
      rw [h2sq]; exact Nat.le_of_lt hhi_const
    have hdiff : (hi * ((2 * sQ q) * (2 * sQ q)) * (den * den) - 16 * (q * q) * (num * num)) * ((2 * rP2 p) * (2 * rP2 p)) +
        16 * (q * q) * (num * num) * ((2 * rP2 p) * (2 * rP2 p)) =
        hi * ((2 * sQ q) * (2 * sQ q)) * (den * den) * ((2 * rP2 p) * (2 * rP2 p)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hhi']
    have hlt_s : 16 * (den * den) * ((p * p * q) * (p * p * q) + hi * (rP2 p * sQ q)) <
        16 * (den * den) * (hi * ((rP2 p * sQ q) * (rP2 p * sQ q))) := by
      rw [Nat.mul_add, hA_term, hA2_term]; omega
    have hlt : (p * p * q) * (p * p * q) + hi * (rP2 p * sQ q) < hi * ((rP2 p * sQ q) * (rP2 p * sQ q)) :=
      Nat.lt_of_mul_lt_mul_left hlt_s
    have hsub := mul_sub_one_add hi (rP2 p * sQ q) hA1
    omega

def checkOddQFrom (p start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let q := 2 * (start + n) + 3
    (if p == 3 && q == 3 then true else (Np2q p q * Np2q p q - 1) % Dp2q p q != 0) && checkOddQFrom p start n

theorem checkOddQFrom_sound (p start len : Nat) (h : checkOddQFrom p start len = true)
    (j : Nat) (hlo : start ≤ j) (hhi : j < start + len) (hne : ¬ (p = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q p (2 * j + 3) ∣ Np2q p (2 * j + 3) * Np2q p (2 * j + 3) - 1) := by
  induction len with
  | zero => omega
  | succ n ih =>
    unfold checkOddQFrom at h
    simp only [Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with
    | inl hlt => exact ih h.2 hlt
    | inr heq =>
      have hj : j = start + n := by omega
      subst hj
      have h1 := h.1
      have hcond : ¬ ((p == 3) = true ∧ (2 * (start + n) + 3 == 3) = true) := by
        intro ⟨hp, hq⟩; exact hne ⟨beq_iff_eq.mp hp, beq_iff_eq.mp hq⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at h1
      simp only [bne_iff_ne, ne_eq] at h1
      intro hdvd
      exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

def checkOddPFrom (q start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let p := 2 * (start + n) + 3
    (if p == 3 && q == 3 then true else (Np2q p q * Np2q p q - 1) % Dp2q p q != 0) && checkOddPFrom q start n

theorem checkOddPFrom_sound (q start len : Nat) (h : checkOddPFrom q start len = true)
    (i : Nat) (hlo : start ≤ i) (hhi : i < start + len) (hne : ¬ (2 * i + 3 = 3 ∧ q = 3)) :
    ¬ (Dp2q (2 * i + 3) q ∣ Np2q (2 * i + 3) q * Np2q (2 * i + 3) q - 1) := by
  induction len with
  | zero => omega
  | succ n ih =>
    unfold checkOddPFrom at h
    simp only [Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with
    | inl hlt => exact ih h.2 hlt
    | inr heq =>
      have hi : i = start + n := by omega
      subst hi
      have h1 := h.1
      have hcond : ¬ ((2 * (start + n) + 3 == 3) = true ∧ (q == 3) = true) := by
        intro ⟨hp, hq⟩; exact hne ⟨beq_iff_eq.mp hp, beq_iff_eq.mp hq⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at h1
      simp only [bne_iff_ne, ne_eq] at h1
      intro hdvd
      exact h1 (Nat.mod_eq_zero_of_dvd hdvd)


theorem ordowski_p2q_p3 (j : Nat) (hne : ¬ (3 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 3 (2 * j + 3) ∣ Np2q 3 (2 * j + 3) * Np2q 3 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 80
  · exact checkOddQFrom_sound 3 0 80 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 3 20 10000 9939 163 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p5 (j : Nat) (hne : ¬ (5 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 5 (2 * j + 3) ∣ Np2q 5 (2 * j + 3) * Np2q 5 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 30
  · exact checkOddQFrom_sound 5 0 30 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 5 20 500 492 63 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p7 (j : Nat) (hne : ¬ (7 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 7 (2 * j + 3) ∣ Np2q 7 (2 * j + 3) * Np2q 7 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 22
  · exact checkOddQFrom_sound 7 0 22 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 7 19 1000 979 47 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p9 (j : Nat) (hne : ¬ (9 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 9 (2 * j + 3) ∣ Np2q 9 (2 * j + 3) * Np2q 9 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 112
  · exact checkOddQFrom_sound 9 0 112 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 9 19 5000 4978 227 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p11 (j : Nat) (hne : ¬ (11 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 11 (2 * j + 3) ∣ Np2q 11 (2 * j + 3) * Np2q 11 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 26
  · exact checkOddQFrom_sound 11 0 26 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 11 18 500 491 55 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p13 (j : Nat) (hne : ¬ (13 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 13 (2 * j + 3) ∣ Np2q 13 (2 * j + 3) * Np2q 13 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 59
  · exact checkOddQFrom_sound 13 0 59 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 13 18 5000 4959 121 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p15 (j : Nat) (hne : ¬ (15 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 15 (2 * j + 3) ∣ Np2q 15 (2 * j + 3) * Np2q 15 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 120
  · exact checkOddQFrom_sound 15 0 120 (by decide) j (by omega) hc0 hne
  ·
    by_cases hc1 : j < 240
    · exact checkOddQFrom_sound 15 120 120 (by decide) j (by omega) hc1 hne
    ·
      by_cases hc2 : j < 360
      · exact checkOddQFrom_sound 15 240 120 (by decide) j (by omega) hc2 hne
      ·
        by_cases hc3 : j < 480
        · exact checkOddQFrom_sound 15 360 120 (by decide) j (by omega) hc3 hne
        ·
          by_cases hc4 : j < 600
          · exact checkOddQFrom_sound 15 480 120 (by decide) j (by omega) hc4 hne
          ·
            by_cases hc5 : j < 720
            · exact checkOddQFrom_sound 15 600 120 (by decide) j (by omega) hc5 hne
            ·
              by_cases hc6 : j < 832
              · exact checkOddQFrom_sound 15 720 112 (by decide) j (by omega) hc6 hne
              ·
                exact ordowski_p2q_fixed_p_tail 15 18 5000 4997 1667 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p17 (j : Nat) (hne : ¬ (17 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 17 (2 * j + 3) ∣ Np2q 17 (2 * j + 3) * Np2q 17 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 21
  · exact checkOddQFrom_sound 17 0 21 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 17 17 500 489 45 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p19 (j : Nat) (hne : ¬ (19 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 19 (2 * j + 3) ∣ Np2q 19 (2 * j + 3) * Np2q 19 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 27
  · exact checkOddQFrom_sound 19 0 27 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 19 17 2000 1965 57 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p21 (j : Nat) (hne : ¬ (21 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 21 (2 * j + 3) ∣ Np2q 21 (2 * j + 3) * Np2q 21 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 35
  · exact checkOddQFrom_sound 21 0 35 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 21 17 5000 4932 73 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p23 (j : Nat) (hne : ¬ (23 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 23 (2 * j + 3) ∣ Np2q 23 (2 * j + 3) * Np2q 23 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 48
  · exact checkOddQFrom_sound 23 0 48 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 23 17 100 99 99 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p25 (j : Nat) (hne : ¬ (25 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 25 (2 * j + 3) ∣ Np2q 25 (2 * j + 3) * Np2q 25 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 69
  · exact checkOddQFrom_sound 25 0 69 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 25 17 10000 9929 141 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p27 (j : Nat) (hne : ¬ (27 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 27 (2 * j + 3) ∣ Np2q 27 (2 * j + 3) * Np2q 27 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 110
  · exact checkOddQFrom_sound 27 0 110 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 27 17 2000 1991 223 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p29 (j : Nat) (hne : ¬ (29 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 29 (2 * j + 3) ∣ Np2q 29 (2 * j + 3) * Np2q 29 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 120
  · exact checkOddQFrom_sound 29 0 120 (by decide) j (by omega) hc0 hne
  ·
    by_cases hc1 : j < 216
    · exact checkOddQFrom_sound 29 120 96 (by decide) j (by omega) hc1 hne
    ·
      exact ordowski_p2q_fixed_p_tail 29 17 10000 9977 435 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p31 (j : Nat) (hne : ¬ (31 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 31 (2 * j + 3) ∣ Np2q 31 (2 * j + 3) * Np2q 31 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 120
  · exact checkOddQFrom_sound 31 0 120 (by decide) j (by omega) hc0 hne
  ·
    by_cases hc1 : j < 240
    · exact checkOddQFrom_sound 31 120 120 (by decide) j (by omega) hc1 hne
    ·
      by_cases hc2 : j < 360
      · exact checkOddQFrom_sound 31 240 120 (by decide) j (by omega) hc2 hne
      ·
        by_cases hc3 : j < 480
        · exact checkOddQFrom_sound 31 360 120 (by decide) j (by omega) hc3 hne
        ·
          by_cases hc4 : j < 600
          · exact checkOddQFrom_sound 31 480 120 (by decide) j (by omega) hc4 hne
          ·
            by_cases hc5 : j < 720
            · exact checkOddQFrom_sound 31 600 120 (by decide) j (by omega) hc5 hne
            ·
              by_cases hc6 : j < 840
              · exact checkOddQFrom_sound 31 720 120 (by decide) j (by omega) hc6 hne
              ·
                by_cases hc7 : j < 960
                · exact checkOddQFrom_sound 31 840 120 (by decide) j (by omega) hc7 hne
                ·
                  by_cases hc8 : j < 1080
                  · exact checkOddQFrom_sound 31 960 120 (by decide) j (by omega) hc8 hne
                  ·
                    by_cases hc9 : j < 1200
                    · exact checkOddQFrom_sound 31 1080 120 (by decide) j (by omega) hc9 hne
                    ·
                      by_cases hc10 : j < 1320
                      · exact checkOddQFrom_sound 31 1200 120 (by decide) j (by omega) hc10 hne
                      ·
                        by_cases hc11 : j < 1440
                        · exact checkOddQFrom_sound 31 1320 120 (by decide) j (by omega) hc11 hne
                        ·
                          by_cases hc12 : j < 1560
                          · exact checkOddQFrom_sound 31 1440 120 (by decide) j (by omega) hc12 hne
                          ·
                            by_cases hc13 : j < 1665
                            · exact checkOddQFrom_sound 31 1560 105 (by decide) j (by omega) hc13 hne
                            ·
                              exact ordowski_p2q_fixed_p_tail 31 17 10000 9997 3333 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_p33 (j : Nat) (hne : ¬ (33 = 3 ∧ 2 * j + 3 = 3)) :
    ¬ (Dp2q 33 (2 * j + 3) ∣ Np2q 33 (2 * j + 3) * Np2q 33 (2 * j + 3) - 1) := by
  by_cases hc0 : j < 16
  · exact checkOddQFrom_sound 33 0 16 (by decide) j (by omega) hc0 hne
  ·
    exact ordowski_p2q_fixed_p_tail 33 16 500 486 35 (2 * j + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem ordowski_p2q_q3 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 3 = 3)) :
    ¬ (Dp2q (2 * i + 3) 3 ∣ Np2q (2 * i + 3) 3 * Np2q (2 * i + 3) 3 - 1) := by
  by_cases hc0 : i < 9
  · exact checkOddPFrom_sound 3 0 9 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 3 8 10 100 105 21 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    have hN2 : 2 ≤ Np2q (2 * i + 3) 3 := by unfold Np2q; have := Nat.mul_le_mul (by omega : 3 ≤ 2 * i + 3) (by omega : 3 ≤ 2 * i + 3); omega
    have hA1 : 1 ≤ Ap2q (2 * i + 3) 3 := by unfold Ap2q; exact Nat.le_trans (by decide : 1 ≤ 4 * 2) (Nat.mul_le_mul (rP2_ge_four (2 * i + 3) (by omega) (by omega)) (by decide : 2 ≤ sQ 3))
    exact no_div_8_10 hN2 hA1 hlo hhi

theorem ordowski_p2q_q5 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 5 = 3)) :
    ¬ (Dp2q (2 * i + 3) 5 ∣ Np2q (2 * i + 3) 5 * Np2q (2 * i + 3) 5 - 1) := by
  by_cases hc0 : i < 12
  · exact checkOddPFrom_sound 5 0 12 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 5 11 12 2000 2077 27 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q7 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 7 = 3)) :
    ¬ (Dp2q (2 * i + 3) 7 ∣ Np2q (2 * i + 3) 7 * Np2q (2 * i + 3) 7 - 1) := by
  by_cases hc0 : i < 16
  · exact checkOddPFrom_sound 7 0 16 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 7 12 13 2000 2059 35 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q9 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 9 = 3)) :
    ¬ (Dp2q (2 * i + 3) 9 ∣ Np2q (2 * i + 3) 9 * Np2q (2 * i + 3) 9 - 1) := by
  by_cases hc0 : i < 120
  · exact checkOddPFrom_sound 9 0 120 (by decide) i (by omega) hc0 hne
  ·
    by_cases hc1 : i < 240
    · exact checkOddPFrom_sound 9 120 120 (by decide) i (by omega) hc1 hne
    ·
      by_cases hc2 : i < 333
      · exact checkOddPFrom_sound 9 240 93 (by decide) i (by omega) hc2 hne
      ·
        have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 9 12 13 2000 2003 669 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
        exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q11 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 11 = 3)) :
    ¬ (Dp2q (2 * i + 3) 11 ∣ Np2q (2 * i + 3) 11 * Np2q (2 * i + 3) 11 - 1) := by
  by_cases hc0 : i < 24
  · exact checkOddPFrom_sound 11 0 24 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 11 13 14 100 102 51 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q13 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 13 = 3)) :
    ¬ (Dp2q (2 * i + 3) 13 ∣ Np2q (2 * i + 3) 13 * Np2q (2 * i + 3) 13 - 1) := by
  by_cases hc0 : i < 68
  · exact checkOddPFrom_sound 13 0 68 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 13 13 14 10000 10073 139 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q15 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 15 = 3)) :
    ¬ (Dp2q (2 * i + 3) 15 ∣ Np2q (2 * i + 3) 15 * Np2q (2 * i + 3) 15 - 1) := by
  by_cases hc0 : i < 15
  · exact checkOddPFrom_sound 15 0 15 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 15 14 15 500 516 33 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q17 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 17 = 3)) :
    ¬ (Dp2q (2 * i + 3) 17 ∣ Np2q (2 * i + 3) 17 * Np2q (2 * i + 3) 17 - 1) := by
  by_cases hc0 : i < 19
  · exact checkOddPFrom_sound 17 0 19 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 17 14 15 200 205 41 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q19 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 19 = 3)) :
    ¬ (Dp2q (2 * i + 3) 19 ∣ Np2q (2 * i + 3) 19 * Np2q (2 * i + 3) 19 - 1) := by
  by_cases hc0 : i < 26
  · exact checkOddPFrom_sound 19 0 26 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 19 14 15 1000 1019 55 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q21 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 21 = 3)) :
    ¬ (Dp2q (2 * i + 3) 21 ∣ Np2q (2 * i + 3) 21 * Np2q (2 * i + 3) 21 - 1) := by
  by_cases hc0 : i < 34
  · exact checkOddPFrom_sound 21 0 34 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 21 14 15 10000 10143 71 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q23 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 23 = 3)) :
    ¬ (Dp2q (2 * i + 3) 23 ∣ Np2q (2 * i + 3) 23 * Np2q (2 * i + 3) 23 - 1) := by
  by_cases hc0 : i < 48
  · exact checkOddPFrom_sound 23 0 48 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 23 14 15 10000 10103 99 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q25 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 25 = 3)) :
    ¬ (Dp2q (2 * i + 3) 25 ∣ Np2q (2 * i + 3) 25 * Np2q (2 * i + 3) 25 - 1) := by
  by_cases hc0 : i < 72
  · exact checkOddPFrom_sound 25 0 72 (by decide) i (by omega) hc0 hne
  ·
    have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 25 14 15 10000 10069 147 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q27 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 27 = 3)) :
    ¬ (Dp2q (2 * i + 3) 27 ∣ Np2q (2 * i + 3) 27 * Np2q (2 * i + 3) 27 - 1) := by
  by_cases hc0 : i < 120
  · exact checkOddPFrom_sound 27 0 120 (by decide) i (by omega) hc0 hne
  ·
    by_cases hc1 : i < 121
    · exact checkOddPFrom_sound 27 120 1 (by decide) i (by omega) hc1 hne
    ·
      have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 27 14 15 10000 10041 245 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_q29 (i : Nat) (hne : ¬ (2 * i + 3 = 3 ∧ 29 = 3)) :
    ¬ (Dp2q (2 * i + 3) 29 ∣ Np2q (2 * i + 3) 29 * Np2q (2 * i + 3) 29 - 1) := by
  by_cases hc0 : i < 120
  · exact checkOddPFrom_sound 29 0 120 (by decide) i (by omega) hc0 hne
  ·
    by_cases hc1 : i < 240
    · exact checkOddPFrom_sound 29 120 120 (by decide) i (by omega) hc1 hne
    ·
      by_cases hc2 : i < 312
      · exact checkOddPFrom_sound 29 240 72 (by decide) i (by omega) hc2 hne
      ·
        have ⟨hlo, hhi⟩ := ordowski_p2q_fixed_q_bounds 29 14 15 5000 5008 627 (2 * i + 3) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
        exact no_div_of_sandwich hlo hhi

theorem ordowski_p2q_no_solution (p q : Nat)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1)
    (hne : ¬ (p = 3 ∧ q = 3)) :
    ¬ (Dp2q p q ∣ Np2q p q * Np2q p q - 1) := by
  have hi_eq : p = 2 * ((p - 3) / 2) + 3 := by omega
  have hj_eq : q = 2 * ((q - 3) / 2) + 3 := by omega
  generalize hi : (p - 3) / 2 = i at hi_eq
  generalize hj : (q - 3) / 2 = j at hj_eq
  subst hi_eq; subst hj_eq
  by_cases hip : i < 16
  · match h : i with
    | 0 => exact ordowski_p2q_p3 j hne
    | 1 => exact ordowski_p2q_p5 j hne
    | 2 => exact ordowski_p2q_p7 j hne
    | 3 => exact ordowski_p2q_p9 j hne
    | 4 => exact ordowski_p2q_p11 j hne
    | 5 => exact ordowski_p2q_p13 j hne
    | 6 => exact ordowski_p2q_p15 j hne
    | 7 => exact ordowski_p2q_p17 j hne
    | 8 => exact ordowski_p2q_p19 j hne
    | 9 => exact ordowski_p2q_p21 j hne
    | 10 => exact ordowski_p2q_p23 j hne
    | 11 => exact ordowski_p2q_p25 j hne
    | 12 => exact ordowski_p2q_p27 j hne
    | 13 => exact ordowski_p2q_p29 j hne
    | 14 => exact ordowski_p2q_p31 j hne
    | 15 => exact ordowski_p2q_p33 j hne
    | n + 16 => omega
  · by_cases hjq : j < 14
    · match h : j with
      | 0 => exact ordowski_p2q_q3 i hne
      | 1 => exact ordowski_p2q_q5 i hne
      | 2 => exact ordowski_p2q_q7 i hne
      | 3 => exact ordowski_p2q_q9 i hne
      | 4 => exact ordowski_p2q_q11 i hne
      | 5 => exact ordowski_p2q_q13 i hne
      | 6 => exact ordowski_p2q_q15 i hne
      | 7 => exact ordowski_p2q_q17 i hne
      | 8 => exact ordowski_p2q_q19 i hne
      | 9 => exact ordowski_p2q_q21 i hne
      | 10 => exact ordowski_p2q_q23 i hne
      | 11 => exact ordowski_p2q_q25 i hne
      | 12 => exact ordowski_p2q_q27 i hne
      | 13 => exact ordowski_p2q_q29 i hne
      | n + 14 => omega
    · exact ordowski_p2q_large (2 * i + 3) (2 * j + 3) (by omega) (by omega) (by omega) (by omega)

theorem ordowski_p2q_distinct_odd (p q : Nat)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hneq : p ≠ q) :
    ¬ (Dp2q p q ∣ Np2q p q * Np2q p q - 1) :=
  ordowski_p2q_no_solution p q hp3 hq3 hpodd hqodd (fun ⟨h1, h2⟩ => hneq (h1.trans h2.symm))

end OeisA224OrdowskiP2Q

#print axioms OeisA224OrdowskiP2Q.no_eq_k16
#print axioms OeisA224OrdowskiP2Q.no_eq_k9
#print axioms OeisA224OrdowskiP2Q.ordowski_p2q_large
#print axioms OeisA224OrdowskiP2Q.ordowski_p2q_no_solution
#print axioms OeisA224OrdowskiP2Q.ordowski_p2q_distinct_odd
