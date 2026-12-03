/-!
# Erdős 272 — Formal Lean 4.36.0 Verification of Neon Theorem 1 (Steps 5–7)

## What this file proves (universally, for ALL d0 >= 1, c >= 4, x : Int)
This file formalizes and machine-verifies Steps 5, 6, and 7 of Theorem 1
from `projects/e272/teslim/T3_neon9301_20261203-1526.kismi.md`:
For the alternating geometric set `C = { (-2)^k * d0 | 0 <= k < c }` with `c >= 4` and `d0 >= 1`,
and `Q = Z \ ({0} ∪ C)`:
1. `no_good_pair_in_C`: `G(C) = 0` (no pair `{u, v} ⊆ C` satisfies `v ∈ {-u, 2u, u/2}`).
2. `not_inC_mul_small`: all 9 witness multiples `{-4, -3, -1, -6, 2, 3, 5, 8, 12} * d0` lie outside `C`.
3. `step6_not_in_Pd`: `A_min(d0, -8*d0) ∩ Q` is NOT a finite non-empty arithmetic progression.
4. `step7_no_valid_x`: For EVERY `x ∈ Q` (`x ≠ 0 ∧ x ∉ C`), it is impossible that
   both `q1 = {d0, x}` is (good or `A_min(d0, x) ∩ Q` is an AP) AND
   `q2 = {-8*d0, x}` is (good or `A_min(-8*d0, x) ∩ Q` is an AP).
5. `isAP_inter_interval`: Intersection of any finite AP with an integer interval `[lo, hi]`
   (if non-empty) is a finite non-empty AP, justifying the reduction from `A ∈ S_d` to `A_min(u, x)`.

## What this file does NOT prove
- Steps 1–4 of Theorem 1 (already audited in `projects/e272/hakem_triyaj/NEON_9301_DOGRULAMA_20261203.md`).
- Yang's black-box lemmas (Y1), (Y2), (Y3) or the global Erdős 272 conjecture `t_ns(N) = C(N,2) + 1`.
- Zero `sorry`, zero `native_decide`, zero custom axioms; pure Lean 4.36.0 Init kernel.
-/

namespace Erdos272NeonThm1

/-- The alternating geometric set `C = { (-2)^k * d0 | 0 <= k < c }`. -/
def inC (d0 c : Nat) (y : Int) : Prop :=
  ∃ k : Nat, k < c ∧ y = ((-2 : Int) ^ k) * (d0 : Int)

/-- `x` lies in `Q = Z \ ({0} ∪ C)`. -/
def inQ (d0 c : Nat) (x : Int) : Prop :=
  x ≠ 0 ∧ ¬ inC d0 c x

/-- Good pair `{u, v}` (for `u, v ≠ 0`): `v ∈ {-u, 2u, u/2}`. -/
def isGoodPair (u v : Int) : Prop :=
  v = -u ∨ v = 2 * u ∨ u = 2 * v

/-- A predicate `S : Int → Prop` is a finite non-empty arithmetic progression. -/
def IsAP (S : Int → Prop) : Prop :=
  ∃ a D : Int, 0 < D ∧ ∃ m : Nat, 0 < m ∧
    ∀ t : Int, S t ↔ ∃ j : Nat, j < m ∧ t = a + (j : Int) * D

/-- `t ∈ A_min(u, x) = [min(0, u, x), max(0, u, x)]_d` where `d = gcd(|u|, |x|)`. -/
def inAmin (u x : Int) (t : Int) : Prop :=
  let d : Int := (Nat.gcd u.natAbs x.natAbs : Int)
  min 0 (min u x) ≤ t ∧ t ≤ max 0 (max u x) ∧ d ∣ t

/-- `A_min(u, x) ∩ Q` is a finite non-empty arithmetic progression. -/
def aminQIsAP (d0 c : Nat) (u x : Int) : Prop :=
  IsAP (fun t => inAmin u x t ∧ inQ d0 c t)

/-! ### Section 1: Elementary properties of `(-2)^k` and `C` -/

private theorem natAbs_neg_two_pow (k : Nat) : ((-2 : Int) ^ k).natAbs = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
    rfl

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem two_pow_strictMono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ]
    by_cases hab : a = b
    · subst hab; have := two_pow_pos a; omega
    · have := ih (by omega); omega

private theorem two_pow_injective {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have := two_pow_strictMono hlt; omega
  · by_cases hgt : b < a
    · have := two_pow_strictMono hgt; omega
    · omega

private theorem two_pow_ge_32 {k : Nat} (hk : 5 ≤ k) : 32 ≤ 2 ^ k := by
  have h5 : 2 ^ 5 = 32 := by decide
  by_cases heq : k = 5
  · subst heq; omega
  · have := two_pow_strictMono (a := 5) (b := k) (by omega)
    omega

private theorem neg_two_pow_ne_zero (k : Nat) : (-2 : Int) ^ k ≠ 0 := by
  intro h
  have h1 : ((-2 : Int) ^ k).natAbs = 0 := by rw [h]; rfl
  rw [natAbs_neg_two_pow] at h1
  have := two_pow_pos k
  omega

private theorem neg_two_pow_ne_of_small (m : Int) (hm_abs : m.natAbs ≤ 15)
    (hm0 : m ≠ 1) (hm1 : m ≠ -2) (hm2 : m ≠ 4) (hm3 : m ≠ -8) (k : Nat) :
    (-2 : Int) ^ k ≠ m := by
  match k with
  | 0 => intro h; exact hm0 h.symm
  | 1 => intro h; exact hm1 h.symm
  | 2 => intro h; exact hm2 h.symm
  | 3 => intro h; exact hm3 h.symm
  | 4 =>
    intro h
    have h4 : (-2 : Int) ^ 4 = 16 := by decide
    rw [h4] at h
    omega
  | k + 5 =>
    intro h
    have h1 := natAbs_neg_two_pow (k + 5)
    rw [h] at h1
    have h2 := two_pow_ge_32 (k := k + 5) (by omega)
    omega

/-- (P3a): Every element of `C` is divisible by `d0`. -/
theorem d0_dvd_of_inC {d0 c : Nat} {y : Int} (hy : inC d0 c y) : (d0 : Int) ∣ y := by
  rcases hy with ⟨k, _, rfl⟩
  exact ⟨(-2 : Int) ^ k, by rw [Int.mul_comm]⟩

/-- (P2): None of `{-4, -3, -1, -6, 2, 3, 5, 8, 12} * d0` belongs to `C`. -/
theorem not_inC_mul_small {d0 c : Nat} (hd0 : 0 < d0) (m : Int) (hm_abs : m.natAbs ≤ 15)
    (hm0 : m ≠ 1) (hm1 : m ≠ -2) (hm2 : m ≠ 4) (hm3 : m ≠ -8) :
    ¬ inC d0 c (m * (d0 : Int)) := by
  rintro ⟨k, _, hk⟩
  have hd0_ne : (d0 : Int) ≠ 0 := by omega
  have heq : (-2 : Int) ^ k = m := Int.eq_of_mul_eq_mul_right hd0_ne hk.symm
  exact neg_two_pow_ne_of_small m hm_abs hm0 hm1 hm2 hm3 k heq

/-- Membership of `d0, -2d0, 4d0, -8d0` in `C` for `c >= 4`. -/
theorem mem_C_d0 {d0 c : Nat} (hc : 4 ≤ c) : inC d0 c (d0 : Int) :=
  ⟨0, by omega, by simp⟩

theorem mem_C_neg2d0 {d0 c : Nat} (hc : 4 ≤ c) : inC d0 c (-2 * (d0 : Int)) :=
  ⟨1, by omega, by simp⟩

theorem mem_C_4d0 {d0 c : Nat} (hc : 4 ≤ c) : inC d0 c (4 * (d0 : Int)) :=
  ⟨2, by omega, by show (4 : Int) * d0 = (-2 : Int) ^ 2 * d0; rfl⟩

theorem mem_C_neg8d0 {d0 c : Nat} (hc : 4 ≤ c) : inC d0 c (-8 * (d0 : Int)) :=
  ⟨3, by omega, by show (-8 : Int) * d0 = (-2 : Int) ^ 3 * d0; rfl⟩

/-- (P3b): `G(C) = 0` — no pair in `C` is a good pair. -/
theorem no_good_pair_in_C {d0 c : Nat} (hd0 : 0 < d0) {y1 y2 : Int}
    (h1 : inC d0 c y1) (h2 : inC d0 c y2) : ¬ isGoodPair y1 y2 := by
  rcases h1 with ⟨k1, _, rfl⟩
  rcases h2 with ⟨k2, _, rfl⟩
  have hd0_ne : (d0 : Int) ≠ 0 := by omega
  rintro (heq | heq | heq)
  · have hpow : (-2 : Int) ^ k2 = -((-2 : Int) ^ k1) := by
      apply Int.eq_of_mul_eq_mul_right hd0_ne
      rw [Int.neg_mul]; exact heq
    have habs : 2 ^ k2 = 2 ^ k1 := by
      have := congrArg Int.natAbs hpow
      rw [natAbs_neg_two_pow, Int.natAbs_neg, natAbs_neg_two_pow] at this
      exact this
    have hk : k2 = k1 := two_pow_injective habs
    subst hk
    have h0 : (-2 : Int) ^ k2 = 0 := by omega
    exact neg_two_pow_ne_zero k2 h0
  · have hpow : (-2 : Int) ^ k2 = 2 * ((-2 : Int) ^ k1) := by
      apply Int.eq_of_mul_eq_mul_right hd0_ne
      rw [Int.mul_assoc]; exact heq
    have habs : 2 ^ k2 = 2 ^ (k1 + 1) := by
      have h := congrArg Int.natAbs hpow
      rw [natAbs_neg_two_pow, Int.natAbs_mul, natAbs_neg_two_pow] at h
      change 2 ^ k2 = 2 * 2 ^ k1 at h
      rw [Nat.pow_succ, Nat.mul_comm]
      exact h
    have hk : k2 = k1 + 1 := two_pow_injective habs
    subst hk
    rw [Int.pow_succ] at hpow
    have h0 : (-2 : Int) ^ k1 = 0 := by omega
    exact neg_two_pow_ne_zero k1 h0
  · have hpow : (-2 : Int) ^ k1 = 2 * ((-2 : Int) ^ k2) := by
      apply Int.eq_of_mul_eq_mul_right hd0_ne
      rw [Int.mul_assoc]; exact heq
    have habs : 2 ^ k1 = 2 ^ (k2 + 1) := by
      have h := congrArg Int.natAbs hpow
      rw [natAbs_neg_two_pow, Int.natAbs_mul, natAbs_neg_two_pow] at h
      change 2 ^ k1 = 2 * 2 ^ k2 at h
      rw [Nat.pow_succ, Nat.mul_comm]
      exact h
    have hk : k1 = k2 + 1 := two_pow_injective habs
    subst hk
    rw [Int.pow_succ] at hpow
    have h0 : (-2 : Int) ^ k2 = 0 := by omega
    exact neg_two_pow_ne_zero k2 h0

/-- (P1) restricted to divisors of `8 * d0`: if `-d' ∈ C` and `d' ∣ 8*d0`, then `d' = 2d0 ∨ d' = 8d0`. -/
theorem neg_inC_dvd_8d0 {d0 c d' : Nat} (hd0 : 0 < d0) (hd' : 0 < d')
    (hC : inC d0 c (-(d' : Int))) (hdvd : d' ∣ 8 * d0) :
    d' = 2 * d0 ∨ d' = 8 * d0 := by
  rcases hC with ⟨k, _, hk⟩
  have hle : d' ≤ 8 * d0 := Nat.le_of_dvd (by omega) hdvd
  have habs := congrArg Int.natAbs hk
  rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul, natAbs_neg_two_pow, Int.natAbs_natCast] at habs
  match k with
  | 0 =>
    simp at hk; omega
  | 1 =>
    left; simp at habs; omega
  | 2 =>
    have h2 : (-2 : Int) ^ 2 = 4 := by decide
    rw [h2] at hk; omega
  | 3 =>
    right; simp at habs; omega
  | k + 4 =>
    have hge : 16 ≤ 2 ^ (k + 4) := by
      have h4 : 2 ^ 4 = 16 := by decide
      by_cases h0 : k = 0
      · subst h0; omega
      · have := two_pow_strictMono (a := 4) (b := k + 4) (by omega); omega
    have : 16 * d0 ≤ d' := by
      rw [habs]
      exact Nat.mul_le_mul_right d0 hge
    omega

/-- (P1) restricted to divisors of `8 * d0`: if `+d' ∈ C` and `d' ∣ 8*d0`, then `d' = d0 ∨ d' = 4d0`. -/
theorem pos_inC_dvd_8d0 {d0 c d' : Nat} (hd0 : 0 < d0) (hd' : 0 < d')
    (hC : inC d0 c (d' : Int)) (hdvd : d' ∣ 8 * d0) :
    d' = d0 ∨ d' = 4 * d0 := by
  rcases hC with ⟨k, _, hk⟩
  have hle : d' ≤ 8 * d0 := Nat.le_of_dvd (by omega) hdvd
  have habs := congrArg Int.natAbs hk
  rw [Int.natAbs_natCast, Int.natAbs_mul, natAbs_neg_two_pow, Int.natAbs_natCast] at habs
  match k with
  | 0 =>
    left; simp at habs; omega
  | 1 =>
    have h1 : (-2 : Int) ^ 1 = -2 := by decide
    rw [h1] at hk; omega
  | 2 =>
    right; simp at habs; omega
  | 3 =>
    have h3 : (-2 : Int) ^ 3 = -8 := by decide
    rw [h3] at hk; omega
  | k + 4 =>
    have hge : 16 ≤ 2 ^ (k + 4) := by
      have h4 : 2 ^ 4 = 16 := by decide
      by_cases h0 : k = 0
      · subst h0; omega
      · have := two_pow_strictMono (a := 4) (b := k + 4) (by omega); omega
    have : 16 * d0 ≤ d' := by
      rw [habs]
      exact Nat.mul_le_mul_right d0 hge
    omega

/-! ### Section 2: General AP lemmas (gap contradiction, interval intersection, symmetric step) -/

/-- Left-handed AP gap contradiction: if `x1, x2, x3 ∈ S`, `x1 < x2`, `g < x3`,
    and `g - x1 = p * (x2 - x1)` for some `p : Nat`, then `S g` must hold. -/
theorem not_isAP_of_gap {S : Int → Prop} (hAP : IsAP S)
    {x1 x2 x3 g : Int} (h1 : S x1) (h2 : S x2) (h3 : S x3) (hg : ¬ S g)
    (h12 : x1 < x2) (hgt : g < x3) (p : Nat) (hgp : g - x1 = (p : Int) * (x2 - x1)) : False := by
  rcases hAP with ⟨a, D, hD, m, hm, hiff⟩
  rcases (hiff x1).mp h1 with ⟨j1, hj1, hx1⟩
  rcases (hiff x2).mp h2 with ⟨j2, hj2, hx2⟩
  rcases (hiff x3).mp h3 with ⟨j3, hj3, hx3⟩
  have hj12 : j1 < j2 := by
    apply Classical.byContradiction; intro hle
    have hle' : (j2 : Int) ≤ (j1 : Int) := by omega
    have : (j2 : Int) * D ≤ (j1 : Int) * D := Int.mul_le_mul_of_nonneg_right hle' (by omega)
    omega
  let jg : Nat := j1 + p * (j2 - j1)
  have hgx : g = a + (jg : Int) * D := by
    have hdiff : x2 - x1 = ((j2 - j1 : Nat) : Int) * D := by
      rw [hx2, hx1]
      have hsub : ((j2 - j1 : Nat) : Int) = (j2 : Int) - (j1 : Int) := by omega
      rw [hsub, Int.sub_mul]
      omega
    have hcast : (jg : Int) = (j1 : Int) + (p : Int) * ((j2 - j1 : Nat) : Int) := by
      simp only [jg, Int.natCast_add, Int.natCast_mul]
    rw [hcast, Int.add_mul, Int.mul_assoc, ← hdiff]
    omega
  have hjg_lt : jg < j3 := by
    apply Classical.byContradiction; intro hge
    have hge' : (j3 : Int) ≤ (jg : Int) := by omega
    have : (j3 : Int) * D ≤ (jg : Int) * D := Int.mul_le_mul_of_nonneg_right hge' (by omega)
    omega
  exact hg ((hiff g).mpr ⟨jg, by omega, hgx⟩)

/-- Right-handed AP gap contradiction: if `x1, x2, x3 ∈ S`, `x2 < x3`, `x1 < g`,
    and `x3 - g = p * (x3 - x2)` for some `p : Nat`, then `S g` must hold. -/
theorem not_isAP_of_gap_right {S : Int → Prop} (hAP : IsAP S)
    {x1 x2 x3 g : Int} (h1 : S x1) (h2 : S x2) (h3 : S x3) (hg : ¬ S g)
    (h23 : x2 < x3) (h1g : x1 < g) (p : Nat) (hgp : x3 - g = (p : Int) * (x3 - x2)) : False := by
  rcases hAP with ⟨a, D, hD, m, hm, hiff⟩
  rcases (hiff x1).mp h1 with ⟨j1, hj1, hx1⟩
  rcases (hiff x2).mp h2 with ⟨j2, hj2, hx2⟩
  rcases (hiff x3).mp h3 with ⟨j3, hj3, hx3⟩
  have hj23 : j2 < j3 := by
    apply Classical.byContradiction; intro hle
    have hle' : (j3 : Int) ≤ (j2 : Int) := by omega
    have : (j3 : Int) * D ≤ (j2 : Int) * D := Int.mul_le_mul_of_nonneg_right hle' (by omega)
    omega
  have hdiff : x3 - x2 = ((j3 - j2 : Nat) : Int) * D := by
    rw [hx3, hx2]
    have hsub : ((j3 - j2 : Nat) : Int) = (j3 : Int) - (j2 : Int) := by omega
    rw [hsub, Int.sub_mul]
    omega
  have hstep_le : p * (j3 - j2) ≤ j3 := by
    apply Classical.byContradiction; intro hgt
    have hgt' : (j3 : Int) < ((p * (j3 - j2) : Nat) : Int) := by omega
    have hmul : (j3 : Int) * D < ((p * (j3 - j2) : Nat) : Int) * D := Int.mul_lt_mul_of_pos_right hgt' hD
    have hcast : ((p * (j3 - j2) : Nat) : Int) * D = (p : Int) * (((j3 - j2 : Nat) : Int) * D) := by
      rw [Int.natCast_mul, Int.mul_assoc]
    rw [hcast, ← hdiff, ← hgp] at hmul
    have : 0 ≤ (j1 : Int) * D := Int.mul_nonneg (by omega) (by omega)
    omega
  let jg : Nat := j3 - p * (j3 - j2)
  have hgx : g = a + (jg : Int) * D := by
    have hcast : (jg : Int) = (j3 : Int) - (p : Int) * ((j3 - j2 : Nat) : Int) := by
      have : (jg : Int) = (j3 : Int) - ((p * (j3 - j2) : Nat) : Int) := by omega
      rw [this, Int.natCast_mul]
    rw [hcast, Int.sub_mul, Int.mul_assoc, ← hdiff]
    omega
  exact hg ((hiff g).mpr ⟨jg, by omega, hgx⟩)

/-- If `S` is a finite AP of multiples of `d > 0`, `0 ∉ S`, and `-d ∈ S`, `+d ∈ S`,
    then no even multiple `2 * k * d` lies in `S`. -/
theorem not_mem_even_mul_of_neg_pos {S : Int → Prop} {d : Int} (hd : 0 < d)
    (hAP : IsAP S) (hmult : ∀ t, S t → d ∣ t) (h0 : ¬ S 0)
    (hneg : S (-d)) (hpos : S d) (k : Int) : ¬ S (2 * k * d) := by
  rcases hAP with ⟨a, D, hD, m, hm, hiff⟩
  rcases (hiff (-d)).mp hneg with ⟨j1, hj1, hx1⟩
  rcases (hiff d).mp hpos with ⟨j2, hj2, hx2⟩
  have hj12 : j1 < j2 := by
    apply Classical.byContradiction; intro hle
    have hle' : (j2 : Int) ≤ (j1 : Int) := by omega
    have : (j2 : Int) * D ≤ (j1 : Int) * D := Int.mul_le_mul_of_nonneg_right hle' (by omega)
    omega
  have hstep : j2 = j1 + 1 := by
    apply Classical.byContradiction; intro hne
    have hmid_lt : j1 + 1 < j2 := by omega
    let t : Int := a + ((j1 + 1 : Nat) : Int) * D
    have htS : S t := (hiff t).mpr ⟨j1 + 1, by omega, rfl⟩
    have ht_gt : -d < t := by
      have : (j1 : Int) * D < ((j1 + 1 : Nat) : Int) * D := Int.mul_lt_mul_of_pos_right (by omega) hD
      omega
    have ht_lt : t < d := by
      have : ((j1 + 1 : Nat) : Int) * D < (j2 : Int) * D := Int.mul_lt_mul_of_pos_right (by omega) hD
      omega
    rcases hmult t htS with ⟨q, hq⟩
    have hq0 : q = 0 := by
      apply Classical.byContradiction; intro hqne
      by_cases hqp : 0 < q
      · have : d * 1 ≤ d * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : d * q ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    subst hq0
    have ht0 : t = 0 := by omega
    rw [ht0] at htS
    exact h0 htS
  have hD_eq : D = 2 * d := by
    subst hstep
    have hcast : ((j1 + 1 : Nat) : Int) = (j1 : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul] at hx2
    omega
  intro heven
  rcases (hiff (2 * k * d)).mp heven with ⟨j, _, hj⟩
  have hdiff : 2 * k * d - (-d) = ((j : Int) - (j1 : Int)) * (2 * d) := by
    rw [hj, hx1, hD_eq, Int.sub_mul]
    omega
  have hodd : (2 * k + 1) * d = (2 * ((j : Int) - (j1 : Int))) * d := by
    have : 2 * k * d - (-d) = (2 * k + 1) * d := by rw [Int.add_mul, Int.one_mul]; omega
    have h2 : ((j : Int) - (j1 : Int)) * (2 * d) = (2 * ((j : Int) - (j1 : Int))) * d := by
      rw [← Int.mul_assoc, Int.mul_comm ((j : Int) - (j1 : Int)) 2]
    omega
  have hcancel : 2 * k + 1 = 2 * ((j : Int) - (j1 : Int)) := Int.eq_of_mul_eq_mul_right (by omega) hodd
  omega

/-- Intersection of a finite AP with an integer interval `[lo, hi]`, if non-empty, is a finite AP.
    This justifies replacing `A ∈ S_d` by `A_min(u, x) = A ∩ [min(0,u,x), max(0,u,x)]`. -/
theorem isAP_inter_interval {S : Int → Prop} (hAP : IsAP S) (lo hi : Int)
    (hne : ∃ t, S t ∧ lo ≤ t ∧ t ≤ hi) :
    IsAP (fun t => S t ∧ lo ≤ t ∧ t ≤ hi) := by
  rcases hAP with ⟨a, D, hD, m, hm, hiff⟩
  have hne_j : ∃ j : Nat, j < m ∧ lo ≤ a + (j : Int) * D ∧ a + (j : Int) * D ≤ hi := by
    rcases hne with ⟨t, htS, hlo, hhi⟩
    rcases (hiff t).mp htS with ⟨j, hjm, rfl⟩
    exact ⟨j, hjm, hlo, hhi⟩
  let P : Nat → Prop := fun j => j < m ∧ lo ≤ a + (j : Int) * D ∧ a + (j : Int) * D ≤ hi
  have hmin : ∃ j0, P j0 ∧ ∀ j, P j → j0 ≤ j := by
    have haux : ∀ n, (∃ j, j ≤ n ∧ P j) → ∃ j0, P j0 ∧ ∀ j, P j → j0 ≤ j := by
      intro n
      induction n with
      | zero =>
        rintro ⟨j, hj0, hPj⟩
        have : j = 0 := by omega
        subst this
        exact ⟨0, hPj, fun _ _ => Nat.zero_le _⟩
      | succ n ih =>
        rintro ⟨j, hjn, hPj⟩
        by_cases hprev : ∃ j', j' ≤ n ∧ P j'
        · exact ih hprev
        · refine ⟨n + 1, ?_, ?_⟩
          · have : j = n + 1 := by
              apply Classical.byContradiction; intro hne'
              exact hprev ⟨j, by omega, hPj⟩
            subst this; exact hPj
          · intro k hPk
            apply Classical.byContradiction; intro hlt
            exact hprev ⟨k, by omega, hPk⟩
    rcases hne_j with ⟨j, hjm, hlo, hhi⟩
    exact haux m ⟨j, by omega, hjm, hlo, hhi⟩
  have hmax : ∃ j1, P j1 ∧ ∀ j, P j → j ≤ j1 := by
    have haux : ∀ n, (∃ j, j ≤ n ∧ P j) → ∃ j1, j1 ≤ n ∧ P j1 ∧ ∀ j, j ≤ n → P j → j ≤ j1 := by
      intro n
      induction n with
      | zero =>
        rintro ⟨j, hj0, hPj⟩
        have : j = 0 := by omega
        subst this
        exact ⟨0, Nat.le_refl 0, hPj, fun k hk _ => by omega⟩
      | succ n ih =>
        rintro ⟨j, hjn, hPj⟩
        by_cases htop : P (n + 1)
        · exact ⟨n + 1, Nat.le_refl _, htop, fun k hk _ => hk⟩
        · have hprev : ∃ j', j' ≤ n ∧ P j' := by
            refine ⟨j, ?_, hPj⟩
            apply Classical.byContradiction; intro hgt
            have : j = n + 1 := by omega
            subst this; exact htop hPj
          rcases ih hprev with ⟨j1, hj1n, hPj1, hmax1⟩
          refine ⟨j1, by omega, hPj1, fun k hk hPk => ?_⟩
          have hkn : k ≤ n := by
            apply Classical.byContradiction; intro hgt
            have : k = n + 1 := by omega
            subst this; exact htop hPk
          exact hmax1 k hkn hPk
    rcases hne_j with ⟨j, hjm, hlo, hhi⟩
    rcases haux m ⟨j, by omega, hjm, hlo, hhi⟩ with ⟨j1, _, hPj1, hmax1⟩
    exact ⟨j1, hPj1, fun k hPk => hmax1 k (by omega) hPk⟩
  rcases hmin with ⟨j0, hPj0, hj0_min⟩
  rcases hmax with ⟨j1, hPj1, hj1_max⟩
  have hj01 : j0 ≤ j1 := hj0_min j1 hPj1
  refine ⟨a + (j0 : Int) * D, D, hD, j1 - j0 + 1, by omega, ?_⟩
  intro t
  constructor
  · rintro ⟨htS, hlo, hhi⟩
    rcases (hiff t).mp htS with ⟨j, hjm, rfl⟩
    have hPj : P j := ⟨hjm, hlo, hhi⟩
    have hle0 : j0 ≤ j := hj0_min j hPj
    have hle1 : j ≤ j1 := hj1_max j hPj
    refine ⟨j - j0, by omega, ?_⟩
    have hcast : ((j - j0 : Nat) : Int) = (j : Int) - (j0 : Int) := by omega
    rw [hcast, Int.sub_mul]
    omega
  · rintro ⟨k, hk, rfl⟩
    have hcast : (a + (j0 : Int) * D) + (k : Int) * D = a + ((j0 + k : Nat) : Int) * D := by
      rw [Int.natCast_add, Int.add_mul]; omega
    rw [hcast]
    refine ⟨(hiff _).mpr ⟨j0 + k, by omega, rfl⟩, ?_, ?_⟩
    · have : (j0 : Int) * D ≤ ((j0 + k : Nat) : Int) * D := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have := hPj0.2.1; omega
    · have : ((j0 + k : Nat) : Int) * D ≤ (j1 : Int) * D := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have := hPj1.2.2; omega

/-! ### Section 3: Helper witnesses for recurring gap patterns -/

/-- Helper: `[-4d0, -d0]_{d0}` inside `S` cannot be an AP (missing `-2d0 ∈ C`). -/
private theorem contradiction_neg4_to_neg1 {d0 c : Nat} (hd0 : 0 < d0) (hc : 4 ≤ c)
    {u x : Int} (hAP : aminQIsAP d0 c u x)
    (hlo : min 0 (min u x) ≤ -4 * (d0 : Int)) (hhi : -(d0 : Int) ≤ max 0 (max u x))
    (hdvd : (Nat.gcd u.natAbs x.natAbs : Int) ∣ (d0 : Int)) : False := by
  have h_m4 : inAmin u x (-4 * d0) ∧ inQ d0 c (-4 * d0) := by
    refine ⟨⟨hlo, by omega, Int.dvd_trans hdvd ⟨-4, by rw [Int.mul_comm]⟩⟩,
      by omega, not_inC_mul_small hd0 (-4) (by decide) (by omega) (by omega) (by omega) (by omega)⟩
  have h_m3 : inAmin u x (-3 * d0) ∧ inQ d0 c (-3 * d0) := by
    refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨-3, by rw [Int.mul_comm]⟩⟩,
      by omega, not_inC_mul_small hd0 (-3) (by decide) (by omega) (by omega) (by omega) (by omega)⟩
  have h_m1 : inAmin u x (-1 * d0) ∧ inQ d0 c (-1 * d0) := by
    refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨-1, by rw [Int.mul_comm]⟩⟩,
      by omega, not_inC_mul_small hd0 (-1) (by decide) (by omega) (by omega) (by omega) (by omega)⟩
  have h_m2 : ¬ (inAmin u x (-2 * d0) ∧ inQ d0 c (-2 * d0)) := fun h => h.2.2 (mem_C_neg2d0 hc)
  exact not_isAP_of_gap hAP h_m4 h_m3 h_m1 h_m2 (by omega) (by omega) 2 (by omega)

/-- Helper: `[2d0, 5d0]_{d0}` inside `S` cannot be an AP (missing `4d0 ∈ C`). -/
private theorem contradiction_2_to_5 {d0 c : Nat} (hd0 : 0 < d0) (hc : 4 ≤ c)
    {u x : Int} (hAP : aminQIsAP d0 c u x)
    (hlo : min 0 (min u x) ≤ 2 * (d0 : Int)) (hhi : 5 * (d0 : Int) ≤ max 0 (max u x))
    (hdvd : (Nat.gcd u.natAbs x.natAbs : Int) ∣ (d0 : Int)) : False := by
  have h_2 : inAmin u x (2 * d0) ∧ inQ d0 c (2 * d0) := by
    refine ⟨⟨hlo, by omega, Int.dvd_trans hdvd ⟨2, by rw [Int.mul_comm]⟩⟩,
      by omega, not_inC_mul_small hd0 2 (by decide) (by omega) (by omega) (by omega) (by omega)⟩
  have h_3 : inAmin u x (3 * d0) ∧ inQ d0 c (3 * d0) := by
    refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨3, by rw [Int.mul_comm]⟩⟩,
      by omega, not_inC_mul_small hd0 3 (by decide) (by omega) (by omega) (by omega) (by omega)⟩
  have h_5 : inAmin u x (5 * d0) ∧ inQ d0 c (5 * d0) := by
    refine ⟨⟨by omega, hhi, Int.dvd_trans hdvd ⟨5, by rw [Int.mul_comm]⟩⟩,
      by omega, not_inC_mul_small hd0 5 (by decide) (by omega) (by omega) (by omega) (by omega)⟩
  have h_4 : ¬ (inAmin u x (4 * d0) ∧ inQ d0 c (4 * d0)) := fun h => h.2.2 (mem_C_4d0 hc)
  exact not_isAP_of_gap hAP h_2 h_3 h_5 h_4 (by omega) (by omega) 2 (by omega)

/-! ### Section 4: Step 6 (Case I: `{d0, -8d0} ∈ P_{d0}` is impossible) -/

/-- **Theorem (Step 6)**: For all `d0 >= 1` and `c >= 4`, `A_min(d0, -8*d0) ∩ Q` is NOT an AP. -/
theorem step6_not_in_Pd (d0 c : Nat) (hd0 : 0 < d0) (hc : 4 ≤ c) :
    ¬ aminQIsAP d0 c (d0 : Int) (-8 * (d0 : Int)) := by
  intro hAP
  have hgcd : Nat.gcd (d0 : Int).natAbs (-8 * (d0 : Int)).natAbs = d0 := by
    have h1 : (d0 : Int).natAbs = d0 := Int.natAbs_natCast d0
    have h2 : (-8 * (d0 : Int)).natAbs = 8 * d0 := by
      rw [Int.natAbs_mul]; rfl
    rw [h1, h2]
    exact Nat.gcd_eq_left ⟨8, by omega⟩
  have hlo : min 0 (min (d0 : Int) (-8 * (d0 : Int))) ≤ -4 * (d0 : Int) := by omega
  have hhi : -(d0 : Int) ≤ max 0 (max (d0 : Int) (-8 * (d0 : Int))) := by omega
  have hdvd : (Nat.gcd (d0 : Int).natAbs (-8 * (d0 : Int)).natAbs : Int) ∣ (d0 : Int) := by
    rw [hgcd]; exact Int.dvd_refl _
  exact contradiction_neg4_to_neg1 hd0 hc hAP hlo hhi hdvd

/-! ### Section 5: Step 7 (Case II: no `x ∈ Q` satisfies both `q1` and `q2`) -/

/-- Helper for `q1 = {d0, x}` when `x > 0` and `x = 8 * b * d0` (`b >= 1`). -/
private theorem step7A_q1_mul8 {d0 c b : Nat} (hd0 : 0 < d0) (hc : 4 ≤ c) (hb : 1 ≤ b)
    (hq1 : isGoodPair (d0 : Int) ((8 * b : Nat) * (d0 : Int)) ∨
           aminQIsAP d0 c (d0 : Int) ((8 * b : Nat) * (d0 : Int))) : False := by
  have hx_ge : 8 * (d0 : Int) ≤ ((8 * b : Nat) : Int) * (d0 : Int) := by
    have : (8 : Int) ≤ ((8 * b : Nat) : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_right this (by omega)
  rcases hq1 with hgood | hAP
  · rcases hgood with h1 | h2 | h3 <;> omega
  · have hdvd : (Nat.gcd (d0 : Int).natAbs (((8 * b : Nat) : Int) * (d0 : Int)).natAbs : Int) ∣ (d0 : Int) := by
      have h1 : (d0 : Int).natAbs = d0 := Int.natAbs_natCast d0
      have h2 : Nat.gcd d0 (((8 * b : Nat) : Int) * (d0 : Int)).natAbs ∣ d0 := Nat.gcd_dvd_left _ _
      rw [h1]
      exact Int.ofNat_dvd.mpr h2
    exact contradiction_2_to_5 hd0 hc hAP (by omega) (by omega) hdvd

/-- **Subcase 7A**: `x > 0` leads to contradiction. -/
private theorem step7A_pos {d0 c : Nat} (hd0 : 0 < d0) (hc : 4 ≤ c) {x : Int}
    (hx_pos : 0 < x) (hxQ : inQ d0 c x)
    (hq1 : isGoodPair (d0 : Int) x ∨ aminQIsAP d0 c (d0 : Int) x)
    (hq2 : isGoodPair (-8 * (d0 : Int)) x ∨ aminQIsAP d0 c (-8 * (d0 : Int)) x) : False := by
  rcases hq2 with hgood2 | hAP2
  · have hx8 : x = ((8 * 1 : Nat) : Int) * (d0 : Int) := by
      rcases hgood2 with h1 | h2 | h3 <;> omega
    rw [hx8] at hq1
    exact step7A_q1_mul8 hd0 hc (b := 1) (by omega) hq1
  · let d' : Nat := Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs
    have h8abs : (-8 * (d0 : Int)).natAbs = 8 * d0 := by rw [Int.natAbs_mul]; rfl
    have hxabs : (x.natAbs : Int) = x := by omega
    have hd'_dvd_8d0 : d' ∣ 8 * d0 := by
      show Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs ∣ 8 * d0
      rw [h8abs]; exact Nat.gcd_dvd_left _ _
    have hd'_dvd_x : d' ∣ x.natAbs := Nat.gcd_dvd_right _ _
    have hd'_pos : 0 < d' := Nat.gcd_pos_of_pos_left _ (by rw [h8abs]; omega)
    rcases hd'_dvd_8d0 with ⟨a, ha⟩
    rcases hd'_dvd_x with ⟨b, hb⟩
    have ha_pos : 0 < a := by
      exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at ha; omega
    have hb_pos : 0 < b := by
      exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hb; omega
    have hcop : Nat.gcd a b = 1 := by
      have h1 : Nat.gcd (d' * a) (d' * b) = d' * Nat.gcd a b := Nat.gcd_mul_left d' a b
      have h2 : Nat.gcd (d' * a) (d' * b) = d' := by
        rw [← ha, ← hb, ← h8abs]
      have h3 : d' * Nat.gcd a b = d' * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hd'_pos h3
    by_cases hnegC : inC d0 c (-(d' : Int))
    · rcases neg_inC_dvd_8d0 hd0 hd'_pos hnegC ⟨a, ha⟩ with hd2 | hd8
      · have hx_ge : 2 * (d0 : Int) ≤ x := by
          have : d' ≤ x.natAbs := Nat.le_of_dvd (by omega) ⟨b, hb⟩
          omega
        have hlo : min 0 (min (-8 * (d0 : Int)) x) ≤ -6 * (d0 : Int) := by omega
        have hhi : 2 * (d0 : Int) ≤ max 0 (max (-8 * (d0 : Int)) x) := by omega
        have hgcd_eq : (Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs : Int) = 2 * (d0 : Int) := by
          change (d' : Int) = 2 * (d0 : Int); omega
        have h_m6 : inAmin (-8 * d0) x (-6 * d0) ∧ inQ d0 c (-6 * d0) := by
          refine ⟨⟨hlo, by omega, by rw [hgcd_eq]; exact ⟨-3, by omega⟩⟩,
            by omega, not_inC_mul_small hd0 (-6) (by decide) (by omega) (by omega) (by omega) (by omega)⟩
        have h_m4 : inAmin (-8 * d0) x (-4 * d0) ∧ inQ d0 c (-4 * d0) := by
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨-2, by omega⟩⟩,
            by omega, not_inC_mul_small hd0 (-4) (by decide) (by omega) (by omega) (by omega) (by omega)⟩
        have h_2 : inAmin (-8 * d0) x (2 * d0) ∧ inQ d0 c (2 * d0) := by
          refine ⟨⟨by omega, hhi, by rw [hgcd_eq]; exact ⟨1, by omega⟩⟩,
            by omega, not_inC_mul_small hd0 2 (by decide) (by omega) (by omega) (by omega) (by omega)⟩
        have h_m2 : ¬ (inAmin (-8 * d0) x (-2 * d0) ∧ inQ d0 c (-2 * d0)) := fun h => h.2.2 (mem_C_neg2d0 hc)
        exact not_isAP_of_gap hAP2 h_m6 h_m4 h_2 h_m2 (by omega) (by omega) 2 (by omega)
      · have hx_eq : x = ((8 * b : Nat) : Int) * (d0 : Int) := by
          have hxb : x.natAbs = 8 * b * d0 := by
            rw [hb, hd8]; rw [Nat.mul_assoc, Nat.mul_comm d0 b, ← Nat.mul_assoc]
          have : x = (x.natAbs : Int) := by omega
          rw [this, hxb, Int.natCast_mul]
        rw [hx_eq] at hq1
        exact step7A_q1_mul8 hd0 hc hb_pos hq1
    · by_cases hposC : inC d0 c (d' : Int)
      · rcases pos_inC_dvd_8d0 hd0 hd'_pos hposC ⟨a, ha⟩ with hd1 | hd4
        · have hdvd : (Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs : Int) ∣ (d0 : Int) := by
            change (d' : Int) ∣ (d0 : Int); rw [hd1]; exact Int.dvd_refl _
          exact contradiction_neg4_to_neg1 hd0 hc hAP2 (by omega) (by omega) hdvd
        · have ha2 : a = 2 := by rw [hd4] at ha; exact (Nat.eq_of_mul_eq_mul_left (n := 4 * d0) (by omega) (by omega : 4 * d0 * 2 = 4 * d0 * a)).symm
          subst ha2
          have hb_ne2 : b ≠ 2 := by
            intro h; subst h; simp at hcop
          by_cases hb1 : b = 1
          · subst hb1
            have hx4 : x = 4 * (d0 : Int) := by
              have : x.natAbs = 4 * d0 := by rw [hb, hd4, Nat.mul_one]
              omega
            rw [hx4] at hxQ
            exact hxQ.2 (mem_C_4d0 hc)
          · have hb3 : 3 ≤ b := by omega
            have hx_ge : 12 * (d0 : Int) ≤ x := by
              have : 12 * d0 ≤ x.natAbs := by
                rw [hb, hd4]
                have := Nat.mul_le_mul_left (4 * d0) hb3
                omega
              omega
            have hgcd_eq : (Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs : Int) = 4 * (d0 : Int) := by
              change (d' : Int) = 4 * (d0 : Int); omega
            have h_m4 : inAmin (-8 * d0) x (-4 * d0) ∧ inQ d0 c (-4 * d0) := by
              refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨-1, by omega⟩⟩,
                by omega, not_inC_mul_small hd0 (-4) (by decide) (by omega) (by omega) (by omega) (by omega)⟩
            have h_8 : inAmin (-8 * d0) x (8 * d0) ∧ inQ d0 c (8 * d0) := by
              refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨2, by omega⟩⟩,
                by omega, not_inC_mul_small hd0 8 (by decide) (by omega) (by omega) (by omega) (by omega)⟩
            have h_12 : inAmin (-8 * d0) x (12 * d0) ∧ inQ d0 c (12 * d0) := by
              refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨3, by omega⟩⟩,
                by omega, not_inC_mul_small hd0 12 (by decide) (by omega) (by omega) (by omega) (by omega)⟩
            have h_4 : ¬ (inAmin (-8 * d0) x (4 * d0) ∧ inQ d0 c (4 * d0)) := fun h => h.2.2 (mem_C_4d0 hc)
            exact not_isAP_of_gap_right hAP2 h_m4 h_8 h_12 h_4 (by omega) (by omega) 2 (by omega)
      · have hgcd_eq : (Nat.gcd (-8 * (d0 : Int)).natAbs x.natAbs : Int) = (d' : Int) := rfl
        have hd'_le_8 : (d' : Int) ≤ 8 * (d0 : Int) := by
          have := Nat.le_of_dvd (by omega) ⟨a, ha⟩; omega
        have hd'_le_x : (d' : Int) ≤ x := by
          have := Nat.le_of_dvd (by omega) ⟨b, hb⟩; omega
        have hnegS : inAmin (-8 * d0) x (-(d' : Int)) ∧ inQ d0 c (-(d' : Int)) := by
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨-1, by omega⟩⟩, by omega, hnegC⟩
        have hposS : inAmin (-8 * d0) x (d' : Int) ∧ inQ d0 c (d' : Int) := by
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨1, by omega⟩⟩, by omega, hposC⟩
        have h0S : ¬ (inAmin (-8 * d0) x 0 ∧ inQ d0 c 0) := fun h => h.2.1 rfl
        have hmult : ∀ t, (inAmin (-8 * d0) x t ∧ inQ d0 c t) → (d' : Int) ∣ t := fun _ h => h.1.2.2
        have heven_inC : ∀ k : Int, k ≠ 0 → -8 * (d0 : Int) ≤ 2 * k * (d' : Int) →
            2 * k * (d' : Int) ≤ x → inC d0 c (2 * k * (d' : Int)) := by
          intro k hk hlo hhi
          have hnotS := not_mem_even_mul_of_neg_pos (by omega) hAP2 hmult h0S hnegS hposS k
          apply Classical.byContradiction; intro hnotC
          apply hnotS
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨2 * k, by rw [Int.mul_comm]⟩⟩,
            ?_, hnotC⟩
          intro h0
          have := Int.mul_eq_zero.mp h0
          omega
        by_cases ha1 : a = 1
        · subst ha1; simp at ha
          have : -(d' : Int) = -8 * (d0 : Int) := by omega
          rw [this] at hnegC
          exact hnegC (mem_C_neg8d0 hc)
        · by_cases ha2 : a = 2
          · subst ha2
            have hd4 : d' = 4 * d0 := by omega
            have hb_ne2 : b ≠ 2 := by intro h; subst h; simp at hcop
            by_cases hb1 : b = 1
            · subst hb1
              have hx4 : x = 4 * (d0 : Int) := by
                have : x.natAbs = 4 * d0 := by rw [hb, hd4, Nat.mul_one]
                omega
              rw [hx4] at hxQ
              exact hxQ.2 (mem_C_4d0 hc)
            · have hb3 : 3 ≤ b := by omega
              have hx_ge : 8 * (d0 : Int) ≤ x := by
                have : 8 * d0 ≤ x.natAbs := by
                  rw [hb, hd4]; have := Nat.mul_le_mul_left (4 * d0) hb3; omega
                omega
              have h8C : inC d0 c (8 * (d0 : Int)) := by
                have h2d := heven_inC 1 (by omega) (by omega) (by omega)
                have : 2 * (1 : Int) * (d' : Int) = 8 * (d0 : Int) := by omega
                rw [this] at h2d; exact h2d
              exact not_inC_mul_small hd0 8 (by decide) (by omega) (by omega) (by omega) (by omega) h8C
          · by_cases ha3 : a = 3
            · subst ha3
              have h_m2d : inC d0 c (2 * (-1 : Int) * (d' : Int)) :=
                heven_inC (-1) (by omega) (by omega) (by omega)
              rcases d0_dvd_of_inC h_m2d with ⟨q, hq⟩
              have h16 : (16 : Int) * (d0 : Int) = (3 * (-q)) * (d0 : Int) := by
                have h3 : (3 : Int) * (d' : Int) = 8 * (d0 : Int) := by omega
                have hq' : (2 : Int) * (d' : Int) = (-q) * (d0 : Int) := by
                  have : (d0 : Int) * q = -2 * (d' : Int) := by omega
                  rw [Int.neg_mul, Int.mul_comm q]; omega
                have h6a : (6 : Int) * (d' : Int) = 16 * (d0 : Int) := by omega
                have h6b : (6 : Int) * (d' : Int) = 3 * (2 * (d' : Int)) := by omega
                rw [hq', ← Int.mul_assoc] at h6b
                omega
              have h3dvd : (16 : Int) = 3 * (-q) := Int.eq_of_mul_eq_mul_right (by omega) h16
              omega
            · have ha4 : 4 ≤ a := by omega
              have h4d_le : 4 * (d' : Int) ≤ 8 * (d0 : Int) := by
                have : d' * 4 ≤ d' * a := Nat.mul_le_mul_left d' ha4
                omega
              have h_m2d : inC d0 c (2 * (-1 : Int) * (d' : Int)) :=
                heven_inC (-1) (by omega) (by omega) (by omega)
              have h_m4d : inC d0 c (2 * (-2 : Int) * (d' : Int)) :=
                heven_inC (-2) (by omega) (by omega) (by omega)
              exact no_good_pair_in_C hd0 h_m2d h_m4d (Or.inr (Or.inl (by omega)))

/-- **Subcase 7B**: `x < 0` leads to contradiction. -/
private theorem step7B_neg {d0 c : Nat} (hd0 : 0 < d0) (hc : 4 ≤ c) {x : Int}
    (hx_neg : x < 0) (hxQ : inQ d0 c x)
    (hq1 : isGoodPair (d0 : Int) x ∨ aminQIsAP d0 c (d0 : Int) x)
    (hq2 : isGoodPair (-8 * (d0 : Int)) x ∨ aminQIsAP d0 c (-8 * (d0 : Int)) x) : False := by
  rcases hq1 with hgood1 | hAP1
  · have hx_m1 : x = -(d0 : Int) := by
      rcases hgood1 with h1 | h2 | h3 <;> omega
    rw [hx_m1] at hq2
    rcases hq2 with hgood2 | hAP2
    · rcases hgood2 with h1 | h2 | h3 <;> omega
    · have hdvd : (Nat.gcd (-8 * (d0 : Int)).natAbs (-(d0 : Int)).natAbs : Int) ∣ (d0 : Int) := by
        have h2 : (-(d0 : Int)).natAbs = d0 := by rw [Int.natAbs_neg]; exact Int.natAbs_natCast d0
        rw [h2]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact contradiction_neg4_to_neg1 hd0 hc hAP2 (by omega) (by omega) hdvd
  · let d : Nat := Nat.gcd (d0 : Int).natAbs x.natAbs
    have hd0abs : (d0 : Int).natAbs = d0 := Int.natAbs_natCast d0
    have hxabs : (x.natAbs : Int) = -x := by omega
    have hd_dvd_d0 : d ∣ d0 := by
      show Nat.gcd (d0 : Int).natAbs x.natAbs ∣ d0
      rw [hd0abs]; exact Nat.gcd_dvd_left _ _
    have hd_dvd_x : d ∣ x.natAbs := Nat.gcd_dvd_right _ _
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by rw [hd0abs]; omega)
    rcases hd_dvd_d0 with ⟨a, ha⟩
    rcases hd_dvd_x with ⟨b, hb⟩
    have ha_pos : 0 < a := by
      exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at ha; omega
    have hb_pos : 0 < b := by
      exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hb; omega
    have hcop : Nat.gcd a b = 1 := by
      have h1 : Nat.gcd (d * a) (d * b) = d * Nat.gcd a b := Nat.gcd_mul_left d a b
      have h2 : Nat.gcd (d * a) (d * b) = d := by
        rw [← ha, ← hb, ← hd0abs]
      have h3 : d * Nat.gcd a b = d * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hd_pos h3
    by_cases hnegC : inC d0 c (-(d : Int))
    · have hd0_dvd_d : d0 ∣ d := by
        have h1 := d0_dvd_of_inC hnegC
        have h2 : (d0 : Int) ∣ (d : Int) := Int.dvd_neg.mp h1
        exact Int.ofNat_dvd.mp h2
      have heq : d = d0 := Nat.dvd_antisymm ⟨a, ha⟩ hd0_dvd_d
      have hm1 : -(d : Int) = -1 * (d0 : Int) := by omega
      rw [hm1] at hnegC
      exact not_inC_mul_small hd0 (-1) (by decide) (by omega) (by omega) (by omega) (by omega) hnegC
    · by_cases hposC : inC d0 c (d : Int)
      · have hd0_dvd_d : d0 ∣ d := Int.ofNat_dvd.mp (d0_dvd_of_inC hposC)
        have heq : d = d0 := Nat.dvd_antisymm ⟨a, ha⟩ hd0_dvd_d
        have hx_eq : x = -(b : Int) * (d0 : Int) := by
          have h1 : x.natAbs = b * d0 := by rw [hb, heq, Nat.mul_comm]
          have h2 : -(x) = (x.natAbs : Int) := by omega
          rw [h1, Int.natCast_mul] at h2
          rw [Int.neg_mul]; omega
        by_cases hb1 : b = 1
        · subst hb1
          have hx_m1 : x = -(d0 : Int) := by omega
          rw [hx_m1] at hq2
          rcases hq2 with hgood2 | hAP2
          · rcases hgood2 with h1 | h2 | h3 <;> omega
          · have hdvd : (Nat.gcd (-8 * (d0 : Int)).natAbs (-(d0 : Int)).natAbs : Int) ∣ (d0 : Int) := by
              have h2 : (-(d0 : Int)).natAbs = d0 := by rw [Int.natAbs_neg]; exact Int.natAbs_natCast d0
              rw [h2]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
            exact contradiction_neg4_to_neg1 hd0 hc hAP2 (by omega) (by omega) hdvd
        · by_cases hb2 : b = 2
          · subst hb2
            have hx_m2 : x = -2 * (d0 : Int) := by omega
            rw [hx_m2] at hxQ
            exact hxQ.2 (mem_C_neg2d0 hc)
          · by_cases hb3 : b = 3
            · subst hb3
              have hx_m3 : x = -3 * (d0 : Int) := by omega
              rw [hx_m3] at hq2
              rcases hq2 with hgood2 | hAP2
              · rcases hgood2 with h1 | h2 | h3 <;> omega
              · have hgcd : Nat.gcd (-8 * (d0 : Int)).natAbs (-3 * (d0 : Int)).natAbs = d0 := by
                  have h1 : (-8 * (d0 : Int)).natAbs = 8 * d0 := by rw [Int.natAbs_mul]; rfl
                  have h2 : (-3 * (d0 : Int)).natAbs = 3 * d0 := by rw [Int.natAbs_mul]; rfl
                  rw [h1, h2, Nat.gcd_mul_right]
                  have : Nat.gcd 8 3 = 1 := by decide
                  rw [this, Nat.one_mul]
                have hdvd : (Nat.gcd (-8 * (d0 : Int)).natAbs (-3 * (d0 : Int)).natAbs : Int) ∣ (d0 : Int) := by
                  rw [hgcd]; exact Int.dvd_refl _
                exact contradiction_neg4_to_neg1 hd0 hc hAP2 (by omega) (by omega) hdvd
            · have hb4 : 4 ≤ b := by omega
              have hx_le : x ≤ -4 * (d0 : Int) := by
                have : 4 * d0 ≤ x.natAbs := by
                  rw [hb, heq]; have := Nat.mul_le_mul_left d0 hb4; omega
                omega
              have hdvd : (Nat.gcd (d0 : Int).natAbs x.natAbs : Int) ∣ (d0 : Int) := by
                change (d : Int) ∣ (d0 : Int); rw [heq]; exact Int.dvd_refl _
              exact contradiction_neg4_to_neg1 hd0 hc hAP1 (by omega) (by omega) hdvd
      · have hgcd_eq : (Nat.gcd (d0 : Int).natAbs x.natAbs : Int) = (d : Int) := rfl
        have hd_le_d0 : (d : Int) ≤ (d0 : Int) := by
          have := Nat.le_of_dvd (by omega) ⟨a, ha⟩; omega
        have hx_le_negd : x ≤ -(d : Int) := by
          have := Nat.le_of_dvd (by omega) ⟨b, hb⟩; omega
        have hnegS : inAmin d0 x (-(d : Int)) ∧ inQ d0 c (-(d : Int)) := by
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨-1, by omega⟩⟩, by omega, hnegC⟩
        have hposS : inAmin d0 x (d : Int) ∧ inQ d0 c (d : Int) := by
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨1, by omega⟩⟩, by omega, hposC⟩
        have h0S : ¬ (inAmin d0 x 0 ∧ inQ d0 c 0) := fun h => h.2.1 rfl
        have hmult : ∀ t, (inAmin d0 x t ∧ inQ d0 c t) → (d : Int) ∣ t := fun _ h => h.1.2.2
        have heven_inC : ∀ k : Int, k ≠ 0 → x ≤ 2 * k * (d : Int) →
            2 * k * (d : Int) ≤ (d0 : Int) → inC d0 c (2 * k * (d : Int)) := by
          intro k hk hlo hhi
          have hnotS := not_mem_even_mul_of_neg_pos (by omega) hAP1 hmult h0S hnegS hposS k
          apply Classical.byContradiction; intro hnotC
          apply hnotS
          refine ⟨⟨by omega, by omega, by rw [hgcd_eq]; exact ⟨2 * k, by rw [Int.mul_comm]⟩⟩,
            ?_, hnotC⟩
          intro h0
          have := Int.mul_eq_zero.mp h0
          omega
        by_cases ha1 : a = 1
        · subst ha1; simp at ha
          have : (d : Int) = (d0 : Int) := by omega
          rw [this] at hposC
          exact hposC (mem_C_d0 hc)
        · by_cases ha2 : a = 2
          · subst ha2
            have hd0_2d : d0 = 2 * d := by omega
            have hb_ne2 : b ≠ 2 := by intro h; subst h; simp at hcop
            by_cases hb1 : b = 1
            · subst hb1
              have hx_md : x = -(d : Int) := by
                have : x.natAbs = d := by rw [hb]; omega
                omega
              rw [hx_md] at hq2
              rcases hq2 with hgood2 | hAP2
              · rcases hgood2 with h1 | h2 | h3 <;> omega
              · have hgcd2 : (Nat.gcd (-8 * (d0 : Int)).natAbs (-(d : Int)).natAbs : Int) = (d : Int) := by
                  have h1 : (-8 * (d0 : Int)).natAbs = 16 * d := by
                    rw [Int.natAbs_mul]; change 8 * d0 = 16 * d; omega
                  have h2 : (-(d : Int)).natAbs = d := by rw [Int.natAbs_neg]; exact Int.natAbs_natCast d
                  rw [h1, h2]
                  have : Nat.gcd (16 * d) d = d := Nat.gcd_eq_right ⟨16, by omega⟩
                  omega
                have h_m6d : inAmin (-8 * d0) (-d) (-6 * (d : Int)) ∧ inQ d0 c (-6 * (d : Int)) := by
                  refine ⟨⟨by omega, by omega, by rw [hgcd2]; exact ⟨-6, by omega⟩⟩, by omega, ?_⟩
                  have : -6 * (d : Int) = -3 * (d0 : Int) := by omega
                  rw [this]
                  exact not_inC_mul_small hd0 (-3) (by decide) (by omega) (by omega) (by omega) (by omega)
                have h_m5d : inAmin (-8 * d0) (-d) (-5 * (d : Int)) ∧ inQ d0 c (-5 * (d : Int)) := by
                  refine ⟨⟨by omega, by omega, by rw [hgcd2]; exact ⟨-5, by omega⟩⟩, by omega, ?_⟩
                  intro hC
                  rcases d0_dvd_of_inC hC with ⟨q, hq⟩
                  have h2 : (2 * q) * (d : Int) = (-5) * (d : Int) := by
                    have : (d0 : Int) = 2 * (d : Int) := by omega
                    rw [this] at hq
                    have : (2 * (d : Int)) * q = (2 * q) * (d : Int) := by
                      rw [Int.mul_assoc, Int.mul_comm (d : Int) q, ← Int.mul_assoc]
                    omega
                  have hq5 : 2 * q = -5 := Int.eq_of_mul_eq_mul_right (by omega) h2
                  omega
                have h_m3d : inAmin (-8 * d0) (-d) (-3 * (d : Int)) ∧ inQ d0 c (-3 * (d : Int)) := by
                  refine ⟨⟨by omega, by omega, by rw [hgcd2]; exact ⟨-3, by omega⟩⟩, by omega, ?_⟩
                  intro hC
                  rcases d0_dvd_of_inC hC with ⟨q, hq⟩
                  have h2 : (2 * q) * (d : Int) = (-3) * (d : Int) := by
                    have : (d0 : Int) = 2 * (d : Int) := by omega
                    rw [this] at hq
                    have : (2 * (d : Int)) * q = (2 * q) * (d : Int) := by
                      rw [Int.mul_assoc, Int.mul_comm (d : Int) q, ← Int.mul_assoc]
                    omega
                  have hq3 : 2 * q = -3 := Int.eq_of_mul_eq_mul_right (by omega) h2
                  omega
                have h_m4d : ¬ (inAmin (-8 * d0) (-d) (-4 * (d : Int)) ∧ inQ d0 c (-4 * (d : Int))) := by
                  intro h
                  have : -4 * (d : Int) = -2 * (d0 : Int) := by omega
                  rw [this] at h
                  exact h.2.2 (mem_C_neg2d0 hc)
                exact not_isAP_of_gap hAP2 h_m6d h_m5d h_m3d h_m4d (by omega) (by omega) 2 (by omega)
            · have hb3 : 3 ≤ b := by omega
              have hx_le : x ≤ -2 * (d : Int) := by
                have : 2 * d ≤ x.natAbs := by
                  rw [hb]; have := Nat.mul_le_mul_left d hb3; omega
                omega
              have h_m2d : inC d0 c (2 * (-1 : Int) * (d : Int)) :=
                heven_inC (-1) (by omega) (by omega) (by omega)
              have : 2 * (-1 : Int) * (d : Int) = -1 * (d0 : Int) := by omega
              rw [this] at h_m2d
              exact not_inC_mul_small hd0 (-1) (by decide) (by omega) (by omega) (by omega) (by omega) h_m2d
          · by_cases ha3 : a = 3
            · subst ha3
              have h_2d : inC d0 c (2 * (1 : Int) * (d : Int)) :=
                heven_inC 1 (by omega) (by omega) (by omega)
              rcases d0_dvd_of_inC h_2d with ⟨q, hq⟩
              have h3 : (3 * q) * (d : Int) = (2 : Int) * (d : Int) := by
                have : (d0 : Int) = 3 * (d : Int) := by omega
                rw [this] at hq
                have : (3 * (d : Int)) * q = (3 * q) * (d : Int) := by
                  rw [Int.mul_assoc, Int.mul_comm (d : Int) q, ← Int.mul_assoc]
                omega
              have hq2 : 3 * q = 2 := Int.eq_of_mul_eq_mul_right (by omega) h3
              omega
            · have ha4 : 4 ≤ a := by omega
              have h4d_le : 4 * (d : Int) ≤ (d0 : Int) := by
                have : d * 4 ≤ d * a := Nat.mul_le_mul_left d ha4
                omega
              have h_2d : inC d0 c (2 * (1 : Int) * (d : Int)) :=
                heven_inC 1 (by omega) (by omega) (by omega)
              have h_4d : inC d0 c (2 * (2 : Int) * (d : Int)) :=
                heven_inC 2 (by omega) (by omega) (by omega)
              exact no_good_pair_in_C hd0 h_2d h_4d (Or.inr (Or.inl (by omega)))

/-- **Main Theorem (Step 7)**: For ALL `d0 >= 1`, `c >= 4`, and ALL `x ∈ Q`,
    it is impossible that both `{d0, x}` and `{-8*d0, x}` are either good or yield an AP in `A_min ∩ Q`. -/
theorem step7_no_valid_x (d0 c : Nat) (hd0 : 0 < d0) (hc : 4 ≤ c) (x : Int) (hxQ : inQ d0 c x)
    (hq1 : isGoodPair (d0 : Int) x ∨ aminQIsAP d0 c (d0 : Int) x)
    (hq2 : isGoodPair (-8 * (d0 : Int)) x ∨ aminQIsAP d0 c (-8 * (d0 : Int)) x) : False := by
  by_cases hpos : 0 < x
  · exact step7A_pos hd0 hc hpos hxQ hq1 hq2
  · have hneg : x < 0 := by have := hxQ.1; omega
    exact step7B_neg hd0 hc hneg hxQ hq1 hq2

#print axioms Erdos272NeonThm1.no_good_pair_in_C
#print axioms Erdos272NeonThm1.isAP_inter_interval
#print axioms Erdos272NeonThm1.step6_not_in_Pd
#print axioms Erdos272NeonThm1.step7_no_valid_x

end Erdos272NeonThm1
