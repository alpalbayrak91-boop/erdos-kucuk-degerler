import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

open scoped Nat

namespace Erdos727

private def chebM (n : ℕ) : ℕ :=
  (30 * n)! * n ! / ((15 * n)! * (10 * n)! * (6 * n)!)

private def cHi : ℕ := 1007769600000
private def cLo : ℕ := 234375000000

private def topProd (n : ℕ) : ℕ :=
  (30 * n + 1) * (30 * n + 7) * (30 * n + 11) * (30 * n + 13) *
  (30 * n + 17) * (30 * n + 19) * (30 * n + 23) * (30 * n + 29)

private def botProd (n : ℕ) : ℕ :=
  (30 * n + 6) * (30 * n + 10) * (30 * n + 12) * (30 * n + 15) *
  (30 * n + 18) * (30 * n + 20) * (30 * n + 24) * (30 * n + 30)

private lemma f30_rem_bounds (r d : ℕ) (hd : 0 < d) (hr : r < d) :
    15 * r / d + 10 * r / d + 6 * r / d ≤ 30 * r / d ∧
    30 * r / d ≤ 15 * r / d + 10 * r / d + 6 * r / d + 1 := by
  have hlt : 30 * r / d < 30 := Nat.div_lt_of_lt_mul (by omega)
  have h30_lo : (30 * r / d) * d ≤ 30 * r := Nat.div_mul_le_self (30 * r) d
  have h30_hi : 30 * r < (30 * r / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := 30 * r) hd
    linarith
  have h15_lo : (15 * r / d) * d ≤ 15 * r := Nat.div_mul_le_self (15 * r) d
  have h15_hi : 15 * r < (15 * r / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := 15 * r) hd
    linarith
  have h10_lo : (10 * r / d) * d ≤ 10 * r := Nat.div_mul_le_self (10 * r) d
  have h10_hi : 10 * r < (10 * r / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := 10 * r) hd
    linarith
  have h6_lo : (6 * r / d) * d ≤ 6 * r := Nat.div_mul_le_self (6 * r) d
  have h6_hi : 6 * r < (6 * r / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := 6 * r) hd
    linarith
  set k := 30 * r / d
  have hk15 : 15 * r / d = k / 2 := by
    have h1 : (k / 2) * d ≤ 15 * r := by
      have : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      nlinarith
    have h2 : 15 * r < (k / 2 + 1) * d := by
      have : k < 2 * (k / 2 + 1) := by omega
      nlinarith
    exact Nat.div_eq_of_lt_le h1 h2
  have hk10 : 10 * r / d = k / 3 := by
    have h1 : (k / 3) * d ≤ 10 * r := by
      have : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
      nlinarith
    have h2 : 10 * r < (k / 3 + 1) * d := by
      have : k < 3 * (k / 3 + 1) := by omega
      nlinarith
    exact Nat.div_eq_of_lt_le h1 h2
  have hk6 : 6 * r / d = k / 5 := by
    have h1 : (k / 5) * d ≤ 6 * r := by
      have : 5 * (k / 5) ≤ k := Nat.mul_div_le k 5
      nlinarith
    have h2 : 6 * r < (k / 5 + 1) * d := by
      have : k < 5 * (k / 5 + 1) := by omega
      nlinarith
    exact Nat.div_eq_of_lt_le h1 h2
  rw [hk15, hk10, hk6]
  have hk_lt : k < 30 := hlt
  interval_cases k <;> omega

private lemma f30_bounds (a d : ℕ) (hd : 0 < d) :
    15 * a / d + 10 * a / d + 6 * a / d ≤ 30 * a / d + a / d ∧
    30 * a / d + a / d ≤ 15 * a / d + 10 * a / d + 6 * a / d + 1 := by
  set q := a / d
  set r := a % d
  have ha : a = d * q + r := (Nat.div_add_mod a d).symm
  have hr : r < d := Nat.mod_lt a hd
  have hmul (c : ℕ) : c * a / d = c * q + c * r / d := by
    rw [ha, mul_add, ← mul_assoc, mul_comm c d, mul_assoc, Nat.mul_add_div hd]
  rw [hmul 30, hmul 15, hmul 10, hmul 6]
  have hr0 : r / d = 0 := Nat.div_eq_of_lt hr
  have hrem := f30_rem_bounds r d hd hr
  omega

private lemma f30_eq_one (a d : ℕ) (h1 : 5 * a < d) (h2 : d ≤ 30 * a) :
    30 * a / d + a / d = 15 * a / d + 10 * a / d + 6 * a / d + 1 := by
  have hd : 0 < d := by omega
  have ha0 : a / d = 0 := Nat.div_eq_of_lt (by omega)
  have hlt : 30 * a / d < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hge : 1 ≤ 30 * a / d := Nat.div_pos h2 hd
  have h30_lo : (30 * a / d) * d ≤ 30 * a := Nat.div_mul_le_self (30 * a) d
  have h30_hi : 30 * a < (30 * a / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := 30 * a) hd; linarith
  set k := 30 * a / d
  have hk15 : 15 * a / d = k / 2 := by
    apply Nat.div_eq_of_lt_le <;> [have := Nat.mul_div_le k 2; have : k < 2 * (k / 2 + 1) := by omega] <;> nlinarith
  have hk10 : 10 * a / d = k / 3 := by
    apply Nat.div_eq_of_lt_le <;> [have := Nat.mul_div_le k 3; have : k < 3 * (k / 3 + 1) := by omega] <;> nlinarith
  have hk6 : 6 * a / d = k / 5 := by
    apply Nat.div_eq_of_lt_le <;> [have := Nat.mul_div_le k 5; have : k < 5 * (k / 5 + 1) := by omega] <;> nlinarith
  rw [ha0, hk15, hk10, hk6]
  have hk_lt : k < 6 := hlt
  have hk_ge : 1 ≤ k := hge
  interval_cases k <;> omega

private lemma chebM_dvd (n : ℕ) :
    (15 * n)! * (10 * n)! * (6 * n)! ∣ (30 * n)! * n ! := by
  have hden_ne : (15 * n)! * (10 * n)! * (6 * n)! ≠ 0 := by positivity
  have hnum_ne : (30 * n)! * n ! ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_def _ hp]
    set b := Nat.log p (30 * n) + 1
    have hb30 : Nat.log p (30 * n) < b := Nat.lt_succ_self _
    have hb15 : Nat.log p (15 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
    have hb10 : Nat.log p (10 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
    have hb6 : Nat.log p (6 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
    have hb1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
    rw [multiplicity_factorial hb30, multiplicity_factorial hb15, multiplicity_factorial hb10,
      multiplicity_factorial hb6, multiplicity_factorial hb1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (f30_bounds n (p ^ i) (pow_pos hp.pos i)).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma chebM_pos (n : ℕ) : 0 < chebM n := by
  unfold chebM
  exact Nat.div_pos (Nat.le_of_dvd (by positivity) (chebM_dvd n)) (by positivity)

private lemma chebM_mul_den (n : ℕ) :
    chebM n * ((15 * n)! * (10 * n)! * (6 * n)!) = (30 * n)! * n ! :=
  Nat.div_mul_cancel (chebM_dvd n)

private lemma factorial_add_const (m : ℕ) : ∀ k : ℕ,
    (m + k)! = (∏ i ∈ Finset.Icc 1 k, (m + i)) * m ! := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (by omega)]
    ring

private lemma mul_rearrange_cheb (c1 c2 c3 A B1 B2 C1 C2 D F30 F15 F10 F6 F1 n1 : ℕ)
    (hC : c1 * c2 = c3 * 10) :
    (c1 * A * B1 * C1 * D * F30 * (n1 * F1)) * (F15 * F10 * F6) * (c2 * B2 * C2) =
    c3 * (F30 * F1) * ((A * F15) * (10 * n1 * B1 * B2 * F10) * (C1 * C2 * F6)) * D := by
  calc _ = (c1 * c2) * (A * B1 * B2 * C1 * C2 * D * F30 * F15 * F10 * F6 * F1 * n1) := by ring
    _ = (c3 * 10) * _ := by rw [hC]
    _ = _ := by ring

private lemma chebM_step_eq (n : ℕ) :
    chebM (n + 1) * botProd n = cHi * chebM n * topProd n := by
  have hden0 : 0 < (15 * n)! * (10 * n)! * (6 * n)! := by positivity
  have hden1 : 0 < (15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))! := by positivity
  suffices h :
      (chebM (n + 1) * ((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!)) *
        ((15 * n)! * (10 * n)! * (6 * n)!) * botProd n =
      cHi * (chebM n * ((15 * n)! * (10 * n)! * (6 * n)!)) *
        ((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) * topProd n by
    have hpos : 0 < ((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) *
        ((15 * n)! * (10 * n)! * (6 * n)!) := mul_pos hden1 hden0
    have h' : (chebM (n + 1) * botProd n) * (((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) *
        ((15 * n)! * (10 * n)! * (6 * n)!)) =
        (cHi * chebM n * topProd n) * (((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) *
        ((15 * n)! * (10 * n)! * (6 * n)!)) := by
      linarith [show (chebM (n + 1) * botProd n) * (((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) *
          ((15 * n)! * (10 * n)! * (6 * n)!)) = (chebM (n + 1) * ((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!)) *
          ((15 * n)! * (10 * n)! * (6 * n)!) * botProd n by ring,
        show (cHi * chebM n * topProd n) * (((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) *
          ((15 * n)! * (10 * n)! * (6 * n)!)) = cHi * (chebM n * ((15 * n)! * (10 * n)! * (6 * n)!)) *
          ((15 * (n + 1))! * (10 * (n + 1))! * (6 * (n + 1))!) * topProd n by ring]
    exact Nat.eq_of_mul_eq_mul_right hpos h'
  rw [chebM_mul_den (n + 1), chebM_mul_den n]
  have h30 : (30 * (n + 1))! = (∏ i ∈ Finset.Icc 1 30, (30 * n + i)) * (30 * n)! := by
    rw [show 30 * (n + 1) = 30 * n + 30 by ring, factorial_add_const]
  have h15 : (15 * (n + 1))! = (∏ i ∈ Finset.Icc 1 15, (15 * n + i)) * (15 * n)! := by
    rw [show 15 * (n + 1) = 15 * n + 15 by ring, factorial_add_const]
  have h10 : (10 * (n + 1))! = (∏ i ∈ Finset.Icc 1 10, (10 * n + i)) * (10 * n)! := by
    rw [show 10 * (n + 1) = 10 * n + 10 by ring, factorial_add_const]
  have h6 : (6 * (n + 1))! = (∏ i ∈ Finset.Icc 1 6, (6 * n + i)) * (6 * n)! := by
    rw [show 6 * (n + 1) = 6 * n + 6 by ring, factorial_add_const]
  rw [h30, h15, h10, h6, Nat.factorial_succ]
  -- Split Icc 1 30 into 4 disjoint finsets (instant, zero polynomial expansion)
  have hsplit30 : Finset.Icc 1 30 =
      (((Finset.Icc 1 15).image (2 * ·) ∪ {3, 9, 15, 21, 27}) ∪ {5, 25}) ∪
      {1, 7, 11, 13, 17, 19, 23, 29} := by decide
  have hP30 : ∏ i ∈ Finset.Icc 1 30, (30 * n + i) =
      (2 ^ 15 * 3 ^ 5 * 5 ^ 2) * (∏ i ∈ Finset.Icc 1 15, (15 * n + i)) *
      ((10 * n + 1) * (10 * n + 3) * (10 * n + 5) * (10 * n + 7) * (10 * n + 9)) *
      ((6 * n + 1) * (6 * n + 5)) * topProd n := by
    rw [hsplit30,
      Finset.prod_union (by decide), Finset.prod_union (by decide), Finset.prod_union (by decide),
      Finset.prod_image (fun a _ b _ h => by omega)]
    have heven : ∏ k ∈ Finset.Icc 1 15, (30 * n + 2 * k) =
        2 ^ 15 * ∏ k ∈ Finset.Icc 1 15, (15 * n + k) := by
      have h1 : ∀ k, 30 * n + 2 * k = 2 * (15 * n + k) := fun k => by ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have h3 : ∏ i ∈ ({3, 9, 15, 21, 27} : Finset ℕ), (30 * n + i) =
        3 ^ 5 * ((10 * n + 1) * (10 * n + 3) * (10 * n + 5) * (10 * n + 7) * (10 * n + 9)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have h5 : ∏ i ∈ ({5, 25} : Finset ℕ), (30 * n + i) =
        5 ^ 2 * ((6 * n + 1) * (6 * n + 5)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have htop : ∏ i ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), (30 * n + i) = topProd n := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      unfold topProd; ac_rfl
    rw [heven, h3, h5, htop]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hP10 : ∏ i ∈ Finset.Icc 1 10, (10 * n + i) =
      10 * (n + 1) * ((10 * n + 1) * (10 * n + 3) * (10 * n + 5) * (10 * n + 7) * (10 * n + 9)) *
      ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8)) := by
    have hs : Finset.Icc 1 10 = ({10} ∪ {1, 3, 5, 7, 9}) ∪ {2, 4, 6, 8} := by decide
    rw [hs, Finset.prod_union (by decide), Finset.prod_union (by decide),
      Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hP6 : ∏ i ∈ Finset.Icc 1 6, (6 * n + i) =
      ((6 * n + 1) * (6 * n + 5)) * ((6 * n + 2) * (6 * n + 3) * (6 * n + 4) * (6 * n + 6)) := by
    have hs : Finset.Icc 1 6 = {1, 5} ∪ {2, 3, 4, 6} := by decide
    rw [hs, Finset.prod_union (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hBot : botProd n = (3 ^ 4 * 5 ^ 4) *
      ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8)) *
      ((6 * n + 2) * (6 * n + 3) * (6 * n + 4) * (6 * n + 6)) := by
    unfold botProd
    have h1 : (30 * n + 6) * (30 * n + 12) * (30 * n + 18) * (30 * n + 24) =
        3 ^ 4 * ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8)) := by ring
    have h2 : (30 * n + 10) * (30 * n + 15) * (30 * n + 20) * (30 * n + 30) =
        5 ^ 4 * ((6 * n + 2) * (6 * n + 3) * (6 * n + 4) * (6 * n + 6)) := by ring
    calc (30 * n + 6) * (30 * n + 10) * (30 * n + 12) * (30 * n + 15) *
          (30 * n + 18) * (30 * n + 20) * (30 * n + 24) * (30 * n + 30)
        = ((30 * n + 6) * (30 * n + 12) * (30 * n + 18) * (30 * n + 24)) *
          ((30 * n + 10) * (30 * n + 15) * (30 * n + 20) * (30 * n + 30)) := by ac_rfl
      _ = _ := by rw [h1, h2]; ring
  have hC : (2 ^ 15 * 3 ^ 5 * 5 ^ 2) * (3 ^ 4 * 5 ^ 4) = cHi * 10 := by unfold cHi; norm_num
  rw [hP30, hP10, hP6, hBot]
  exact mul_rearrange_cheb (2 ^ 15 * 3 ^ 5 * 5 ^ 2) (3 ^ 4 * 5 ^ 4) cHi
    (∏ i ∈ Finset.Icc 1 15, (15 * n + i))
    ((10 * n + 1) * (10 * n + 3) * (10 * n + 5) * (10 * n + 7) * (10 * n + 9))
    ((10 * n + 2) * (10 * n + 4) * (10 * n + 6) * (10 * n + 8))
    ((6 * n + 1) * (6 * n + 5))
    ((6 * n + 2) * (6 * n + 3) * (6 * n + 4) * (6 * n + 6))
    (topProd n) (30 * n)! (15 * n)! (10 * n)! (6 * n)! (n !) (n + 1) hC

private lemma topProd_le_botProd (n : ℕ) : topProd n ≤ botProd n := by
  unfold topProd botProd
  gcongr <;> omega

private lemma chebM_le_cHi_pow (n : ℕ) : chebM n ≤ cHi ^ n := by
  induction n with
  | zero => simp [chebM]
  | succ n ih =>
    have hbot : 0 < botProd n := by unfold botProd; positivity
    have hstep : chebM (n + 1) * botProd n ≤ cHi * chebM n * botProd n := by
      rw [chebM_step_eq]
      exact Nat.mul_le_mul_left _ (topProd_le_botProd n)
    have h1 : chebM (n + 1) ≤ cHi * chebM n := Nat.le_of_mul_le_mul_right hstep hbot
    calc chebM (n + 1) ≤ cHi * chebM n := h1
      _ ≤ cHi * cHi ^ n := Nat.mul_le_mul_left _ ih
      _ = cHi ^ (n + 1) := by ring

private lemma cLo_mul_le_chebM_succ (n : ℕ) (hn : 1 ≤ n) :
    cLo * chebM n ≤ chebM (n + 1) := by
  have hbot : 0 < botProd n := by unfold botProd; positivity
  have hmul : 5 ^ 8 * botProd n ≤ 6 ^ 8 * topProd n := by
    unfold topProd botProd
    have h1 : 5 * (30 * n + 6) ≤ 6 * (30 * n + 1) := by omega
    have h2 : 5 * (30 * n + 10) ≤ 6 * (30 * n + 7) := by omega
    have h3 : 5 * (30 * n + 12) ≤ 6 * (30 * n + 11) := by omega
    have h4 : 5 * (30 * n + 15) ≤ 6 * (30 * n + 13) := by omega
    have h5 : 5 * (30 * n + 18) ≤ 6 * (30 * n + 17) := by omega
    have h6 : 5 * (30 * n + 20) ≤ 6 * (30 * n + 19) := by omega
    have h7 : 5 * (30 * n + 24) ≤ 6 * (30 * n + 23) := by omega
    have h8 : 5 * (30 * n + 30) ≤ 6 * (30 * n + 29) := by omega
    calc 5 ^ 8 * ((30 * n + 6) * (30 * n + 10) * (30 * n + 12) * (30 * n + 15) *
            (30 * n + 18) * (30 * n + 20) * (30 * n + 24) * (30 * n + 30))
        = (5 * (30 * n + 6)) * (5 * (30 * n + 10)) * (5 * (30 * n + 12)) * (5 * (30 * n + 15)) *
          (5 * (30 * n + 18)) * (5 * (30 * n + 20)) * (5 * (30 * n + 24)) * (5 * (30 * n + 30)) := by ring
      _ ≤ (6 * (30 * n + 1)) * (6 * (30 * n + 7)) * (6 * (30 * n + 11)) * (6 * (30 * n + 13)) *
          (6 * (30 * n + 17)) * (6 * (30 * n + 19)) * (6 * (30 * n + 23)) * (6 * (30 * n + 29)) := by gcongr
      _ = 6 ^ 8 * ((30 * n + 1) * (30 * n + 7) * (30 * n + 11) * (30 * n + 13) *
          (30 * n + 17) * (30 * n + 19) * (30 * n + 23) * (30 * n + 29)) := by ring
  have hconst : cLo * 6 ^ 8 = cHi * 5 ^ 8 := by unfold cLo cHi; norm_num
  have hstep : cLo * chebM n * (6 ^ 8 * botProd n) ≤ chebM (n + 1) * (6 ^ 8 * botProd n) := by
    calc cLo * chebM n * (6 ^ 8 * botProd n)
        = (cLo * 6 ^ 8) * chebM n * botProd n := by ring
      _ = cHi * chebM n * (5 ^ 8 * botProd n) := by rw [hconst]; ring
      _ ≤ cHi * chebM n * (6 ^ 8 * topProd n) := Nat.mul_le_mul_left _ hmul
      _ = 6 ^ 8 * (cHi * chebM n * topProd n) := by ring
      _ = 6 ^ 8 * (chebM (n + 1) * botProd n) := by rw [chebM_step_eq]
      _ = chebM (n + 1) * (6 ^ 8 * botProd n) := by ring
  exact Nat.le_of_mul_le_mul_right hstep (by positivity)

private lemma cLo_pow_le_chebM (n : ℕ) (hn : 1 ≤ n) : cLo ^ (n - 1) ≤ chebM n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero]
      exact chebM_pos 1
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      calc cLo ^ (m + 1 + 1 - 1) = cLo * cLo ^ (m + 1 - 1) := by
            rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']
        _ ≤ cLo * chebM (m + 1) := Nat.mul_le_mul_left _ (ih hm)
        _ ≤ chebM (m + 1 + 1) := cLo_mul_le_chebM_succ (m + 1) hm

private lemma factorization_chebM_le (n p : ℕ) (hp : p.Prime) :
    (chebM n).factorization p ≤ Nat.log p (30 * n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul := chebM_mul_den n
  have hf := congrArg (fun x => x.factorization p) hmul
  rw [Nat.factorization_mul (chebM_pos n).ne' (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at hf
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_def _ hp] at hf
  set b := Nat.log p (30 * n) + 1
  have hb30 : Nat.log p (30 * n) < b := Nat.lt_succ_self _
  have hb15 : Nat.log p (15 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  have hb10 : Nat.log p (10 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  have hb6 : Nat.log p (6 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  have hb1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  rw [multiplicity_factorial hb30, multiplicity_factorial hb15, multiplicity_factorial hb10,
    multiplicity_factorial hb6, multiplicity_factorial hb1] at hf
  have hsum : ∑ i ∈ Finset.Ico 1 b, (30 * n / p ^ i + n / p ^ i) ≤
      ∑ i ∈ Finset.Ico 1 b, (15 * n / p ^ i + 10 * n / p ^ i + 6 * n / p ^ i + 1) := by
    refine Finset.sum_le_sum fun i _ => (f30_bounds n (p ^ i) (pow_pos hp.pos i)).2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum
  have hcard : b - 1 = Nat.log p (30 * n) := by omega
  rw [hcard] at hsum
  rw [Nat.factorization_def _ hp]
  omega

private lemma log_sub_log_le_factorization_chebM (n p : ℕ) (hp : p.Prime) :
    Nat.log p (30 * n) - Nat.log p (5 * n) ≤ (chebM n).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul := chebM_mul_den n
  have hf := congrArg (fun x => x.factorization p) hmul
  rw [Nat.factorization_mul (chebM_pos n).ne' (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at hf
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_def _ hp] at hf
  set b := Nat.log p (30 * n) + 1
  have hb30 : Nat.log p (30 * n) < b := Nat.lt_succ_self _
  have hb15 : Nat.log p (15 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  have hb10 : Nat.log p (10 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  have hb6 : Nat.log p (6 * n) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  have hb1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb30
  rw [multiplicity_factorial hb30, multiplicity_factorial hb15, multiplicity_factorial hb10,
    multiplicity_factorial hb6, multiplicity_factorial hb1] at hf
  set a := Nat.log p (5 * n) + 1
  have hsub : Finset.Ico a b ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico (by omega) le_rfl
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, (15 * n / p ^ i + 10 * n / p ^ i + 6 * n / p ^ i) +
      (Finset.Ico a b).card ≤ ∑ i ∈ Finset.Ico 1 b, (30 * n / p ^ i + n / p ^ i) := by
    have h1 : (Finset.Ico a b).card = ∑ i ∈ Finset.Ico 1 b, if i ∈ Finset.Ico a b then 1 else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with hia
    · have hi1 : a ≤ i := (Finset.mem_Ico.mp hia).1
      have hi2 : i < b := (Finset.mem_Ico.mp hia).2
      have h5 : 5 * n < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
      have h30 : p ^ i ≤ 30 * n := by
        by_cases hn0 : n = 0
        · simp [hn0, b] at hi2; omega
        · exact Nat.pow_le_of_le_log (by omega) (by omega)
      have heq := f30_eq_one n (p ^ i) h5 h30
      omega
    · exact le_trans (by omega) (f30_bounds n (p ^ i) (pow_pos hp.pos i)).1
  simp only [Finset.sum_add_distrib, Nat.card_Ico] at hsum_le
  have hcard : b - a = Nat.log p (30 * n) - Nat.log p (5 * n) := by omega
  rw [hcard] at hsum_le
  rw [Nat.factorization_def _ hp]
  omega

private lemma log_chebM_eq_sum (n : ℕ) :
    Real.log (chebM n) = ∑ p ∈ Nat.primesLE (30 * n), ((chebM n).factorization p : ℝ) * Real.log p := by
  have hpos : (chebM n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (chebM_pos n).ne'
  have hfac := Nat.prod_factorization_pow_eq_self (chebM_pos n).ne'
  have hsub : (chebM n).primeFactors ⊆ Nat.primesLE (30 * n) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hdvd : p ∣ (30 * n)! * n ! := by
      rw [← chebM_mul_den n]; exact dvd_mul_of_dvd_left hp.2.1 _
    have hle : p ≤ 30 * n := by
      rcases hp.1.dvd_mul.mp hdvd with h1 | h2
      · exact hp.1.dvd_factorial.mp h1
      · exact le_trans (hp.1.dvd_factorial.mp h2) (by omega)
    rw [Nat.mem_primesLE]
    exact ⟨hle, hp.1⟩
  have hlog : Real.log (chebM n) = ∑ p ∈ (chebM n).primeFactors, ((chebM n).factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp'.ne_zero)
  rw [hlog]
  refine Finset.sum_subset hsub fun p _ hpnot => ?_
  have h0 : (chebM n).factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hpnot
  simp [h0]

private lemma log_chebM_le_psi (n : ℕ) : Real.log (chebM n) ≤ Chebyshev.psi (30 * n) := by
  have hpsi := Chebyshev.psi_eq_sum_mul_log_prime (30 * n)
  rw [show ((30 * n : ℕ) : ℝ) = 30 * (n : ℝ) by push_cast; ring] at hpsi
  rw [log_chebM_eq_sum n, hpsi]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
  gcongr
  exact_mod_cast factorization_chebM_le n p hp'

private lemma psi_sub_psi_le_log_chebM (n : ℕ) :
    Chebyshev.psi (30 * n) - Chebyshev.psi (5 * n) ≤ Real.log (chebM n) := by
  have hpsi30 := Chebyshev.psi_eq_sum_mul_log_prime (30 * n)
  have hpsi5 := Chebyshev.psi_eq_sum_mul_log_prime (5 * n)
  rw [show ((30 * n : ℕ) : ℝ) = 30 * (n : ℝ) by push_cast; ring] at hpsi30
  rw [show ((5 * n : ℕ) : ℝ) = 5 * (n : ℝ) by push_cast; ring] at hpsi5
  rw [hpsi30, hpsi5, log_chebM_eq_sum n]
  have hsub : Nat.primesLE (5 * n) ⊆ Nat.primesLE (30 * n) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hpsi5_eq : ∑ p ∈ Nat.primesLE (5 * n), (Nat.log p (5 * n) : ℝ) * Real.log p =
      ∑ p ∈ Nat.primesLE (30 * n), (Nat.log p (5 * n) : ℝ) * Real.log p := by
    refine Finset.sum_subset hsub fun p hp hpnot => ?_
    rw [Nat.mem_primesLE] at hp hpnot
    have hgt : 5 * n < p := by by_contra h; exact hpnot ⟨by omega, hp.2⟩
    simp [Nat.log_eq_zero_iff.mpr (Or.inl hgt)]
  rw [hpsi5_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
  have hmono : Nat.log p (5 * n) ≤ Nat.log p (30 * n) := Nat.log_mono_right (by omega)
  rw [← sub_mul]
  gcongr
  have h1 := log_sub_log_le_factorization_chebM n p hp'
  have h2 : ((Nat.log p (30 * n) - Nat.log p (5 * n) : ℕ) : ℝ) ≤ ((chebM n).factorization p : ℝ) :=
    by exact_mod_cast h1
  rwa [Nat.cast_sub hmono] at h2

private lemma log_cHi_le : Real.log (cHi : ℝ) ≤ 40 * Real.log 2 := by
  have h1 : (cHi : ℝ) ≤ (2 : ℝ) ^ 40 := by unfold cHi; norm_num
  calc Real.log (cHi : ℝ) ≤ Real.log ((2 : ℝ) ^ 40) := Real.log_le_log (by unfold cHi; norm_num) h1
    _ = 40 * Real.log 2 := by rw [Real.log_pow]; norm_num

private lemma log_cLo_ge : (113 : ℝ) / 3 * Real.log 2 ≤ Real.log (cLo : ℝ) := by
  have h1 : (2 : ℝ) ^ 113 ≤ (cLo : ℝ) ^ 3 := by unfold cLo; norm_num
  have h2 : Real.log ((2 : ℝ) ^ 113) ≤ Real.log ((cLo : ℝ) ^ 3) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  norm_num at h2
  linarith

private lemma psi_upper_linear (m : ℕ) :
    Chebyshev.psi m ≤ (161 : ℝ) / 100 * Real.log 2 * m + 50000 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hm : m < 6000
    · have h1 := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (Nat.cast_nonneg m)
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4, Real.log_pow]
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num; linarith
      have hm' : (m : ℝ) ≤ 6000 := by exact_mod_cast le_of_lt hm
      nlinarith
    · push Not at hm
      set n := m / 30 + 1
      have h30n : m ≤ 30 * n := by omega
      have h5n_lt : 5 * n < m := by omega
      have hpsi_mono : Chebyshev.psi m ≤ Chebyshev.psi (30 * n) := by
        have := Chebyshev.psi_mono (show (m : ℝ) ≤ (30 * n : ℕ) by exact_mod_cast h30n)
        simpa using this
      have hsub := psi_sub_psi_le_log_chebM n
      have hlogM : Real.log (chebM n) ≤ 40 * Real.log 2 * n := by
        have hMle : (chebM n : ℝ) ≤ (cHi : ℝ) ^ n := by exact_mod_cast chebM_le_cHi_pow n
        have hpos : (0 : ℝ) < chebM n := by exact_mod_cast chebM_pos n
        calc Real.log (chebM n) ≤ Real.log ((cHi : ℝ) ^ n) := Real.log_le_log hpos hMle
          _ = n * Real.log (cHi : ℝ) := by rw [Real.log_pow]
          _ ≤ n * (40 * Real.log 2) := by gcongr; exact log_cHi_le
          _ = 40 * Real.log 2 * n := by ring
      have hih := ih (5 * n) h5n_lt
      have hn_le : (n : ℝ) ≤ (m : ℝ) / 30 + 1 := by
        have h' : ((m / 30 : ℕ) : ℝ) * 30 ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m 30
        have hcast : (n : ℝ) = ((m / 30 : ℕ) : ℝ) + 1 := by simp [n]
        linarith
      have hm_ge : (6000 : ℝ) ≤ m := by exact_mod_cast hm
      have h5n_cast : (5 * (n : ℝ)) = ((5 * n : ℕ) : ℝ) := by push_cast; ring
      have h30n_cast : (30 * (n : ℝ)) = ((30 * n : ℕ) : ℝ) := by push_cast; ring
      rw [← h5n_cast] at hih
      nlinarith

private lemma psi_lower_linear (m : ℕ) :
    (113 : ℝ) / 90 * Real.log 2 * m - 100 * Real.log 2 ≤ Chebyshev.psi m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hm : m < 60
  · have hnn := Chebyshev.psi_nonneg (m : ℝ)
    have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast le_of_lt hm
    nlinarith
  · push Not at hm
    set n := m / 30
    have hn1 : 1 ≤ n := by omega
    have h30n : 30 * n ≤ m := Nat.mul_div_le m 30
    have hpsi_mono : Chebyshev.psi (30 * n) ≤ Chebyshev.psi m := by
      have := Chebyshev.psi_mono (show ((30 * n : ℕ) : ℝ) ≤ m by exact_mod_cast h30n)
      simpa using this
    have hlogM := log_chebM_le_psi n
    have hMge : (cLo : ℝ) ^ (n - 1) ≤ chebM n := by exact_mod_cast cLo_pow_le_chebM n hn1
    have hlog_ge : ((n - 1 : ℕ) : ℝ) * ((113 : ℝ) / 3 * Real.log 2) ≤ Real.log (chebM n) := by
      calc ((n - 1 : ℕ) : ℝ) * ((113 : ℝ) / 3 * Real.log 2)
          ≤ ((n - 1 : ℕ) : ℝ) * Real.log (cLo : ℝ) := by gcongr; exact log_cLo_ge
        _ = Real.log ((cLo : ℝ) ^ (n - 1)) := by rw [Real.log_pow]
        _ ≤ Real.log (chebM n) := Real.log_le_log (by unfold cLo; positivity) hMge
    have hn_ge : (m : ℝ) / 30 - 1 ≤ n := by
      have : m < 30 * (n + 1) := by omega
      have h' : (m : ℝ) ≤ 30 * ((n : ℝ) + 1) := by exact_mod_cast le_of_lt this
      linarith
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn1
    rw [hsub1] at hlog_ge
    nlinarith

private lemma exists_prime_between_three_halves_and_two (p : ℕ) (_hp : p.Prime)
    (hp_large : 10 ^ 16 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ 3 * p < 2 * q ∧ q < 2 * p := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
    linarith
  have h2p_ge1 : (1 : ℝ) ≤ (2 * p : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * p)
  have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h2p_ge1
  have hpsi_sub_theta : Chebyshev.psi (2 * p : ℕ) - Chebyshev.theta (2 * p : ℕ) ≤
      2 * Real.sqrt (2 * p : ℕ) * Real.log (2 * p : ℕ) := by
    exact le_trans (le_abs_self _) habs
  have hlo := psi_lower_linear (2 * p)
  have hhi := psi_upper_linear (3 * p / 2)
  have htheta_le : Chebyshev.theta (3 * p / 2 : ℕ) ≤ Chebyshev.psi (3 * p / 2 : ℕ) :=
    Chebyshev.theta_le_psi _
  -- Bound 2 * sqrt(2p) * log(2p) using y = sqrt(sqrt(2p))
  set x : ℝ := ((2 * p : ℕ) : ℝ)
  have hx_eq : x = 2 * (p : ℝ) := by simp [x]
  have hp_real : (10 ^ 16 : ℝ) ≤ (p : ℝ) := by
    have h : ((10 ^ 16 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
    norm_num at h ⊢
    exact h
  have hx_ge : (2 : ℝ) * 10 ^ 16 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy4 : y ^ 4 = x := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hy2]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlogx : Real.log x ≤ 4 * y := by
    have h1 := Real.log_le_sub_one_of_pos hy_pos
    rw [← hy4, Real.log_pow]
    norm_num
    linarith
  have hy_ge : (10000 : ℝ) ≤ y := by
    by_contra hlt
    push Not at hlt
    have h2 : y ^ 2 < 10000 ^ 2 := by nlinarith
    have h4 : y ^ 4 < 10000 ^ 4 := by nlinarith [sq_nonneg y]
    linarith
  have herr : 2 * Real.sqrt x * Real.log x ≤ (8 : ℝ) / 10000 * x := by
    have h1 : 2 * Real.sqrt x * Real.log x ≤ 2 * y ^ 2 * (4 * y) := by
      rw [hy2]; gcongr
    have h2 : 8 * y ^ 3 * 10000 ≤ 8 * y ^ 4 := by nlinarith [pow_pos hy_pos 3]
    rw [hy4] at h2
    linarith
  have h3p2_le : ((3 * p / 2 : ℕ) : ℝ) ≤ 3 * (p : ℝ) / 2 := by
    have : 2 * (3 * p / 2) ≤ 3 * p := Nat.mul_div_le (3 * p) 2
    have h' : (2 : ℝ) * ((3 * p / 2 : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast this
    linarith
  have htheta_gt : Chebyshev.theta (3 * p / 2 : ℕ) < Chebyshev.theta (2 * p : ℕ) := by
    have hhi' : Chebyshev.psi (3 * p / 2 : ℕ) ≤
        (161 : ℝ) / 100 * Real.log 2 * (3 / 4 * x) + 50000 := by
      have h34 : ((3 * p / 2 : ℕ) : ℝ) ≤ 3 / 4 * x := by linarith
      have hmono_r : (161 : ℝ) / 100 * Real.log 2 * ((3 * p / 2 : ℕ) : ℝ) ≤
          (161 : ℝ) / 100 * Real.log 2 * (3 / 4 * x) := by gcongr
      linarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hgap : (173 : ℝ) / 7200 * x ≤ (173 : ℝ) / 3600 * Real.log 2 * x := by nlinarith
    linarith
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log] at htheta_gt
  by_contra hnone
  push Not at hnone
  have hsub : Nat.primesLE (2 * p) ⊆ Nat.primesLE (3 * p / 2) := by
    intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    refine ⟨?_, hq.2⟩
    by_contra hgt
    push Not at hgt
    have h3p : 3 * p < 2 * q := by omega
    have hq_ge : 2 * p ≤ q := hnone q hq.2 h3p
    have hq_eq : q = 2 * p := by omega
    have h2dvd : 2 ∣ q := ⟨p, hq_eq⟩
    have h2eq : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.2).mp h2dvd
    omega
  have hle : ∑ q ∈ Nat.primesLE (2 * p), Real.log q ≤ ∑ q ∈ Nat.primesLE (3 * p / 2), Real.log q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_le)
  linarith

private lemma balakram_dvd (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h1 : 3 * p < 2 * q) (h2 : q < 2 * p) :
    let n := p * q - 1
    (n + 1)! ^ 2 ∣ (2 * n)! := by
  intro n
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpq_pos : 1 ≤ p * q := by nlinarith
  have hn1 : n + 1 = p * q := Nat.sub_add_cancel hpq_pos
  have hne : p ≠ q := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_dvd : p ^ 2 ∣ (2 * n).choose n := by
    rw [multiplicity_dvd_iff_le (Nat.choose_ne_zero (by omega))]
    set b := max 3 (Nat.log p (2 * n) + 1)
    have hb : Nat.log p (n + n) < b := by rw [← two_mul]; omega
    rw [two_mul, multiplicity_choose' hb]
    have hsub : ({1, 2} : Finset ℕ) ⊆ (Finset.Ico 1 b).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      rcases hi with rfl | rfl
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hmod : n % p = p - 1 := by
          have : n = p * (q - 1) + (p - 1) := by
            dsimp only [n]; zify [hpq_pos, show 1 ≤ q by omega, show 1 ≤ p by omega]; ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [pow_one, hmod]; omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hlt2 : p * q - 1 < 2 * p ^ 2 := by nlinarith
        have hge1 : p ^ 2 ≤ p * q - 1 := by nlinarith
        have hmod : n % p ^ 2 = p * q - 1 - p ^ 2 := by
          have : n = p ^ 2 * 1 + (p * q - 1 - p ^ 2) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : 3 * p ^ 2 + 2 ≤ 2 * (p * q) := by nlinarith
        omega
    calc 2 = ({1, 2} : Finset ℕ).card := by decide
      _ ≤ _ := Finset.card_le_card hsub
  have hq_dvd : q ^ 2 ∣ (2 * n).choose n := by
    rw [multiplicity_dvd_iff_le (Nat.choose_ne_zero (by omega))]
    set b := max 3 (Nat.log q (2 * n) + 1)
    have hb : Nat.log q (n + n) < b := by rw [← two_mul]; omega
    rw [two_mul, multiplicity_choose' hb]
    have hsub : ({1, 2} : Finset ℕ) ⊆ (Finset.Ico 1 b).filter (fun i => q ^ i ≤ n % q ^ i + n % q ^ i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      rcases hi with rfl | rfl
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hmod : n % q = q - 1 := by
          have : n = q * (p - 1) + (q - 1) := by
            dsimp only [n]; zify [hpq_pos, show 1 ≤ q by omega, show 1 ≤ p by omega]; ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [pow_one, hmod]; omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hlt : n < q ^ 2 := by nlinarith
        rw [Nat.mod_eq_of_lt hlt]
        have : q ^ 2 + 2 ≤ 2 * (p * q) := by nlinarith
        omega
    calc 2 = ({1, 2} : Finset ℕ).card := by decide
      _ ≤ _ := Finset.card_le_card hsub
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow 2 2
  have hpq_dvd : (p * q) ^ 2 ∣ (2 * n).choose n := by
    rw [mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  rcases hpq_dvd with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hch
  calc (2 * n)! = (2 * n).choose n * n ! * n ! := hch.symm
    _ = ((p * q) ^ 2 * c) * n ! * n ! := by rw [hc]
    _ = ((n + 1) * n !) ^ 2 * c := by rw [hn1]; ring
    _ = (n + 1)! ^ 2 * c := by rw [Nat.factorial_succ]

theorem erdos_727.variants.k_1 :
    letI k := 1
    Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (10 ^ 16) (N + 2))
  have hp_large : 10 ^ 16 ≤ p := le_trans (le_max_left _ _) hp_ge
  obtain ⟨q, hq, h1, h2⟩ := exists_prime_between_three_halves_and_two p hp hp_large
  refine ⟨p * q - 1, balakram_dvd p q hp hq h1 h2, ?_⟩
  have hN : N + 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
  omega

end Erdos727
