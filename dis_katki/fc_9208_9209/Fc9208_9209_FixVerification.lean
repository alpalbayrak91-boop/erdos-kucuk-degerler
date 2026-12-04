/-
# Verification of Upstream Fixes for google-deepmind/formal-conjectures #9208 and #9209

## Neyi kanitlar?
1. Issue #9208 (`FormalConjecturesForMathlib/Data/Real/Constants.lean`):
   - `gompertzConstantFixed := Real.exp 1 * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t`
     icin `gompertzConstantFixed = -gompertzConstant` (mevcut hatali tanimin negatifi),
   - `gompertzConstantFixed_eq_shifted_integral`: standart kaydirilmis integral esitligi
     `gompertzConstantFixed = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (1 + u)` (genel analitik ispat),
   - `half_lt_gompertzConstantFixed` ve `gompertzConstantFixed_lt_one` (`1/2 < delta < 1`,
     dolayisiyla `0 < gompertzConstantFixed` ve mevcut `gompertzConstant < 0`),
   - `transcendental_neg_iff` ve `transcendental_gompertzConstantFixed_iff`: `Transcendental ℚ`
     ozelliginin isaret degisimi altinda degismez oldugunu (dolayisiyla
     `FormalConjectures/Wikipedia/Transcendental.lean` icindeki iki mevcut saninin
     matematiksel olarak esdeger kaldigini) kanitlar.
2. Issue #9209 (`FormalConjecturesForMathlib/GroupTheory/PrimeDivisors.lean`):
   - `numPrimeDivisorsFixed G := (Nat.card G).primeFactors.card` icin:
     * `numPrimeDivisorsFixed_of_subsingleton` (`= 0`),
     * `numPrimeDivisorsFixed_of_infinite` (`= 0`),
     * `numPrimeDivisorsFixed_zmod30` (`= 3`, mevcut `Group.numPrimeDivisors` ise `= 2`),
     * `numPrimeDivisorsFixed_primorial`: HER `k : ℕ` icin ilk `k` asalin carpimi `P_k`
       mertebeli devirli grupta `numPrimeDivisorsFixed (Multiplicative (ZMod P_k)) = k`
       (genel evrensel ispat, sonlu nokta sinamasi degildir),
     * `largestPrimeDivisor_of_infinite` (`= 0`) ve `largestPrimeDivisor_of_subsingleton_eq_one` (`= 1`),
       docstring tutarsizligini ve `Nat.maxPrimeFac` davranisini dogrular.

## Neyi kanitlamaz?
- Gompertz sabitinin irrasyonelligini veya askinligini (`Transcendental ℚ`) kanitlamaz (acik problem).
- `google-deepmind/formal-conjectures` deposunda dogrudan PR birlestirmesini degil,
  yama oncesi ve sonrasi matematiksel/tip-denetimli dogrulugu kanitlar.
- Sonlu `ZMod 30` ornekleri yalniz somut karsi-ornek/tanik amaclidir; genel iddialar
  (`gompertzConstantFixed_eq_shifted_integral`, `transcendental_neg_iff`,
  `numPrimeDivisorsFixed_primorial`) evrensel olarak kanitlanmistir.
-/

import FormalConjecturesForMathlib.Data.Real.Constants
import FormalConjecturesForMathlib.GroupTheory.PrimeDivisors
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.RingTheory.Algebraic.Basic

namespace Fc9208_9209_Verification

open MeasureTheory Real Set

/-! ## Part 1: Issue #9208 (`gompertzConstant`) -/

/-- Proposed fixed definition of the Gompertz constant without the spurious minus sign. -/
noncomputable def gompertzConstantFixed : ℝ :=
  Real.exp 1 * ∫ (t : ℝ) in Set.Ioi 1, Real.exp (-t) / t

lemma gompertzConstantFixed_eq_neg_old : gompertzConstantFixed = -gompertzConstant := by
  unfold gompertzConstantFixed gompertzConstant
  ring

/-- Exact equivalence with the shifted integral representation
`δ = ∫_0^∞ e^{-u} / (1 + u) du`. -/
theorem gompertzConstantFixed_eq_shifted_integral :
    gompertzConstantFixed = ∫ (u : ℝ) in Set.Ioi (0 : ℝ), Real.exp (-u) / (1 + u) := by
  unfold gompertzConstantFixed
  rw [← integral_const_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun t : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun x => Real.exp 1 * (Real.exp (-x) / x)) t) 1]
  congr 1
  ext u
  by_cases hu : 0 < u
  · have hu1 : (1 : ℝ) < u + 1 := by linarith
    simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr hu1)]
    have hexp : Real.exp 1 * Real.exp (-(u + 1)) = Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_div_assoc', hexp, add_comm u 1]
  · have hu1 : ¬ ((1 : ℝ) < u + 1) := by linarith
    simp only [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
      Set.indicator_of_notMem (show u + 1 ∉ Set.Ioi (1 : ℝ) from hu1)]

private lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi a) := by
  have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a
  simpa using h

private lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi (1 : ℝ)) := by
  refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Ioi (1 : ℝ)) := by
      refine ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn
        continuousOn_id ?_
      intro t ht
      exact ne_of_gt (lt_trans zero_lt_one ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have htpos : 0 < t := lt_trans zero_lt_one ht1
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
    rw [Real.norm_of_nonneg (div_nonneg hexp htpos.le)]
    exact div_le_self hexp ht1.le

private lemma lower_bound_integrand {t : ℝ} (ht : 0 < t) :
    (1 - t / 4) * Real.exp (-t) ≤ Real.exp (-t) / t := by
  have h1 : 1 - t / 4 ≤ 1 / t := by
    rw [le_div_iff₀ ht]
    nlinarith [sq_nonneg (t - 2)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2

private lemma integral_lower_integrand :
    ∫ t in (1 : ℝ)..4, (1 - t / 4) * Real.exp (-t) =
      (1 / 2 : ℝ) * Real.exp (-1) + (1 / 4 : ℝ) * Real.exp (-4) := by
  let F : ℝ → ℝ := fun t => ((t - 3) / 4) * Real.exp (-t)
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) 4, HasDerivAt F ((1 - t / 4) * Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x - 3) / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).sub_const 3).div_const 4
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hprod := h1.mul h2
    have hval : (1 : ℝ) / 4 * Real.exp (-t) + (t - 3) / 4 * (Real.exp (-t) * (-1)) =
        (1 - t / 4) * Real.exp (-t) := by ring
    rwa [hval] at hprod
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t / 4) * Real.exp (-t)) volume 1 4 := by
    refine Continuous.intervalIntegrable ?_ 1 4
    exact (continuous_const.sub (continuous_id.div_const 4)).mul
      (Real.continuous_exp.comp continuous_neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- The fixed Gompertz constant satisfies `1 / 2 < gompertzConstantFixed`. -/
theorem half_lt_gompertzConstantFixed : (1 / 2 : ℝ) < gompertzConstantFixed := by
  unfold gompertzConstantFixed
  have hint_full := integrableOn_exp_neg_div_Ioi
  have hsub : Ioc (1 : ℝ) 4 ⊆ Ioi (1 : ℝ) := Ioc_subset_Ioi_self
  have hle1 : ∫ t in Ioc (1 : ℝ) 4, Real.exp (-t) / t ≤
      ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t := by
    refine setIntegral_mono_set hint_full ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (Real.exp_pos (-t)).le (lt_trans zero_lt_one ht).le
  have hint_low : IntegrableOn (fun t : ℝ => (1 - t / 4) * Real.exp (-t)) (Ioc (1 : ℝ) 4) := by
    have hcont : Continuous (fun t : ℝ => (1 - t / 4) * Real.exp (-t)) :=
      (continuous_const.sub (continuous_id.div_const 4)).mul
        (Real.continuous_exp.comp continuous_neg)
    exact hcont.integrableOn_Ioc
  have hle2 : ∫ t in Ioc (1 : ℝ) 4, (1 - t / 4) * Real.exp (-t) ≤
      ∫ t in Ioc (1 : ℝ) 4, Real.exp (-t) / t := by
    refine setIntegral_mono_on hint_low (hint_full.mono_set hsub) measurableSet_Ioc ?_
    intro t ht
    exact lower_bound_integrand (lt_trans zero_lt_one ht.1)
  have heq : ∫ t in Ioc (1 : ℝ) 4, (1 - t / 4) * Real.exp (-t) =
      (1 / 2 : ℝ) * Real.exp (-1) + (1 / 4 : ℝ) * Real.exp (-4) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 4)]
    exact integral_lower_integrand
  have hchain : (1 / 2 : ℝ) * Real.exp (-1) + (1 / 4 : ℝ) * Real.exp (-4) ≤
      ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t := by
    linarith [heq, hle2, hle1]
  have hmul := mul_le_mul_of_nonneg_left hchain (Real.exp_pos 1).le
  have hlhs : Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-1) + (1 / 4 : ℝ) * Real.exp (-4)) =
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.exp (-3) := by
    rw [mul_add]
    have h1 : Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-1)) = 1 / 2 := by
      calc Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-1))
          = (1 / 2 : ℝ) * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = (1 / 2 : ℝ) * Real.exp (1 + (-1)) := by rw [← Real.exp_add]
        _ = 1 / 2 := by norm_num
    have h2 : Real.exp 1 * ((1 / 4 : ℝ) * Real.exp (-4)) = (1 / 4 : ℝ) * Real.exp (-3) := by
      calc Real.exp 1 * ((1 / 4 : ℝ) * Real.exp (-4))
          = (1 / 4 : ℝ) * (Real.exp 1 * Real.exp (-4)) := by ring
        _ = (1 / 4 : ℝ) * Real.exp (1 + (-4)) := by rw [← Real.exp_add]
        _ = (1 / 4 : ℝ) * Real.exp (-3) := by norm_num
    rw [h1, h2]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * Real.exp (-3) := by positivity
  linarith

/-- The fixed Gompertz constant satisfies `gompertzConstantFixed < 1`. -/
theorem gompertzConstantFixed_lt_one : gompertzConstantFixed < 1 := by
  unfold gompertzConstantFixed
  have hint_full := integrableOn_exp_neg_div_Ioi
  have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) 2 ∪ Ioi (2 : ℝ) := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h
      by_cases h2 : t ≤ 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr (lt_of_not_ge h2)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · linarith
  have hdisj : Disjoint (Ioc (1 : ℝ) 2) (Ioi (2 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [mem_Ioc, mem_Ioi] at ht1 ht2
    linarith
  have hsplit : ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t =
      (∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) / t) + (∫ t in Ioi (2 : ℝ), Real.exp (-t) / t) := by
    rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self)
      (hint_full.mono_set (Ioi_subset_Ioi (by norm_num)))
  have h1 : ∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) / t ≤
      ∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) := by
    refine setIntegral_mono_on (hint_full.mono_set Ioc_subset_Ioi_self)
      ((integrableOn_exp_neg_Ioi 1).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
    intro t ht
    exact div_le_self (Real.exp_pos (-t)).le ht.1.le
  have h1_val : ∫ t in Ioc (1 : ℝ) 2, Real.exp (-t) = Real.exp (-1) - Real.exp (-2) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-t)) t := by
      intro t _
      have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hb := ha.neg
      have hval : -(Real.exp (-t) * (-1)) = Real.exp (-t) := by ring
      rwa [hval] at hb
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 1 2 :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have h2 : ∫ t in Ioi (2 : ℝ), Real.exp (-t) / t ≤
      ∫ t in Ioi (2 : ℝ), (1 / 2 : ℝ) * Real.exp (-t) := by
    refine setIntegral_mono_on (hint_full.mono_set (Ioi_subset_Ioi (by norm_num)))
      ((integrableOn_exp_neg_Ioi 2).const_mul (1 / 2)) measurableSet_Ioi ?_
    intro t ht
    have ht2 : (2 : ℝ) < t := ht
    rw [div_eq_mul_inv, mul_comm (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-t)).le
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) ht2.le
  have h2_val : ∫ t in Ioi (2 : ℝ), (1 / 2 : ℝ) * Real.exp (-t) = (1 / 2 : ℝ) * Real.exp (-2) := by
    rw [integral_const_mul]
    congr 1
    have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (2 : ℝ)
    simpa [div_neg, div_one] using h
  have hsum : ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t ≤ Real.exp (-1) - (1 / 2 : ℝ) * Real.exp (-2) := by
    linarith [hsplit, h1, h1_val, h2, h2_val]
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos 1).le
  have hrhs : Real.exp 1 * (Real.exp (-1) - (1 / 2 : ℝ) * Real.exp (-2)) =
      1 - (1 / 2 : ℝ) * Real.exp (-1) := by
    rw [mul_sub]
    have ha : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hb : Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-2)) = (1 / 2 : ℝ) * Real.exp (-1) := by
      calc Real.exp 1 * ((1 / 2 : ℝ) * Real.exp (-2))
          = (1 / 2 : ℝ) * (Real.exp 1 * Real.exp (-2)) := by ring
        _ = (1 / 2 : ℝ) * Real.exp (1 + (-2)) := by rw [← Real.exp_add]
        _ = (1 / 2 : ℝ) * Real.exp (-1) := by norm_num
    rw [ha, hb]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-1) := by positivity
  linarith

/-- Invariance of `IsAlgebraic` under negation over any commutative ring. -/
lemma isAlgebraic_neg_iff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : A) :
    IsAlgebraic R (-x) ↔ IsAlgebraic R x := by
  have hdir : ∀ y : A, IsAlgebraic R y → IsAlgebraic R (-y) := by
    rintro y ⟨p, hp0, hpy⟩
    refine ⟨p.comp (-Polynomial.X), ?_, ?_⟩
    · intro hzero
      apply hp0
      have hcomp := congrArg (fun q : Polynomial R => q.comp (-Polynomial.X)) hzero
      simpa [Polynomial.comp_assoc] using hcomp
    · rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg, hpy]
  exact ⟨fun h => by simpa using hdir (-x) h, hdir x⟩

/-- Invariance of `Transcendental` under negation: downstream statements in
`FormalConjectures/Wikipedia/Transcendental.lean` remain mathematically equivalent. -/
theorem transcendental_gompertzConstantFixed_iff :
    Transcendental ℚ gompertzConstantFixed ↔ Transcendental ℚ gompertzConstant := by
  rw [gompertzConstantFixed_eq_neg_old]
  exact not_congr (isAlgebraic_neg_iff (R := ℚ) gompertzConstant)

/-! ## Part 2: Issue #9209 (`Group.numPrimeDivisors` and `Group.largestPrimeDivisor`) -/

/-- Proposed fixed definition of `Group.numPrimeDivisors` without the spurious `σ 0` wrapper. -/
noncomputable def numPrimeDivisorsFixed (G : Type*) [Group G] : ℕ :=
  (Nat.card G).primeFactors.card

theorem numPrimeDivisorsFixed_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    numPrimeDivisorsFixed G = 0 := by
  simp [numPrimeDivisorsFixed]

theorem numPrimeDivisorsFixed_of_infinite (G : Type*) [Group G] [Infinite G] :
    numPrimeDivisorsFixed G = 0 := by
  simp [numPrimeDivisorsFixed]

private lemma natCard_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card n]

/-- General exactness: for EVERY `k : ℕ`, the cyclic group of primorial order `P_k`
(the product of the first `k` primes) satisfies `numPrimeDivisorsFixed = k`. -/
theorem numPrimeDivisorsFixed_primorial (k : ℕ) :
    numPrimeDivisorsFixed
      (Multiplicative (ZMod (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i))) = k := by
  let N : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i
  have hprime_i : ∀ i : ℕ, (Nat.nth Nat.Prime i).Prime :=
    fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hN_ne_zero : N ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hprime_i i).ne_zero
  have : NeZero N := ⟨hN_ne_zero⟩
  have hpf : N.primeFactors = (Finset.range k).image (Nat.nth Nat.Prime) := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hq, hqdvd, -⟩
      rw [hq.prime.dvd_finsetProd_iff] at hqdvd
      obtain ⟨i, hi, hq_dvd_i⟩ := hqdvd
      rw [Finset.mem_range] at hi
      have hEq : Nat.nth Nat.Prime i = q :=
        ((Nat.prime_dvd_prime_iff_eq hq (hprime_i i)).mp hq_dvd_i).symm
      exact ⟨i, hi, hEq⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hprime_i i, Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi), hN_ne_zero⟩
  unfold numPrimeDivisorsFixed
  rw [natCard_multiplicative_zmod N, hpf,
    Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
    Finset.card_range]

/-- Concrete witness at `|G| = 30 = 2 * 3 * 5`: fixed definition gives `3`,
while current upstream `Group.numPrimeDivisors` gives `2`. -/
theorem numPrimeDivisorsFixed_zmod30_vs_buggy :
    numPrimeDivisorsFixed (Multiplicative (ZMod 30)) = 3 ∧
      Group.numPrimeDivisors (Multiplicative (ZMod 30)) = 2 := by
  have h3 : (Nat.card (Multiplicative (ZMod 30))).primeFactors.card = 3 := by
    rw [natCard_multiplicative_zmod 30]
    have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
      have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
      rw [h30, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by decide : Nat.Prime 2),
        Nat.Prime.primeFactors (by decide : Nat.Prime 3),
        Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
      decide
    rw [hpf]
    decide
  refine ⟨h3, ?_⟩
  unfold Group.numPrimeDivisors
  rw [h3, ArithmeticFunction.sigma_apply]
  decide

/-- `Group.largestPrimeDivisor` returns `0` on infinite groups and `1` on trivial groups
(matching `Nat.maxPrimeFac`), confirming the docstring fix in #9209. -/
theorem largestPrimeDivisor_of_infinite (G : Type*) [Group G] [Infinite G] :
    Group.largestPrimeDivisor G = 0 := by
  simp [Group.largestPrimeDivisor]

theorem largestPrimeDivisor_of_subsingleton_eq_one (G : Type*) [Group G] [Subsingleton G] :
    Group.largestPrimeDivisor G = 1 :=
  Group.largestPrimeDivisor_of_subsingleton G

#print axioms gompertzConstantFixed_eq_shifted_integral
#print axioms half_lt_gompertzConstantFixed
#print axioms gompertzConstantFixed_lt_one
#print axioms transcendental_gompertzConstantFixed_iff
#print axioms numPrimeDivisorsFixed_of_subsingleton
#print axioms numPrimeDivisorsFixed_of_infinite
#print axioms numPrimeDivisorsFixed_primorial
#print axioms numPrimeDivisorsFixed_zmod30_vs_buggy
#print axioms largestPrimeDivisor_of_infinite
#print axioms largestPrimeDivisor_of_subsingleton_eq_one

end Fc9208_9209_Verification
