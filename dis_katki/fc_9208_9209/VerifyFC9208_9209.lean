import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Cardinal.Finite
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac

/-!
# Machine-Verified Proof Suite for formal-conjectures Issues #9208 and #9209

## What this file proves
1. For Issue #9208 (`FormalConjecturesForMathlib/Data/Real/Constants.lean`),
   using the patched definition `gompertzConstantPatched := exp 1 * ∫ t in Set.Ioi 1, exp (-t) / t`:
   - `integrableOn_exp_neg_div_Ioi`: Bochner integrability of `t ↦ exp (-t) / t` on `(1, ∞)`.
   - `half_lt_gompertzConstant`: `1 / 2 < gompertzConstantPatched` (exact antiderivative on `[1, 4]`).
   - `gompertzConstant_pos`: `0 < gompertzConstantPatched`.
   - `gompertzConstant_lt_one`: `gompertzConstantPatched < 1` (interval split `(1, 2] ∪ (2, ∞)`).
   - `gompertzConstant_mem_Ioo`: `gompertzConstantPatched ∈ Set.Ioo (1 / 2) 1`.
   - `transcendental_neg_iff`: `Transcendental ℚ (-x) ↔ Transcendental ℚ x`, proving that
     `FormalConjectures/Wikipedia/Transcendental.lean` statements are invariant under the sign fix.
2. For Issue #9209 (`FormalConjecturesForMathlib/GroupTheory/PrimeDivisors.lean`),
   using the patched definitions `numPrimeDivisorsPatched G := (Nat.card G).primeFactors.card`
   and `largestPrimeDivisorPatched G := (Nat.card G).maxPrimeFac`:
   - `numPrimeDivisors_of_subsingleton_patched` (`= 0`) and `numPrimeDivisors_of_infinite_patched` (`= 0`).
   - `numPrimeDivisors_zmod30_eq_three` (`= 3`, finite arithmetic helper uses `decide` on primes 2, 3, 5).
   - `numPrimeDivisors_primorial_eq_k`: universal proof for ALL `k : ℕ` (no `decide`) that the
     cyclic group of order `∏ i < k, p_i` has `numPrimeDivisorsPatched = k`.
   - `largestPrimeDivisor_of_subsingleton_patched` (`= 1`), `largestPrimeDivisor_of_infinite_patched` (`= 0`),
     and `largestPrimeDivisor_zmod30_eq_five` (`= 5`).

## What this file does NOT prove
- Does NOT prove irrationality or transcendence of the Gompertz constant.
- Does NOT directly modify upstream `google-deepmind/formal-conjectures` `main`; it certifies
  the exact patched definitions from `0001-fix-9208-gompertz-constant-sign.patch` and
  `0002-fix-9209-group-prime-divisors.patch`.
- Finite primality/set checks inside `numPrimeDivisors_zmod30_eq_three` and
  `largestPrimeDivisor_zmod30_eq_five` use `decide`; all general theorems (`half_lt_gompertzConstant`,
  `gompertzConstant_lt_one`, `transcendental_neg_iff`, `numPrimeDivisors_primorial_eq_k`) use zero `decide`.
-/

namespace VerifyFC9208_9209

open MeasureTheory Real Set

/-- Patched definition of `gompertzConstant` for #9208. -/
noncomputable def gompertzConstantPatched : ℝ :=
  Real.exp 1 * ∫ (t : ℝ) in Set.Ioi 1, Real.exp (-t) / t

/-- Patched definition of `Group.numPrimeDivisors` for #9209. -/
noncomputable def numPrimeDivisorsPatched (G : Type*) [Group G] : ℕ :=
  (Nat.card G).primeFactors.card

/-- Definition of `Group.largestPrimeDivisor` (docstring aligned in #9209). -/
noncomputable def largestPrimeDivisorPatched (G : Type*) [Group G] : ℕ :=
  (Nat.card G).maxPrimeFac

/-! ### Part 1: Verification of #9208 (`gompertzConstant`) -/

lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi a) := by
  have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a
  simpa using h

theorem integrableOn_exp_neg_div_Ioi :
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
    have hprod : HasDerivAt (fun x : ℝ => ((x - 3) / 4) * Real.exp (-x))
        ((1 / 4) * Real.exp (-t) + ((t - 3) / 4) * (Real.exp (-t) * (-1))) t :=
      h1.mul h2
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

theorem half_lt_gompertzConstant : (1 / 2 : ℝ) < gompertzConstantPatched := by
  unfold gompertzConstantPatched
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

theorem gompertzConstant_pos : 0 < gompertzConstantPatched := by
  linarith [half_lt_gompertzConstant]

theorem gompertzConstant_lt_one : gompertzConstantPatched < 1 := by
  unfold gompertzConstantPatched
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
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := by
        simpa using (hasDerivAt_neg t).exp
      have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-t) * (-1))) t :=
        h1.neg
      have hval : -(Real.exp (-t) * (-1)) = Real.exp (-t) := by ring
      rwa [hval] at h2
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

theorem gompertzConstant_mem_Ioo : gompertzConstantPatched ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  ⟨half_lt_gompertzConstant, gompertzConstant_lt_one⟩

private lemma isAlgebraic_neg_of_isAlgebraic {y : ℝ} (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (-y) := by
  obtain ⟨p, hp0, hpy⟩ := hy
  refine ⟨p.comp (-Polynomial.X), ?_, ?_⟩
  · intro hcomp
    apply hp0
    have h1 := congrArg (fun q => q.comp (-Polynomial.X)) hcomp
    simp only [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
      Polynomial.comp_X, Polynomial.zero_comp] at h1
    exact h1
  · rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg, hpy]

theorem transcendental_neg_iff (x : ℝ) :
    Transcendental ℚ (-x) ↔ Transcendental ℚ x := by
  simp only [Transcendental]
  constructor
  · intro h hx
    exact h (isAlgebraic_neg_of_isAlgebraic hx)
  · intro h hnx
    have hx := isAlgebraic_neg_of_isAlgebraic hnx
    rw [neg_neg] at hx
    exact h hx

/-! ### Part 2: Verification of #9209 (`Group.numPrimeDivisors` & `Group.largestPrimeDivisor`) -/

private lemma natCard_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card n]

theorem numPrimeDivisors_of_subsingleton_patched (G : Type*) [Group G] [Subsingleton G] :
    numPrimeDivisorsPatched G = 0 := by
  simp [numPrimeDivisorsPatched]

theorem numPrimeDivisors_of_infinite_patched (G : Type*) [Group G] [Infinite G] :
    numPrimeDivisorsPatched G = 0 := by
  simp [numPrimeDivisorsPatched]

theorem numPrimeDivisors_zmod30_eq_three :
    numPrimeDivisorsPatched (Multiplicative (ZMod 30)) = 3 := by
  unfold numPrimeDivisorsPatched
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

/-- Universal exactness for ALL `k : ℕ`: the cyclic group of order equal to the `k`-th primorial
`∏ i < k, p_i` has `numPrimeDivisorsPatched = k` (zero `decide`). -/
theorem numPrimeDivisors_primorial_eq_k (k : ℕ) :
    ∃ (G : Type) (_ : Group G), numPrimeDivisorsPatched G = k := by
  let N : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i
  have hprime_i : ∀ i : ℕ, (Nat.nth Nat.Prime i).Prime :=
    fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hN_ne_zero : N ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    exact (hprime_i i).ne_zero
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
  refine ⟨Multiplicative (ZMod N), inferInstance, ?_⟩
  unfold numPrimeDivisorsPatched
  rw [natCard_multiplicative_zmod N, hpf,
    Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
    Finset.card_range]

theorem largestPrimeDivisor_of_subsingleton_patched (G : Type*) [Group G] [Subsingleton G] :
    largestPrimeDivisorPatched G = 1 := by
  simp [largestPrimeDivisorPatched]

theorem largestPrimeDivisor_of_infinite_patched (G : Type*) [Group G] [Infinite G] :
    largestPrimeDivisorPatched G = 0 := by
  simp [largestPrimeDivisorPatched]

theorem largestPrimeDivisor_zmod30_eq_five :
    largestPrimeDivisorPatched (Multiplicative (ZMod 30)) = 5 := by
  unfold largestPrimeDivisorPatched
  rw [natCard_multiplicative_zmod 30]
  decide +kernel

#print axioms integrableOn_exp_neg_div_Ioi
#print axioms half_lt_gompertzConstant
#print axioms gompertzConstant_pos
#print axioms gompertzConstant_lt_one
#print axioms gompertzConstant_mem_Ioo
#print axioms transcendental_neg_iff
#print axioms numPrimeDivisors_of_subsingleton_patched
#print axioms numPrimeDivisors_of_infinite_patched
#print axioms numPrimeDivisors_zmod30_eq_three
#print axioms numPrimeDivisors_primorial_eq_k
#print axioms largestPrimeDivisor_of_subsingleton_patched
#print axioms largestPrimeDivisor_of_infinite_patched
#print axioms largestPrimeDivisor_zmod30_eq_five

end VerifyFC9208_9209
