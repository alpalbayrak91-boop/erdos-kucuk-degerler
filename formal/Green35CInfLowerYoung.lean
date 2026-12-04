/-
SPDX-License-Identifier: MIT

Green's Open Problem 35: Proof of `c_inf_lower_young : (c 2) ^ 2 <= c top`.

What this file proves:
- Preserves verbatim the upstream definitions `Green35.IsUnitIntervalDensity` and
  `Green35.c` and the theorem signature `Green35.variants.c_inf_lower_young`
  from `FormalConjectures/GreensOpenProblems/35.lean`.
- Proves universally over all `f : Real -> Real` satisfying `IsUnitIntervalDensity f`
  that `(eLpNorm (f * f) 2) ^ 2 <= eLpNorm (f * f) top`, and deduces
  `(c 2) ^ 2 <= c top` via `le_sInf`.
- Uses only standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero `sorry`, `admit`, `decide`, or `native_decide`.

What this file does NOT prove:
- Does not prove the open problem `green_35.lower`, nor the numerical bounds
  `green_35.upper`, `c_2_lower`, `c_inf_lower`, `c_inf_upper`, `c_inf_upper_ae25`,
  or `c_inf_upper_ggtw25`.
-/

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on [0, 1] with total integral 1. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of the Lp norm of f * f over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

namespace variants

/-- For a nonnegative integrable function with integral 1, the lintegral of its enorm is 1. -/
private lemma lintegral_enorm_eq_one_of_integral_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_int : Integrable g μ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_integral : ∫ x, g x ∂μ = 1) :
    ∫⁻ x, ‖g x‖ₑ ∂μ = 1 := by
  have h1 : ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg)
  rw [hg_integral, ENNReal.ofReal_one] at h1
  rw [h1]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (hg_nonneg x)]

/-- For any a.e. strongly measurable function `g` with `∫⁻ x, ‖g x‖ₑ ∂μ = 1`,
`(eLpNorm g 2 μ) ^ 2 ≤ eLpNorm g ∞ μ`. -/
private lemma eLpNorm_two_sq_le_top_of_lintegral_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_meas : AEStronglyMeasurable g μ)
    (hg_lintegral : ∫⁻ x, ‖g x‖ₑ ∂μ = 1) :
    (eLpNorm g 2 μ) ^ 2 ≤ eLpNorm g ∞ μ := by
  have h_eLp2_sq : (eLpNorm g 2 μ) ^ 2 = ∫⁻ x, ‖g x‖ₑ * ‖g x‖ₑ ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    have hmul : (1 / (2 : ℝ)) * (2 : ℝ) = 1 := by norm_num
    rw [hmul, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, sq]
  have h_ae : ∀ᵐ x ∂μ, ‖g x‖ₑ * ‖g x‖ₑ ≤ ‖g x‖ₑ * eLpNorm g ∞ μ := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    rw [eLpNorm_exponent_top]
    exact mul_le_mul_of_nonneg_left hx zero_le
  rw [h_eLp2_sq]
  calc
    ∫⁻ x, ‖g x‖ₑ * ‖g x‖ₑ ∂μ
      ≤ ∫⁻ x, ‖g x‖ₑ * eLpNorm g ∞ μ ∂μ := lintegral_mono_ae h_ae
    _ = (∫⁻ x, ‖g x‖ₑ ∂μ) * eLpNorm g ∞ μ :=
        lintegral_mul_const'' (f := fun x => ‖g x‖ₑ) (eLpNorm g ∞ μ) hg_meas.enorm
    _ = eLpNorm g ∞ μ := by rw [hg_lintegral, one_mul]

/-- For any unit-interval density `f`, its self-convolution satisfies
`(eLpNorm (f ⋆ f) 2) ^ 2 ≤ eLpNorm (f ⋆ f) ∞`. -/
private lemma eLpNorm_two_sq_le_top_of_density {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    (eLpNorm (f ⋆ f) 2) ^ 2 ≤ eLpNorm (f ⋆ f) ∞ := by
  rcases hf with ⟨hf_int, hf_nonneg, _hf_supp, hf_eq⟩
  have hg_nonneg : ∀ x, 0 ≤ (f ⋆ f) x := fun x =>
    integral_nonneg fun t => mul_nonneg (hf_nonneg t) (hf_nonneg (x - t))
  have hg_int : Integrable (f ⋆ f) :=
    hf_int.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf_int
  have hg_integral : ∫ x, (f ⋆ f) x = 1 := by
    rw [integral_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf_int hf_int, hf_eq]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]
  have hg_lintegral : ∫⁻ x, ‖(f ⋆ f) x‖ₑ = 1 :=
    lintegral_enorm_eq_one_of_integral_one hg_int hg_nonneg hg_integral
  exact eLpNorm_two_sq_le_top_of_lintegral_one hg_int.aestronglyMeasurable hg_lintegral

/-- A comparison bound from Young's inequality. -/
theorem c_inf_lower_young : (c 2) ^ 2 ≤ c ∞ := by
  refine le_sInf ?_
  rintro r ⟨f, hf, rfl⟩
  have hle : c 2 ≤ eLpNorm (f ⋆ f) 2 := sInf_le ⟨f, hf, rfl⟩
  exact (pow_le_pow_left' hle 2).trans (eLpNorm_two_sq_le_top_of_density hf)

end variants

end Green35

#print axioms Green35.variants.c_inf_lower_young
