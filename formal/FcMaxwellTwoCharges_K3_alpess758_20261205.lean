/-
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOTA-K3-alpess758-202612050150 | Task: IS-GUNDEM-02 | Model: Gemini
Upstream target: google-deepmind/formal-conjectures
  File: FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean (main blob SHA: 34d487824feddbbe8a9e29ef1f06bdd9d1427ecc)
  Theorem: Arxiv.«2607.27197».maxwell_conjecture.variants.two_charges

What IS proved:
  Using verbatim upstream definitions `potential` and `equilibria`:
  for any two nonzero point charges `q : Fin 2 → ℝ` at distinct positions `a : Fin 2 → EuclideanSpace ℝ (Fin 3)`,
  there is at most one equilibrium point: `(equilibria q a).encard ≤ 1`.
  Universal analytic proof (`Set.encard_le_one_iff_subsingleton`); zero `decide`, zero `sorryAx`.

What is NOT proved:
  Does not prove the general Maxwell conjecture for `n ≥ 3` charges (`(n - 1)^2` bound).
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Set.Card

open scoped Gradient

namespace Arxiv.«2607.27197»

noncomputable def potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∑ j, q j / dist x (a j)

def equilibria {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | x ∉ Set.range a ∧ ∇ (potential q a) x = 0}

private lemma hasGradientAt_inv_dist (q : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) (hxc : x ≠ c) :
    HasGradientAt (fun y => q / dist y c) (-(q / ‖x - c‖ ^ 3) • (x - c)) x := by
  have hne : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr hne
  have hsq_pos : 0 < ‖x - c‖ ^ 2 := by positivity
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y - c) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const c
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ (y - c) (y - c))
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (x - c))) x := by
    have h1 := HasFDerivAt.inner (𝕜 := ℝ) hsub hsub
    convert h1 using 1
    ext v
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm v (x - c)]
  have hnormsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y - c‖ ^ 2)
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (x - c))) x := by
    convert hinner using 1
    ext y
    exact (real_inner_self_eq_norm_sq (y - c)).symm
  have hrpow : HasDerivAt (fun u : ℝ => q * u ^ (-(1 / 2 : ℝ)))
      (q * (-(1 / 2 : ℝ) * (‖x - c‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1))) (‖x - c‖ ^ 2) :=
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hsq_pos))).const_mul q
  have hpow_eval : (‖x - c‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖x - c‖ ^ 3)⁻¹ := by
    rw [show (‖x - c‖ ^ 2 : ℝ) = ‖x - c‖ ^ (2 : ℝ) by exact (Real.rpow_natCast ‖x - c‖ 2).symm]
    rw [← Real.rpow_mul (le_of_lt hnorm_pos)]
    have hexp : (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = -(3 : ℝ) := by ring
    rw [hexp, Real.rpow_neg (le_of_lt hnorm_pos)]
    exact congrArg Inv.inv (Real.rpow_natCast ‖x - c‖ 3)
  have hcomp := hrpow.comp_hasFDerivAt x hnormsq
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) => q / dist y c) =
      ((fun u : ℝ => q * u ^ (-(1 / 2 : ℝ))) ∘ (fun y => ‖y - c‖ ^ 2)) := by
    ext y
    simp only [Function.comp_apply, dist_eq_norm, div_eq_mul_inv]
    congr 1
    rw [show (‖y - c‖ ^ 2 : ℝ) = ‖y - c‖ ^ (2 : ℝ) by exact (Real.rpow_natCast ‖y - c‖ 2).symm]
    rw [← Real.rpow_mul (norm_nonneg (y - c))]
    have hexp : (2 : ℝ) * -(1 * (2 : ℝ)⁻¹) = -(1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext v
  rw [hpow_eval]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hne_norm : ‖x - c‖ ≠ 0 := ne_of_gt hnorm_pos
  field_simp [hne_norm]

theorem maxwell_conjecture.variants.two_charges
    (q : Fin 2 → ℝ) (a : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) :
    (equilibria q a).encard ≤ 1 := by
  rw [Set.encard_le_one_iff_subsingleton]
  intro x hx y hy
  have hgrad : ∀ z ∈ equilibria q a,
      (q 0 / ‖z - a 0‖ ^ 3) • (z - a 0) + (q 1 / ‖z - a 1‖ ^ 3) • (z - a 1) = 0 := by
    intro z hz
    have hz0 : z ≠ a 0 := fun h => hz.1 ⟨0, h.symm⟩
    have hz1 : z ≠ a 1 := fun h => hz.1 ⟨1, h.symm⟩
    have hg0 := hasGradientAt_inv_dist (q 0) (a 0) z hz0
    have hg1 := hasGradientAt_inv_dist (q 1) (a 1) z hz1
    have hg : HasGradientAt (potential q a)
        (-(q 0 / ‖z - a 0‖ ^ 3) • (z - a 0) + -(q 1 / ‖z - a 1‖ ^ 3) • (z - a 1)) z := by
      have hpot : potential q a = fun w => q 0 / dist w (a 0) + q 1 / dist w (a 1) := by
        ext w; simp [potential, Fin.sum_univ_two]
      rw [hpot, hasGradientAt_iff_hasFDerivAt, map_add]
      exact (hasGradientAt_iff_hasFDerivAt.mp hg0).add (hasGradientAt_iff_hasFDerivAt.mp hg1)
    have h0 : -(q 0 / ‖z - a 0‖ ^ 3) • (z - a 0) + -(q 1 / ‖z - a 1‖ ^ 3) • (z - a 1) = 0 := by
      rw [← hg.gradient, hz.2]
    have := congrArg Neg.neg h0
    simpa [neg_add, neg_smul, add_comm] using this
  set r : ℝ := Real.sqrt (|q 0| / |q 1|)
  set lam : ℝ := -(q 1 / q 0) * r ^ 3
  have h_eq : ∀ z ∈ equilibria q a, z - a 0 = lam • (z - a 1) := by
    intro z hz
    have hz0 : z ≠ a 0 := fun h => hz.1 ⟨0, h.symm⟩
    have hz1 : z ≠ a 1 := fun h => hz.1 ⟨1, h.symm⟩
    have hn0 : 0 < ‖z - a 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
    have hn1 : 0 < ‖z - a 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    have h1 := hgrad z hz
    have h2 : (q 0 / ‖z - a 0‖ ^ 3) • (z - a 0) = (-(q 1 / ‖z - a 1‖ ^ 3)) • (z - a 1) := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h1
    have hnorm := congrArg norm h2
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos hn0, abs_of_pos hn1] at hnorm
    have hratio_sq : (‖z - a 0‖ / ‖z - a 1‖) ^ 2 = |q 0| / |q 1| := by
      have hq0 : |q 0| ≠ 0 := abs_ne_zero.mpr (hq 0)
      have hq1 : |q 1| ≠ 0 := abs_ne_zero.mpr (hq 1)
      have hn0' : ‖z - a 0‖ ≠ 0 := ne_of_gt hn0
      have hn1' : ‖z - a 1‖ ≠ 0 := ne_of_gt hn1
      field_simp [hq0, hq1, hn0', hn1'] at hnorm ⊢
      nlinarith
    have hratio : ‖z - a 0‖ / ‖z - a 1‖ = r := by
      have hnonneg : 0 ≤ ‖z - a 0‖ / ‖z - a 1‖ := div_nonneg (le_of_lt hn0) (le_of_lt hn1)
      change ‖z - a 0‖ / ‖z - a 1‖ = Real.sqrt (|q 0| / |q 1|)
      rw [← hratio_sq, Real.sqrt_sq hnonneg]
    have hc0 : q 0 / ‖z - a 0‖ ^ 3 ≠ 0 := div_ne_zero (hq 0) (pow_ne_zero 3 (ne_of_gt hn0))
    have h3 : z - a 0 = ((q 0 / ‖z - a 0‖ ^ 3)⁻¹ * (-(q 1 / ‖z - a 1‖ ^ 3))) • (z - a 1) := by
      have hstep := congrArg ((q 0 / ‖z - a 0‖ ^ 3)⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul] at hstep
      exact hstep
    rw [h3]
    congr 1
    change (q 0 / ‖z - a 0‖ ^ 3)⁻¹ * (-(q 1 / ‖z - a 1‖ ^ 3)) = -(q 1 / q 0) * r ^ 3
    rw [← hratio]
    have hq0 : q 0 ≠ 0 := hq 0
    have hn0' : ‖z - a 0‖ ≠ 0 := ne_of_gt hn0
    have hn1' : ‖z - a 1‖ ≠ 0 := ne_of_gt hn1
    field_simp [hq0, hn0', hn1']
  have hx_eq := h_eq x hx
  have hy_eq := h_eq y hy
  have hlam_ne : lam ≠ 1 := by
    intro hlam
    rw [hlam, one_smul] at hx_eq
    have ha01 : a 0 = a 1 := by
      have := sub_eq_sub_iff_add_eq_add.mp hx_eq
      have h' : x + a 1 = x + a 0 := by simpa [add_comm] using this
      exact (add_left_cancel h').symm
    have : (0 : Fin 2) = 1 := ha ha01
    exact Fin.zero_ne_one this
  have hsub_eq : (1 - lam) • (x - y) = 0 := by
    calc (1 - lam) • (x - y) = (x - y) - lam • (x - y) := by rw [sub_smul, one_smul]
      _ = ((x - a 0) - (y - a 0)) - lam • ((x - a 1) - (y - a 1)) := by
            congr 1
            · abel
            · congr 1; abel
      _ = (lam • (x - a 1) - lam • (y - a 1)) - lam • ((x - a 1) - (y - a 1)) := by
            rw [hx_eq, hy_eq]
      _ = 0 := by simp only [smul_sub]; abel
  have h1lam : (1 - lam) ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  have hxy : x - y = 0 := (smul_eq_zero.mp hsub_eq).resolve_left h1lam
  exact sub_eq_zero.mp hxy

end Arxiv.«2607.27197»

#print axioms Arxiv.«2607.27197».maxwell_conjecture.variants.two_charges
