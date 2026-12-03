/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Erdos Problem 232 -- Complete Universal Proof of Hexagonal Lattice Lower Bound

What this file proves (universally, with zero sorry and zero decide shortcuts):
- `Erdos232.erdos_232.variants.hexagonal_lower_bound`: `Real.pi / (8 * Real.sqrt 3) <= m_1`,
  where `m_1` is the supremum of upper Lebesgue densities of null-measurable unit-distance-avoiding
  subsets of `EuclideanSpace R (Fin 2)`.
- Construction: union of open Euclidean balls of radius `1/2` centered at the regular hexagonal
  lattice `Z * (2, 0) + Z * (1, sqrt 3)` (minimum pairwise distance 2, fundamental cell area
  `2 * sqrt 3`). Proves measurability, unit-distance avoidance, pairwise disjointness, cell covering
  of `B(0, R - 5)`, packing lower bound `pi/(8*sqrt(3)) * ((R-5)/R)^2`, limsup lower bound, and
  `BddAbove` of the `sSup` set.

What this file does NOT prove:
- `Erdos232.erdos_232`, `Erdos232.erdos_232.variants.acmvz_set`, `Erdos232.erdos_232.variants.acmvz`
  (already linked to external Lean proofs in upstream `232.lean`), and
  `Erdos232.erdos_232.variants.croft_lower_bound` (0.22936 <= m_1) remain outside this file.
-/

open Filter MeasureTheory

namespace Erdos232

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def UnitDistanceAvoiding (S : Set E2) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

noncomputable def ballDensity (A : Set E2) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E2) R)).toReal

noncomputable def upperDensity (A : Set E2) : ℝ :=
  limsup (ballDensity A) atTop

noncomputable def m₁ : ℝ :=
  sSup {d : ℝ | ∃ A : Set E2, NullMeasurableSet A volume ∧
    UnitDistanceAvoiding A ∧ upperDensity A = d}

private noncomputable def hexV₁ : E2 := WithLp.toLp 2 ![(2 : ℝ), 0]
private noncomputable def hexV₂ : E2 := WithLp.toLp 2 ![(1 : ℝ), Real.sqrt 3]

private noncomputable def hexLat (p : ℤ × ℤ) : E2 :=
  (p.1 : ℝ) • hexV₁ + (p.2 : ℝ) • hexV₂

private lemma hexLat_norm_sq (p : ℤ × ℤ) :
    ‖hexLat p‖ ^ 2 = 4 * ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, hexLat, hexV₁, hexV₂]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma hexLat_norm_ge_two {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    2 ≤ ‖hexLat p‖ := by
  have hint : (1 : ℤ) ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
    have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 h.2)
    rcases hne with ha | hb
    · have h1 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.2]
    · have h1 : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1]
  have hreal : (4 : ℝ) ≤ ‖hexLat p‖ ^ 2 := by
    rw [hexLat_norm_sq]
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
      exact_mod_cast hint
    linarith
  nlinarith [norm_nonneg (hexLat p)]

private lemma hexLat_dist_ge_two {p q : ℤ × ℤ} (hpq : p ≠ q) :
    2 ≤ dist (hexLat p) (hexLat q) := by
  rw [dist_eq_norm]
  have hsub : hexLat p - hexLat q = hexLat (p.1 - q.1, p.2 - q.2) := by
    ext i
    fin_cases i <;> simp [hexLat, hexV₁, hexV₂] <;> ring
  rw [hsub]
  apply hexLat_norm_ge_two
  intro h
  apply hpq
  have h1 : p.1 - q.1 = 0 := congrArg Prod.fst h
  have h2 : p.2 - q.2 = 0 := congrArg Prod.snd h
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

private noncomputable def hexSet : Set E2 :=
  ⋃ p : ℤ × ℤ, Metric.ball (hexLat p) (1 / 2)

private lemma hexSet_nullMeasurable : NullMeasurableSet hexSet volume :=
  (isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet.nullMeasurableSet

private lemma hexSet_unitDistanceAvoiding : UnitDistanceAvoiding hexSet := by
  intro x hx y hy
  rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
  rcases Set.mem_iUnion.mp hy with ⟨q, hyq⟩
  rw [Metric.mem_ball] at hxp hyq
  by_cases hpq : p = q
  · subst hpq
    have hlt : dist x y < 1 := calc
      dist x y ≤ dist x (hexLat p) + dist (hexLat p) y := dist_triangle x (hexLat p) y
      _ = dist x (hexLat p) + dist y (hexLat p) := by rw [dist_comm (hexLat p) y]
      _ < 1 / 2 + 1 / 2 := add_lt_add hxp hyq
      _ = 1 := by norm_num
    exact ne_of_lt hlt
  · have h2 : 2 ≤ dist (hexLat p) (hexLat q) := hexLat_dist_ge_two hpq
    have htri : dist (hexLat p) (hexLat q) ≤ dist (hexLat p) x + dist x y + dist y (hexLat q) := by
      linarith [dist_triangle (hexLat p) y (hexLat q), dist_triangle (hexLat p) x y]
    rw [dist_comm (hexLat p) x] at htri
    have hgt : 1 < dist x y := by linarith
    exact ne_of_gt hgt

private lemma hexBalls_pairwiseDisjoint :
    Pairwise fun p q : ℤ × ℤ => Disjoint (Metric.ball (hexLat p) (1 / 2)) (Metric.ball (hexLat q) (1 / 2)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  rw [Metric.mem_ball] at hxp hxq
  have h2 : 2 ≤ dist (hexLat p) (hexLat q) := hexLat_dist_ge_two hpq
  have htri : dist (hexLat p) (hexLat q) ≤ dist (hexLat p) x + dist x (hexLat q) :=
    dist_triangle _ x _
  rw [dist_comm (hexLat p) x] at htri
  linarith

private lemma volume_ball_two (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  norm_num
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt Real.pi_nonneg, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private noncomputable def hexLin : E2 →ₗ[ℝ] E2 :=
  { toFun := fun u => u 0 • hexV₁ + u 1 • hexV₂
    map_add' := fun u v => by ext i; fin_cases i <;> simp [hexV₁, hexV₂] <;> ring
    map_smul' := fun c u => by ext i; fin_cases i <;> simp [hexV₁, hexV₂] <;> ring }

private lemma hexLin_det : hexLin.det = 2 * Real.sqrt 3 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b hexLin = !![2, 1; 0, Real.sqrt 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, hexLin, hexV₁, hexV₂, LinearMap.toMatrix_apply]
  rw [hmat, Matrix.det_fin_two]
  simp

private def unitSquare2 : Set E2 :=
  (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)

private lemma volume_unitSquare2 : volume unitSquare2 = 1 := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [unitSquare2, hmp.measure_preimage hmeas.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private noncomputable def hexCell : Set E2 := hexLin '' unitSquare2

private lemma volume_hexCell : volume hexCell = ENNReal.ofReal (2 * Real.sqrt 3) := by
  rw [hexCell, MeasureTheory.Measure.addHaar_image_linearMap, hexLin_det, volume_unitSquare2, mul_one]
  rw [abs_of_pos (by positivity)]

private lemma hexCell_norm_le {y : E2} (hy : y ∈ hexCell) : ‖y‖ ≤ 4 := by
  rcases hy with ⟨u, hu, rfl⟩
  have hu0 : 0 ≤ u 0 ∧ u 0 < 1 := hu 0 (Set.mem_univ _)
  have hu1 : 0 ≤ u 1 ∧ u 1 < 1 := hu 1 (Set.mem_univ _)
  have hv1 : ‖hexV₁‖ = 2 := by
    have hsq : ‖hexV₁‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hexV₁]; norm_num
    nlinarith [norm_nonneg hexV₁]
  have hv2 : ‖hexV₂‖ = 2 := by
    have hsq : ‖hexV₂‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hexV₂]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [norm_nonneg hexV₂]
  calc ‖hexLin u‖ = ‖u 0 • hexV₁ + u 1 • hexV₂‖ := rfl
    _ ≤ ‖u 0 • hexV₁‖ + ‖u 1 • hexV₂‖ := norm_add_le _ _
    _ = |u 0| * ‖hexV₁‖ + |u 1| * ‖hexV₂‖ := by simp [norm_smul]
    _ ≤ 1 * 2 + 1 * 2 := by
      rw [hv1, hv2, abs_of_nonneg hu0.1, abs_of_nonneg hu1.1]; linarith
    _ = 4 := by norm_num

private lemma exists_hexLat_cell (x : E2) :
    ∃ p : ℤ × ℤ, ∃ y ∈ hexCell, x = hexLat p + y := by
  let t : ℝ := x 1 / Real.sqrt 3
  let s : ℝ := (x 0 - t) / 2
  let a : ℤ := ⌊s⌋
  let b : ℤ := ⌊t⌋
  let u : E2 := WithLp.toLp 2 ![s - a, t - b]
  have hu : u ∈ unitSquare2 := by
    intro i _
    fin_cases i
    · exact ⟨sub_nonneg.mpr (Int.floor_le s), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)⟩
    · exact ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  refine ⟨(a, b), hexLin u, ⟨u, hu, rfl⟩, ?_⟩
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (by positivity)
  ext i
  fin_cases i
  · simp [hexLat, hexLin, hexV₁, hexV₂, u, s]
    ring
  · simp [hexLat, hexLin, hexV₁, hexV₂, u, t]
    field_simp [hsq3]
    ring

private lemma ballDensity_le_one (A : Set E2) (R : ℝ) : ballDensity A R ≤ 1 := by
  unfold ballDensity
  by_cases hR : R ≤ 0
  · have hempty : Metric.ball (0 : E2) R = ∅ := Metric.ball_eq_empty.mpr hR
    simp [hempty]
  · push Not at hR
    have hvol_pos : 0 < (volume (Metric.ball (0 : E2) R)).toReal := by
      rw [volume_ball_two 0 (le_of_lt hR), ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [div_le_one hvol_pos]
    exact ENNReal.toReal_mono (by rw [volume_ball_two 0 (le_of_lt hR)]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)

private lemma ballDensity_nonneg (A : Set E2) (R : ℝ) : 0 ≤ ballDensity A R := by
  unfold ballDensity
  positivity

private lemma upperDensity_le_one (A : Set E2) : upperDensity A ≤ 1 := by
  unfold upperDensity
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun R => ballDensity_nonneg A R)) ?_
  exact Filter.Eventually.of_forall (fun R => ballDensity_le_one A R)

private lemma hexSet_ballDensity_ge {R : ℝ} (hR : 6 ≤ R) :
    Real.pi / (8 * Real.sqrt 3) * ((R - 5) / R) ^ 2 ≤ ballDensity hexSet R := by
  classical
  let M : ℤ := ⌈R⌉ + 2
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let S : Finset (ℤ × ℤ) := box.filter (fun p => ‖hexLat p‖ < R - 1 / 2)
  have hmem_S : ∀ p : ℤ × ℤ, ‖hexLat p‖ < R - 1 / 2 → p ∈ S := by
    intro p hp
    have hsq : ‖hexLat p‖ ^ 2 = (2 * (p.1 : ℝ) + (p.2 : ℝ)) ^ 2 + 3 * (p.2 : ℝ) ^ 2 := by
      rw [hexLat_norm_sq]; ring
    have hlt : ‖hexLat p‖ < R := by linarith
    have h2 : (2 * (p.1 : ℝ) + (p.2 : ℝ)) ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (hexLat p)]
    have h3 : (p.2 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (hexLat p)]
    have hab1 : |2 * (p.1 : ℝ) + (p.2 : ℝ)| ≤ R := by
      rw [← sq_abs, ← sq_abs R] at h2
      nlinarith [abs_nonneg (2 * (p.1 : ℝ) + (p.2 : ℝ)), abs_of_pos (by linarith : 0 < R)]
    have hab2 : |(p.2 : ℝ)| ≤ R := by
      rw [← sq_abs, ← sq_abs R] at h3
      nlinarith [abs_nonneg (p.2 : ℝ), abs_of_pos (by linarith : 0 < R)]
    have h1b := abs_le.mp hab1
    have h2b := abs_le.mp hab2
    have hM : R ≤ (M : ℝ) := by
      have : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
      push_cast [M]; linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, hp⟩
    · constructor
      · exact_mod_cast (by linarith : -(M : ℝ) ≤ (p.1 : ℝ))
      · exact_mod_cast (by linarith : (p.1 : ℝ) ≤ (M : ℝ))
    · constructor
      · exact_mod_cast (by linarith : -(M : ℝ) ≤ (p.2 : ℝ))
      · exact_mod_cast (by linarith : (p.2 : ℝ) ≤ (M : ℝ))
  have hcov : Metric.ball (0 : E2) (R - 5) ⊆ ⋃ p ∈ S, (fun y => hexLat p + y) '' hexCell := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rcases exists_hexLat_cell x with ⟨p, y, hy, rfl⟩
    have hy4 : ‖y‖ ≤ 4 := hexCell_norm_le hy
    have hp_norm : ‖hexLat p‖ < R - 1 / 2 := by
      have htri : ‖hexLat p‖ ≤ ‖hexLat p + y‖ + ‖y‖ := by
        have := norm_sub_le (hexLat p + y) y
        simpa using this
      linarith
    exact Set.mem_biUnion (hmem_S p hp_norm) ⟨y, hy, rfl⟩
  have hvol_cov : ENNReal.ofReal (Real.pi * (R - 5) ^ 2) ≤ (S.card : ENNReal) * ENNReal.ofReal (2 * Real.sqrt 3) := by
    calc ENNReal.ofReal (Real.pi * (R - 5) ^ 2)
        = volume (Metric.ball (0 : E2) (R - 5)) := (volume_ball_two 0 (by linarith)).symm
      _ ≤ volume (⋃ p ∈ S, (fun y => hexLat p + y) '' hexCell) := measure_mono hcov
      _ ≤ ∑ p ∈ S, volume ((fun y => hexLat p + y) '' hexCell) := measure_biUnion_finset_le S _
      _ = ∑ _p ∈ S, volume hexCell := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have htr : (fun y => hexLat p + y) '' hexCell = (fun y => -hexLat p + y) ⁻¹' hexCell := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa using hy
          · intro hz; exact ⟨-hexLat p + z, hz, by abel⟩
        rw [htr, MeasureTheory.measure_preimage_add]
      _ = (S.card : ENNReal) * ENNReal.ofReal (2 * Real.sqrt 3) := by
        rw [Finset.sum_const, nsmul_eq_mul, volume_hexCell]
  have hballs_sub : (⋃ p ∈ S, Metric.ball (hexLat p) (1 / 2)) ⊆ hexSet ∩ Metric.ball 0 R := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    have hp_norm : ‖hexLat p‖ < R - 1 / 2 := (Finset.mem_filter.mp hp).2
    refine ⟨Set.mem_iUnion.mpr ⟨p, hxp⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hxp
    have htri : ‖x‖ ≤ ‖x - hexLat p‖ + ‖hexLat p‖ := by
      have := norm_add_le (x - hexLat p) (hexLat p)
      simpa using this
    linarith
  have hvol_pack : (S.card : ENNReal) * ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ 2) ≤ volume (hexSet ∩ Metric.ball 0 R) := by
    calc (S.card : ENNReal) * ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ 2)
        = ∑ p ∈ S, volume (Metric.ball (hexLat p) (1 / 2)) := by
          rw [Finset.sum_congr rfl (fun p _ => volume_ball_two (hexLat p) (by norm_num))]
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ p ∈ S, Metric.ball (hexLat p) (1 / 2)) := by
          rw [measure_biUnion_finset (fun p _ q _ hpq => hexBalls_pairwiseDisjoint hpq) (fun _ _ => measurableSet_ball)]
      _ ≤ volume (hexSet ∩ Metric.ball 0 R) := measure_mono hballs_sub
  have hcov_real : Real.pi * (R - 5) ^ 2 ≤ (S.card : ℝ) * (2 * Real.sqrt 3) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hvol_cov
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have hpack_real : (S.card : ℝ) * (Real.pi * (1 / 2 : ℝ) ^ 2) ≤ (volume (hexSet ∩ Metric.ball 0 R)).toReal := by
    have hfin : volume (hexSet ∩ Metric.ball 0 R) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_ball_two 0 (by linarith)]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    have := ENNReal.toReal_mono hfin hvol_pack
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have hvolR : (volume (Metric.ball (0 : E2) R)).toReal = Real.pi * R ^ 2 := by
    rw [volume_ball_two 0 (by linarith), ENNReal.toReal_ofReal (by positivity)]
  unfold ballDensity
  rw [hvolR]
  have hS_ge : Real.pi * (R - 5) ^ 2 / (2 * Real.sqrt 3) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; exact hcov_real
  have hnum : Real.pi * (R - 5) ^ 2 / (2 * Real.sqrt 3) * (Real.pi * (1 / 2 : ℝ) ^ 2) ≤
      (volume (hexSet ∩ Metric.ball 0 R)).toReal :=
    (mul_le_mul_of_nonneg_right hS_ge (by positivity)).trans hpack_real
  rw [le_div_iff₀ (by positivity)]
  have hsq3 : 0 < Real.sqrt 3 := by positivity
  have hRpos : 0 < R := by linarith
  have halg : Real.pi / (8 * Real.sqrt 3) * ((R - 5) / R) ^ 2 * (Real.pi * R ^ 2) =
      Real.pi * (R - 5) ^ 2 / (2 * Real.sqrt 3) * (Real.pi * (1 / 2 : ℝ) ^ 2) := by
    field_simp [ne_of_gt hRpos, ne_of_gt hsq3]
    ring
  linarith

theorem erdos_232.variants.hexagonal_lower_bound :
    Real.pi / (8 * Real.sqrt 3) ≤ m₁ := by
  have hlim : Tendsto (fun R : ℝ => Real.pi / (8 * Real.sqrt 3) * ((R - 5) / R) ^ 2)
      atTop (nhds (Real.pi / (8 * Real.sqrt 3))) := by
    have h1 : Tendsto (fun R : ℝ => (R - 5) / R) atTop (nhds 1) := by
      have h0 : Tendsto (fun R : ℝ => (5 : ℝ) / R) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub : Tendsto (fun R : ℝ => 1 - (5 : ℝ) / R) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [ne_of_gt hR]
    have h2 : Tendsto (fun R : ℝ => ((R - 5) / R) ^ 2) atTop (nhds (1 ^ 2)) := h1.pow 2
    simpa using h2.const_mul (Real.pi / (8 * Real.sqrt 3))
  have hupper : Real.pi / (8 * Real.sqrt 3) ≤ upperDensity hexSet := by
    unfold upperDensity
    rw [← hlim.limsup_eq]
    exact Filter.limsup_le_limsup
      (by filter_upwards [eventually_ge_atTop (6 : ℝ)] with R hR; exact hexSet_ballDensity_ge hR)
      (isCoboundedUnder_le_of_le atTop (fun R => by positivity))
      (isBoundedUnder_of ⟨1, fun R => ballDensity_le_one hexSet R⟩)
  have hbdd : BddAbove {d : ℝ | ∃ A : Set E2, NullMeasurableSet A volume ∧
      UnitDistanceAvoiding A ∧ upperDensity A = d} := by
    refine ⟨1, ?_⟩
    rintro d ⟨A, _, _, rfl⟩
    exact upperDensity_le_one A
  exact hupper.trans (le_csSup hbdd ⟨hexSet, hexSet_nullMeasurable, hexSet_unitDistanceAvoiding, rfl⟩)

#print axioms erdos_232.variants.hexagonal_lower_bound

end Erdos232
