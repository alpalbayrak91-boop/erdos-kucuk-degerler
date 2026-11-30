import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal

namespace Erdos120

/--
There exists a set E in R, dependent on set A in R,
of positive measure which does not contain any set of the shape a * A + b
for some a, b in R and a != 0.
-/
def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/--
Steinhaus [St20] has proved Erdos 120 to be false whenever A is a finite set.
-/
theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  rintro ⟨E, hE_meas, hE_pos, hE_avoid⟩
  by_cases hA_emp : A = ∅
  · subst hA_emp
    exact hE_avoid 1 0 one_ne_zero (by simp)
  have hA_ne : A.Nonempty := Set.ne_empty_iff_nonempty.mp hA_emp
  let S : Finset ℝ := h.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hA_ne
    exact ⟨x, h.mem_toFinset.mpr hx⟩
  have hn_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have h_ae : ∀ᵐ x ∂(volume.restrict E),
      Tendsto (fun r : ℝ => volume (E ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) E 1]
      with x hx
    exact hx (fun _ => x) id tendsto_id
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun r hr =>
        Metric.mem_closedBall_self (by simpa using le_of_lt (Set.mem_Ioi.mp hr)))
  have h_ne_zero : (volume.restrict E) ≠ 0 := by
    intro h0
    have : volume E = 0 := by
      simpa [Measure.restrict_apply_univ] using congrFun (congrArg DFunLike.coe h0) Set.univ
    exact ne_of_gt hE_pos this
  have : (ae (volume.restrict E)).NeBot := ae_neBot.mpr h_ne_zero
  obtain ⟨x₀, hx₀⟩ := h_ae.exists
  -- Choose threshold t = 1 - 1 / (2 * n) < 1
  have ht_lt : ENNReal.ofReal (1 - 1 / (2 * (S.card : ℝ))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr <| by
      have : (0 : ℝ) < 1 / (2 * (S.card : ℝ)) := by positivity
      linarith
  have h_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - 1 / (2 * (S.card : ℝ))) <
        volume (E ∩ closedBall x₀ r) / volume (closedBall x₀ r) :=
    hx₀.eventually (Ioi_mem_nhds ht_lt)
  obtain ⟨δ, hδ_dens, hδ_mem⟩ := (h_ev.and self_mem_nhdsWithin).exists
  have hδ_pos : 0 < δ := Set.mem_Ioi.mp hδ_mem
  -- Compute volume (closedBall x₀ δ) = ENNReal.ofReal (2 * δ)
  have h_ball_vol : volume (closedBall x₀ δ) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_closedBall]
  have h_ball_ne_zero : volume (closedBall x₀ δ) ≠ 0 := by
    rw [h_ball_vol]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have h_ball_ne_top : volume (closedBall x₀ δ) ≠ ⊤ := by
    rw [h_ball_vol]
    exact ENNReal.ofReal_ne_top
  -- Deduce volume (closedBall x₀ δ \ E) < ENNReal.ofReal (δ / S.card)
  have h_inter_gt : ENNReal.ofReal (1 - 1 / (2 * (S.card : ℝ))) * volume (closedBall x₀ δ) <
      volume (E ∩ closedBall x₀ δ) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl h_ball_ne_zero) (Or.inl h_ball_ne_top)] at hδ_dens
  have h_diff_lt : volume (closedBall x₀ δ \ E) < ENNReal.ofReal (δ / (S.card : ℝ)) := by
    have h_split : volume (closedBall x₀ δ) =
        volume (E ∩ closedBall x₀ δ) + volume (closedBall x₀ δ \ E) := by
      have h1 : closedBall x₀ δ = (closedBall x₀ δ ∩ E) ∪ (closedBall x₀ δ \ E) :=
        (Set.inter_union_sdiff (closedBall x₀ δ) E).symm
      conv_lhs => rw [h1]
      rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (measurableSet_closedBall.diff hE_meas), inter_comm]
    have h_mul : ENNReal.ofReal (1 - 1 / (2 * (S.card : ℝ))) * volume (closedBall x₀ δ) +
        ENNReal.ofReal (δ / (S.card : ℝ)) = volume (closedBall x₀ δ) := by
      rw [h_ball_vol, ← ENNReal.ofReal_mul (by
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast hn_pos
        have : 1 / (2 * (S.card : ℝ)) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by positivity); linarith
        linarith),
        ← ENNReal.ofReal_add (by
          have : (1 : ℝ) ≤ S.card := by exact_mod_cast hn_pos
          have : 1 / (2 * (S.card : ℝ)) ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by positivity); linarith
          nlinarith) (by positivity)]
      congr 1
      have hn_ne : (S.card : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    by_contra h_ge
    push Not at h_ge
    have h_lt : volume (closedBall x₀ δ) <
        volume (E ∩ closedBall x₀ δ) + volume (closedBall x₀ δ \ E) := by
      calc volume (closedBall x₀ δ)
          = ENNReal.ofReal (1 - 1 / (2 * (S.card : ℝ))) * volume (closedBall x₀ δ) +
              ENNReal.ofReal (δ / (S.card : ℝ)) := h_mul.symm
        _ < volume (E ∩ closedBall x₀ δ) + volume (closedBall x₀ δ \ E) :=
            ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top h_inter_gt h_ge
    exact (ne_of_lt h_lt) h_split
  -- Bound max |x| for x in S
  let R : ℝ := 1 + S.sup' hS_ne (fun x => |x|)
  have hR_pos : 0 < R := by
    have : 0 ≤ S.sup' hS_ne (fun x => |x|) := by
      obtain ⟨x, hx⟩ := hS_ne
      exact le_trans (abs_nonneg x) (Finset.le_sup' (fun y => |y|) hx)
    linarith
  have hx_le_R : ∀ x ∈ S, |x| ≤ R := by
    intro x hx
    have := Finset.le_sup' (fun y => |y|) hx
    linarith
  let a : ℝ := δ / (2 * R)
  have ha_pos : 0 < a := by positivity
  let J : Set ℝ := closedBall x₀ (δ / 2)
  -- For each x in S, bad set B x = {b in J | a * x + b notin E}
  let B : ℝ → Set ℝ := fun x => {b ∈ J | a * x + b ∉ E}
  have hB_meas : ∀ x ∈ S, volume (B x) ≤ volume (closedBall x₀ δ \ E) := by
    intro x hx
    have hB_sub : B x ⊆ (fun b => b + a * x) ⁻¹' (closedBall x₀ δ \ E) := by
      intro b ⟨hbJ, hbNotE⟩
      refine ⟨?_, by simpa [add_comm] using hbNotE⟩
      rw [mem_closedBall, Real.dist_eq] at hbJ ⊢
      have hax : |a * x| ≤ δ / 2 := by
        rw [abs_mul, abs_of_pos ha_pos]
        have h1 : |x| ≤ R := hx_le_R x hx
        calc δ / (2 * R) * |x| ≤ δ / (2 * R) * R := by gcongr
          _ = δ / 2 := by field_simp
      have htri : |b + a * x - x₀| ≤ |b - x₀| + |a * x| := by
        simpa [add_sub_right_comm] using abs_add_le (b - x₀) (a * x)
      linarith
    calc volume (B x)
        ≤ volume ((fun b => b + a * x) ⁻¹' (closedBall x₀ δ \ E)) := measure_mono hB_sub
      _ = volume (closedBall x₀ δ \ E) := measure_preimage_add_right volume (a * x) _
  -- Sum over x in S is strictly less than volume J = ENNReal.ofReal δ
  have h_union_lt : volume (⋃ x ∈ S, B x) < volume J := by
    have h1 : volume (⋃ x ∈ S, B x) ≤ ∑ x ∈ S, volume (B x) := measure_biUnion_finset_le S B
    have h2 : ∑ x ∈ S, volume (B x) ≤ (S.card : ℝ≥0∞) * volume (closedBall x₀ δ \ E) := by
      calc ∑ x ∈ S, volume (B x)
          ≤ ∑ _x ∈ S, volume (closedBall x₀ δ \ E) := Finset.sum_le_sum hB_meas
        _ = (S.card : ℝ≥0∞) * volume (closedBall x₀ δ \ E) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (S.card : ℝ≥0∞) * volume (closedBall x₀ δ \ E) <
        (S.card : ℝ≥0∞) * ENNReal.ofReal (δ / (S.card : ℝ)) := by
      simpa [mul_comm] using
        ENNReal.mul_lt_mul_left (Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)) (ENNReal.natCast_ne_top _)
          h_diff_lt
    have h4 : (S.card : ℝ≥0∞) * ENNReal.ofReal (δ / (S.card : ℝ)) = volume J := by
      rw [Real.volume_closedBall, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hn_ne : (S.card : ℝ) ≠ 0 := by positivity
      field_simp
    exact lt_of_le_of_lt (h1.trans h2) (h4 ▸ h3)
  -- Therefore J \ (⋃ x ∈ S, B x) is nonempty
  have h_diff_ne : (J \ ⋃ x ∈ S, B x).Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_emp
    exact not_le_of_gt h_union_lt (measure_mono h_emp)
  obtain ⟨b, hbJ, hbGood⟩ := h_diff_ne
  apply hE_avoid a b (ne_of_gt ha_pos)
  rintro _ ⟨x, hxA, rfl⟩
  by_contra hnotE
  apply hbGood
  exact Set.mem_biUnion (h.mem_toFinset.mpr hxA) ⟨hbJ, hnotE⟩

end Erdos120
