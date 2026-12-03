/-
# Erdos929.erdos_929.variants.trivial_upper (IS-GUNDEM-02 / SAAT-mahokardas1-202612030250)

* Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/929.lean
* What this file proves: Universal textbook upper bound `erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1`
  for all k : ℕ, via exact (k+1)!-periodicity of AllHaveSmallPrimeFactor (k+1) k and squeeze-theorem natural density c / (k+1)! > 0.
* What this file does NOT prove: Does NOT prove the open conjectures `erdos_929.parts.i`, `erdos_929.parts.ii`, or Rosser's sieve bound.
-/

import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter
open scoped Nat Topology

namespace Erdos929

def AllHaveSmallPrimeFactor (x k n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i

noncomputable def S (k : ℕ) : ℕ :=
  sInf {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}

theorem S_le {k x : ℕ} (h : {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity) :
    S k ≤ x := by
  unfold S
  exact Nat.sInf_le h

private lemma periodic_allHaveSmallPrimeFactor (k n : ℕ) :
    AllHaveSmallPrimeFactor (k + 1) k (n + (k + 1)!) ↔ AllHaveSmallPrimeFactor (k + 1) k n := by
  constructor <;> intro h i hi
  · rcases h i hi with ⟨p, hp, hple, hdvd⟩
    refine ⟨p, hp, hple, ?_⟩
    have hpf : p ∣ (k + 1)! := Nat.dvd_factorial hp.pos hple
    have hadd : n + (k + 1)! + i = (n + i) + (k + 1)! := by omega
    rw [hadd] at hdvd
    exact (Nat.dvd_add_left hpf).mp hdvd
  · rcases h i hi with ⟨p, hp, hple, hdvd⟩
    refine ⟨p, hp, hple, ?_⟩
    have hpf : p ∣ (k + 1)! := Nat.dvd_factorial hp.pos hple
    have hadd : n + (k + 1)! + i = (n + i) + (k + 1)! := by omega
    rw [hadd]
    exact dvd_add hdvd hpf

private lemma periodic_mul (T : Set ℕ) (M : ℕ) (hper : ∀ n, n + M ∈ T ↔ n ∈ T) :
    ∀ q r, q * M + r ∈ T ↔ r ∈ T := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (q + 1) * M + r = (q * M + r) + M := by ring
    rw [h1, hper, ih]

private lemma ncard_periodic_mul (T : Set ℕ) (M : ℕ) (_hM : 0 < M)
    (hper : ∀ n, n + M ∈ T ↔ n ∈ T) (q : ℕ) :
    (T ∩ Set.Iio (q * M)).ncard = q * (T ∩ Set.Iio M).ncard := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : T ∩ Set.Iio ((q + 1) * M) =
        (T ∩ Set.Iio (q * M)) ∪ ((fun x => q * M + x) '' (T ∩ Set.Iio M)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨hyT, hylt⟩
        by_cases hlt : y < q * M
        · exact Or.inl ⟨hyT, hlt⟩
        · right
          refine ⟨y - q * M, ⟨?_, ?_⟩, by omega⟩
          · have hyeq : q * M + (y - q * M) = y := by omega
            rw [← periodic_mul T M hper q (y - q * M), hyeq]
            exact hyT
          · have : (q + 1) * M = q * M + M := by ring
            omega
      · rintro (⟨hyT, hlt⟩ | ⟨x, ⟨hxT, hxlt⟩, rfl⟩)
        · refine ⟨hyT, lt_of_lt_of_le hlt ?_⟩
          exact Nat.mul_le_mul_right M (Nat.le_succ q)
        · refine ⟨(periodic_mul T M hper q x).mpr hxT, ?_⟩
          have : (q + 1) * M = q * M + M := by ring
          omega
    have hdisj : Disjoint (T ∩ Set.Iio (q * M)) ((fun x => q * M + x) '' (T ∩ Set.Iio M)) := by
      rw [Set.disjoint_left]
      rintro y ⟨-, hlt⟩ ⟨x, -, rfl⟩
      simp only [Set.mem_Iio] at hlt
      omega
    have hfin1 : (T ∩ Set.Iio (q * M)).Finite := (Set.finite_Iio _).subset Set.inter_subset_right
    have hfin2 : ((fun x => q * M + x) '' (T ∩ Set.Iio M)).Finite :=
      ((Set.finite_Iio _).subset Set.inter_subset_right).image _
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, ih,
      Set.ncard_image_of_injective _ (fun a b hab => by omega)]
    ring

theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1 := by
  apply S_le
  set T : Set ℕ := {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n}
  set M : ℕ := (k + 1)!
  have hM_pos : 0 < M := Nat.factorial_pos (k + 1)
  have hper : ∀ n, n + M ∈ T ↔ n ∈ T := fun n => periodic_allHaveSmallPrimeFactor k n
  set c : ℕ := (T ∩ Set.Iio M).ncard
  have hc_pos : 0 < c := by
    have hne : (T ∩ Set.Iio M).Nonempty := by
      by_cases hk : k = 0
      · refine ⟨0, ?_, hM_pos⟩
        intro i hi
        simp only [hk, Finset.mem_Icc] at hi
        omega
      · refine ⟨1, ?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          have h2 : 2 ≤ 1 + i := by omega
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : 1 + i ≠ 1)
          exact ⟨p, hp, le_trans (Nat.le_of_dvd (by omega) hpdvd) (by omega), hpdvd⟩
        · have hk2 : 2 ≤ k + 1 := by omega
          calc 1 < 2 := by omega
            _ = 2! := rfl
            _ ≤ (k + 1)! := Nat.factorial_le hk2
    exact Set.ncard_pos ((Set.finite_Iio M).subset Set.inter_subset_right) |>.mpr hne
  refine ⟨(c : ℝ) / (M : ℝ), div_pos (Nat.cast_pos.mpr hc_pos) (Nat.cast_pos.mpr hM_pos), ?_⟩
  rw [Set.HasDensity]
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlo : Tendsto (fun b : ℕ => ((c : ℝ) / (M : ℝ)) * (1 - (M : ℝ) / (b : ℝ))) atTop (𝓝 ((c : ℝ) / (M : ℝ))) := by
    have h0 : Tendsto (fun b : ℕ => (M : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul ((c : ℝ) / (M : ℝ))
  have hhi : Tendsto (fun b : ℕ => ((c : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (b : ℝ))) atTop (𝓝 ((c : ℝ) / (M : ℝ))) := by
    have h0 : Tendsto (fun b : ℕ => (M : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul ((c : ℝ) / (M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop M] with b hb
    have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos hb)
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    have hle1 : (b / M) * c ≤ (T ∩ Set.Iio b).ncard := by
      rw [← ncard_periodic_mul T M hM_pos hper (b / M)]
      apply Set.ncard_le_ncard _ ((Set.finite_Iio b).subset Set.inter_subset_right)
      exact Set.inter_subset_inter_right T (Set.Iio_subset_Iio (Nat.div_mul_le_self b M))
    have hq_lo : ((b : ℝ) - (M : ℝ)) / (M : ℝ) ≤ ((b / M : ℕ) : ℝ) := by
      rw [div_le_iff₀ hM_posR]
      have hmod : b = (b / M) * M + b % M := (Nat.div_add_mod' b M).symm
      have hrem : b % M < M := Nat.mod_lt b hM_pos
      have : (b : ℝ) = ((b / M : ℕ) : ℝ) * (M : ℝ) + ((b % M : ℕ) : ℝ) := by exact_mod_cast hmod
      have : ((b % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hrem
      linarith
    calc ((c : ℝ) / (M : ℝ)) * (1 - (M : ℝ) / (b : ℝ))
        = (((b : ℝ) - (M : ℝ)) / (M : ℝ)) * (c : ℝ) / (b : ℝ) := by field_simp
      _ ≤ ((b / M : ℕ) : ℝ) * (c : ℝ) / (b : ℝ) := by
          apply div_le_div_of_nonneg_right _ hb_posR.le
          exact mul_le_mul_of_nonneg_right hq_lo (Nat.cast_nonneg c)
      _ ≤ ((T ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
          apply div_le_div_of_nonneg_right _ hb_posR.le
          exact_mod_cast hle1
  · filter_upwards [eventually_ge_atTop M] with b hb
    have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos hb)
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    have hle2 : (T ∩ Set.Iio b).ncard ≤ (b / M + 1) * c := by
      rw [← ncard_periodic_mul T M hM_pos hper (b / M + 1)]
      apply Set.ncard_le_ncard _ ((Set.finite_Iio _).subset Set.inter_subset_right)
      refine Set.inter_subset_inter_right T (Set.Iio_subset_Iio ?_)
      have hmod : b = (b / M) * M + b % M := (Nat.div_add_mod' b M).symm
      have hrem : b % M < M := Nat.mod_lt b hM_pos
      have : (b / M + 1) * M = (b / M) * M + M := by ring
      omega
    have hq_hi : ((b / M : ℕ) : ℝ) + 1 ≤ ((b : ℝ) + (M : ℝ)) / (M : ℝ) := by
      rw [le_div_iff₀ hM_posR]
      have hmul : (b / M) * M ≤ b := Nat.div_mul_le_self b M
      have : ((b / M : ℕ) : ℝ) * (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmul
      linarith
    calc ((T ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
        ≤ (((b / M : ℕ) : ℝ) + 1) * (c : ℝ) / (b : ℝ) := by
          apply div_le_div_of_nonneg_right _ hb_posR.le
          exact_mod_cast hle2
      _ ≤ (((b : ℝ) + (M : ℝ)) / (M : ℝ)) * (c : ℝ) / (b : ℝ) := by
          apply div_le_div_of_nonneg_right _ hb_posR.le
          exact mul_le_mul_of_nonneg_right hq_hi (Nat.cast_nonneg c)
      _ = ((c : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (b : ℝ)) := by field_simp

end Erdos929
