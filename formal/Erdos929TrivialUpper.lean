import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Asymptotics

namespace Erdos929

/-- Each of the integers `n + 1, …, n + k` is divisible by some prime `≤ x`. -/
def AllHaveSmallPrimeFactor (x k n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i

/-- $S(k)$ is the least $x$ such that the set of $n$ for which each of $n+1, \ldots, n+k$ is
divisible by a prime $\leq x$ has positive density. -/
noncomputable def S (k : ℕ) : ℕ :=
  sInf {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}

/-- If the set of `n` such that each of `n + 1, …, n + k` is divisible by a prime `≤ x` has
positive density, then `S k ≤ x`. -/
theorem S_le {k x : ℕ} (h : {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity) :
    S k ≤ x := by
  unfold S
  exact Nat.sInf_le h

private lemma allHaveSmallPrimeFactor_add_factorial (k n : ℕ) :
    AllHaveSmallPrimeFactor (k + 1) k (n + (k + 1).factorial) ↔
      AllHaveSmallPrimeFactor (k + 1) k n := by
  constructor <;> intro h i hi
  · obtain ⟨p, hp, hple, hdvd⟩ := h i hi
    refine ⟨p, hp, hple, ?_⟩
    have hpM : p ∣ (k + 1).factorial := Nat.dvd_factorial hp.pos hple
    have hrew : n + (k + 1).factorial + i = (n + i) + (k + 1).factorial := by omega
    rw [hrew] at hdvd
    exact (Nat.dvd_add_left hpM).mp hdvd
  · obtain ⟨p, hp, hple, hdvd⟩ := h i hi
    refine ⟨p, hp, hple, ?_⟩
    have hpM : p ∣ (k + 1).factorial := Nat.dvd_factorial hp.pos hple
    have hrew : n + (k + 1).factorial + i = (n + i) + (k + 1).factorial := by omega
    rw [hrew]
    exact dvd_add hdvd hpM

private lemma ncard_periodic_mul (T : Set ℕ) (M : ℕ) (hper : ∀ n, n + M ∈ T ↔ n ∈ T) (q : ℕ) :
    (T ∩ Set.Iio (q * M)).ncard = q * (T ∩ Set.Iio M).ncard := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : T ∩ Set.Iio ((q + 1) * M) =
        (T ∩ Set.Iio (q * M)) ∪ ((fun x => x + q * M) '' (T ∩ Set.Iio M)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_image]
      constructor
      · intro ⟨hyT, hylt⟩
        by_cases hlt : y < q * M
        · exact Or.inl ⟨hyT, hlt⟩
        · right
          have hq1 : (q + 1) * M = q * M + M := by ring
          refine ⟨y - q * M, ⟨?_, by omega⟩, by omega⟩
          have hper_q : ∀ r x, x + r * M ∈ T ↔ x ∈ T := by
            intro r
            induction r with
            | zero => intro x; simp
            | succ r ihr =>
              intro x
              have h1 : x + (r + 1) * M = (x + r * M) + M := by ring
              rw [h1, hper, ihr]
          have hsub : (y - q * M) + q * M = y := by omega
          exact (hper_q q (y - q * M)).mp (hsub.symm ▸ hyT)
      · intro h
        rcases h with ⟨hyT, hylt⟩ | ⟨x, ⟨hxT, hxlt⟩, rfl⟩
        · exact ⟨hyT, lt_of_lt_of_le hylt (Nat.mul_le_mul_right M (Nat.le_succ q))⟩
        · have hper_q : ∀ r x, x + r * M ∈ T ↔ x ∈ T := by
            intro r
            induction r with
            | zero => intro x; simp
            | succ r ihr =>
              intro x
              have h1 : x + (r + 1) * M = (x + r * M) + M := by ring
              rw [h1, hper, ihr]
          refine ⟨(hper_q q x).mpr hxT, ?_⟩
          have h1 : (q + 1) * M = q * M + M := by ring
          omega
    have hdisj : Disjoint (T ∩ Set.Iio (q * M)) ((fun x => x + q * M) '' (T ∩ Set.Iio M)) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      rcases hy2 with ⟨x, _, rfl⟩
      have : x + q * M < q * M := hy1.2
      omega
    have hfin1 : (T ∩ Set.Iio (q * M)).Finite := (Set.finite_Iio (q * M)).inter_of_right T
    have hfin2 : ((fun x => x + q * M) '' (T ∩ Set.Iio M)).Finite :=
      ((Set.finite_Iio M).inter_of_right T).image _
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, ih,
      Set.ncard_image_of_injective _ (fun a b hab => by omega)]
    ring

private lemma one_mod_mem_allHaveSmallPrimeFactor (k : ℕ) :
    1 % (k + 1).factorial ∈ {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n} ∩
      Set.Iio (k + 1).factorial := by
  have hMpos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
  refine ⟨?_, Nat.mod_lt 1 hMpos⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hk1 : 1 ≤ k := by omega
  have hMge2 : 2 ≤ (k + 1).factorial := by
    have h2 : 2 ≤ k + 1 := by omega
    exact le_trans h2 (Nat.self_le_factorial (k + 1))
  have hmod1 : 1 % (k + 1).factorial = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1]
  let p := (1 + i).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hple : p ≤ k + 1 := le_trans (Nat.minFac_le (by omega)) (by omega)
  exact ⟨p, hp, hple, Nat.minFac_dvd (1 + i)⟩

/--
It is trivial that $S(k)\leq k+1$ since, for example, one can take $n\equiv 1\pmod{(k+1)!}$.
-/
theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1 := by
  apply S_le
  let T : Set ℕ := {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n}
  let M : ℕ := (k + 1).factorial
  have hMpos : 0 < M := Nat.factorial_pos (k + 1)
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  let c : ℕ := (T ∩ Set.Iio M).ncard
  have hcpos : 0 < c := by
    have hmem : 1 % M ∈ T ∩ Set.Iio M := one_mod_mem_allHaveSmallPrimeFactor k
    have hfin : (T ∩ Set.Iio M).Finite := (Set.finite_Iio M).inter_of_right T
    exact (Set.ncard_pos hfin).mpr ⟨1 % M, hmem⟩
  have hper : ∀ n, n + M ∈ T ↔ n ∈ T := fun n => allHaveSmallPrimeFactor_add_factorial k n
  refine ⟨(c : ℝ) / (M : ℝ), div_pos (Nat.cast_pos.mpr hcpos) hMreal, ?_⟩
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  have hlo : Tendsto (fun b : ℕ => (c : ℝ) / (M : ℝ) - (c : ℝ) / (b : ℝ)) atTop
      (nhds ((c : ℝ) / (M : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (c : ℝ) / (M : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
  have hhi : Tendsto (fun b : ℕ => (c : ℝ) / (M : ℝ) + (c : ℝ) / (b : ℝ)) atTop
      (nhds ((c : ℝ) / (M : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (c : ℝ) / (M : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop M] with b hb
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hMpos hb)
    let q := b / M
    have hqM_le : q * M ≤ b := Nat.div_mul_le_self b M
    have hb_lt : b < (q + 1) * M := by
      have h1 : b % M < M := Nat.mod_lt b hMpos
      have h2 : M * q + b % M = b := Nat.div_add_mod b M
      have h3 : (q + 1) * M = M * q + M := by ring
      omega
    have hcard_ge : q * c ≤ (T ∩ Set.Iio b).ncard := by
      rw [← ncard_periodic_mul T M hper q]
      exact Set.ncard_le_ncard (Set.inter_subset_inter_right T (Set.Iio_subset_Iio hqM_le))
        ((Set.finite_Iio b).inter_of_right T)
    have hq_real : (b : ℝ) / (M : ℝ) - 1 ≤ (q : ℝ) := by
      have h1 : (b : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast le_of_lt hb_lt
      rw [Nat.cast_add, Nat.cast_one] at h1
      rw [sub_le_iff_le_add, div_le_iff₀ hMreal]
      linarith
    have hnum : ((b : ℝ) / (M : ℝ) - 1) * (c : ℝ) ≤ ((T ∩ Set.Iio b).ncard : ℝ) := by
      calc ((b : ℝ) / (M : ℝ) - 1) * (c : ℝ)
          ≤ (q : ℝ) * (c : ℝ) := mul_le_mul_of_nonneg_right hq_real (Nat.cast_nonneg c)
        _ = ((q * c : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((T ∩ Set.Iio b).ncard : ℝ) := by exact_mod_cast hcard_ge
    have hdiv : (((b : ℝ) / (M : ℝ) - 1) * (c : ℝ)) / (b : ℝ) ≤
        ((T ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_right hnum hbpos.le
    have heq : (((b : ℝ) / (M : ℝ) - 1) * (c : ℝ)) / (b : ℝ) =
        (c : ℝ) / (M : ℝ) - (c : ℝ) / (b : ℝ) := by
      field_simp [hbpos.ne', hMreal.ne']
    linarith
  · filter_upwards [eventually_ge_atTop M] with b hb
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hMpos hb)
    let q := b / M
    have hqM_le : q * M ≤ b := Nat.div_mul_le_self b M
    have hb_le : b ≤ (q + 1) * M := by
      have h1 : b % M < M := Nat.mod_lt b hMpos
      have h2 : M * q + b % M = b := Nat.div_add_mod b M
      have h3 : (q + 1) * M = M * q + M := by ring
      omega
    have hcard_le : (T ∩ Set.Iio b).ncard ≤ (q + 1) * c := by
      rw [← ncard_periodic_mul T M hper (q + 1)]
      exact Set.ncard_le_ncard (Set.inter_subset_inter_right T (Set.Iio_subset_Iio hb_le))
        ((Set.finite_Iio ((q + 1) * M)).inter_of_right T)
    have hq_real : (q : ℝ) ≤ (b : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMreal]
      exact_mod_cast hqM_le
    have hnum : ((T ∩ Set.Iio b).ncard : ℝ) ≤ ((b : ℝ) / (M : ℝ) + 1) * (c : ℝ) := by
      calc ((T ∩ Set.Iio b).ncard : ℝ)
          ≤ (((q + 1) * c : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = ((q : ℝ) + 1) * (c : ℝ) := by push_cast; rfl
        _ ≤ ((b : ℝ) / (M : ℝ) + 1) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg c)
    have hdiv : ((T ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) ≤
        (((b : ℝ) / (M : ℝ) + 1) * (c : ℝ)) / (b : ℝ) :=
      div_le_div_of_nonneg_right hnum hbpos.le
    have heq : (((b : ℝ) / (M : ℝ) + 1) * (c : ℝ)) / (b : ℝ) =
        (c : ℝ) / (M : ℝ) + (c : ℝ) / (b : ℝ) := by
      field_simp [hbpos.ne', hMreal.ne']
    linarith

end Erdos929
