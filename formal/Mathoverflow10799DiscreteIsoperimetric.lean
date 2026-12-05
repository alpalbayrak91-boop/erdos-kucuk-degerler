import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Mathoverflow10799

open Finset Real

noncomputable def μ {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ #S * (1 - p) ^ (n - #S)

noncomputable def μFamily {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ F, μ p S

def boundaryCount (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Xor (S ∈ F) (symmDiff S {i} ∈ F)).card

noncomputable def edgeBoundary (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S : Finset (Fin n), μ p S * boundaryCount n F S

abbrev IsMonotoneIncreasing {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  IsUpperSet (↑F : Set (Finset (Fin n)))

private def embed0 {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map Fin.castSuccEmb

private def embed1 {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (S.map Fin.castSuccEmb)

private lemma card_embed0 {n : ℕ} (S : Finset (Fin n)) :
    #(embed0 S) = #S := by
  simp [embed0]

private lemma card_embed1 {n : ℕ} (S : Finset (Fin n)) :
    #(embed1 S) = #S + 1 := by
  rw [embed1, Finset.card_insert_eq_ite]
  simp [Fin.castSucc_ne_last]

private lemma μ_nonneg {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1) (S : Finset (Fin n)) :
    0 ≤ μ p S := by
  unfold μ
  exact mul_nonneg (pow_nonneg (le_of_lt hp) _) (pow_nonneg (by linarith) _)

private lemma μ_embed0 {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    μ p (embed0 S) = (1 - p) * μ p S := by
  have hle : #S ≤ n := by
    simpa using Finset.card_le_univ S
  have hsub : n + 1 - #S = (n - #S) + 1 := by omega
  simp only [μ, card_embed0, hsub, pow_succ]
  ring

private lemma μ_embed1 {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    μ p (embed1 S) = p * μ p S := by
  have hsub : n + 1 - (#S + 1) = n - #S := by omega
  simp only [μ, card_embed1, hsub, pow_succ]
  ring

private lemma symmDiff_embed0_last {n : ℕ} (S : Finset (Fin n)) :
    symmDiff (embed0 S) {Fin.last n} = embed1 S := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;>
    simp [Finset.mem_symmDiff, embed0, embed1, Fin.castSucc_ne_last]

private lemma symmDiff_embed1_last {n : ℕ} (S : Finset (Fin n)) :
    symmDiff (embed1 S) {Fin.last n} = embed0 S := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;>
    simp [Finset.mem_symmDiff, embed0, embed1, Fin.castSucc_ne_last]

private lemma symmDiff_embed0_castSucc {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    symmDiff (embed0 S) {i.castSucc} = embed0 (symmDiff S {i}) := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;>
    simp [Finset.mem_symmDiff, embed0, Fin.castSucc_ne_last, eq_comm]

private lemma symmDiff_embed1_castSucc {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    symmDiff (embed1 S) {i.castSucc} = embed1 (symmDiff S {i}) := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;>
    simp [Finset.mem_symmDiff, embed1, Fin.castSucc_ne_last, eq_comm]

private def splitEquiv (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun
    | (false, S) => embed0 S
    | (true, S) => embed1 S
  invFun T := (decide (Fin.last n ∈ T), Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ T)
  left_inv := by
    rintro ⟨b, S⟩
    cases b
    · apply Prod.ext
      · simp [embed0, Fin.castSucc_ne_last]
      · ext i
        simp [embed0]
    · apply Prod.ext
      · simp [embed1]
      · ext i
        simp [embed1, Fin.castSucc_ne_last]
  right_inv := by
    intro T
    by_cases h : Fin.last n ∈ T
    · ext j
      refine Fin.lastCases ?_ ?_ j <;>
        simp [embed1, h, Fin.castSucc_ne_last]
    · ext j
      refine Fin.lastCases ?_ ?_ j <;>
        simp [embed0, h, Fin.castSucc_ne_last]

private lemma boundaryCount_embed0 {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (hsub : (Finset.univ.filter fun S : Finset (Fin n) ↦ embed0 S ∈ F) ⊆
            (Finset.univ.filter fun S : Finset (Fin n) ↦ embed1 S ∈ F))
    (S : Finset (Fin n)) :
    boundaryCount (n + 1) F (embed0 S) =
      boundaryCount n (Finset.univ.filter fun T ↦ embed0 T ∈ F) S +
        if S ∈ (Finset.univ.filter fun T ↦ embed1 T ∈ F) \
               (Finset.univ.filter fun T ↦ embed0 T ∈ F) then 1 else 0 := by
  classical
  simp only [boundaryCount, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [symmDiff_embed0_castSucc]
  · rw [symmDiff_embed0_last]
    have himp : embed0 S ∈ F → embed1 S ∈ F := by
      intro h0
      have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ embed0 T ∈ F) := by
        simpa using h0
      exact (Finset.mem_filter.mp (hsub hmem)).2
    by_cases h0 : embed0 S ∈ F <;> by_cases h1 : embed1 S ∈ F <;>
      simp_all [Xor]

private lemma boundaryCount_embed1 {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (hsub : (Finset.univ.filter fun S : Finset (Fin n) ↦ embed0 S ∈ F) ⊆
            (Finset.univ.filter fun S : Finset (Fin n) ↦ embed1 S ∈ F))
    (S : Finset (Fin n)) :
    boundaryCount (n + 1) F (embed1 S) =
      boundaryCount n (Finset.univ.filter fun T ↦ embed1 T ∈ F) S +
        if S ∈ (Finset.univ.filter fun T ↦ embed1 T ∈ F) \
               (Finset.univ.filter fun T ↦ embed0 T ∈ F) then 1 else 0 := by
  classical
  simp only [boundaryCount, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [symmDiff_embed1_castSucc]
  · rw [symmDiff_embed1_last]
    have himp : embed0 S ∈ F → embed1 S ∈ F := by
      intro h0
      have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ embed0 T ∈ F) := by
        simpa using h0
      exact (Finset.mem_filter.mp (hsub hmem)).2
    by_cases h0 : embed0 S ∈ F <;> by_cases h1 : embed1 S ∈ F <;>
      simp_all [Xor]

private lemma μFamily_split {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1)))) :
    μFamily p F =
      p * μFamily p (Finset.univ.filter fun S : Finset (Fin n) ↦ embed1 S ∈ F) +
      (1 - p) * μFamily p (Finset.univ.filter fun S : Finset (Fin n) ↦ embed0 S ∈ F) := by
  classical
  have hF : ∑ T ∈ F, μ p T = ∑ T : Finset (Fin (n + 1)), if T ∈ F then μ p T else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext T
    simp
  rw [μFamily, hF]
  rw [← Equiv.sum_comp (splitEquiv n)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [splitEquiv, Equiv.coe_fn_mk, μ_embed1, μ_embed0]
  have h1 : (∑ S : Finset (Fin n), if embed1 S ∈ F then p * μ p S else 0) =
      p * μFamily p (Finset.univ.filter fun S : Finset (Fin n) ↦ embed1 S ∈ F) := by
    unfold μFamily
    rw [Finset.mul_sum, Finset.sum_filter]
  have h0 : (∑ S : Finset (Fin n), if embed0 S ∈ F then (1 - p) * μ p S else 0) =
      (1 - p) * μFamily p (Finset.univ.filter fun S : Finset (Fin n) ↦ embed0 S ∈ F) := by
    unfold μFamily
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [h1, h0]

private lemma edgeBoundary_split {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1))))
    (hsub : (Finset.univ.filter fun S : Finset (Fin n) ↦ embed0 S ∈ F) ⊆
            (Finset.univ.filter fun S : Finset (Fin n) ↦ embed1 S ∈ F)) :
    let F₀ := Finset.univ.filter fun S : Finset (Fin n) ↦ embed0 S ∈ F
    let F₁ := Finset.univ.filter fun S : Finset (Fin n) ↦ embed1 S ∈ F
    edgeBoundary (n + 1) p F =
      p * edgeBoundary n p F₁ + (1 - p) * edgeBoundary n p F₀ +
        (μFamily p F₁ - μFamily p F₀) := by
  classical
  intro F₀ F₁
  unfold edgeBoundary
  rw [← Equiv.sum_comp (splitEquiv n)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [splitEquiv, Equiv.coe_fn_mk, μ_embed1, μ_embed0]
  have h1 : ∀ S : Finset (Fin n),
      (p * μ p S) * (boundaryCount (n + 1) F (embed1 S) : ℝ) =
        p * (μ p S * (boundaryCount n F₁ S : ℝ)) +
          p * (if S ∈ F₁ \ F₀ then μ p S else 0) := by
    intro S
    rw [boundaryCount_embed1 F hsub S, Nat.cast_add]
    split_ifs <;> ring
  have h0 : ∀ S : Finset (Fin n),
      ((1 - p) * μ p S) * (boundaryCount (n + 1) F (embed0 S) : ℝ) =
        (1 - p) * (μ p S * (boundaryCount n F₀ S : ℝ)) +
          (1 - p) * (if S ∈ F₁ \ F₀ then μ p S else 0) := by
    intro S
    rw [boundaryCount_embed0 F hsub S, Nat.cast_add]
    split_ifs <;> ring
  simp_rw [h1, h0, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsdiff :
      p * (∑ S : Finset (Fin n), if S ∈ F₁ \ F₀ then μ p S else 0) +
        (1 - p) * (∑ S : Finset (Fin n), if S ∈ F₁ \ F₀ then μ p S else 0) =
      μFamily p F₁ - μFamily p F₀ := by
    have hsum : (∑ S : Finset (Fin n), if S ∈ F₁ \ F₀ then μ p S else 0) =
        ∑ S ∈ F₁ \ F₀, μ p S := by
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp
    rw [hsum]
    have hadd := Finset.sum_sdiff (f := μ p) hsub
    unfold μFamily
    linarith
  linarith

private lemma scalar_isoperimetric_step {p a b : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hb : 0 ≤ b) (hba : b ≤ a) :
    let m := p * a + (1 - p) * b
    m * Real.logb p m / p ≤
      p * (a * Real.logb p a / p) + (1 - p) * (b * Real.logb p b / p) + (a - b) := by
  intro m
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hlogp_neg : Real.log p < 0 := Real.log_neg hp hp'
  have hlogp_ne : Real.log p ≠ 0 := ne_of_lt hlogp_neg
  have hpos : 0 < p * (-Real.log p) := mul_pos hp (neg_pos.mpr hlogp_neg)
  let h : ℝ → ℝ := fun x ↦
    p * (-Real.log p) * (x - b) - p * (x * Real.log x) - (1 - p) * (b * Real.log b) +
      (p * x + (1 - p) * b) * Real.log (p * x + (1 - p) * b)
  have hid :
      p * (-Real.log p) *
        ((p * (a * Real.logb p a / p) + (1 - p) * (b * Real.logb p b / p) + (a - b)) -
          m * Real.logb p m / p) = h a := by
    simp only [h, m, Real.logb]
    field_simp [hp_ne, hlogp_ne]
    ring
  suffices hmain : 0 ≤ h a by
    have hmul : 0 ≤ p * (-Real.log p) *
        ((p * (a * Real.logb p a / p) + (1 - p) * (b * Real.logb p b / p) + (a - b)) -
          m * Real.logb p m / p) := by
      rw [hid]
      exact hmain
    have hdiff : 0 ≤
        (p * (a * Real.logb p a / p) + (1 - p) * (b * Real.logb p b / p) + (a - b)) -
          m * Real.logb p m / p :=
      nonneg_of_mul_nonneg_right hmul hpos
    linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rcases eq_or_lt_of_le hba with rfl | ha_pos
    · simp [h]
    · have hlog_pa : Real.log (p * a) = Real.log p + Real.log a :=
        Real.log_mul hp_ne (ne_of_gt ha_pos)
      have hzero : h a = 0 := by
        simp only [h, mul_zero, sub_zero, add_zero, hlog_pa]
        ring
      linarith
  · have hderiv : ∀ x ∈ Set.Icc b a,
        HasDerivAt h (p * Real.log ((p * x + (1 - p) * b) / (p * x))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hb_pos hx.1
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hmx_pos : 0 < p * x + (1 - p) * b := by nlinarith
      have hmx_ne : p * x + (1 - p) * b ≠ 0 := ne_of_gt hmx_pos
      have h1 : HasDerivAt (fun y ↦ p * (-Real.log p) * (y - b))
          (p * (-Real.log p) * 1) x :=
        ((hasDerivAt_id x).sub_const b).const_mul (p * (-Real.log p))
      have h2 : HasDerivAt (fun y ↦ p * (y * Real.log y))
          (p * (1 * Real.log x + x * x⁻¹)) x :=
        ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx_ne)).const_mul p
      have h3 : HasDerivAt (fun _ : ℝ ↦ (1 - p) * (b * Real.log b)) 0 x :=
        hasDerivAt_const x ((1 - p) * (b * Real.log b))
      have hlin : HasDerivAt (fun y ↦ p * y + (1 - p) * b) (p * 1) x :=
        ((hasDerivAt_id x).const_mul p).add_const ((1 - p) * b)
      have h4 : HasDerivAt (fun y ↦ (p * y + (1 - p) * b) * Real.log (p * y + (1 - p) * b))
          (p * 1 * Real.log (p * x + (1 - p) * b) +
            (p * x + (1 - p) * b) * (p * 1 / (p * x + (1 - p) * b))) x :=
        hlin.mul (hlin.log hmx_ne)
      have hraw := ((h1.sub h2).sub h3).add h4
      have hlog_eq :
          Real.log ((p * x + (1 - p) * b) / (p * x)) =
            Real.log (p * x + (1 - p) * b) - (Real.log p + Real.log x) := by
        rw [Real.log_div hmx_ne (mul_ne_zero hp_ne hx_ne), Real.log_mul hp_ne hx_ne]
      have hval :
          p * (-Real.log p) * 1 - p * (1 * Real.log x + x * x⁻¹) - 0 +
            (p * 1 * Real.log (p * x + (1 - p) * b) +
              (p * x + (1 - p) * b) * (p * 1 / (p * x + (1 - p) * b))) =
          p * Real.log ((p * x + (1 - p) * b) / (p * x)) := by
        rw [hlog_eq]
        field_simp [hx_ne, hmx_ne]
        ring
      rwa [hval] at hraw
    have hmono : MonotoneOn h (Set.Icc b a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc b a) ?_ ?_ ?_
      · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc : x ∈ Set.Icc b a := interior_subset hx
        rw [(hderiv x hxIcc).deriv]
        have hx_pos : 0 < x := lt_of_lt_of_le hb_pos hxIcc.1
        have hratio : 1 ≤ (p * x + (1 - p) * b) / (p * x) :=
          (one_le_div (mul_pos hp hx_pos)).mpr (by nlinarith)
        exact mul_nonneg (le_of_lt hp) (Real.log_nonneg hratio)
    have hle : h b ≤ h a :=
      hmono (Set.left_mem_Icc.mpr hba) (Set.right_mem_Icc.mpr hba) hba
    have hb0 : h b = 0 := by
      simp only [h]
      have hpb : p * b + (1 - p) * b = b := by ring
      rw [hpb]
      ring
    linarith

theorem discrete_isoperimetric_inequality (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F) :
    let m := μFamily p F
    edgeBoundary n p F ≥ m * Real.logb p m / p := by
  induction n with
  | zero =>
    dsimp only
    have hedge : edgeBoundary 0 p F = 0 := by
      simp [edgeBoundary, boundaryCount]
    rw [hedge]
    by_cases hmem : (∅ : Finset (Fin 0)) ∈ F
    · have hFeq : F = {∅} := by
        ext S
        have hS : S = ∅ := Subsingleton.elim S ∅
        subst hS
        simp [hmem]
      have hm : μFamily p F = 1 := by
        simp [hFeq, μFamily, μ]
      simp [hm]
    · have hFeq : F = ∅ := by
        ext S
        have hS : S = ∅ := Subsingleton.elim S ∅
        subst hS
        simp [hmem]
      have hm : μFamily p F = 0 := by
        simp [hFeq, μFamily]
      simp [hm]
  | succ n ih =>
    dsimp only
    let F₀ : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ embed0 S ∈ F
    let F₁ : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ embed1 S ∈ F
    have hF₀ : IsMonotoneIncreasing F₀ := by
      intro S T hST hS
      have hS' : embed0 S ∈ F := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      have hsub : embed0 S ≤ embed0 T := Finset.map_subset_map.mpr hST
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hF hsub hS'⟩)
    have hF₁ : IsMonotoneIncreasing F₁ := by
      intro S T hST hS
      have hS' : embed1 S ∈ F := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      have hsub : embed1 S ≤ embed1 T :=
        Finset.insert_subset_insert (Fin.last n) (Finset.map_subset_map.mpr hST)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hF hsub hS'⟩)
    have hsub : F₀ ⊆ F₁ := by
      intro S hS
      have hS' : embed0 S ∈ F := (Finset.mem_filter.mp hS).2
      have hle : embed0 S ≤ embed1 S := Finset.subset_insert (Fin.last n) (S.map Fin.castSuccEmb)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hF hle hS'⟩
    have hb_nonneg : 0 ≤ μFamily p F₀ :=
      Finset.sum_nonneg fun S _ ↦ μ_nonneg hp hp' S
    have hba : μFamily p F₀ ≤ μFamily p F₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦ μ_nonneg hp hp' S
    have ih₀ : edgeBoundary n p F₀ ≥ μFamily p F₀ * Real.logb p (μFamily p F₀) / p :=
      ih F₀ hF₀
    have ih₁ : edgeBoundary n p F₁ ≥ μFamily p F₁ * Real.logb p (μFamily p F₁) / p :=
      ih F₁ hF₁
    have hμ : μFamily p F = p * μFamily p F₁ + (1 - p) * μFamily p F₀ :=
      μFamily_split p F
    have hbd : edgeBoundary (n + 1) p F =
        p * edgeBoundary n p F₁ + (1 - p) * edgeBoundary n p F₀ +
          (μFamily p F₁ - μFamily p F₀) :=
      edgeBoundary_split p F hsub
    have hscalar := scalar_isoperimetric_step hp hp' hb_nonneg hba
    dsimp only at hscalar
    rw [hμ, hbd]
    have h1 : p * (μFamily p F₁ * Real.logb p (μFamily p F₁) / p) ≤
        p * edgeBoundary n p F₁ :=
      mul_le_mul_of_nonneg_left ih₁ (le_of_lt hp)
    have h0 : (1 - p) * (μFamily p F₀ * Real.logb p (μFamily p F₀) / p) ≤
        (1 - p) * edgeBoundary n p F₀ :=
      mul_le_mul_of_nonneg_left ih₀ (by linarith)
    linarith

end Mathoverflow10799
