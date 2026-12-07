module

public import FormalConjecturesForMathlib.Geometry.«2d»
public import FormalConjecturesForMathlib.Geometry.OrdinaryLines
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdos Problem 210: Sharp Even Upper Bound `2 * f(n) <= n` (Boroczky Construction)

Proves `Erdos210.erdos_210.variants.even_upper_bound` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/210.lean`):
for every even `n >= 6`, `2 * f n <= n` (in fact `f (2 * m) <= m` for all `m >= 3`),
using the projective transformation of a regular `m`-gon together with its `m` points
at infinity corresponding to side and diagonal directions (Boroczky 1968;
Green-Tao 2013, Proposition 2.1).
-/

@[expose] public section

namespace Erdos210

open EuclideanGeometry Filter

/-- The sharp ordinary-line guarantee for noncollinear sets of `n` points.
Copied verbatim from `FormalConjectures/ErdosProblems/210.lean`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

theorem f_le {n : ℕ} {s : Finset ℝ²} (hn : s.card = n)
    (hs : ¬ Collinear ℝ (s : Set ℝ²)) : f n ≤ (ordinaryLines s).card :=
  csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨s, hn, hs, rfl⟩

namespace EvenUpperBound

lemma eq_of_mul_eq_sub {m a b : ℕ} {t : ℤ} (ha : a < m) (hb : b < m)
    (h : t * (m : ℤ) = (a : ℤ) - (b : ℤ)) : a = b := by
  have ht0 : t = 0 := by
    by_contra ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have : t ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ t := by omega
      nlinarith
  rw [ht0, zero_mul] at h
  omega

noncomputable def beta (m : ℕ) : ℝ := Real.pi / (2 * (m : ℝ))

noncomputable def theta (m i : ℕ) : ℝ := 2 * Real.pi * (i : ℝ) / (m : ℝ)

noncomputable def phi (m k : ℕ) : ℝ := Real.pi * (k : ℝ) / (m : ℝ)

noncomputable def denom (m : ℕ) (x y z : ℝ) : ℝ :=
  Real.cos (beta m) * x + Real.sin (beta m) * y + 2 * z

noncomputable def projPt (m : ℕ) (x y z : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x / denom m x y z, y / denom m x y z]

noncomputable def Px (m i : ℕ) : ℝ := Real.cos (theta m i)
noncomputable def Py (m i : ℕ) : ℝ := Real.sin (theta m i)
noncomputable def Qx (m k : ℕ) : ℝ := -Real.sin (phi m k)
noncomputable def Qy (m k : ℕ) : ℝ := Real.cos (phi m k)

noncomputable def P (m i : ℕ) : ℝ² := projPt m (Px m i) (Py m i) 1
noncomputable def Q (m k : ℕ) : ℝ² := projPt m (Qx m k) (Qy m k) 0

lemma denom_linear (m : ℕ) (a b x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    denom m (a * x₁ + b * x₂) (a * y₁ + b * y₂) (a * z₁ + b * z₂) =
      a * denom m x₁ y₁ z₁ + b * denom m x₂ y₂ z₂ := by
  unfold denom; ring

lemma denom_P_pos (m i : ℕ) : 0 < denom m (Px m i) (Py m i) 1 := by
  unfold denom Px Py
  have hcos : Real.cos (beta m) * Real.cos (theta m i) +
      Real.sin (beta m) * Real.sin (theta m i) = Real.cos (beta m - theta m i) := by
    rw [Real.cos_sub]
  have hge : -1 ≤ Real.cos (beta m - theta m i) := Real.neg_one_le_cos _
  linarith

lemma denom_P_ne_zero (m i : ℕ) : denom m (Px m i) (Py m i) 1 ≠ 0 :=
  ne_of_gt (denom_P_pos m i)

lemma denom_Q_ne_zero {m : ℕ} (hm : 0 < m) (k : ℕ) :
    denom m (Qx m k) (Qy m k) 0 ≠ 0 := by
  unfold denom Qx Qy
  have hsin : Real.cos (beta m) * (-Real.sin (phi m k)) +
      Real.sin (beta m) * Real.cos (phi m k) + 2 * 0 = Real.sin (beta m - phi m k) := by
    rw [Real.sin_sub]; ring
  rw [hsin]
  intro hzero
  rw [Real.sin_eq_zero_iff] at hzero
  obtain ⟨t, ht⟩ := hzero
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (t : ℝ) * (2 * (m : ℝ)) = 1 - 2 * (k : ℝ) := by
    have h2 : (t : ℝ) * Real.pi = Real.pi / (2 * (m : ℝ)) - Real.pi * (k : ℝ) / (m : ℝ) := ht
    have h3 : (t : ℝ) * (2 * (m : ℝ)) * Real.pi = (1 - 2 * (k : ℝ)) * Real.pi := by
      field_simp at h2 ⊢
      linarith
    exact mul_right_cancel₀ (ne_of_gt hpi) h3
  have h_int : ((t * (2 * (m : ℤ)) : ℤ) : ℝ) = ((1 - 2 * (k : ℤ) : ℤ) : ℝ) := by
    push_cast; linarith
  have h_eq : t * (2 * (m : ℤ)) = 1 - 2 * (k : ℤ) := Int.cast_injective h_int
  have h_even : 2 * (t * (m : ℤ) + (k : ℤ)) = 1 := by linarith
  omega

lemma projPt_eq_imp {m : ℕ} {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hd₁ : denom m x₁ y₁ z₁ ≠ 0) (hd₂ : denom m x₂ y₂ z₂ ≠ 0)
    (heq : projPt m x₁ y₁ z₁ = projPt m x₂ y₂ z₂) :
    x₁ = (denom m x₁ y₁ z₁ / denom m x₂ y₂ z₂) * x₂ ∧
    y₁ = (denom m x₁ y₁ z₁ / denom m x₂ y₂ z₂) * y₂ ∧
    z₁ = (denom m x₁ y₁ z₁ / denom m x₂ y₂ z₂) * z₂ := by
  set d₁ := denom m x₁ y₁ z₁ with hd1_def
  set d₂ := denom m x₂ y₂ z₂ with hd2_def
  have h0 : x₁ / d₁ = x₂ / d₂ := by
    have := congrArg (fun p : ℝ² => p 0) heq
    simpa [projPt, hd1_def, hd2_def] using this
  have h1 : y₁ / d₁ = y₂ / d₂ := by
    have := congrArg (fun p : ℝ² => p 1) heq
    simpa [projPt, hd1_def, hd2_def] using this
  have hx : x₁ = (d₁ / d₂) * x₂ := by
    field_simp [hd₁, hd₂] at h0 ⊢; linarith
  have hy : y₁ = (d₁ / d₂) * y₂ := by
    field_simp [hd₁, hd₂] at h1 ⊢; linarith
  have hz : z₁ = (d₁ / d₂) * z₂ := by
    have hdef₁ : d₁ = Real.cos (beta m) * x₁ + Real.sin (beta m) * y₁ + 2 * z₁ := hd1_def
    have hdef₂ : d₂ = Real.cos (beta m) * x₂ + Real.sin (beta m) * y₂ + 2 * z₂ := hd2_def
    rw [hx, hy] at hdef₁
    field_simp [hd₂] at hdef₁ ⊢
    have hsub : d₁ * (Real.cos (beta m) * x₂ + Real.sin (beta m) * y₂ + 2 * z₂) = d₁ * d₂ := by
      rw [← hdef₂]
    linarith
  exact ⟨hx, hy, hz⟩

lemma projPt_mem_line_of_lincomb {m : ℕ} {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ a b : ℝ}
    (hd₁ : denom m x₁ y₁ z₁ ≠ 0) (hd₂ : denom m x₂ y₂ z₂ ≠ 0)
    (hd₃ : denom m x₃ y₃ z₃ ≠ 0)
    (hx : x₃ = a * x₁ + b * x₂) (hy : y₃ = a * y₁ + b * y₂) (hz : z₃ = a * z₁ + b * z₂) :
    projPt m x₃ y₃ z₃ ∈ line[ℝ, projPt m x₁ y₁ z₁, projPt m x₂ y₂ z₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  set d₁ := denom m x₁ y₁ z₁
  set d₂ := denom m x₂ y₂ z₂
  set d₃ := denom m x₃ y₃ z₃
  refine ⟨b * d₂ / d₃, ?_⟩
  have hd3_eq : d₃ = a * d₁ + b * d₂ := by
    dsimp only [d₁, d₂, d₃]
    rw [hx, hy, hz, denom_linear]
  ext j
  revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp [AffineMap.lineMap_apply_module', projPt]
    change (b * d₂ / d₃) * (x₂ / d₂ - x₁ / d₁) + x₁ / d₁ = x₃ / d₃
    field_simp [hd₁, hd₂, hd₃]
    rw [hx, hd3_eq]
    ring
  · simp [AffineMap.lineMap_apply_module', projPt]
    change (b * d₂ / d₃) * (y₂ / d₂ - y₁ / d₁) + y₁ / d₁ = y₃ / d₃
    field_simp [hd₁, hd₂, hd₃]
    rw [hy, hd3_eq]
    ring

lemma P_ne_Q {m : ℕ} (hm : 0 < m) (i k : ℕ) : P m i ≠ Q m k := by
  intro heq
  have h := projPt_eq_imp (denom_P_ne_zero m i) (denom_Q_ne_zero hm k) heq
  have hz := h.2.2
  simp at hz

lemma P_injOn {m : ℕ} (hm : 0 < m) : Set.InjOn (P m) (Finset.range m) := by
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h := projPt_eq_imp (denom_P_ne_zero m i) (denom_P_ne_zero m j) heq
  have hr : denom m (Px m i) (Py m i) 1 / denom m (Px m j) (Py m j) 1 = 1 := by
    linarith [h.2.2]
  have hcos : Real.cos (theta m i) = Real.cos (theta m j) := by
    have := h.1; rw [hr, one_mul] at this; exact this
  have hsin : Real.sin (theta m i) = Real.sin (theta m j) := by
    have := h.2.1; rw [hr, one_mul] at this; exact this
  have hcos_diff : Real.cos (theta m i - theta m j) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [Real.cos_sq_add_sin_sq (theta m j)]
  rw [Real.cos_eq_one_iff] at hcos_diff
  obtain ⟨t, ht⟩ := hcos_diff
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h_real : ((t * (m : ℤ) : ℤ) : ℝ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) := by
    have h2 : (t : ℝ) * (2 * Real.pi) = 2 * Real.pi * (i : ℝ) / (m : ℝ) -
        2 * Real.pi * (j : ℝ) / (m : ℝ) := ht
    have h3 : (t : ℝ) * (m : ℝ) * (2 * Real.pi) = ((i : ℝ) - (j : ℝ)) * (2 * Real.pi) := by
      field_simp at h2 ⊢; linarith
    have h4 := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h3
    push_cast; linarith
  exact eq_of_mul_eq_sub hi hj (Int.cast_injective h_real)

lemma Q_injOn {m : ℕ} (hm : 0 < m) : Set.InjOn (Q m) (Finset.range m) := by
  intro k hk l hl heq
  simp only [Finset.coe_range, Set.mem_Iio] at hk hl
  have h := projPt_eq_imp (denom_Q_ne_zero hm k) (denom_Q_ne_zero hm l) heq
  set r := denom m (Qx m k) (Qy m k) 0 / denom m (Qx m l) (Qy m l) 0
  have hx : -Real.sin (phi m k) = r * (-Real.sin (phi m l)) := h.1
  have hy : Real.cos (phi m k) = r * Real.cos (phi m l) := h.2.1
  have hsin_diff : Real.sin (phi m k - phi m l) = 0 := by
    rw [Real.sin_sub]
    have h1 : Real.sin (phi m k) = r * Real.sin (phi m l) := by linarith
    rw [h1, hy]; ring
  rw [Real.sin_eq_zero_iff] at hsin_diff
  obtain ⟨t, ht⟩ := hsin_diff
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h_real : ((t * (m : ℤ) : ℤ) : ℝ) = (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) := by
    have h2 : (t : ℝ) * Real.pi = Real.pi * (k : ℝ) / (m : ℝ) - Real.pi * (l : ℝ) / (m : ℝ) := ht
    have h3 : (t : ℝ) * (m : ℝ) * Real.pi = ((k : ℝ) - (l : ℝ)) * Real.pi := by
      field_simp at h2 ⊢; linarith
    have h4 := mul_right_cancel₀ (ne_of_gt hpi) h3
    push_cast; linarith
  exact eq_of_mul_eq_sub hk hl (Int.cast_injective h_real)

noncomputable def boroczkySet (m : ℕ) : Finset ℝ² := by
  classical
  exact (Finset.range m).image (P m) ∪ (Finset.range m).image (Q m)

lemma boroczkySet_card {m : ℕ} (hm : 0 < m) : (boroczkySet m).card = 2 * m := by
  classical
  unfold boroczkySet
  have hdisj : Disjoint ((Finset.range m).image (P m)) ((Finset.range m).image (Q m)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_image] at hp hq
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨k, _, hk⟩ := hq
    exact P_ne_Q hm i k hk.symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (P_injOn hm),
    Finset.card_image_of_injOn (Q_injOn hm),
    Finset.card_range]
  omega

lemma boroczkySet_not_collinear {m : ℕ} (hm : 3 ≤ m) :
    ¬ Collinear ℝ ((boroczkySet m : Finset ℝ²) : Set ℝ²) := by
  classical
  intro hcol
  have hm_pos : 0 < m := by omega
  have hP0 : P m 0 ∈ (boroczkySet m : Set ℝ²) := by
    simp only [Finset.mem_coe, boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨0, by omega, rfl⟩
  have hP1 : P m 1 ∈ (boroczkySet m : Set ℝ²) := by
    simp only [Finset.mem_coe, boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨1, by omega, rfl⟩
  have hP2 : P m 2 ∈ (boroczkySet m : Set ℝ²) := by
    simp only [Finset.mem_coe, boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨2, by omega, rfl⟩
  have hne : P m 0 ≠ P m 1 := by
    intro heq
    have := P_injOn hm_pos (by simp; omega) (by simp; omega) heq
    omega
  have hmem : P m 2 ∈ line[ℝ, P m 0, P m 1] :=
    hcol.mem_affineSpan_of_mem_of_ne hP0 hP1 hP2 hne
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  set d₀ := denom m (Px m 0) (Py m 0) 1 with hd0_def
  set d₁ := denom m (Px m 1) (Py m 1) 1 with hd1_def
  set d₂ := denom m (Px m 2) (Py m 2) 1 with hd2_def
  have hd₀ : d₀ ≠ 0 := denom_P_ne_zero m 0
  have hd₁ : d₁ ≠ 0 := denom_P_ne_zero m 1
  have hd₂ : d₂ ≠ 0 := denom_P_ne_zero m 2
  set a := (1 - t) * (d₂ / d₀)
  set b := t * (d₂ / d₁)
  have h0_coord : t * (Px m 1 / d₁ - Px m 0 / d₀) + Px m 0 / d₀ = Px m 2 / d₂ := by
    have := congrArg (fun p : ℝ² => p 0) ht
    simpa [AffineMap.lineMap_apply_module', P, projPt, hd0_def, hd1_def, hd2_def] using this
  have h1_coord : t * (Py m 1 / d₁ - Py m 0 / d₀) + Py m 0 / d₀ = Py m 2 / d₂ := by
    have := congrArg (fun p : ℝ² => p 1) ht
    simpa [AffineMap.lineMap_apply_module', P, projPt, hd0_def, hd1_def, hd2_def] using this
  have hx : Px m 2 = a * Px m 0 + b * Px m 1 := by
    dsimp only [a, b]
    field_simp [hd₀, hd₁, hd₂] at h0_coord ⊢; linarith
  have hy : Py m 2 = a * Py m 0 + b * Py m 1 := by
    dsimp only [a, b]
    field_simp [hd₀, hd₁, hd₂] at h1_coord ⊢; linarith
  have hab : a + b = 1 := by
    have hdef0 : d₀ = Real.cos (beta m) * Px m 0 + Real.sin (beta m) * Py m 0 + 2 * 1 := hd0_def
    have hdef1 : d₁ = Real.cos (beta m) * Px m 1 + Real.sin (beta m) * Py m 1 + 2 * 1 := hd1_def
    have hdef2 : d₂ = Real.cos (beta m) * Px m 2 + Real.sin (beta m) * Py m 2 + 2 * 1 := hd2_def
    have hlin : a * d₀ + b * d₁ = d₂ := by
      dsimp only [a, b]; field_simp [hd₀, hd₁]; ring
    rw [hx, hy] at hdef2
    rw [hdef0, hdef1, hdef2] at hlin
    linarith
  set α := theta m 1
  have hth0 : theta m 0 = 0 := by unfold theta; simp
  have hth2 : theta m 2 = 2 * α := by unfold α theta; push_cast; ring
  have hPx0 : Px m 0 = 1 := by unfold Px; rw [hth0, Real.cos_zero]
  have hPy0 : Py m 0 = 0 := by unfold Py; rw [hth0, Real.sin_zero]
  have hPx1 : Px m 1 = Real.cos α := rfl
  have hPy1 : Py m 1 = Real.sin α := rfl
  have hPx2 : Px m 2 = 2 * (Real.cos α) ^ 2 - 1 := by
    unfold Px; rw [hth2, Real.cos_two_mul]
  have hPy2 : Py m 2 = 2 * Real.sin α * Real.cos α := by
    unfold Py; rw [hth2, Real.sin_two_mul]
  have hsin_pos : 0 < Real.sin α := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold α theta
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      positivity
    · unfold α theta
      have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [div_lt_iff₀ (by linarith)]
      push_cast
      nlinarith
  have hb_eq : b = 2 * Real.cos α := by
    rw [hPy2, hPy0, hPy1] at hy
    have : (b - 2 * Real.cos α) * Real.sin α = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hcos_eq : Real.cos α = 1 := by
    rw [hPx2, hPx0, hPx1, hb_eq] at hx
    linarith
  have hsin_zero : Real.sin α = 0 := by
    have := Real.sin_sq_add_cos_sq α
    rw [hcos_eq] at this
    nlinarith
  linarith

lemma Q_mem_line_Q_Q {m : ℕ} (hm : 0 < m) {k₁ k₂ k₃ : ℕ}
    (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hne : k₁ ≠ k₂) :
    Q m k₃ ∈ line[ℝ, Q m k₁, Q m k₂] := by
  set s := Real.sin (phi m k₂ - phi m k₁)
  have hs : s ≠ 0 := by
    intro hzero
    rw [Real.sin_eq_zero_iff] at hzero
    obtain ⟨t, ht⟩ := hzero
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h_real : ((t * (m : ℤ) : ℤ) : ℝ) = (((k₂ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) := by
      have h2 : (t : ℝ) * Real.pi = Real.pi * (k₂ : ℝ) / (m : ℝ) - Real.pi * (k₁ : ℝ) / (m : ℝ) := ht
      have h3 : (t : ℝ) * (m : ℝ) * Real.pi = ((k₂ : ℝ) - (k₁ : ℝ)) * Real.pi := by
        field_simp at h2 ⊢; linarith
      have h4 := mul_right_cancel₀ (ne_of_gt hpi) h3
      push_cast; linarith
    exact hne (eq_of_mul_eq_sub hk₂ hk₁ (Int.cast_injective h_real)).symm
  apply projPt_mem_line_of_lincomb (denom_Q_ne_zero hm k₁) (denom_Q_ne_zero hm k₂)
    (denom_Q_ne_zero hm k₃)
    (a := Real.sin (phi m k₂ - phi m k₃) / s)
    (b := Real.sin (phi m k₃ - phi m k₁) / s)
  · unfold Qx
    field_simp [hs]
    dsimp only [s]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · unfold Qy
    field_simp [hs]
    dsimp only [s]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · ring

lemma P_sub_P_eq_smul_Q {m : ℕ} (hm : 0 < m) {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    ∃ c : ℝ, c ≠ 0 ∧
      Px m j - Px m i = c * Qx m ((i + j) % m) ∧
      Py m j - Py m i = c * Qy m ((i + j) % m) := by
  set k := (i + j) % m
  set q := (i + j) / m
  have hdiv : i + j = q * m + k := by
    dsimp only [q, k]; linarith [Nat.div_add_mod (i + j) m]
  set half_sum := (theta m i + theta m j) / 2
  set half_diff := (theta m j - theta m i) / 2
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hhs : half_sum = phi m k + (q : ℝ) * Real.pi := by
    dsimp only [half_sum, theta, phi]
    have hdiv_r : (i : ℝ) + (j : ℝ) = (q : ℝ) * (m : ℝ) + (k : ℝ) := by exact_mod_cast hdiv
    field_simp [hm_ne]
    nlinarith
  have hsin_hs : Real.sin half_sum = (-1 : ℝ) ^ q * Real.sin (phi m k) := by
    rw [hhs, Real.sin_add_nat_mul_pi]
  have hcos_hs : Real.cos half_sum = (-1 : ℝ) ^ q * Real.cos (phi m k) := by
    rw [hhs, Real.cos_add_nat_mul_pi]
  set c := 2 * (-1 : ℝ) ^ q * Real.sin half_diff
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hc
    have hsin0 : Real.sin half_diff = 0 := by
      have hpow : ((-1 : ℝ) ^ q) ≠ 0 := pow_ne_zero q (by norm_num)
      have : 2 * (-1 : ℝ) ^ q ≠ 0 := mul_ne_zero (by norm_num) hpow
      exact (mul_eq_zero.mp hc).resolve_left this
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨t, ht⟩ := hsin0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h_real : ((t * (m : ℤ) : ℤ) : ℝ) = (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) := by
      have h2 : (t : ℝ) * Real.pi = (2 * Real.pi * (j : ℝ) / (m : ℝ) -
          2 * Real.pi * (i : ℝ) / (m : ℝ)) / 2 := ht
      have h3 : (t : ℝ) * (m : ℝ) * Real.pi = ((j : ℝ) - (i : ℝ)) * Real.pi := by
        field_simp at h2 ⊢; linarith
      have h4 := mul_right_cancel₀ (ne_of_gt hpi) h3
      push_cast; linarith
    exact hne (eq_of_mul_eq_sub hj hi (Int.cast_injective h_real)).symm
  · unfold Px Qx
    have h1 : Real.cos (theta m j) - Real.cos (theta m i) =
        -2 * Real.sin ((theta m j + theta m i) / 2) * Real.sin ((theta m j - theta m i) / 2) :=
      Real.cos_sub_cos (theta m j) (theta m i)
    have h2 : (theta m j + theta m i) / 2 = half_sum := by dsimp only [half_sum]; ring
    rw [h1, h2, hsin_hs]
    dsimp only [c, half_diff]; ring
  · unfold Py Qy
    have h1 : Real.sin (theta m j) - Real.sin (theta m i) =
        2 * Real.sin ((theta m j - theta m i) / 2) * Real.cos ((theta m j + theta m i) / 2) :=
      Real.sin_sub_sin (theta m j) (theta m i)
    have h2 : (theta m j + theta m i) / 2 = half_sum := by dsimp only [half_sum]; ring
    rw [h1, h2, hcos_hs]
    dsimp only [c, half_diff]; ring

lemma Q_mem_line_P_P {m : ℕ} (hm : 0 < m) {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    Q m ((i + j) % m) ∈ line[ℝ, P m i, P m j] := by
  obtain ⟨c, hc, hx, hy⟩ := P_sub_P_eq_smul_Q hm hi hj hne
  apply projPt_mem_line_of_lincomb (denom_P_ne_zero m i) (denom_P_ne_zero m j)
    (denom_Q_ne_zero hm ((i + j) % m)) (a := -1 / c) (b := 1 / c)
  · field_simp [hc]; linarith
  · field_simp [hc]; linarith
  · field_simp [hc]; ring

lemma P_mem_line_P_Q {m : ℕ} (hm : 0 < m) {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    P m j ∈ line[ℝ, P m i, Q m ((i + j) % m)] := by
  obtain ⟨c, _, hx, hy⟩ := P_sub_P_eq_smul_Q hm hi hj hne
  apply projPt_mem_line_of_lincomb (denom_P_ne_zero m i)
    (denom_Q_ne_zero hm ((i + j) % m)) (denom_P_ne_zero m j) (a := 1) (b := c)
  · linarith
  · linarith
  · ring

lemma not_mem_ordinaryLines_of_third {s : Finset ℝ²} {a b c : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hmem : c ∈ line[ℝ, a, b]) :
    line[ℝ, a, b] ∉ ordinaryLines s := by
  classical
  intro hord
  have hcard := (mem_ordinaryLines.mp hord).2
  have ha_mem : a ∈ line[ℝ, a, b] := left_mem_affineSpan_pair ℝ a b
  have hb_mem : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
  have hsub : ({a, b, c} : Finset ℝ²) ⊆ s.filter fun p => p ∈ line[ℝ, a, b] := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    rcases hp with rfl | rfl | rfl
    · exact ⟨ha, ha_mem⟩
    · exact ⟨hb, hb_mem⟩
    · exact ⟨hc, hmem⟩
  have h3 : ({a, b, c} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
    simp [hab, hca.symm]
  have hle := Finset.card_le_card hsub
  omega

open scoped Classical in
lemma ordinaryLines_boroczkySet_subset {m : ℕ} (hm : 3 ≤ m) :
    ordinaryLines (boroczkySet m) ⊆
      (Finset.range m).image (fun i => line[ℝ, P m i, Q m ((2 * i) % m)]) := by
  have hm_pos : 0 < m := by omega
  intro L hL
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
  have ha' := ha
  have hb' := hb
  simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha' hb'
  rcases ha' with ⟨i, hi, rfl⟩ | ⟨k₁, hk₁, rfl⟩
  · rcases hb' with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
    · have hij : i ≠ j := fun h => hab (by rw [h])
      have hQ_mem : Q m ((i + j) % m) ∈ boroczkySet m := by
        simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨(i + j) % m, Nat.mod_lt _ hm_pos, rfl⟩
      exact False.elim (not_mem_ordinaryLines_of_third ha hb hQ_mem hab
        (P_ne_Q hm_pos i _).symm (P_ne_Q hm_pos j _).symm
        (Q_mem_line_P_P hm_pos hi hj hij) hL)
    · set j := (m + k - i) % m
      have hj : j < m := Nat.mod_lt _ hm_pos
      have hsum : (i + j) % m = k := by
        dsimp only [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : i + (m + k - i) = m + k := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
      by_cases hij : i = j
      · have hk_eq : k = (2 * i) % m := by
          rw [← hsum, ← hij]; congr 1; omega
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_range.mpr hi, by rw [hk_eq]⟩
      · have hPj_mem : P m j ∈ boroczkySet m := by
          simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inl ⟨j, hj, rfl⟩
        have hPj_ne_Pi : P m j ≠ P m i := fun heq =>
          hij (P_injOn hm_pos (by simp; omega) (by simp; omega) heq).symm
        have hmem_line : P m j ∈ line[ℝ, P m i, Q m k] := by
          rw [← hsum]; exact P_mem_line_P_Q hm_pos hi hj hij
        exact False.elim (not_mem_ordinaryLines_of_third ha hb hPj_mem hab
          hPj_ne_Pi (P_ne_Q hm_pos j k) hmem_line hL)
  · rcases hb' with ⟨i, hi, rfl⟩ | ⟨k₂, hk₂, rfl⟩
    · rw [AffineSubspace.affineSpan_pair_comm] at hL ⊢
      set j := (m + k₁ - i) % m
      have hj : j < m := Nat.mod_lt _ hm_pos
      have hsum : (i + j) % m = k₁ := by
        dsimp only [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : i + (m + k₁ - i) = m + k₁ := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hk₁]
      by_cases hij : i = j
      · have hk_eq : k₁ = (2 * i) % m := by
          rw [← hsum, ← hij]; congr 1; omega
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_range.mpr hi, by rw [hk_eq]⟩
      · have hPj_mem : P m j ∈ boroczkySet m := by
          simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inl ⟨j, hj, rfl⟩
        have hPj_ne_Pi : P m j ≠ P m i := fun heq =>
          hij (P_injOn hm_pos (by simp; omega) (by simp; omega) heq).symm
        have hmem_line : P m j ∈ line[ℝ, P m i, Q m k₁] := by
          rw [← hsum]; exact P_mem_line_P_Q hm_pos hi hj hij
        exact False.elim (not_mem_ordinaryLines_of_third hb ha hPj_mem hab.symm
          hPj_ne_Pi (P_ne_Q hm_pos j k₁) hmem_line hL)
    · have hk12 : k₁ ≠ k₂ := fun h => hab (by rw [h])
      have hex : ∃ k₃, k₃ < m ∧ k₃ ≠ k₁ ∧ k₃ ≠ k₂ := by
        by_cases h0 : 0 ≠ k₁ ∧ 0 ≠ k₂
        · exact ⟨0, by omega, h0.1, h0.2⟩
        · by_cases h1 : 1 ≠ k₁ ∧ 1 ≠ k₂
          · exact ⟨1, by omega, h1.1, h1.2⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      obtain ⟨k₃, hk₃, h31, h32⟩ := hex
      have hQ3_mem : Q m k₃ ∈ boroczkySet m := by
        simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨k₃, hk₃, rfl⟩
      have hQ3_ne_1 : Q m k₃ ≠ Q m k₁ := fun heq =>
        h31 (Q_injOn hm_pos (by simp; omega) (by simp; omega) heq)
      have hQ3_ne_2 : Q m k₃ ≠ Q m k₂ := fun heq =>
        h32 (Q_injOn hm_pos (by simp; omega) (by simp; omega) heq)
      exact False.elim (not_mem_ordinaryLines_of_third ha hb hQ3_mem hab
        hQ3_ne_1 hQ3_ne_2 (Q_mem_line_Q_Q hm_pos hk₁ hk₂ hk12) hL)

open scoped Classical in
lemma ordinaryLines_boroczkySet_card_le {m : ℕ} (hm : 3 ≤ m) :
    (ordinaryLines (boroczkySet m)).card ≤ m := by
  calc
    (ordinaryLines (boroczkySet m)).card ≤
        ((Finset.range m).image (fun i => line[ℝ, P m i, Q m ((2 * i) % m)])).card :=
      Finset.card_le_card (ordinaryLines_boroczkySet_subset hm)
    _ ≤ (Finset.range m).card := Finset.card_image_le
    _ = m := Finset.card_range m

/-- Quantitative Boroczky bound: for every `m >= 3`, `f (2 * m) <= m`. -/
theorem f_two_mul_le {m : ℕ} (hm : 3 ≤ m) : f (2 * m) ≤ m :=
  (f_le (boroczkySet_card (by omega)) (boroczkySet_not_collinear hm)).trans
    (ordinaryLines_boroczkySet_card_le hm)

end EvenUpperBound

/-- Green and Tao [GrTa13, Proposition 2.1] give configurations attaining `n/2`
ordinary lines for sufficiently large even `n` (in fact all even `n >= 6`).
Verbatim `Erdos210.erdos_210.variants.even_upper_bound` from
`FormalConjectures/ErdosProblems/210.lean`. -/
theorem erdos_210.variants.even_upper_bound :
    ∀ᶠ n : ℕ in atTop, Even n → 2 * f n ≤ n := by
  rw [Filter.eventually_atTop]
  refine ⟨6, fun n hn heven => ?_⟩
  obtain ⟨m, rfl⟩ := heven
  have hm : 3 ≤ m := by omega
  have hle : f (2 * m) ≤ m := EvenUpperBound.f_two_mul_le hm
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  omega

end Erdos210
