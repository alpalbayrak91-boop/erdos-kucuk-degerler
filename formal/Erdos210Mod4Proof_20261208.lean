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

Erdos Problem 210: Sharp Even Upper Bound `2 * f(n) <= n` and Centered Boroczky
`n == 1 (mod 4)` Variant (`f(4 * k + 1) <= 3 * k` for `k >= 2`, `f(5) <= 4` at `k = 1`).

References:
- https://www.erdosproblems.com/210
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/210.lean
- Green, B. and Tao, T., "On sets defining few ordinary lines",
  Discrete and Computational Geometry 50 (2013), 409-468 (Proposition 2.1 and Theorem 2.2).
-/
module

public import FormalConjecturesForMathlib.Geometry.«2d»
public import FormalConjecturesForMathlib.Geometry.OrdinaryLines
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Erdos210

open EuclideanGeometry Filter

/-- The sharp ordinary-line guarantee for noncollinear sets of `n` points in `ℝ²`.
Copied verbatim from `FormalConjectures/ErdosProblems/210.lean`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

/-- A configuration bounds the sharp guarantee from above.
Copied verbatim from `FormalConjectures/ErdosProblems/210.lean`. -/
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

lemma mod_add_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma eq_of_add_mod_eq_two_mul_mod {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : (i + j) % m = (2 * i) % m) : j = i := by
  have h2i : 2 * i = i + i := by omega
  rw [h2i, mod_add_of_lt hi hj, mod_add_of_lt hi hi] at h
  split_ifs at h <;> omega

lemma partner_mod_add {m i k : ℕ} (hi : i < m) (hk : k < m) :
    (i + (m + k - i) % m) % m = k := by
  have hj_val : (m + k - i) % m = if k < i then m + k - i else k - i := by
    split_ifs with hki
    · exact Nat.mod_eq_of_lt (by omega)
    · have h1 : m + k - i = (k - i) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hj_lt : (m + k - i) % m < m := Nat.mod_lt _ (by omega)
  rw [mod_add_of_lt hi hj_lt, hj_val]
  split_ifs <;> omega

lemma cos_sub_cos_eq (x y : ℝ) :
    Real.cos x - Real.cos y = -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2) := by
  have h1 := Real.cos_add ((x + y) / 2) ((x - y) / 2)
  have h2 := Real.cos_sub ((x + y) / 2) ((x - y) / 2)
  have hx : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hy : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [hx] at h1
  rw [hy] at h2
  linarith

lemma sin_sub_sin_eq (x y : ℝ) :
    Real.sin x - Real.sin y = 2 * Real.sin ((x - y) / 2) * Real.cos ((x + y) / 2) := by
  have h1 := Real.sin_add ((x + y) / 2) ((x - y) / 2)
  have h2 := Real.sin_sub ((x + y) / 2) ((x - y) / 2)
  have hx : (x + y) / 2 + (x - y) / 2 = x := by ring
  have hy : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [hx] at h1
  rw [hy] at h2
  linarith

lemma line_eq_of_mem_of_mem_of_ne {u v a b : ℝ²}
    (hu : u ∈ line[ℝ, a, b]) (hv : v ∈ line[ℝ, a, b])
    (huv : u ≠ v) (hab : a ≠ b) :
    line[ℝ, u, v] = line[ℝ, a, b] := by
  have hle : line[ℝ, u, v] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hu hv
  have hdir1 : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hdir2 : Module.finrank ℝ (line[ℝ, u, v]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr huv)
  have : FiniteDimensional ℝ (line[ℝ, a, b]).direction :=
    FiniteDimensional.of_finrank_pos (by rw [hdir1]; norm_num)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ u v) hu).mpr
  exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hdir2.trans hdir1.symm)

noncomputable def beta (m : ℕ) : ℝ := Real.pi / (2 * (m : ℝ))
noncomputable def theta (m i : ℕ) : ℝ := 2 * Real.pi * (i : ℝ) / (m : ℝ)
noncomputable def phi (m k : ℕ) : ℝ := Real.pi * (k : ℝ) / (m : ℝ)

noncomputable def denom (m : ℕ) (x y z : ℝ) : ℝ :=
  Real.cos (beta m) * x + Real.sin (beta m) * y + 2 * z

noncomputable def projPt (m : ℕ) (x y z : ℝ) : ℝ² :=
  !₂[x / denom m x y z, y / denom m x y z]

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
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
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
  fin_cases j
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

lemma not_mem_line_Q_Q_of_z_ne_zero {m : ℕ} (hm : 0 < m) {x y z : ℝ}
    (hd : denom m x y z ≠ 0) (hz : z ≠ 0) (k₁ k₂ : ℕ) :
    projPt m x y z ∉ line[ℝ, Q m k₁, Q m k₂] := by
  intro hmem
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  set d := denom m x y z with hd_def
  set d₁ := denom m (Qx m k₁) (Qy m k₁) 0 with hd1_def
  set d₂ := denom m (Qx m k₂) (Qy m k₂) 0 with hd2_def
  have hd₁ : d₁ ≠ 0 := denom_Q_ne_zero hm k₁
  have hd₂ : d₂ ≠ 0 := denom_Q_ne_zero hm k₂
  have h0_eq : x / d = (1 - t) * (Qx m k₁ / d₁) + t * (Qx m k₂ / d₂) := by
    have := congrArg (fun v : ℝ² => v 0) ht
    simp [Q, projPt, AffineMap.lineMap_apply, ← hd_def, ← hd1_def, ← hd2_def] at this
    linarith
  have h1_eq : y / d = (1 - t) * (Qy m k₁ / d₁) + t * (Qy m k₂ / d₂) := by
    have := congrArg (fun v : ℝ² => v 1) ht
    simp [Q, projPt, AffineMap.lineMap_apply, ← hd_def, ← hd1_def, ← hd2_def] at this
    linarith
  have hA : (Real.cos (beta m) * Qx m k₁ + Real.sin (beta m) * Qy m k₁) / d₁ = 1 := by
    have hnum : Real.cos (beta m) * Qx m k₁ + Real.sin (beta m) * Qy m k₁ = d₁ := by
      rw [hd1_def]; unfold denom; ring
    rw [hnum, div_self hd₁]
  have hB : (Real.cos (beta m) * Qx m k₂ + Real.sin (beta m) * Qy m k₂) / d₂ = 1 := by
    have hnum : Real.cos (beta m) * Qx m k₂ + Real.sin (beta m) * Qy m k₂ = d₂ := by
      rw [hd2_def]; unfold denom; ring
    rw [hnum, div_self hd₂]
  have h_comb : Real.cos (beta m) * (x / d) + Real.sin (beta m) * (y / d) = 1 := by
    rw [h0_eq, h1_eq]
    calc
      Real.cos (beta m) * ((1 - t) * (Qx m k₁ / d₁) + t * (Qx m k₂ / d₂)) +
          Real.sin (beta m) * ((1 - t) * (Qy m k₁ / d₁) + t * (Qy m k₂ / d₂))
        = (1 - t) * ((Real.cos (beta m) * Qx m k₁ + Real.sin (beta m) * Qy m k₁) / d₁) +
            t * ((Real.cos (beta m) * Qx m k₂ + Real.sin (beta m) * Qy m k₂) / d₂) := by ring
      _ = (1 - t) * 1 + t * 1 := by rw [hA, hB]
      _ = 1 := by ring
  have h_self : Real.cos (beta m) * (x / d) + Real.sin (beta m) * (y / d) + 2 * z / d = 1 := by
    calc
      Real.cos (beta m) * (x / d) + Real.sin (beta m) * (y / d) + 2 * z / d
        = (Real.cos (beta m) * x + Real.sin (beta m) * y + 2 * z) / d := by ring
      _ = d / d := rfl
      _ = 1 := div_self hd
  have h2z : 2 * z / d = 0 := by linarith
  have h2z_ne : 2 * z / d ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hz) hd
  exact h2z_ne h2z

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
    nlinarith [Real.sin_sq_add_cos_sq (theta m j)]
  rw [Real.cos_eq_one_iff] at hcos_diff
  obtain ⟨t, ht⟩ := hcos_diff
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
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
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h_real : ((t * (m : ℤ) : ℤ) : ℝ) = (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) := by
    have h2 : (t : ℝ) * Real.pi = Real.pi * (k : ℝ) / (m : ℝ) - Real.pi * (l : ℝ) / (m : ℝ) := ht
    have h3 : (t : ℝ) * (m : ℝ) * Real.pi = ((k : ℝ) - (l : ℝ)) * Real.pi := by
      field_simp at h2 ⊢; linarith
    have h4 := mul_right_cancel₀ (ne_of_gt hpi) h3
    push_cast; linarith
  exact eq_of_mul_eq_sub hk hl (Int.cast_injective h_real)

lemma eq_of_Q_mem_of_Q_mem_of_z_ne_zero {m : ℕ} (hm : 0 < m) {a b : ℝ²} (hab : a ≠ b)
    {x y z : ℝ} (hd : denom m x y z ≠ 0) (hz : z ≠ 0)
    (hp : projPt m x y z ∈ line[ℝ, a, b])
    {k₁ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (hQ₁ : Q m k₁ ∈ line[ℝ, a, b]) (hQ₂ : Q m k₂ ∈ line[ℝ, a, b]) :
    k₁ = k₂ := by
  by_contra hne
  have hQne : Q m k₁ ≠ Q m k₂ := fun h =>
    hne (Q_injOn hm (by simp; exact hk₁) (by simp; exact hk₂) h)
  have hL : line[ℝ, Q m k₁, Q m k₂] = line[ℝ, a, b] :=
    line_eq_of_mem_of_mem_of_ne hQ₁ hQ₂ hQne hab
  rw [← hL] at hp
  exact not_mem_line_Q_Q_of_z_ne_zero hm hd hz k₁ k₂ hp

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

lemma boroczkySet_not_collinear {m : ℕ} (hm : 2 ≤ m) :
    ¬ Collinear ℝ ((boroczkySet m : Finset ℝ²) : Set ℝ²) := by
  classical
  intro hcol
  have hm_pos : 0 < m := by omega
  have hP0 : P m 0 ∈ (boroczkySet m : Set ℝ²) := by
    simp only [Finset.mem_coe, boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨0, by omega, rfl⟩
  have hQ0 : Q m 0 ∈ (boroczkySet m : Set ℝ²) := by
    simp only [Finset.mem_coe, boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨0, by omega, rfl⟩
  have hQ1 : Q m 1 ∈ (boroczkySet m : Set ℝ²) := by
    simp only [Finset.mem_coe, boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨1, by omega, rfl⟩
  have hne : Q m 0 ≠ Q m 1 := fun h => by
    have := Q_injOn hm_pos (by simp; omega) (by simp; omega) h
    omega
  have hmem : P m 0 ∈ line[ℝ, Q m 0, Q m 1] :=
    hcol.mem_affineSpan_of_mem_of_ne hQ0 hQ1 hP0 hne
  exact not_mem_line_Q_Q_of_z_ne_zero hm_pos (denom_P_ne_zero m 0) one_ne_zero 0 1 hmem

lemma Q_mem_line_Q_Q {m : ℕ} (hm : 0 < m) {k₁ k₂ k₃ : ℕ}
    (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hne : k₁ ≠ k₂) :
    Q m k₃ ∈ line[ℝ, Q m k₁, Q m k₂] := by
  have hs : Real.sin (phi m k₂ - phi m k₁) ≠ 0 := by
    intro hzero
    rw [Real.sin_eq_zero_iff] at hzero
    obtain ⟨t, ht⟩ := hzero
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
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
    (a := Real.sin (phi m k₂ - phi m k₃) / Real.sin (phi m k₂ - phi m k₁))
    (b := Real.sin (phi m k₃ - phi m k₁) / Real.sin (phi m k₂ - phi m k₁))
  · unfold Qx
    field_simp
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · unfold Qy
    field_simp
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
    field_simp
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
    have h1 := cos_sub_cos_eq (theta m j) (theta m i)
    have h2 : (theta m j + theta m i) / 2 = half_sum := by dsimp only [half_sum]; ring
    rw [h1, h2, hsin_hs]
    dsimp only [c, half_diff]; ring
  · unfold Py Qy
    have h1 := sin_sub_sin_eq (theta m j) (theta m i)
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
  · ring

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
      have hsum : (i + j) % m = k := partner_mod_add hi hk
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
      have hsum : (i + j) % m = k₁ := partner_mod_add hi hk₁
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
  (f_le (boroczkySet_card (by omega)) (boroczkySet_not_collinear (by omega))).trans
    (ordinaryLines_boroczkySet_card_le hm)

end EvenUpperBound

/-- Green and Tao [GrTa13, Proposition 2.1] give configurations attaining `n / 2`
ordinary lines for sufficiently large even `n` (in fact all even `n >= 6`).
Verbatim signature of `Erdos210.erdos_210.variants.even_upper_bound` from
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

namespace Mod4Eq1Center

open EvenUpperBound

noncomputable def O_pt (m : ℕ) : ℝ² := projPt m 0 0 1

lemma denom_O_ne_zero (m : ℕ) : denom m 0 0 1 ≠ 0 := by
  unfold denom; norm_num

lemma O_ne_P {m : ℕ} (i : ℕ) : O_pt m ≠ P m i := by
  intro heq
  have h := projPt_eq_imp (denom_O_ne_zero m) (denom_P_ne_zero m i) heq
  have hr : denom m 0 0 1 / denom m (Px m i) (Py m i) 1 = 1 := by linarith [h.2.2]
  have hx : Real.cos (theta m i) = 0 := by
    have h1 := h.1; rw [hr, one_mul] at h1; exact h1.symm
  have hy : Real.sin (theta m i) = 0 := by
    have h2 := h.2.1; rw [hr, one_mul] at h2; exact h2.symm
  have hsq := Real.sin_sq_add_cos_sq (theta m i)
  rw [hx, hy] at hsq
  norm_num at hsq

lemma O_ne_Q {m : ℕ} (hm : 0 < m) (k : ℕ) : O_pt m ≠ Q m k := by
  intro heq
  have h := projPt_eq_imp (denom_O_ne_zero m) (denom_Q_ne_zero hm k) heq
  have hz := h.2.2
  simp at hz

lemma O_notMem_boroczkySet {m : ℕ} (hm : 0 < m) : O_pt m ∉ boroczkySet m := by
  classical
  simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  rintro (⟨i, _, hi⟩ | ⟨k, _, hk⟩)
  · exact O_ne_P i hi.symm
  · exact O_ne_Q hm k hk.symm

/-- Centered Boroczky `(4 * k + 1)`-point configuration: regular `2k`-gon vertices
`P_0, ..., P_{2k-1}`, `2k` points at infinity `Q_0, ..., Q_{2k-1}`, and center `O`. -/
noncomputable def boroczkyCenterSet (k : ℕ) : Finset ℝ² := by
  classical
  exact insert (O_pt (2 * k)) (boroczkySet (2 * k))

lemma boroczkyCenterSet_card {k : ℕ} (hk : 1 ≤ k) :
    (boroczkyCenterSet k).card = 4 * k + 1 := by
  classical
  unfold boroczkyCenterSet
  rw [Finset.card_insert_of_notMem (O_notMem_boroczkySet (by omega)), boroczkySet_card (by omega)]
  ring

lemma boroczkyCenterSet_not_collinear {k : ℕ} (hk : 1 ≤ k) :
    ¬ Collinear ℝ (boroczkyCenterSet k : Set ℝ²) := by
  classical
  intro hcol
  exact boroczkySet_not_collinear (by omega : 2 ≤ 2 * k)
    (hcol.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))

lemma diam_val {r i : ℕ} (_hr : 1 ≤ r) (hi : i < 2 * r) :
    (i + r) % (2 * r) = if i < r then i + r else i - r := by
  split_ifs with hir
  · exact Nat.mod_eq_of_lt (by omega)
  · have h1 : i + r = (i - r) + 2 * r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma diam_ne {r i : ℕ} (hr : 1 ≤ r) (hi : i < 2 * r) :
    (i + r) % (2 * r) ≠ i := by
  rw [diam_val hr hi]
  split_ifs <;> omega

lemma add_diam_mod_ne_two_mul_mod {r i : ℕ} (hr : 1 ≤ r) (hi : i < 2 * r) :
    (i + (i + r) % (2 * r)) % (2 * r) ≠ (2 * i) % (2 * r) := by
  have hj : (i + r) % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
  have h2i : 2 * i = i + i := by omega
  rw [h2i, mod_add_of_lt hi hj, mod_add_of_lt hi hi, diam_val hr hi]
  split_ifs <;> omega

lemma add_diam_mod_parity {r i : ℕ} (hr : 1 ≤ r) (hi : i < 2 * r) :
    ((i + (i + r) % (2 * r)) % (2 * r)) % 2 = r % 2 := by
  have hj : (i + r) % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
  rw [mod_add_of_lt hi hj, diam_val hr hi]
  split_ifs <;> omega

lemma P_diam_mem_line {r i : ℕ} (hr : 1 ≤ r) (hi : i < 2 * r) :
    P (2 * r) ((i + r) % (2 * r)) ∈ line[ℝ, O_pt (2 * r), P (2 * r) i] := by
  set j := (i + r) % (2 * r)
  have hr_ne : (2 * (r : ℝ)) ≠ 0 := by positivity
  have hcast : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have htheta : theta (2 * r) j = theta (2 * r) i + Real.pi ∨
      theta (2 * r) j = theta (2 * r) i - Real.pi := by
    unfold theta
    by_cases hlt : i < r
    · left
      have hj_eq : j = i + r := by
        dsimp only [j]; rw [diam_val hr hi]; simp [hlt]
      rw [hj_eq, hcast]
      calc
        2 * Real.pi * ((i + r : ℕ) : ℝ) / (2 * (r : ℝ))
          = (2 * Real.pi * (i : ℝ) + (2 * (r : ℝ)) * Real.pi) / (2 * (r : ℝ)) := by
              push_cast; ring
        _ = 2 * Real.pi * (i : ℝ) / (2 * (r : ℝ)) + (2 * (r : ℝ)) * Real.pi / (2 * (r : ℝ)) := by
              rw [add_div]
        _ = 2 * Real.pi * (i : ℝ) / (2 * (r : ℝ)) + Real.pi := by
              rw [mul_div_cancel_left₀ Real.pi hr_ne]
    · right
      have hj_eq : j = i - r := by
        dsimp only [j]; rw [diam_val hr hi]; simp [hlt]
      have hi_ge : r ≤ i := by omega
      rw [hj_eq, hcast]
      calc
        2 * Real.pi * ((i - r : ℕ) : ℝ) / (2 * (r : ℝ))
          = (2 * Real.pi * (i : ℝ) - (2 * (r : ℝ)) * Real.pi) / (2 * (r : ℝ)) := by
              rw [Nat.cast_sub hi_ge]; ring
        _ = 2 * Real.pi * (i : ℝ) / (2 * (r : ℝ)) - (2 * (r : ℝ)) * Real.pi / (2 * (r : ℝ)) := by
              rw [sub_div]
        _ = 2 * Real.pi * (i : ℝ) / (2 * (r : ℝ)) - Real.pi := by
              rw [mul_div_cancel_left₀ Real.pi hr_ne]
  have hPx : Px (2 * r) j = -Px (2 * r) i := by
    unfold Px
    rcases htheta with h | h <;> rw [h]
    · exact Real.cos_add_pi _
    · exact Real.cos_sub_pi _
  have hPy : Py (2 * r) j = -Py (2 * r) i := by
    unfold Py
    rcases htheta with h | h <;> rw [h]
    · exact Real.sin_add_pi _
    · exact Real.sin_sub_pi _
  apply projPt_mem_line_of_lincomb (denom_O_ne_zero (2 * r))
    (denom_P_ne_zero (2 * r) i) (denom_P_ne_zero (2 * r) j) (a := 2) (b := -1)
  · linarith
  · linarith
  · ring

lemma P_mem_line_O_Q_of_parity {r k : ℕ} (hr : 1 ≤ r) (hk : k < 2 * r) (hpar : k % 2 = r % 2) :
    ∃ i, i < 2 * r ∧ P (2 * r) i ∈ line[ℝ, O_pt (2 * r), Q (2 * r) k] := by
  set i := (k + r) / 2
  have hi_eq : 2 * i = k + r := by dsimp only [i]; omega
  have hi : i < 2 * r := by dsimp only [i]; omega
  refine ⟨i, hi, ?_⟩
  have hr_ne : (2 * (r : ℝ)) ≠ 0 := by positivity
  have htheta : theta (2 * r) i = phi (2 * r) k + Real.pi / 2 := by
    unfold theta phi
    have hcast : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have h2i : 2 * (i : ℝ) = (k : ℝ) + (r : ℝ) := by exact_mod_cast hi_eq
    rw [hcast]
    calc
      2 * Real.pi * (i : ℝ) / (2 * (r : ℝ))
        = Real.pi * (2 * (i : ℝ)) / (2 * (r : ℝ)) := by ring
      _ = Real.pi * ((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) := by rw [h2i]
      _ = Real.pi * (k : ℝ) / (2 * (r : ℝ)) + (2 * (r : ℝ)) * (Real.pi / 2) / (2 * (r : ℝ)) := by
            rw [← add_div]; ring_nf
      _ = Real.pi * (k : ℝ) / (2 * (r : ℝ)) + Real.pi / 2 := by
            rw [mul_div_cancel_left₀ (Real.pi / 2) hr_ne]
  have hPx : Px (2 * r) i = Qx (2 * r) k := by
    unfold Px Qx; rw [htheta, Real.cos_add_pi_div_two]
  have hPy : Py (2 * r) i = Qy (2 * r) k := by
    unfold Py Qy; rw [htheta, Real.sin_add_pi_div_two]
  apply projPt_mem_line_of_lincomb (denom_O_ne_zero (2 * r))
    (denom_Q_ne_zero (by omega) k) (denom_P_ne_zero (2 * r) i) (a := 1) (b := 1)
  · linarith
  · linarith
  · ring

def rayIdx (r j : ℕ) : ℕ := 2 * j + (1 - r % 2)

lemma filter_mod2_ne_eq_image (r : ℕ) :
    (Finset.range (2 * r)).filter (fun k => k % 2 ≠ r % 2) =
      (Finset.range r).image (rayIdx r) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, rayIdx]
  constructor
  · rintro ⟨hk, hpar⟩
    exact ⟨k / 2, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by omega, by omega⟩

lemma card_filter_mod2_ne (r : ℕ) :
    ((Finset.range (2 * r)).filter (fun k => k % 2 ≠ r % 2)).card = r := by
  rw [filter_mod2_ne_eq_image, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ _ j₂ _ h
  dsimp only [rayIdx] at h
  omega

noncomputable def tangentLines (r : ℕ) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (Finset.range (2 * r)).image
    (fun i => line[ℝ, P (2 * r) i, Q (2 * r) ((2 * i) % (2 * r))])

noncomputable def centerRayLines (r : ℕ) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact ((Finset.range (2 * r)).filter (fun k => k % 2 ≠ r % 2)).image
    (fun k => line[ℝ, O_pt (2 * r), Q (2 * r) k])

open scoped Classical in
lemma filter_tangent_eq {r i : ℕ} (hr : 1 ≤ r) (hi : i < 2 * r) :
    (boroczkyCenterSet r).filter
      (fun p => p ∈ line[ℝ, P (2 * r) i, Q (2 * r) ((2 * i) % (2 * r))]) =
      {P (2 * r) i, Q (2 * r) ((2 * i) % (2 * r))} := by
  set m := 2 * r
  set k := (2 * i) % m
  set L := line[ℝ, P m i, Q m k]
  have hm : 0 < m := by omega
  have hk : k < m := Nat.mod_lt _ hm
  have hab : P m i ≠ Q m k := P_ne_Q hm i k
  have hPi_L : P m i ∈ L := left_mem_affineSpan_pair ℝ (P m i) (Q m k)
  have hQk_L : Q m k ∈ L := right_mem_affineSpan_pair ℝ (P m i) (Q m k)
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp_mem, hp_L⟩
    simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
      Finset.mem_image, Finset.mem_range] at hp_mem
    rcases hp_mem with rfl | (⟨j, hj, rfl⟩ | ⟨k', hk', rfl⟩)
    · have hOP_ne : O_pt m ≠ P m i := O_ne_P i
      have hL_OP : line[ℝ, O_pt m, P m i] = L :=
        line_eq_of_mem_of_mem_of_ne hp_L hPi_L hOP_ne hab
      set j := (i + r) % m
      have hj : j < m := Nat.mod_lt _ hm
      have hj_ne : j ≠ i := diam_ne hr hi
      have hPj_L : P m j ∈ L := by rw [← hL_OP]; exact P_diam_mem_line hr hi
      have hPij_ne : P m i ≠ P m j := fun h =>
        hj_ne (P_injOn hm (by simp; exact hi) (by simp; exact hj) h).symm
      have hL_PP : line[ℝ, P m i, P m j] = L :=
        line_eq_of_mem_of_mem_of_ne hPi_L hPj_L hPij_ne hab
      have hQij_L : Q m ((i + j) % m) ∈ L := by
        rw [← hL_PP]; exact Q_mem_line_P_P hm hi hj hj_ne.symm
      have hmod_eq : (i + j) % m = k :=
        eq_of_Q_mem_of_Q_mem_of_z_ne_zero hm hab (denom_P_ne_zero m i) one_ne_zero
          hPi_L (Nat.mod_lt _ hm) hk hQij_L hQk_L
      exact False.elim (add_diam_mod_ne_two_mul_mod hr hi hmod_eq)
    · by_cases hji : j = i
      · left; rw [hji]
      · have hPij_ne : P m i ≠ P m j := fun h =>
          hji (P_injOn hm (by simp; exact hi) (by simp; exact hj) h).symm
        have hL_PP : line[ℝ, P m i, P m j] = L :=
          line_eq_of_mem_of_mem_of_ne hPi_L hp_L hPij_ne hab
        have hQij_L : Q m ((i + j) % m) ∈ L := by
          rw [← hL_PP]; exact Q_mem_line_P_P hm hi hj (Ne.symm hji)
        have hmod_eq : (i + j) % m = k :=
          eq_of_Q_mem_of_Q_mem_of_z_ne_zero hm hab (denom_P_ne_zero m i) one_ne_zero
            hPi_L (Nat.mod_lt _ hm) hk hQij_L hQk_L
        exact False.elim (hji (eq_of_add_mod_eq_two_mul_mod hi hj hmod_eq))
    · right
      congr 1
      exact eq_of_Q_mem_of_Q_mem_of_z_ne_zero hm hab (denom_P_ne_zero m i) one_ne_zero
        hPi_L hk' hk hp_L hQk_L
  · rintro (rfl | rfl)
    · refine ⟨?_, hPi_L⟩
      simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
        Finset.mem_image, Finset.mem_range]
      exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · refine ⟨?_, hQk_L⟩
      simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
        Finset.mem_image, Finset.mem_range]
      exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

open scoped Classical in
lemma filter_centerRay_eq {r k : ℕ} (hr : 1 ≤ r) (hk : k < 2 * r) (hpar : k % 2 ≠ r % 2) :
    (boroczkyCenterSet r).filter (fun p => p ∈ line[ℝ, O_pt (2 * r), Q (2 * r) k]) =
      {O_pt (2 * r), Q (2 * r) k} := by
  set m := 2 * r
  set L := line[ℝ, O_pt m, Q m k]
  have hm : 0 < m := by omega
  have hab : O_pt m ≠ Q m k := O_ne_Q hm k
  have hO_L : O_pt m ∈ L := left_mem_affineSpan_pair ℝ (O_pt m) (Q m k)
  have hQk_L : Q m k ∈ L := right_mem_affineSpan_pair ℝ (O_pt m) (Q m k)
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp_mem, hp_L⟩
    simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
      Finset.mem_image, Finset.mem_range] at hp_mem
    rcases hp_mem with rfl | (⟨i, hi, rfl⟩ | ⟨k', hk', rfl⟩)
    · exact Or.inl rfl
    · have hOP_ne : O_pt m ≠ P m i := O_ne_P i
      have hL_OP : line[ℝ, O_pt m, P m i] = L :=
        line_eq_of_mem_of_mem_of_ne hO_L hp_L hOP_ne hab
      set j := (i + r) % m
      have hj : j < m := Nat.mod_lt _ hm
      have hj_ne : j ≠ i := diam_ne hr hi
      have hPj_L : P m j ∈ L := by rw [← hL_OP]; exact P_diam_mem_line hr hi
      have hPij_ne : P m i ≠ P m j := fun h =>
        hj_ne (P_injOn hm (by simp; exact hi) (by simp; exact hj) h).symm
      have hL_PP : line[ℝ, P m i, P m j] = L :=
        line_eq_of_mem_of_mem_of_ne hp_L hPj_L hPij_ne hab
      have hQij_L : Q m ((i + j) % m) ∈ L := by
        rw [← hL_PP]; exact Q_mem_line_P_P hm hi hj hj_ne.symm
      have hmod_eq : (i + j) % m = k :=
        eq_of_Q_mem_of_Q_mem_of_z_ne_zero hm hab (denom_O_ne_zero m) one_ne_zero
          hO_L (Nat.mod_lt _ hm) hk hQij_L hQk_L
      have hpar_eq : ((i + j) % m) % 2 = r % 2 := add_diam_mod_parity hr hi
      rw [hmod_eq] at hpar_eq
      exact False.elim (hpar hpar_eq)
    · right
      congr 1
      exact eq_of_Q_mem_of_Q_mem_of_z_ne_zero hm hab (denom_O_ne_zero m) one_ne_zero
        hO_L hk' hk hp_L hQk_L
  · rintro (rfl | rfl)
    · exact ⟨Finset.mem_insert_self _ _, hO_L⟩
    · refine ⟨?_, hQk_L⟩
      simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
        Finset.mem_image, Finset.mem_range]
      exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

open scoped Classical in
lemma tangentLines_subset_ordinaryLines {r : ℕ} (hr : 1 ≤ r) :
    tangentLines r ⊆ ordinaryLines (boroczkyCenterSet r) := by
  intro L hL
  unfold tangentLines at hL
  rw [Finset.mem_image] at hL
  obtain ⟨i, hi, rfl⟩ := hL
  rw [Finset.mem_range] at hi
  have hm : 0 < 2 * r := by omega
  have hk : (2 * i) % (2 * r) < 2 * r := Nat.mod_lt _ hm
  have hab : P (2 * r) i ≠ Q (2 * r) ((2 * i) % (2 * r)) := P_ne_Q hm i _
  rw [mem_ordinaryLines]
  refine ⟨⟨P (2 * r) i, ?_, Q (2 * r) ((2 * i) % (2 * r)), ?_, hab, rfl⟩, ?_⟩
  · simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr ⟨(2 * i) % (2 * r), hk, rfl⟩)
  · rw [filter_tangent_eq hr hi, Finset.card_pair hab]

open scoped Classical in
lemma centerRayLines_subset_ordinaryLines {r : ℕ} (hr : 1 ≤ r) :
    centerRayLines r ⊆ ordinaryLines (boroczkyCenterSet r) := by
  intro L hL
  unfold centerRayLines at hL
  rw [Finset.mem_image] at hL
  obtain ⟨k, hk_mem, rfl⟩ := hL
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  obtain ⟨hk, hpar⟩ := hk_mem
  have hm : 0 < 2 * r := by omega
  have hab : O_pt (2 * r) ≠ Q (2 * r) k := O_ne_Q hm k
  rw [mem_ordinaryLines]
  refine ⟨⟨O_pt (2 * r), Finset.mem_insert_self _ _, Q (2 * r) k, ?_, hab, rfl⟩, ?_⟩
  · simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
  · rw [filter_centerRay_eq hr hk hpar, Finset.card_pair hab]

open scoped Classical in
lemma tangentLines_card {r : ℕ} (hr : 1 ≤ r) : (tangentLines r).card = 2 * r := by
  unfold tangentLines
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ hEq
  simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  have hm : 0 < 2 * r := by omega
  have hf := congrArg (fun L => (boroczkyCenterSet r).filter (fun p => p ∈ L)) hEq
  rw [filter_tangent_eq hr hi₁, filter_tangent_eq hr hi₂] at hf
  have hmem : P (2 * r) i₁ ∈ ({P (2 * r) i₂, Q (2 * r) ((2 * i₂) % (2 * r))} : Finset ℝ²) := by
    rw [← hf]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hP | hQ
  · exact P_injOn hm (by simp; exact hi₁) (by simp; exact hi₂) hP
  · exact False.elim (P_ne_Q hm i₁ _ hQ)

open scoped Classical in
lemma centerRayLines_card {r : ℕ} (hr : 1 ≤ r) : (centerRayLines r).card = r := by
  unfold centerRayLines
  rw [Finset.card_image_of_injOn, card_filter_mod2_ne]
  intro k₁ hk₁ k₂ hk₂ hEq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
  have hm : 0 < 2 * r := by omega
  have hf := congrArg (fun L => (boroczkyCenterSet r).filter (fun p => p ∈ L)) hEq
  rw [filter_centerRay_eq hr hk₁.1 hk₁.2, filter_centerRay_eq hr hk₂.1 hk₂.2] at hf
  have hmem : Q (2 * r) k₁ ∈ ({O_pt (2 * r), Q (2 * r) k₂} : Finset ℝ²) := by
    rw [← hf]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hO | hQ
  · exact False.elim (O_ne_Q hm k₁ hO.symm)
  · exact Q_injOn hm (by simp; exact hk₁.1) (by simp; exact hk₂.1) hQ

open scoped Classical in
lemma disjoint_tangentLines_centerRayLines {r : ℕ} (hr : 1 ≤ r) :
    Disjoint (tangentLines r) (centerRayLines r) := by
  rw [Finset.disjoint_left]
  intro L hT hC
  unfold tangentLines at hT
  unfold centerRayLines at hC
  rw [Finset.mem_image] at hT hC
  obtain ⟨i, hi, rfl⟩ := hT
  obtain ⟨k, hk, hEq⟩ := hC
  rw [Finset.mem_range] at hi
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have hm : 0 < 2 * r := by omega
  have hf := congrArg (fun M => (boroczkyCenterSet r).filter (fun p => p ∈ M)) hEq
  rw [filter_centerRay_eq hr hk.1 hk.2, filter_tangent_eq hr hi] at hf
  have hmem : O_pt (2 * r) ∈ ({P (2 * r) i, Q (2 * r) ((2 * i) % (2 * r))} : Finset ℝ²) := by
    rw [← hf]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hP | hQ
  · exact O_ne_P i hP
  · exact O_ne_Q hm _ hQ

open scoped Classical in
lemma ordinaryLines_boroczkyCenterSet_subset {r : ℕ} (hr : 2 ≤ r) :
    ordinaryLines (boroczkyCenterSet r) ⊆ tangentLines r ∪ centerRayLines r := by
  have hm_pos : 0 < 2 * r := by omega
  intro L hL
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
  have ha_sub : a = O_pt (2 * r) ∨ a ∈ boroczkySet (2 * r) := by
    simpa [boroczkyCenterSet] using ha
  have hb_sub : b = O_pt (2 * r) ∨ b ∈ boroczkySet (2 * r) := by
    simpa [boroczkyCenterSet] using hb
  rcases ha_sub with rfl | ha_b <;> rcases hb_sub with rfl | hb_b
  · exact False.elim (hab rfl)
  · simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hb_b
    rcases hb_b with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · set j := (i + r) % (2 * r)
      have hj : j < 2 * r := Nat.mod_lt _ hm_pos
      have hij : j ≠ i := diam_ne (by omega) hi
      have hPj_mem : P (2 * r) j ∈ boroczkyCenterSet r := by
        simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
          Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      have hPj_ne_O : P (2 * r) j ≠ O_pt (2 * r) := (O_ne_P j).symm
      have hPj_ne_Pi : P (2 * r) j ≠ P (2 * r) i := fun heq =>
        hij (P_injOn hm_pos (by simp; exact hj) (by simp; exact hi) heq)
      exact False.elim (not_mem_ordinaryLines_of_third ha hb hPj_mem hab hPj_ne_O hPj_ne_Pi
        (P_diam_mem_line (by omega) hi) hL)
    · by_cases hpar : k % 2 = r % 2
      · obtain ⟨i, hi, hmem⟩ := P_mem_line_O_Q_of_parity (by omega) hk hpar
        have hPi_mem : P (2 * r) i ∈ boroczkyCenterSet r := by
          simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
            Finset.mem_image, Finset.mem_range]
          exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        exact False.elim (not_mem_ordinaryLines_of_third ha hb hPi_mem hab (O_ne_P i).symm
          (P_ne_Q hm_pos i k) hmem hL)
      · rw [Finset.mem_union]
        right
        unfold centerRayLines
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpar⟩, rfl⟩
  · rw [AffineSubspace.affineSpan_pair_comm] at hL ⊢
    simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha_b
    rcases ha_b with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · set j := (i + r) % (2 * r)
      have hj : j < 2 * r := Nat.mod_lt _ hm_pos
      have hij : j ≠ i := diam_ne (by omega) hi
      have hPj_mem : P (2 * r) j ∈ boroczkyCenterSet r := by
        simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
          Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      have hPj_ne_O : P (2 * r) j ≠ O_pt (2 * r) := (O_ne_P j).symm
      have hPj_ne_Pi : P (2 * r) j ≠ P (2 * r) i := fun heq =>
        hij (P_injOn hm_pos (by simp; exact hj) (by simp; exact hi) heq)
      exact False.elim (not_mem_ordinaryLines_of_third hb ha hPj_mem hab.symm hPj_ne_O hPj_ne_Pi
        (P_diam_mem_line (by omega) hi) hL)
    · by_cases hpar : k % 2 = r % 2
      · obtain ⟨i, hi, hmem⟩ := P_mem_line_O_Q_of_parity (by omega) hk hpar
        have hPi_mem : P (2 * r) i ∈ boroczkyCenterSet r := by
          simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
            Finset.mem_image, Finset.mem_range]
          exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        exact False.elim (not_mem_ordinaryLines_of_third hb ha hPi_mem hab.symm (O_ne_P i).symm
          (P_ne_Q hm_pos i k) hmem hL)
      · rw [Finset.mem_union]
        right
        unfold centerRayLines
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpar⟩, rfl⟩
  · have h_in_b : line[ℝ, a, b] ∈ ordinaryLines (boroczkySet (2 * r)) := by
      rw [mem_ordinaryLines]
      refine ⟨⟨a, ha_b, b, hb_b, hab, rfl⟩, ?_⟩
      have hcard_center := (mem_ordinaryLines.mp hL).2
      have hsub : (boroczkySet (2 * r)).filter (fun p => p ∈ line[ℝ, a, b]) ⊆
          (boroczkyCenterSet r).filter (fun p => p ∈ line[ℝ, a, b]) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_insert_of_mem hp.1, hp.2⟩
      have hle : ((boroczkySet (2 * r)).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
        have := Finset.card_le_card hsub
        omega
      have h2 : 2 ≤ ((boroczkySet (2 * r)).filter (fun p => p ∈ line[ℝ, a, b])).card := by
        have hpair : ({a, b} : Finset ℝ²) ⊆
            (boroczkySet (2 * r)).filter (fun p => p ∈ line[ℝ, a, b]) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rw [Finset.mem_filter]
          rcases hp with rfl | rfl
          · exact ⟨ha_b, left_mem_affineSpan_pair ℝ _ _⟩
          · exact ⟨hb_b, right_mem_affineSpan_pair ℝ _ _⟩
        have hcp : ({a, b} : Finset ℝ²).card = 2 := Finset.card_pair hab
        have := Finset.card_le_card hpair
        omega
      omega
    rw [Finset.mem_union]
    left
    exact ordinaryLines_boroczkySet_subset (by omega : 3 ≤ 2 * r) h_in_b

open scoped Classical in
/-- Exact ordinary-line classification of the centered Boroczky configuration:
for `k >= 2`, `ordinaryLines (boroczkyCenterSet k)` is the disjoint union of the `2k`
polygon tangent lines and the `k` opposite-parity center-to-infinity lines. -/
theorem ordinaryLines_boroczkyCenterSet_eq {k : ℕ} (hk : 2 ≤ k) :
    ordinaryLines (boroczkyCenterSet k) = tangentLines k ∪ centerRayLines k := by
  apply Finset.Subset.antisymm (ordinaryLines_boroczkyCenterSet_subset hk)
  exact Finset.union_subset
    (tangentLines_subset_ordinaryLines (by omega))
    (centerRayLines_subset_ordinaryLines (by omega))

/-- Exact ordinary-line count of the centered Boroczky `(4 * k + 1)`-point configuration:
for every `k >= 2`, `(ordinaryLines (boroczkyCenterSet k)).card = 3 * k`. -/
theorem ordinaryLines_boroczkyCenterSet_card_eq {k : ℕ} (hk : 2 ≤ k) :
    (ordinaryLines (boroczkyCenterSet k)).card = 3 * k := by
  classical
  rw [ordinaryLines_boroczkyCenterSet_eq hk,
    Finset.card_union_of_disjoint (disjoint_tangentLines_centerRayLines (by omega)),
    tangentLines_card (by omega), centerRayLines_card (by omega)]
  ring

theorem ordinaryLines_boroczkyCenterSet_card_le {k : ℕ} (hk : 2 ≤ k) :
    (ordinaryLines (boroczkyCenterSet k)).card ≤ 3 * k :=
  le_of_eq (ordinaryLines_boroczkyCenterSet_card_eq hk)

/-- Quantitative centered Boroczky upper bound: for every `k >= 2` (`n = 4 * k + 1 >= 9`),
`f (4 * k + 1) <= 3 * k`. -/
theorem f_four_mul_add_one_le {k : ℕ} (hk : 2 ≤ k) : f (4 * k + 1) ≤ 3 * k :=
  (f_le (boroczkyCenterSet_card (by omega)) (boroczkyCenterSet_not_collinear (by omega))).trans
    (ordinaryLines_boroczkyCenterSet_card_le hk)

open scoped Classical in
lemma ordinaryLines_boroczkyCenterSet_eq_one_subset {r : ℕ} (hr1 : r = 1) :
    ordinaryLines (boroczkyCenterSet r) ⊆
      insert (line[ℝ, Q (2 * r) 0, Q (2 * r) 1]) (tangentLines r ∪ centerRayLines r) := by
  have hr : 1 ≤ r := by omega
  have hm_pos : 0 < 2 * r := by omega
  intro L hL
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
  have ha_sub : a = O_pt (2 * r) ∨ a ∈ boroczkySet (2 * r) := by
    simpa [boroczkyCenterSet] using ha
  have hb_sub : b = O_pt (2 * r) ∨ b ∈ boroczkySet (2 * r) := by
    simpa [boroczkyCenterSet] using hb
  rcases ha_sub with rfl | ha_b <;> rcases hb_sub with rfl | hb_b
  · exact False.elim (hab rfl)
  · simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hb_b
    rcases hb_b with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · set j := (i + r) % (2 * r)
      have hj : j < 2 * r := Nat.mod_lt _ hm_pos
      have hij : j ≠ i := diam_ne hr hi
      have hPj_mem : P (2 * r) j ∈ boroczkyCenterSet r := by
        simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
          Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      exact False.elim (not_mem_ordinaryLines_of_third ha hb hPj_mem hab (O_ne_P j).symm
        (fun h => hij (P_injOn hm_pos (by simp; exact hj) (by simp; exact hi) h))
        (P_diam_mem_line hr hi) hL)
    · by_cases hpar : k % 2 = r % 2
      · obtain ⟨i, hi, hmem⟩ := P_mem_line_O_Q_of_parity hr hk hpar
        have hPi_mem : P (2 * r) i ∈ boroczkyCenterSet r := by
          simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
            Finset.mem_image, Finset.mem_range]
          exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        exact False.elim (not_mem_ordinaryLines_of_third ha hb hPi_mem hab (O_ne_P i).symm
          (P_ne_Q hm_pos i k) hmem hL)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_union]; right; unfold centerRayLines; rw [Finset.mem_image]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpar⟩, rfl⟩
  · rw [AffineSubspace.affineSpan_pair_comm] at hL ⊢
    simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha_b
    rcases ha_b with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · set j := (i + r) % (2 * r)
      have hj : j < 2 * r := Nat.mod_lt _ hm_pos
      have hij : j ≠ i := diam_ne hr hi
      have hPj_mem : P (2 * r) j ∈ boroczkyCenterSet r := by
        simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
          Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      exact False.elim (not_mem_ordinaryLines_of_third hb ha hPj_mem hab.symm (O_ne_P j).symm
        (fun h => hij (P_injOn hm_pos (by simp; exact hj) (by simp; exact hi) h))
        (P_diam_mem_line hr hi) hL)
    · by_cases hpar : k % 2 = r % 2
      · obtain ⟨i, hi, hmem⟩ := P_mem_line_O_Q_of_parity hr hk hpar
        have hPi_mem : P (2 * r) i ∈ boroczkyCenterSet r := by
          simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
            Finset.mem_image, Finset.mem_range]
          exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        exact False.elim (not_mem_ordinaryLines_of_third hb ha hPi_mem hab.symm (O_ne_P i).symm
          (P_ne_Q hm_pos i k) hmem hL)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_union]; right; unfold centerRayLines; rw [Finset.mem_image]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpar⟩, AffineSubspace.affineSpan_pair_comm⟩
  · simp only [boroczkySet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha_b hb_b
    rcases ha_b with ⟨i, hi, rfl⟩ | ⟨k₁, hk₁, rfl⟩
    · rcases hb_b with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
      · have hij : i ≠ j := fun h => hab (by rw [h])
        have hQ_mem : Q (2 * r) ((i + j) % (2 * r)) ∈ boroczkyCenterSet r := by
          simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
            Finset.mem_image, Finset.mem_range]
          exact Or.inr (Or.inr ⟨(i + j) % (2 * r), Nat.mod_lt _ hm_pos, rfl⟩)
        exact False.elim (not_mem_ordinaryLines_of_third ha hb hQ_mem hab
          (P_ne_Q hm_pos i _).symm (P_ne_Q hm_pos j _).symm
          (Q_mem_line_P_P hm_pos hi hj hij) hL)
      · set j := (2 * r + k - i) % (2 * r)
        have hj : j < 2 * r := Nat.mod_lt _ hm_pos
        have hsum : (i + j) % (2 * r) = k := partner_mod_add hi hk
        by_cases hij : i = j
        · have hk_eq : k = (2 * i) % (2 * r) := by rw [← hsum, ← hij]; congr 1; omega
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_union]; left; unfold tangentLines; rw [Finset.mem_image]
          exact ⟨i, Finset.mem_range.mpr hi, by rw [hk_eq]⟩
        · have hPj_mem : P (2 * r) j ∈ boroczkyCenterSet r := by
            simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
              Finset.mem_image, Finset.mem_range]
            exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
          have hmem_line : P (2 * r) j ∈ line[ℝ, P (2 * r) i, Q (2 * r) k] := by
            rw [← hsum]; exact P_mem_line_P_Q hm_pos hi hj hij
          exact False.elim (not_mem_ordinaryLines_of_third ha hb hPj_mem hab
            (fun h => hij (P_injOn hm_pos (by simp; exact hj) (by simp; exact hi) h).symm)
            (P_ne_Q hm_pos j k) hmem_line hL)
    · rcases hb_b with ⟨i, hi, rfl⟩ | ⟨k₂, hk₂, rfl⟩
      · rw [AffineSubspace.affineSpan_pair_comm] at hL ⊢
        set j := (2 * r + k₁ - i) % (2 * r)
        have hj : j < 2 * r := Nat.mod_lt _ hm_pos
        have hsum : (i + j) % (2 * r) = k₁ := partner_mod_add hi hk₁
        by_cases hij : i = j
        · have hk_eq : k₁ = (2 * i) % (2 * r) := by rw [← hsum, ← hij]; congr 1; omega
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_union]; left; unfold tangentLines; rw [Finset.mem_image]
          exact ⟨i, Finset.mem_range.mpr hi, by rw [hk_eq]; exact AffineSubspace.affineSpan_pair_comm⟩
        · have hPj_mem : P (2 * r) j ∈ boroczkyCenterSet r := by
            simp only [boroczkyCenterSet, Finset.mem_insert, boroczkySet, Finset.mem_union,
              Finset.mem_image, Finset.mem_range]
            exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
          have hmem_line : P (2 * r) j ∈ line[ℝ, P (2 * r) i, Q (2 * r) k₁] := by
            rw [← hsum]; exact P_mem_line_P_Q hm_pos hi hj hij
          exact False.elim (not_mem_ordinaryLines_of_third hb ha hPj_mem hab.symm
            (fun h => hij (P_injOn hm_pos (by simp; exact hj) (by simp; exact hi) h).symm)
            (P_ne_Q hm_pos j k₁) hmem_line hL)
      · have hk12 : k₁ ≠ k₂ := fun h => hab (by rw [h])
        have hcases : (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 0) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_self _ _
        · rw [AffineSubspace.affineSpan_pair_comm]
          exact Finset.mem_insert_self _ _

/-- At `k = 1` (`n = 5`), `boroczkyCenterSet 1` gives `f 5 <= 4`, matching the sharp value
`f 5 = 4` (OEIS A003034). -/
theorem f_five_le_four : f 5 ≤ 4 := by
  classical
  have hle_r : ∀ {r : ℕ}, r = 1 → (ordinaryLines (boroczkyCenterSet r)).card ≤ 4 := by
    intro r hr1
    have hr : 1 ≤ r := by omega
    calc
      (ordinaryLines (boroczkyCenterSet r)).card
        ≤ (insert (line[ℝ, Q (2 * r) 0, Q (2 * r) 1]) (tangentLines r ∪ centerRayLines r)).card :=
          Finset.card_le_card (ordinaryLines_boroczkyCenterSet_eq_one_subset hr1)
      _ ≤ (tangentLines r ∪ centerRayLines r).card + 1 := Finset.card_insert_le _ _
      _ = (tangentLines r).card + (centerRayLines r).card + 1 := by
          rw [Finset.card_union_of_disjoint (disjoint_tangentLines_centerRayLines hr)]
      _ = 2 * r + r + 1 := by rw [tangentLines_card hr, centerRayLines_card hr]
      _ = 4 := by omega
  have hcard5 : (boroczkyCenterSet 1).card = 5 := boroczkyCenterSet_card (le_refl 1)
  exact (f_le hcard5 (boroczkyCenterSet_not_collinear (le_refl 1))).trans (hle_r rfl)

end Mod4Eq1Center

/-- Green and Tao [GrTa13, Proposition 2.1(iv)] give centered Boroczky configurations
attaining `3 * (n / 4)` ordinary lines whenever `n >= 9` and `n % 4 = 1`, matching the
lower bound `erdos_210.variants.green_tao_odd`. -/
theorem erdos_210.variants.mod_four_one_upper_bound :
    ∀ᶠ n : ℕ in atTop, n % 4 = 1 → f n ≤ 3 * (n / 4) := by
  rw [Filter.eventually_atTop]
  refine ⟨9, fun n hn hmod => ?_⟩
  have hk : 2 ≤ n / 4 := by omega
  have hn_eq : n = 4 * (n / 4) + 1 := by omega
  have hle : f (4 * (n / 4) + 1) ≤ 3 * (n / 4) := Mod4Eq1Center.f_four_mul_add_one_le hk
  rw [← hn_eq] at hle
  exact hle

/-- Equivalent division-free `n % 4 = 1` upper bound `4 * f n <= 3 * (n - 1)`. -/
theorem erdos_210.variants.mod4_eq1_upper_bound :
    ∀ᶠ n : ℕ in atTop, n % 4 = 1 → 4 * f n ≤ 3 * (n - 1) := by
  filter_upwards [erdos_210.variants.mod_four_one_upper_bound] with n hu hmod
  have h := hu hmod
  omega

/-- Odd counterpart of `eventually_even_exact`: combining `erdos_210.variants.green_tao_odd`
with `erdos_210.variants.mod_four_one_upper_bound` yields `f n = 3 * (n / 4)` for all
sufficiently large `n == 1 (mod 4)`. -/
theorem eventually_mod_four_one_exact
    (hl : ∀ᶠ n : ℕ in atTop, Odd n → 3 * (n / 4) ≤ f n)
    (hu : ∀ᶠ n : ℕ in atTop, n % 4 = 1 → f n ≤ 3 * (n / 4)) :
    ∀ᶠ n : ℕ in atTop, n % 4 = 1 → f n = 3 * (n / 4) := by
  filter_upwards [hl, hu] with n hl hu hmod
  have hodd : Odd n := ⟨2 * (n / 4), by omega⟩
  exact Nat.le_antisymm (hu hmod) (hl hodd)


#print axioms Mod4Eq1Center.f_four_mul_add_one_le
#print axioms Mod4Eq1Center.f_five_le_four
#print axioms erdos_210.variants.mod_four_one_upper_bound
#print axioms erdos_210.variants.mod4_eq1_upper_bound
#print axioms eventually_mod_four_one_exact

end Erdos210
