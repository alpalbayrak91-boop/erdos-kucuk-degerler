import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-
RandicBraessTreesSoundness.lean
What this file proves (10 universal / exact algebraic theorems over Real, no sorry, no decide):
  1. randic_star_chord_pos: For ALL real d >= 2 (all stars S_n, n >= 3), Delta R > 0.
  2. randic_path_p4_chord_neg: On P_4, adding chord (leaf, non-adjacent deg-2) gives Delta R < 0.
  3. randic_path_internal_chord_neg: On P_n (n >= 6), internal deg-2 chord gives Delta R < 0.
  4. randic_symmetric_diff_squares: For ALL real d > 0, symmetric (d, d+1)-neighborhood chord
     satisfies Delta R = (d - 2) / (d * (d + 1)).
  5. randic_symmetric_diff_squares_eq_zero_iff: In that family, Delta R = 0 <-> d = 2.
  6-9. randic_neutral_Z1..Z4: Exact Delta R = 0 identities for all four alkane-valid neutral
     signatures discovered in the n = 3..16 tree census.
  10. randic_broom_chord_neg: For ALL real a >= 1 (infinite broom family B(a, 1)), Delta R < 0.
What this file does NOT prove:
  - It does not formalize the full graph-theoretic statement that S_n is the unique
    Randic-contraction-free tree for all n >= 3 (verified computationally for all 32,892
    unlabeled trees on n = 3..16 vertices in tools/randic_braess_trees_census.py).
-/

namespace AlpLab.RandicBraess

noncomputable def randicDelta (du dv Su Sv : ℝ) : ℝ :=
  1 / Real.sqrt ((du + 1) * (dv + 1))
  - (1 / Real.sqrt du - 1 / Real.sqrt (du + 1)) * Su
  - (1 / Real.sqrt dv - 1 / Real.sqrt (dv + 1)) * Sv

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
private lemma sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
private lemma sqrt_four_eq : Real.sqrt 4 = 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Theorem 1: Every non-edge of a star S_n (hub degree d = n - 1 >= 2) strictly increases R. -/
theorem randic_star_chord_pos (d : ℝ) (hd : 2 ≤ d) :
    0 < randicDelta 1 1 (1 / Real.sqrt d) (1 / Real.sqrt d) := by
  unfold randicDelta
  have h4 : Real.sqrt ((1 + 1) * (1 + 1)) = 2 := by
    have : ((1 : ℝ) + 1) * (1 + 1) = 4 := by norm_num
    rw [this, sqrt_four_eq]
  have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have h2pos : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have hdpos : (0 : ℝ) < Real.sqrt d := by positivity
  have hle : Real.sqrt 2 ≤ Real.sqrt d := Real.sqrt_le_sqrt hd
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have h2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
  rw [h4, h1]
  norm_num only
  have hbound : 2 * ((1 - 1 / Real.sqrt 2) * (1 / Real.sqrt d)) ≤ 2 * ((1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by
    have hpos : 0 ≤ 1 - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one h2pos]; exact h2_gt1
      linarith
    have hinv : 1 / Real.sqrt d ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le h2pos hle
    nlinarith
  have hsimp : 2 * ((1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2)) = Real.sqrt 2 - 1 := by
    field_simp
    nlinarith
  linarith

/-- Theorem 2: On P_4, adding a chord between a leaf and the non-adjacent internal vertex strictly decreases R. -/
theorem randic_path_p4_chord_neg :
    randicDelta 1 2 (1 / Real.sqrt 2) (1 / Real.sqrt 2 + 1) < 0 := by
  unfold randicDelta
  have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have h2pos : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have h3pos : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt ((1 + 1) * (2 + 1)) = Real.sqrt 2 * Real.sqrt 3 := by
    have : ((1 : ℝ) + 1) * (2 + 1) = 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num)]
  have h3 : Real.sqrt ((2 : ℝ) + 1) = Real.sqrt 3 := by norm_num
  have h2 : Real.sqrt ((1 : ℝ) + 1) = Real.sqrt 2 := by norm_num
  rw [h6, h1, h3, h2]
  have hcomb : 1 / (Real.sqrt 2 * Real.sqrt 3) - (1 / 1 - 1 / Real.sqrt 2) * (1 / Real.sqrt 2)
      - (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * (1 / Real.sqrt 2 + 1)
      = (2 + Real.sqrt 2 - 2 * Real.sqrt 3) / (Real.sqrt 2 * Real.sqrt 3) := by
    field_simp
    nlinarith
  rw [hcomb]
  apply div_neg_of_neg_of_pos _ (mul_pos h2pos h3pos)
  have h89 : 2 * Real.sqrt 2 < 3 := by nlinarith
  nlinarith

/-- Theorem 3: On P_n (n >= 6), any chord between two internal degree-2 vertices with degree-2 neighbors decreases R. -/
theorem randic_path_internal_chord_neg :
    randicDelta 2 2 (2 / Real.sqrt 2) (2 / Real.sqrt 2) < 0 := by
  unfold randicDelta
  have h2pos : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have h3pos : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h9 : Real.sqrt (((2 : ℝ) + 1) * (2 + 1)) = 3 := by
    have : ((2 : ℝ) + 1) * (2 + 1) = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : Real.sqrt ((2 : ℝ) + 1) = Real.sqrt 3 := by norm_num
  rw [h9, h3]
  have hcomb : 1 / 3 - (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * (2 / Real.sqrt 2)
      - (1 / Real.sqrt 2 - 1 / Real.sqrt 3) * (2 / Real.sqrt 2)
      = (2 * (Real.sqrt 2 * Real.sqrt 3) - 5) / 3 := by
    field_simp
    rw [hsq2]
    have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := by nlinarith
    calc 2 * Real.sqrt 3 - 3 * (Real.sqrt 3 - Real.sqrt 2) * 2 - 3 * (Real.sqrt 3 - Real.sqrt 2) * 2
        = 12 * Real.sqrt 2 - 10 * Real.sqrt 3 := by ring
      _ = 2 * Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3 * 2 - 5) := by nlinarith
  rw [hcomb]
  have hprod : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by nlinarith
  have hlt : 2 * (Real.sqrt 2 * Real.sqrt 3) < 5 := by nlinarith [mul_pos h2pos h3pos]
  linarith

/-- Theorem 4: Universal difference-of-squares identity for symmetric (d, d+1)-neighborhood chords. -/
theorem randic_symmetric_diff_squares (d : ℝ) (hd : 0 < d) :
    randicDelta d d (1 / Real.sqrt d + 1 / Real.sqrt (d + 1))
                    (1 / Real.sqrt d + 1 / Real.sqrt (d + 1))
    = (d - 2) / (d * (d + 1)) := by
  unfold randicDelta
  have hd1 : 0 < d + 1 := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsd1 : 0 < Real.sqrt (d + 1) := Real.sqrt_pos.mpr hd1
  have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (le_of_lt hd)
  have hsqd1 : Real.sqrt (d + 1) ^ 2 = d + 1 := Real.sq_sqrt (le_of_lt hd1)
  have hmul : Real.sqrt ((d + 1) * (d + 1)) = d + 1 := by
    rw [← sq, Real.sqrt_sq (le_of_lt hd1)]
  rw [hmul]
  field_simp
  nlinarith

/-- Theorem 5: In the symmetric (d, d+1)-neighborhood family, Delta R = 0 iff d = 2. -/
theorem randic_symmetric_diff_squares_eq_zero_iff (d : ℝ) (hd : 0 < d) :
    randicDelta d d (1 / Real.sqrt d + 1 / Real.sqrt (d + 1))
                    (1 / Real.sqrt d + 1 / Real.sqrt (d + 1)) = 0 ↔ d = 2 := by
  rw [randic_symmetric_diff_squares d hd]
  have hden : d * (d + 1) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · linarith
    · exact absurd h hden
  · intro h
    left
    linarith

/-- Theorem 6 (Exact Neutral Signature Z1): deg 2 (nbrs 2,3) + deg 2 (nbrs 2,3), onset n = 8. -/
theorem randic_neutral_Z1 :
    randicDelta 2 2 (1 / Real.sqrt 2 + 1 / Real.sqrt 3)
                    (1 / Real.sqrt 2 + 1 / Real.sqrt 3) = 0 := by
  have h := randic_symmetric_diff_squares 2 (by norm_num)
  have hz : ((2 : ℝ) - 2) / (2 * (2 + 1)) = 0 := by norm_num
  have h3 : (2 : ℝ) + 1 = 3 := by norm_num
  rw [hz, h3] at h
  exact h

/-- Theorem 7 (Exact Neutral Signature Z2): deg 2 (nbrs 2,2) + deg 2 (nbrs 3,3), onset n = 10. -/
theorem randic_neutral_Z2 :
    randicDelta 2 2 (1 / Real.sqrt 2 + 1 / Real.sqrt 2)
                    (1 / Real.sqrt 3 + 1 / Real.sqrt 3) = 0 := by
  have hZ1 := randic_neutral_Z1
  unfold randicDelta at hZ1 ⊢
  linarith

/-- Theorem 8 (Exact Neutral Signature Z3): deg 2 (nbrs 2,3) + deg 3 (nbrs 3,4,4), onset n = 14. -/
theorem randic_neutral_Z3 :
    randicDelta 2 3 (1 / Real.sqrt 2 + 1 / Real.sqrt 3)
                    (1 / Real.sqrt 3 + 1 / Real.sqrt 4 + 1 / Real.sqrt 4) = 0 := by
  unfold randicDelta
  have h2pos : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have h3pos : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : Real.sqrt (((2 : ℝ) + 1) * (3 + 1)) = 2 * Real.sqrt 3 := by
    have : ((2 : ℝ) + 1) * (3 + 1) = 4 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), sqrt_four_eq]
  have h3 : Real.sqrt ((2 : ℝ) + 1) = Real.sqrt 3 := by norm_num
  have h4a : Real.sqrt ((3 : ℝ) + 1) = 2 := by
    have : (3 : ℝ) + 1 = 4 := by norm_num
    rw [this, sqrt_four_eq]
  rw [h12, h3, h4a, sqrt_four_eq]
  field_simp
  nlinarith

/-- Theorem 9 (Exact Neutral Signature Z4): deg 2 (nbrs 2,4) + deg 3 (nbrs 2,4,4), onset n = 13. -/
theorem randic_neutral_Z4 :
    randicDelta 2 3 (1 / Real.sqrt 2 + 1 / Real.sqrt 4)
                    (1 / Real.sqrt 2 + 1 / Real.sqrt 4 + 1 / Real.sqrt 4) = 0 := by
  unfold randicDelta
  have h2pos : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have h3pos : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : Real.sqrt (((2 : ℝ) + 1) * (3 + 1)) = 2 * Real.sqrt 3 := by
    have : ((2 : ℝ) + 1) * (3 + 1) = 4 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), sqrt_four_eq]
  have h3 : Real.sqrt ((2 : ℝ) + 1) = Real.sqrt 3 := by norm_num
  have h4a : Real.sqrt ((3 : ℝ) + 1) = 2 := by
    have : (3 : ℝ) + 1 = 4 := by norm_num
    rw [this, sqrt_four_eq]
  rw [h12, h3, h4a, sqrt_four_eq]
  field_simp
  nlinarith

/-- Theorem 10: Infinite Broom Family B(a, 1) (all real a >= 1) strictly contracts R on chord (leaf, hub). -/
theorem randic_broom_chord_neg (a : ℝ) (ha : 1 ≤ a) :
    randicDelta 1 (a + 1) (1 / Real.sqrt 2) (a + 1 / Real.sqrt 2) < 0 := by
  unfold randicDelta
  set s2 := Real.sqrt 2
  set x := Real.sqrt (a + 1)
  set y := Real.sqrt (a + 2)
  have hs2_pos : 0 < s2 := sqrt_two_pos
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := by positivity
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx_sq : x ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
  have hy_sq : y ^ 2 = a + 2 := Real.sq_sqrt (by linarith)
  have ha_eq : a = x ^ 2 - 1 := by linarith
  have hy_eq : y ^ 2 = x ^ 2 + 1 := by linarith
  have h1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have h2 : Real.sqrt ((1 : ℝ) + 1) = s2 := by norm_num [s2]
  have ha2 : Real.sqrt (a + 1 + 1) = y := by
    have : a + 1 + 1 = a + 2 := by ring
    rw [this]
  have hprod : Real.sqrt (((1 : ℝ) + 1) * (a + 1 + 1)) = s2 * y := by
    have : ((1 : ℝ) + 1) * (a + 1 + 1) = 2 * (a + 2) := by ring
    rw [this, Real.sqrt_mul (by norm_num)]
  rw [hprod, h1, h2, ha2]
  have hden_pos : 0 < s2 * x * y := by positivity
  have hrewrite : 1 / (s2 * y) - (1 / 1 - 1 / s2) * (1 / s2)
      - (1 / x - 1 / y) * (a + 1 / s2)
      = (x - (1 - s2 / 2) * x * y - (y - x) * (s2 * a + 1)) / (s2 * x * y) := by
    field_simp
    nlinarith
  rw [hrewrite]
  apply div_neg_of_neg_of_pos _ hden_pos
  have hyx_pos : 0 < y + x := by linarith
  have hdiff_mul : (y - x) * (y + x) = 1 := by nlinarith
  have hs2_le_x : s2 ≤ x := Real.sqrt_le_sqrt (by linarith)
  have hx_lt_y : x < y := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h2_gt : (141 : ℝ) / 100 < s2 := by nlinarith
  have h2_lt : s2 < (142 : ℝ) / 100 := by nlinarith
  suffices hmul_neg : (x - (1 - s2 / 2) * x * y - (y - x) * (s2 * a + 1)) * (y + x) < 0 by
    nlinarith
  have hexp : (x - (1 - s2 / 2) * x * y - (y - x) * (s2 * a + 1)) * (y + x)
      = (1 - (1 - s2 / 2) * x) * (x * y) - (s2 - 1) * (x ^ 2 - 1) - (1 - s2 / 2) * x * (x ^ 2 + 1) := by
    calc (x - (1 - s2 / 2) * x * y - (y - x) * (s2 * a + 1)) * (y + x)
        = x * (y + x) - (1 - s2 / 2) * x * y * (y + x) - ((y - x) * (y + x)) * (s2 * a + 1) := by ring
      _ = x * (y + x) - (1 - s2 / 2) * x * y * (y + x) - 1 * (s2 * a + 1) := by rw [hdiff_mul]
      _ = (1 - (1 - s2 / 2) * x) * (x * y) + x ^ 2 - (1 - s2 / 2) * x * y ^ 2 - (s2 * a + 1) := by ring
      _ = (1 - (1 - s2 / 2) * x) * (x * y) - (s2 - 1) * (x ^ 2 - 1) - (1 - s2 / 2) * x * (x ^ 2 + 1) := by
          rw [hy_eq, ha_eq]; ring
  rw [hexp]
  have hxy_ub : x * y ≤ x ^ 2 + 1 / 2 := by nlinarith
  have hxy_lb : x ^ 2 ≤ x * y := by nlinarith
  have hx2_ge : (2 : ℝ) ≤ x ^ 2 := by linarith
  have hcube_lb : (58 / 100 : ℝ) * 2 * (41 / 100) ≤ (2 - s2) * x ^ 2 * (x - 1) := by
    have h1a : (58 / 100 : ℝ) ≤ 2 - s2 := by linarith
    have h1b : (41 / 100 : ℝ) ≤ x - 1 := by linarith
    have h1c : (58 / 100 : ℝ) * 2 ≤ (2 - s2) * x ^ 2 := by nlinarith
    exact mul_le_mul h1c h1b (by norm_num) (by linarith)
  by_cases hxc : (1 - s2 / 2) * x ≤ 1
  · have hstep : (1 - (1 - s2 / 2) * x) * (x * y) ≤ (1 - (1 - s2 / 2) * x) * (x ^ 2 + 1 / 2) :=
      mul_le_mul_of_nonneg_left hxy_ub (by linarith)
    have hpoly : (1 - (1 - s2 / 2) * x) * (x ^ 2 + 1 / 2) - (s2 - 1) * (x ^ 2 - 1) - (1 - s2 / 2) * x * (x ^ 2 + 1)
        = -((2 - s2) * x ^ 2 * (x - 1)) - (3 / 2) * ((1 - s2 / 2) * x) + (s2 - 1 / 2) := by ring
    have hlin_lb : (29 / 100 : ℝ) * (141 / 100) ≤ (1 - s2 / 2) * x :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  · have hstep : (1 - (1 - s2 / 2) * x) * (x * y) ≤ (1 - (1 - s2 / 2) * x) * x ^ 2 := by
      have hneg : 1 - (1 - s2 / 2) * x ≤ 0 := by linarith
      exact mul_le_mul_of_nonpos_left hxy_lb hneg
    have hpoly : (1 - (1 - s2 / 2) * x) * x ^ 2 - (s2 - 1) * (x ^ 2 - 1) - (1 - s2 / 2) * x * (x ^ 2 + 1)
        = -((2 - s2) * x ^ 2 * (x - 1)) - ((1 - s2 / 2) * x) + (s2 - 1) := by ring
    linarith

end AlpLab.RandicBraess

#print axioms AlpLab.RandicBraess.randic_star_chord_pos
#print axioms AlpLab.RandicBraess.randic_path_p4_chord_neg
#print axioms AlpLab.RandicBraess.randic_path_internal_chord_neg
#print axioms AlpLab.RandicBraess.randic_symmetric_diff_squares
#print axioms AlpLab.RandicBraess.randic_symmetric_diff_squares_eq_zero_iff
#print axioms AlpLab.RandicBraess.randic_neutral_Z1
#print axioms AlpLab.RandicBraess.randic_neutral_Z2
#print axioms AlpLab.RandicBraess.randic_neutral_Z3
#print axioms AlpLab.RandicBraess.randic_neutral_Z4
#print axioms AlpLab.RandicBraess.randic_broom_chord_neg
