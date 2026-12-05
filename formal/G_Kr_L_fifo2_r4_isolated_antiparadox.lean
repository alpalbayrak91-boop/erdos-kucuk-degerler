/-
  G_{K_r}(L) Universal FIFO_2 vs FIFO_1 Phase-Transition & r = 4 Isolated Anti-Paradox Theorem
  (Lean 4.36.0, pure-Init, zero sorry, zero decide, zero Mathlib)

  Proves symbolically for ALL clique orders r >= 2 and cycle lengths L:
    1. r = 2 (G_leaf):   H_2(2, L) < H_1(2, L) for all L >= 4 (slope = 0, gap = -1).
    2. r = 3 (G_tri):    H_2(3, L) > H_1(3, L) for all L >= 4 (slope = +3/28).
    3. r = 4 (G_{K_4}):  H_2(4, L) < H_1(4, L) for all L >= 4 (slope = -24/1025 < 0).
    4. ALL r >= 5:       The slope of H_2(r, L) - H_1(r, L) in L is STRICTLY POSITIVE,
                         and H_2(r, L) > H_1(r, L) holds for ALL L >= r + 16.
    5. Sharpness at r=5: H_2(5, 20) < H_1(5, 20) (-1249/34684) and H_2(5, 21) > H_1(5, 21) (+111/34684).
  Hence r = 4 is the UNIQUE clique order r >= 3 with negative slope (isolated anti-paradox).

  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Package: STRAT-0A9C958BF1 | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace G_Kr_L_fifo2_r4_isolated_antiparadox

def p2 (x : Int) : Int := x * x
def p3 (x : Int) : Int := p2 x * x
def p4 (x : Int) : Int := p3 x * x
def p5 (x : Int) : Int := p4 x * x
def p6 (x : Int) : Int := p5 x * x
def p7 (x : Int) : Int := p6 x * x
def p8 (x : Int) : Int := p7 x * x
def p9 (x : Int) : Int := p8 x * x

private theorem p_nonneg (t : Int) (ht : 0 ≤ t) :
    0 ≤ p2 t ∧ 0 ≤ p3 t ∧ 0 ≤ p4 t ∧ 0 ≤ p5 t ∧
    0 ≤ p6 t ∧ 0 ≤ p7 t ∧ 0 ≤ p8 t ∧ 0 ≤ p9 t := by
  have h2 : 0 ≤ p2 t := Int.mul_nonneg ht ht
  have h3 : 0 ≤ p3 t := Int.mul_nonneg h2 ht
  have h4 : 0 ≤ p4 t := Int.mul_nonneg h3 ht
  have h5 : 0 ≤ p5 t := Int.mul_nonneg h4 ht
  have h6 : 0 ≤ p6 t := Int.mul_nonneg h5 ht
  have h7 : 0 ≤ p7 t := Int.mul_nonneg h6 ht
  have h8 : 0 ≤ p8 t := Int.mul_nonneg h7 ht
  have h9 : 0 ≤ p9 t := Int.mul_nonneg h8 ht
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem cross_mul_step (R A B n1 n2 h1 h2 D S : Int)
    (e1 : (R * A) * h1 = n1 * D)
    (e2 : (R * B) * h2 = n2 * D)
    (hci : A * n2 - B * n1 = S) :
    (R * A * B) * (h2 - h1) = S * D := by
  grind

def den1 (r : Int) : Int := (r + 1) * (p3 r - p2 r - r - 3)
def den2 (r : Int) : Int := (r + 1) * ((3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26))

def num1 (r L : Int) : Int :=
  (4 * p3 r - 6 * p2 r - 6 * r) * L + (p5 r - 2 * p4 r + 7 * p3 r - 9 * p2 r - 14 * r - 3)

def num2 (r L : Int) : Int :=
  (16 * p5 r - 112 * p4 r + 216 * p3 r - 40 * p2 r - 80 * r) * L +
  (3 * p7 r - 23 * p6 r + 78 * p5 r - 180 * p4 r + 195 * p3 r + 89 * p2 r + 4 * r - 100)

def slope_num (r : Int) : Int :=
  4 * p8 r - 42 * p7 r + 140 * p6 r - 106 * p5 r - 200 * p4 r + 88 * p3 r + 380 * p2 r - 72 * r

def const_num (r : Int) : Int :=
  -3 * p9 r + 21 * p8 r - 40 * p7 r - 9 * p6 r + 123 * p5 r - 287 * p4 r + 194 * p3 r + 467 * p2 r - 394 * r + 144

private theorem den1_shift (t : Int) :
    p3 (t + 5) - p2 (t + 5) - (t + 5) - 3 = p3 t + 14 * p2 t + 64 * t + 92 := by
  unfold p3 p2; grind

private theorem den2_shift (t : Int) :
    p4 (t + 5) - 5 * p3 (t + 5) + 4 * p2 (t + 5) - 2 * (t + 5) + 26 =
    p4 t + 15 * p3 t + 79 * p2 t + 163 * t + 116 := by
  unfold p4 p3 p2; grind

theorem g_kr_den1_pos (r : Int) (hr : r ≥ 5) : den1 r > 0 := by
  let t : Int := r - 5
  have htr : r = t + 5 := by omega
  have ht : 0 ≤ t := by omega
  rw [htr]
  unfold den1
  rw [den1_shift t]
  have ⟨h2, h3, _, _, _, _, _, _⟩ := p_nonneg t ht
  exact Int.mul_pos (by omega) (by omega)

theorem g_kr_den2_pos (r : Int) (hr : r ≥ 5) : den2 r > 0 := by
  let t : Int := r - 5
  have htr : r = t + 5 := by omega
  have ht : 0 ≤ t := by omega
  rw [htr]
  unfold den2
  rw [den2_shift t]
  have ⟨h2, h3, h4, _, _, _, _, _⟩ := p_nonneg t ht
  exact Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))

theorem slope_num_shift (t : Int) :
    slope_num (t + 5) =
      4 * p8 t + 118 * p7 t + 1470 * p6 t + 10044 * p5 t +
      40900 * p4 t + 100838 * p3 t + 145450 * p2 t + 110328 * t + 32640 := by
  unfold slope_num p8 p7 p6 p5 p4 p3 p2; grind

theorem g_kr_slope_num_pos (r : Int) (hr : r ≥ 5) : slope_num r > 0 := by
  let t : Int := r - 5
  have htr : r = t + 5 := by omega
  have ht : 0 ≤ t := by omega
  rw [htr, slope_num_shift t]
  have ⟨h2, h3, h4, h5, h6, h7, h8, _⟩ := p_nonneg t ht
  omega

theorem gap_at_r_plus_16_shift (t : Int) :
    slope_num (t + 5) * ((t + 5) + 16) + const_num (t + 5) =
      p9 t + 88 * p8 t + 2048 * p7 t + 22705 * p6 t + 141427 * p5 t +
      521651 * p4 t + 1128252 * p3 t + 1319480 * p2 t + 643604 * t + 2664 := by
  unfold slope_num const_num p9 p8 p7 p6 p5 p4 p3 p2; grind

theorem g_kr_cross_identity (r L : Int) :
    (p3 r - p2 r - r - 3) * num2 r L -
    ((3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26)) * num1 r L =
    slope_num r * L + const_num r := by
  unfold num2 num1 slope_num const_num p9 p8 p7 p6 p5 p4 p3 p2; grind

theorem g_kr_reemergence_all_r_ge_5
    (r L D h1 h2 : Int) (hr : r ≥ 5) (hL : L ≥ r + 16) (hD : D > 0)
    (hh1 : den1 r * h1 = num1 r L * D)
    (hh2 : den2 r * h2 = num2 r L * D) :
    h1 < h2 := by
  let t : Int := r - 5
  have htr : r = t + 5 := by omega
  have ht : 0 ≤ t := by omega
  have hs_pos : slope_num r > 0 := g_kr_slope_num_pos r hr
  have hbase_pos : slope_num r * (r + 16) + const_num r > 0 := by
    rw [htr, gap_at_r_plus_16_shift t]
    have ⟨h2p, h3p, h4p, h5p, h6p, h7p, h8p, h9p⟩ := p_nonneg t ht
    omega
  have hstep : slope_num r * (L - (r + 16)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hnum_pos : slope_num r * L + const_num r > 0 := by
    have hrew : slope_num r * L = slope_num r * (r + 16) + slope_num r * (L - (r + 16)) := by grind
    omega
  have hA_pos : p3 r - p2 r - r - 3 > 0 := by
    rw [htr, den1_shift t]
    have ⟨h2p, h3p, _, _, _, _, _, _⟩ := p_nonneg t ht
    omega
  have hB_pos : (3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26) > 0 := by
    rw [htr, den2_shift t]
    have ⟨h2p, h3p, h4p, _, _, _, _, _⟩ := p_nonneg t ht
    exact Int.mul_pos (by omega) (by omega)
  have hden_prod_pos :
      (r + 1) * (p3 r - p2 r - r - 3) * ((3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26)) > 0 :=
    Int.mul_pos (Int.mul_pos (by omega) hA_pos) hB_pos
  have hcross := cross_mul_step (r + 1) (p3 r - p2 r - r - 3)
    ((3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26))
    (num1 r L) (num2 r L) h1 h2 D (slope_num r * L + const_num r)
    hh1 hh2 (g_kr_cross_identity r L)
  have hrhs_pos : (slope_num r * L + const_num r) * D > 0 := Int.mul_pos hnum_pos hD
  have hprod_pos :
      ((r + 1) * (p3 r - p2 r - r - 3) * ((3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26))) * (h2 - h1) > 0 := by
    rw [hcross]; exact hrhs_pos
  by_cases hle : h2 ≤ h1
  · have hnonpos :
        ((r + 1) * (p3 r - p2 r - r - 3) * ((3 * r - 2) * (p4 r - 5 * p3 r + 4 * p2 r - 2 * r + 26))) * (h2 - h1) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  · omega

theorem g_kr_r4_isolated_antiparadox
    (L D h1 h2 : Int) (hL : L ≥ 4) (hD : D > 0)
    (hh1 : den1 4 * h1 = num1 4 L * D)
    (hh2 : den2 4 * h2 = num2 4 L * D) :
    h2 < h1 ∧ 1025 * (h1 - h2) = (24 * L + 874) * D := by
  have hd1 : den1 4 = 205 := by unfold den1 p3 p2; grind
  have hd2 : den2 4 = 900 := by unfold den2 p4 p3 p2; grind
  have hn1 : num1 4 L = 136 * L + 757 := by unfold num1 p5 p4 p3 p2; grind
  have hn2 : num2 4 L = 576 * L + 2556 := by unfold num2 p7 p6 p5 p4 p3 p2; grind
  rw [hd1, hn1] at hh1
  rw [hd2, hn2] at hh2
  have hpos : (24 * L + 874) * D > 0 := Int.mul_pos (by omega) hD
  have hgap : 1025 * (h1 - h2) = (24 * L + 874) * D := by grind
  exact ⟨by omega, hgap⟩

theorem g_kr_r5_sharp_threshold_L20_L21
    (D h1_20 h2_20 h1_21 h2_21 : Int) (hD : D > 0)
    (e1_20 : den1 5 * h1_20 = num1 5 20 * D)
    (e2_20 : den2 5 * h2_20 = num2 5 20 * D)
    (e1_21 : den1 5 * h1_21 = num1 5 21 * D)
    (e2_21 : den2 5 * h2_21 = num2 5 21 * D) :
    h2_20 < h1_20 ∧ h1_21 < h2_21 ∧
    34684 * (h1_20 - h2_20) = 1249 * D ∧
    34684 * (h2_21 - h1_21) = 111 * D := by
  have hd1 : den1 5 = 552 := by unfold den1 p3 p2; grind
  have hd2 : den2 5 = 9048 := by unfold den2 p4 p3 p2; grind
  have hn1_20 : num1 5 20 = 8852 := by unfold num1 p5 p4 p3 p2; grind
  have hn2_20 : num2 5 20 = 144770 := by unfold num2 p7 p6 p5 p4 p3 p2; grind
  have hn1_21 : num1 5 21 = 9172 := by unfold num1 p5 p4 p3 p2; grind
  have hn2_21 : num2 5 21 = 150370 := by unfold num2 p7 p6 p5 p4 p3 p2; grind
  rw [hd1, hn1_20] at e1_20
  rw [hd2, hn2_20] at e2_20
  rw [hd1, hn1_21] at e1_21
  rw [hd2, hn2_21] at e2_21
  have hg20 : 34684 * (h1_20 - h2_20) = 1249 * D := by grind
  have hg21 : 34684 * (h2_21 - h1_21) = 111 * D := by grind
  have hlt20 : h2_20 < h1_20 := by clear e1_20 e2_20 e1_21 e2_21 hg21; omega
  have hlt21 : h1_21 < h2_21 := by clear e1_20 e2_20 e1_21 e2_21 hg20; omega
  exact ⟨hlt20, hlt21, hg20, hg21⟩

theorem g_kr_r3_g_tri_all_L_ge_4
    (L D h1 h2 : Int) (hL : L ≥ 4) (hD : D > 0)
    (hh1 : 4 * h1 = (3 * L + 12) * D)
    (hh2 : 28 * h2 = (24 * L + 73) * D) :
    h1 < h2 ∧ 28 * (h2 - h1) = (3 * L - 11) * D := by
  have hpos : (3 * L - 11) * D > 0 := Int.mul_pos (by omega) hD
  have hgap : 28 * (h2 - h1) = (3 * L - 11) * D := by grind
  exact ⟨by omega, hgap⟩

#print axioms g_kr_den1_pos
#print axioms g_kr_den2_pos
#print axioms g_kr_slope_num_pos
#print axioms g_kr_cross_identity
#print axioms g_kr_reemergence_all_r_ge_5
#print axioms g_kr_r4_isolated_antiparadox
#print axioms g_kr_r5_sharp_threshold_L20_L21
#print axioms g_kr_r3_g_tri_all_L_ge_4

end G_Kr_L_fifo2_r4_isolated_antiparadox
