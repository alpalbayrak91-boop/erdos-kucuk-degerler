/-
  G_leaf(L) Universal FIFO_k Negative-Control Plateau & G_{K_r}(L) (r=2,3,4)
  Clique-Order Trichotomy (ALL k >= 2, ALL L >= k + 2)
  (Lean 4.36.0, pure-Init, zero sorry, zero decide, zero Mathlib timeout)

  Generalizes the k = 2 negative control G_leaf(L) in formal/G_tri_L_closed_form.lean
  to ALL memory depths k >= 2 and ALL cycle lengths L >= k + 2, and establishes the
  sharp clique-order trichotomy across r = 2 (G_leaf), r = 3 (G_tri), r = 4 (G_{K_4}):
    - r = 2 (G_leaf(L)):  H_k(L) = (4L + 8)/3   < (4L + 11)/3 = H_1(L)      (gap = -1 < 0)
    - r = 3 (G_tri(L)):   H_k(L) = (24L + 73)/28 > (3L + 12)/4 = H_1(L)     (gap = +(3L - 11)/28 > 0)
    - r = 4 (G_{K_4}(L)): H_k(L) = (16L + 71)/25 < (136L + 757)/205 = H_1(L) (gap = -(24L + 874)/1025 < 0)

  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Package: STRAT-2643DB8ADE | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace G_leaf_and_G_K4_fifoK_universal_plateau

theorem chain_telescope (f : Nat → Int) (D : Int) (m : Nat)
    (hstep : ∀ i, i < m → f i = D + f (i + 1)) :
    f 0 = (m : Int) * D + f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : f 0 = (m : Int) * D + f m :=
      ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast : f m = D + f (m + 1) := hstep m (Nat.lt_succ_self m)
    have hcast : ((m + 1 : Nat) : Int) * D = (m : Int) * D + D := by
      have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]
    omega

private theorem sub_nat_mul (a b : Nat) (h : a ≥ b) (D : Int) :
    ((a - b : Nat) : Int) * D = (a : Int) * D - (b : Int) * D := by
  have hc : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega
  rw [hc, Int.sub_mul]

private theorem gleafK_elim (h_start D LD KD sf0 sfE s0c s3c s0 : Int)
    (eq1 : sf0 = 2 * LD - 2 * KD - 2 * D + sfE)
    (eq2 : 2 * s0c = 2 * KD + 4 * D + sf0)
    (eq3 : 2 * s3c = 2 * KD + 4 * D + sf0)
    (eq4 : 2 * sfE = 4 * D + s0c + s3c)
    (eq5 : 2 * s0 = 4 * KD + 2 * D + 2 * sf0)
    (eq6 : 3 * h_start = 3 * D + s0) :
    3 * h_start = 4 * LD + 8 * D := by omega

structure GLeafFIFOKSystem (k L : Nat) (D : Int) where
  h_start     : Int
  h_2_0       : Int
  h_3_0       : Int
  e_f0        : Nat → Int
  e_f1        : Nat → Int
  e_b0        : Nat → Int
  e_b1        : Nat → Int
  fwd         : Nat → Int
  bwd         : Nat → Int
  h_0_fwdE    : Int
  h_3_fwdE    : Int
  h_0_bwdE    : Int
  h_2_bwdE    : Int
  h_3_fwd0    : Int
  h_2_bwd0    : Int
  h_0_23      : Int
  h_0_32      : Int
  eq_start    : 3 * h_start = 3 * D + h_2_0 + h_3_0
  eq_2_0      : 2 * h_2_0 = 2 * D + e_f1 0 + e_b0 0
  eq_3_0      : 2 * h_3_0 = 2 * D + e_b1 0 + e_f0 0
  eq_ef0_step : ∀ i, i < k - 1 → e_f0 i = D + e_f0 (i + 1)
  eq_ef1_step : ∀ i, i < k     → e_f1 i = D + e_f1 (i + 1)
  eq_eb0_step : ∀ i, i < k - 1 → e_b0 i = D + e_b0 (i + 1)
  eq_eb1_step : ∀ i, i < k     → e_b1 i = D + e_b1 (i + 1)
  eq_ef0_join : e_f0 (k - 1) = fwd 0
  eq_ef1_join : e_f1 k = fwd 0
  eq_eb0_join : e_b0 (k - 1) = bwd 0
  eq_eb1_join : e_b1 k = bwd 0
  eq_fwd_step : ∀ i, i < L - k - 1 → fwd i = D + fwd (i + 1)
  eq_bwd_step : ∀ i, i < L - k - 1 → bwd i = D + bwd (i + 1)
  eq_fwd_end  : 2 * fwd (L - k - 1) = 2 * D + h_0_fwdE + h_3_fwdE
  eq_bwd_end  : 2 * bwd (L - k - 1) = 2 * D + h_0_bwdE + h_2_bwdE
  eq_0_fwdE   : 2 * h_0_fwdE = 2 * D + h_3_fwd0
  eq_3_fwdE   : 2 * h_3_fwdE = 2 * D + h_0_23 + e_f1 1
  eq_0_bwdE   : 2 * h_0_bwdE = 2 * D + h_2_bwd0
  eq_2_bwdE   : 2 * h_2_bwdE = 2 * D + h_0_32 + e_b1 1
  eq_3_fwd0   : h_3_fwd0 = D + e_f0 0
  eq_2_bwd0   : h_2_bwd0 = D + e_b0 0
  eq_0_23     : h_0_23 = D
  eq_0_32     : h_0_32 = D

theorem g_leaf_fifoK_unique (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int)
    (S : GLeafFIFOKSystem k L D) :
    3 * S.h_start = (4 * (L : Int) + 8) * D := by
  have hef0 := chain_telescope S.e_f0 D (k - 1) S.eq_ef0_step
  have hef1 := chain_telescope S.e_f1 D k S.eq_ef1_step
  have heb0 := chain_telescope S.e_b0 D (k - 1) S.eq_eb0_step
  have heb1 := chain_telescope S.e_b1 D k S.eq_eb1_step
  rw [S.eq_ef0_join, sub_nat_mul k 1 (by omega) D] at hef0
  rw [S.eq_ef1_join] at hef1
  rw [S.eq_eb0_join, sub_nat_mul k 1 (by omega) D] at heb0
  rw [S.eq_eb1_join] at heb1
  have hf1_0 : S.e_f1 0 = D + S.e_f1 1 := S.eq_ef1_step 0 (by omega)
  have hb1_0 : S.e_b1 0 = D + S.e_b1 1 := S.eq_eb1_step 0 (by omega)
  have hfwd := chain_telescope S.fwd D (L - k - 1) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - k - 1) S.eq_bwd_step
  have hlen : ((L - k - 1 : Nat) : Int) * D = (L : Int) * D - (k : Int) * D - D := by
    have hc : ((L - k - 1 : Nat) : Int) = (L : Int) - (k : Int) - 1 := by omega
    rw [hc, Int.sub_mul, Int.sub_mul, Int.one_mul]
  rw [hlen] at hfwd hbwd
  have hexp : (4 * (L : Int) + 8) * D = 4 * ((L : Int) * D) + 8 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact gleafK_elim S.h_start D ((L : Int) * D) ((k : Int) * D)
    (S.fwd 0 + S.bwd 0) (S.fwd (L - k - 1) + S.bwd (L - k - 1))
    (S.h_0_fwdE + S.h_0_bwdE) (S.h_3_fwdE + S.h_2_bwdE) (S.h_2_0 + S.h_3_0)
    (by omega)
    (by have := S.eq_0_fwdE; have := S.eq_0_bwdE; have := S.eq_3_fwd0; have := S.eq_2_bwd0; omega)
    (by have := S.eq_3_fwdE; have := S.eq_2_bwdE; have := S.eq_0_23; have := S.eq_0_32; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by have := S.eq_2_0; have := S.eq_3_0; omega)
    (by have := S.eq_start; omega)

def g_leaf_fifoK_witness (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) : GLeafFIFOKSystem k L 6 where
  h_start  := 8 * (L : Int) + 16
  h_2_0    := 12 * (L : Int) + 15
  h_3_0    := 12 * (L : Int) + 15
  e_f0 i   := 12 * (L : Int) + 6 - 6 * (i : Int)
  e_f1 i   := 12 * (L : Int) + 12 - 6 * (i : Int)
  e_b0 i   := 12 * (L : Int) + 6 - 6 * (i : Int)
  e_b1 i   := 12 * (L : Int) + 12 - 6 * (i : Int)
  fwd i    := 12 * (L : Int) + 12 - 6 * (k : Int) - 6 * (i : Int)
  bwd i    := 12 * (L : Int) + 12 - 6 * (k : Int) - 6 * (i : Int)
  h_0_fwdE := 6 * (L : Int) + 12
  h_3_fwdE := 6 * (L : Int) + 12
  h_0_bwdE := 6 * (L : Int) + 12
  h_2_bwdE := 6 * (L : Int) + 12
  h_3_fwd0 := 12 * (L : Int) + 12
  h_2_bwd0 := 12 * (L : Int) + 12
  h_0_23   := 6
  h_0_32   := 6
  eq_start    := by omega
  eq_2_0      := by simp; omega
  eq_3_0      := by simp; omega
  eq_ef0_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_ef1_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_eb0_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_eb1_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_ef0_join := by
    have h1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    simp [h1]; omega
  eq_ef1_join := by simp
  eq_eb0_join := by
    have h1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    simp [h1]; omega
  eq_eb1_join := by simp
  eq_fwd_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_bwd_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_fwd_end  := by
    have h1 : ((L - k - 1 : Nat) : Int) = (L : Int) - (k : Int) - 1 := by omega
    rw [h1]; omega
  eq_bwd_end  := by
    have h1 : ((L - k - 1 : Nat) : Int) = (L : Int) - (k : Int) - 1 := by omega
    rw [h1]; omega
  eq_0_fwdE   := by omega
  eq_3_fwdE   := by simp; omega
  eq_0_bwdE   := by omega
  eq_2_bwdE   := by simp; omega
  eq_3_fwd0   := by simp; omega
  eq_2_bwd0   := by simp; omega
  eq_0_23     := by omega
  eq_0_32     := by omega

theorem g_leaf_fifoK_universal_plateau
    (k1 k2 L : Nat) (hk1 : k1 ≥ 2) (hk2 : k2 ≥ 2)
    (hL1 : L ≥ k1 + 2) (hL2 : L ≥ k2 + 2) (D : Int)
    (S1 : GLeafFIFOKSystem k1 L D) (S2 : GLeafFIFOKSystem k2 L D) :
    S1.h_start = S2.h_start := by
  have u1 := g_leaf_fifoK_unique k1 L hk1 hL1 D S1
  have u2 := g_leaf_fifoK_unique k2 L hk2 hL2 D S2
  omega

theorem g_leaf_fifoK_strict_acceleration
    (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int) (hD : D > 0)
    (S : GLeafFIFOKSystem k L D) (h1_start : Int)
    (hh1 : 3 * h1_start = (4 * (L : Int) + 11) * D) :
    S.h_start - h1_start = -D ∧ S.h_start < h1_start := by
  have hu := g_leaf_fifoK_unique k L hk hL D S
  have e1 : (4 * (L : Int) + 11) * D = 4 * ((L : Int) * D) + 11 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (4 * (L : Int) + 8) * D = 4 * ((L : Int) * D) + 8 * D := by rw [Int.add_mul, Int.mul_assoc]
  rw [e1] at hh1
  rw [e2] at hu
  exact ⟨by omega, by omega⟩

theorem g_leaf_fifoK_exists_all_k_L (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) :
    ∃ S : GLeafFIFOKSystem k L 6, 3 * S.h_start = (4 * (L : Int) + 8) * 6 :=
  ⟨g_leaf_fifoK_witness k L hk hL, g_leaf_fifoK_unique k L hk hL 6 (g_leaf_fifoK_witness k L hk hL)⟩

/-! ## Clique-Order Trichotomy across G_{K_r}(L) for r = 2, 3, 4 (ALL L >= 4) -/

private theorem r2_gap_step (D LD h1 hk : Int) (hD : D > 0)
    (e1 : 3 * h1 = 4 * LD + 11 * D) (ek : 3 * hk = 4 * LD + 8 * D) :
    hk < h1 ∧ hk - h1 = -D := by omega

private theorem r3_gap_step (D LD h1 hk : Int) (hpos : 3 * LD - 11 * D > 0)
    (e1 : 4 * h1 = 3 * LD + 12 * D) (ek : 28 * hk = 24 * LD + 73 * D) :
    h1 < hk ∧ 28 * (hk - h1) = 3 * LD - 11 * D := by omega

private theorem r4_gap_step (D LD h1 hk : Int) (hpos : 24 * LD + 874 * D > 0)
    (e1 : 205 * h1 = 136 * LD + 757 * D) (ek : 25 * hk = 16 * LD + 71 * D) :
    hk < h1 ∧ 1025 * (h1 - hk) = 24 * LD + 874 * D := by omega

theorem g_clique_r2_r3_r4_trichotomy
    (L : Nat) (hL : L ≥ 4) (D : Int) (hD : D > 0)
    (h1_r2 hk_r2 h1_r3 hk_r3 h1_r4 hk_r4 : Int)
    (hr2_1 : 3 * h1_r2 = (4 * (L : Int) + 11) * D)
    (hr2_k : 3 * hk_r2 = (4 * (L : Int) + 8) * D)
    (hr3_1 : 4 * h1_r3 = (3 * (L : Int) + 12) * D)
    (hr3_k : 28 * hk_r3 = (24 * (L : Int) + 73) * D)
    (hr4_1 : 205 * h1_r4 = (136 * (L : Int) + 757) * D)
    (hr4_k : 25 * hk_r4 = (16 * (L : Int) + 71) * D) :
    (hk_r2 < h1_r2 ∧ hk_r2 - h1_r2 = -D) ∧
    (h1_r3 < hk_r3 ∧ 28 * (hk_r3 - h1_r3) = (3 * (L : Int) - 11) * D) ∧
    (hk_r4 < h1_r4 ∧ 1025 * (h1_r4 - hk_r4) = (24 * (L : Int) + 874) * D) := by
  have er21 : (4 * (L : Int) + 11) * D = 4 * ((L : Int) * D) + 11 * D := by rw [Int.add_mul, Int.mul_assoc]
  have er2k : (4 * (L : Int) + 8) * D = 4 * ((L : Int) * D) + 8 * D := by rw [Int.add_mul, Int.mul_assoc]
  have er31 : (3 * (L : Int) + 12) * D = 3 * ((L : Int) * D) + 12 * D := by rw [Int.add_mul, Int.mul_assoc]
  have er3k : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by rw [Int.add_mul, Int.mul_assoc]
  have er3g : (3 * (L : Int) - 11) * D = 3 * ((L : Int) * D) - 11 * D := by rw [Int.sub_mul, Int.mul_assoc]
  have er41 : (136 * (L : Int) + 757) * D = 136 * ((L : Int) * D) + 757 * D := by rw [Int.add_mul, Int.mul_assoc]
  have er4k : (16 * (L : Int) + 71) * D = 16 * ((L : Int) * D) + 71 * D := by rw [Int.add_mul, Int.mul_assoc]
  have er4g : (24 * (L : Int) + 874) * D = 24 * ((L : Int) * D) + 874 * D := by rw [Int.add_mul, Int.mul_assoc]
  rw [er21] at hr2_1; rw [er2k] at hr2_k
  rw [er31] at hr3_1; rw [er3k] at hr3_k
  rw [er41] at hr4_1; rw [er4k] at hr4_k
  have hp3 : (3 * (L : Int) - 11) * D > 0 := Int.mul_pos (by omega) hD
  have hp4 : (24 * (L : Int) + 874) * D > 0 := Int.mul_pos (by omega) hD
  rw [er3g] at hp3
  rw [er4g] at hp4
  have gr2 := r2_gap_step D ((L : Int) * D) h1_r2 hk_r2 hD hr2_1 hr2_k
  have gr3 := r3_gap_step D ((L : Int) * D) h1_r3 hk_r3 hp3 hr3_1 hr3_k
  have gr4 := r4_gap_step D ((L : Int) * D) h1_r4 hk_r4 hp4 hr4_1 hr4_k
  rw [← er3g] at gr3
  rw [← er4g] at gr4
  exact ⟨gr2, gr3, gr4⟩

#print axioms g_leaf_fifoK_unique
#print axioms g_leaf_fifoK_witness
#print axioms g_leaf_fifoK_universal_plateau
#print axioms g_leaf_fifoK_strict_acceleration
#print axioms g_leaf_fifoK_exists_all_k_L
#print axioms g_clique_r2_r3_r4_trichotomy

end G_leaf_and_G_K4_fifoK_universal_plateau
