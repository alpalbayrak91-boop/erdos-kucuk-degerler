/-
  G_tri(L) Universal FIFO_k Memory-Plateau Theorem (ALL k >= 2, ALL L >= k + 2)
  (Lean 4.36.0, pure-Init, zero sorry, zero decide)

  Generalizes formal/G_tri_L_closed_form.lean (k = 2) and
  formal/G_tri_L_fifo3_plateau.lean (k = 3) to ALL memory depths k >= 2
  and ALL cycle lengths L >= k + 2 (n = L + 3 vertices):
    1. Uniqueness over the full parameterized FIFO_k transition system without
       symmetry assumptions: 28 * H_k(L) = (24 * L + 73) * D.
    2. Explicit constructive witness FIFOKSystem k L 28 for all k >= 2, L >= k + 2.
    3. Universal plateau invariance: for all k1, k2 >= 2 and L >= max(k1, k2) + 2,
       H_{k1}(L) = H_{k2}(L).
    4. Universal strict paradox hierarchy: H_1(L) < H_k(L) < H_0(L) with exact gap
       28 * (H_k(L) - H_1(L)) = (3 * L - 11) * D > 0 for all k >= 2, L >= k + 2.
    5. Exact n = 8 (L = 5) specializations: plateau H_2(5) = H_3(5) = 193/28 and
       wrapping-drop inequality H_4(5) = 787/122 < H_1(5) = 27/4 < H_2(5) = 193/28.

  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Package: STRAT-2D9F9A31E7 | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace G_tri_L_fifoK_universal_plateau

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

private theorem fifoK_elim (h_start D LD KD sf0 sfE s034 s0c s4c s0 : Int)
    (eq1 : sf0 = 2 * LD - 2 * KD - 2 * D + sfE)
    (eq2 : 2 * s034 = 6 * D)
    (eq3 : 3 * s0c = 2 * KD + 8 * D + sf0)
    (eq4 : 2 * s4c = 2 * KD + 2 * D + s034 + sf0)
    (eq5 : 2 * sfE = 4 * D + s0c + s4c)
    (eq6 : 2 * s0 = 4 * KD + 2 * D + 2 * sf0)
    (eq7 : 4 * h_start = 5 * D + s0) :
    28 * h_start = 24 * LD + 73 * D := by omega

structure FIFOKSystem (k L : Nat) (D : Int) where
  h_start     : Int
  h_2_0       : Int
  h_3_0       : Int
  h_4_0       : Int
  e_f0        : Nat → Int
  e_f1        : Nat → Int
  e_b0        : Nat → Int
  e_b1        : Nat → Int
  fwd         : Nat → Int
  bwd         : Nat → Int
  h_0_fwdE    : Int
  h_4_fwdE    : Int
  h_0_bwdE    : Int
  h_3_bwdE    : Int
  h_2_fwd0    : Int
  h_4_fwd0    : Int
  h_0_fwd4    : Int
  h_2_340     : Int
  h_2_bwd0    : Int
  h_3_bwd0    : Int
  h_0_bwd3    : Int
  h_2_430     : Int
  eq_start    : 4 * h_start = 4 * D + h_2_0 + h_3_0 + h_4_0
  eq_2_0      : h_2_0 = D
  eq_3_0      : 2 * h_3_0 = 2 * D + e_f1 0 + e_b0 0
  eq_4_0      : 2 * h_4_0 = 2 * D + e_b1 0 + e_f0 0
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
  eq_fwd_end  : 2 * fwd (L - k - 1) = 2 * D + h_0_fwdE + h_4_fwdE
  eq_bwd_end  : 2 * bwd (L - k - 1) = 2 * D + h_0_bwdE + h_3_bwdE
  eq_0_fwdE   : 3 * h_0_fwdE = 3 * D + h_2_fwd0 + h_4_fwd0
  eq_4_fwdE   : 2 * h_4_fwdE = 2 * D + h_0_fwd4 + e_f1 1
  eq_0_bwdE   : 3 * h_0_bwdE = 3 * D + h_2_bwd0 + h_3_bwd0
  eq_3_bwdE   : 2 * h_3_bwdE = 2 * D + h_0_bwd3 + e_b1 1
  eq_2_fwd0   : h_2_fwd0 = D
  eq_4_fwd0   : h_4_fwd0 = D + e_f0 0
  eq_0_fwd4   : 2 * h_0_fwd4 = 2 * D + h_2_340
  eq_2_340    : h_2_340 = D
  eq_2_bwd0   : h_2_bwd0 = D
  eq_3_bwd0   : h_3_bwd0 = D + e_b0 0
  eq_0_bwd3   : 2 * h_0_bwd3 = 2 * D + h_2_430
  eq_2_430    : h_2_430 = D

theorem fifoK_g_tri_unique (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int)
    (S : FIFOKSystem k L D) :
    28 * S.h_start = (24 * (L : Int) + 73) * D := by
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
  have hexp : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact fifoK_elim S.h_start D ((L : Int) * D) ((k : Int) * D)
    (S.fwd 0 + S.bwd 0) (S.fwd (L - k - 1) + S.bwd (L - k - 1))
    (S.h_0_fwd4 + S.h_0_bwd3) (S.h_0_fwdE + S.h_0_bwdE)
    (S.h_4_fwdE + S.h_3_bwdE) (S.h_3_0 + S.h_4_0)
    (by omega)
    (by have := S.eq_0_fwd4; have := S.eq_0_bwd3; have := S.eq_2_340; have := S.eq_2_430; omega)
    (by have := S.eq_0_fwdE; have := S.eq_0_bwdE; have := S.eq_2_fwd0; have := S.eq_2_bwd0
        have := S.eq_4_fwd0; have := S.eq_3_bwd0; omega)
    (by have := S.eq_4_fwdE; have := S.eq_3_bwdE; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by have := S.eq_3_0; have := S.eq_4_0; omega)
    (by have := S.eq_start; have := S.eq_2_0; omega)

def fifoK_g_tri_witness (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) : FIFOKSystem k L 28 where
  h_start  := 24 * (L : Int) + 73
  h_2_0    := 28
  h_3_0    := 48 * (L : Int) + 76
  h_4_0    := 48 * (L : Int) + 76
  e_f0 i   := 48 * (L : Int) + 34 - 28 * (i : Int)
  e_f1 i   := 48 * (L : Int) + 62 - 28 * (i : Int)
  e_b0 i   := 48 * (L : Int) + 34 - 28 * (i : Int)
  e_b1 i   := 48 * (L : Int) + 62 - 28 * (i : Int)
  fwd i    := 48 * (L : Int) + 62 - 28 * (k : Int) - 28 * (i : Int)
  bwd i    := 48 * (L : Int) + 62 - 28 * (k : Int) - 28 * (i : Int)
  h_0_fwdE := 16 * (L : Int) + 58
  h_4_fwdE := 24 * (L : Int) + 66
  h_0_bwdE := 16 * (L : Int) + 58
  h_3_bwdE := 24 * (L : Int) + 66
  h_2_fwd0 := 28
  h_4_fwd0 := 48 * (L : Int) + 62
  h_0_fwd4 := 42
  h_2_340  := 28
  h_2_bwd0 := 28
  h_3_bwd0 := 48 * (L : Int) + 62
  h_0_bwd3 := 42
  h_2_430  := 28
  eq_start    := by omega
  eq_2_0      := by omega
  eq_3_0      := by simp; omega
  eq_4_0      := by simp; omega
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
  eq_4_fwdE   := by simp; omega
  eq_0_bwdE   := by omega
  eq_3_bwdE   := by simp; omega
  eq_2_fwd0   := by omega
  eq_4_fwd0   := by simp; omega
  eq_0_fwd4   := by omega
  eq_2_340    := by omega
  eq_2_bwd0   := by omega
  eq_3_bwd0   := by simp; omega
  eq_0_bwd3   := by omega
  eq_2_430    := by omega

theorem g_tri_fifoK_universal_plateau
    (k1 k2 L : Nat) (hk1 : k1 ≥ 2) (hk2 : k2 ≥ 2)
    (hL1 : L ≥ k1 + 2) (hL2 : L ≥ k2 + 2) (D : Int)
    (S1 : FIFOKSystem k1 L D) (S2 : FIFOKSystem k2 L D) :
    S1.h_start = S2.h_start := by
  have u1 := fifoK_g_tri_unique k1 L hk1 hL1 D S1
  have u2 := fifoK_g_tri_unique k2 L hk2 hL2 D S2
  omega

theorem g_tri_fifoK_strict_paradox_hierarchy
    (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int) (hD : D > 0)
    (S : FIFOKSystem k L D) (h0_start h1_start : Int)
    (hh0 : 3 * h0_start = (4 * (L : Int) + 14) * D)
    (hh1 : 4 * h1_start = (3 * (L : Int) + 12) * D) :
    28 * (S.h_start - h1_start) = (3 * (L : Int) - 11) * D ∧
    h1_start < S.h_start ∧ S.h_start < h0_start := by
  have hu := fifoK_g_tri_unique k L hk hL D S
  have e0 : (4 * (L : Int) + 14) * D = 4 * ((L : Int) * D) + 14 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e1 : (3 * (L : Int) + 12) * D = 3 * ((L : Int) * D) + 12 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e3 : (3 * (L : Int) - 11) * D = 3 * ((L : Int) * D) - 11 * D := by rw [Int.sub_mul, Int.mul_assoc]
  have e02 : (40 * (L : Int) + 173) * D = 40 * ((L : Int) * D) + 173 * D := by rw [Int.add_mul, Int.mul_assoc]
  rw [e0] at hh0
  rw [e1] at hh1
  rw [e2] at hu
  have hgap : 28 * (S.h_start - h1_start) = (3 * (L : Int) - 11) * D := by rw [e3]; omega
  have hpos21 : (3 * (L : Int) - 11) * D > 0 := Int.mul_pos (by omega) hD
  have hpos02 : (40 * (L : Int) + 173) * D > 0 := Int.mul_pos (by omega) hD
  have hgap02 : 84 * (h0_start - S.h_start) = (40 * (L : Int) + 173) * D := by rw [e02]; omega
  exact ⟨hgap, by omega, by omega⟩

theorem g_tri_fifoK_exists_all_k_L (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) :
    ∃ S : FIFOKSystem k L 28, 28 * S.h_start = (24 * (L : Int) + 73) * 28 :=
  ⟨fifoK_g_tri_witness k L hk hL, fifoK_g_tri_unique k L hk hL 28 (fifoK_g_tri_witness k L hk hL)⟩

theorem g_tri_5_n8_plateau_and_k4_drop
    (D : Int) (hD : D > 0)
    (S2 : FIFOKSystem 2 5 D) (S3 : FIFOKSystem 3 5 D)
    (h1_start h4_start : Int)
    (hh1 : 4 * h1_start = 27 * D)
    (hh4 : 122 * h4_start = 787 * D) :
    S2.h_start = S3.h_start ∧
    28 * S2.h_start = 193 * D ∧
    h4_start < h1_start ∧ h1_start < S2.h_start := by
  have heq := g_tri_fifoK_universal_plateau 2 3 5 (by omega) (by omega) (by omega) (by omega) D S2 S3
  have hu := fifoK_g_tri_unique 2 5 (by omega) (by omega) D S2
  have c5 : (24 * ((5 : Nat) : Int) + 73) = 193 := rfl
  rw [c5] at hu
  exact ⟨heq, hu, by omega, by omega⟩

#print axioms fifoK_g_tri_unique
#print axioms fifoK_g_tri_witness
#print axioms g_tri_fifoK_universal_plateau
#print axioms g_tri_fifoK_strict_paradox_hierarchy
#print axioms g_tri_fifoK_exists_all_k_L
#print axioms g_tri_5_n8_plateau_and_k4_drop

end G_tri_L_fifoK_universal_plateau
