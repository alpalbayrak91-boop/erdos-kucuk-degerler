/-
  G_tri(L) FIFO_3 Memory-Plateau (ALL L >= 5) & L = 4 Wrapping-Drop Proofs
  (Lean 4.36.0, pure-Init, no decide)

  Extends formal/G_tri_L_closed_form.lean (STRAT-023F0A0F33) without modifying its
  SHA-256-locked source:
    1. For ALL L >= 5, proves existence and uniqueness (without symmetry assumptions)
       over the full (2L + 24)-state reachable FIFO_3 state space of G_tri(L):
         H_3(L) = H_2(L) = (24L + 73) / 28
       (exact memory plateau between k = 2 and k = 3).
    2. For L = 4 (n = 7), proves uniqueness and existence over the full 36-state
       reachable FIFO_3 state space where cycle-wrapping triggers the tabu fallback:
         H_3(4) = 179 / 32 < H_1(4) = 6 < H_2(4) = 169 / 28.
    3. Exact n = 8 (L = 5) and n = 9 (L = 6) specializations for G_tri(5) and G_tri(6).

  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Package: STRAT-DC1A9ECABD | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace G_tri_L_fifo3_plateau

theorem chain_telescope (f : Nat → Int) (D : Int) (m : Nat)
    (hstep : ∀ k, k < m → f k = D + f (k + 1)) :
    f 0 = (m : Int) * D + f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : f 0 = (m : Int) * D + f m :=
      ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast : f m = D + f (m + 1) := hstep m (Nat.lt_succ_self m)
    have hcast : ((m + 1 : Nat) : Int) * D = (m : Int) * D + D := by
      have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]
    omega

private theorem sub_nat_mul (L a : Nat) (h : L ≥ a) (D : Int) :
    ((L - a : Nat) : Int) * D = (L : Int) * D - (a : Int) * D := by
  have hc : ((L - a : Nat) : Int) = (L : Int) - (a : Int) := by omega
  rw [hc, Int.sub_mul]

/-! ## 1. Full (2L + 24)-State FIFO_3 System on G_tri(L) for ALL L >= 5 -/

private theorem fifo3_elim (h_start D LD sf0 sfE s034 s0c s4c s0 : Int)
    (eq1 : sf0 = 2 * LD - 8 * D + sfE)
    (eq2 : 2 * s034 = 6 * D)
    (eq3 : 3 * s0c = 14 * D + sf0)
    (eq4 : 2 * s4c = 8 * D + s034 + sf0)
    (eq5 : 2 * sfE = 4 * D + s0c + s4c)
    (eq6 : 2 * s0 = 14 * D + 2 * sf0)
    (eq7 : 4 * h_start = 5 * D + s0) :
    28 * h_start = 24 * LD + 73 * D := by omega

structure FIFO3System (L : Nat) (D : Int) where
  h_start     : Int
  h_2_0       : Int
  h_3_0       : Int
  h_4_0       : Int
  h_4_03      : Int
  h_cLm_03    : Int
  h_3_04      : Int
  h_5_04      : Int
  h_5_034     : Int
  h_cLm2_03L  : Int
  h_cLm_043   : Int
  h_6_045     : Int
  h_6_345     : Int
  h_cLm2_43L  : Int
  fwd         : Nat → Int
  bwd         : Nat → Int
  h_0_bwdE    : Int
  h_3_bwdE    : Int
  h_0_fwdE    : Int
  h_4_fwdE    : Int
  h_2_bwd0    : Int
  h_3_bwd0    : Int
  h_0_bwd3    : Int
  h_cLm_bwd3  : Int
  h_2_fwd0    : Int
  h_4_fwd0    : Int
  h_0_fwd4    : Int
  h_5_fwd4    : Int
  h_cLm_403   : Int
  h_2_430     : Int
  h_5_304     : Int
  h_2_340     : Int
  eq_start     : 4 * h_start = 4 * D + h_2_0 + h_3_0 + h_4_0
  eq_2_0       : h_2_0 = D
  eq_3_0       : 2 * h_3_0 = 2 * D + h_4_03 + h_cLm_03
  eq_4_0       : 2 * h_4_0 = 2 * D + h_3_04 + h_5_04
  eq_4_03      : h_4_03 = D + h_5_034
  eq_cLm_03    : h_cLm_03 = D + h_cLm2_03L
  eq_3_04      : h_3_04 = D + h_cLm_043
  eq_5_04      : h_5_04 = D + h_6_045
  eq_5_034     : h_5_034 = D + h_6_345
  eq_cLm2_03L  : h_cLm2_03L = D + bwd 0
  eq_cLm_043   : h_cLm_043 = D + h_cLm2_43L
  eq_6_045     : h_6_045 = D + fwd 0
  eq_6_345     : h_6_345 = D + fwd 0
  eq_cLm2_43L  : h_cLm2_43L = D + bwd 0
  eq_fwd_step  : ∀ k, k < L - 4 → fwd k = D + fwd (k + 1)
  eq_bwd_step  : ∀ k, k < L - 4 → bwd k = D + bwd (k + 1)
  eq_bwd_end   : 2 * bwd (L - 4) = 2 * D + h_0_bwdE + h_3_bwdE
  eq_fwd_end   : 2 * fwd (L - 4) = 2 * D + h_0_fwdE + h_4_fwdE
  eq_0_bwdE    : 3 * h_0_bwdE = 3 * D + h_2_bwd0 + h_3_bwd0
  eq_3_bwdE    : 2 * h_3_bwdE = 2 * D + h_0_bwd3 + h_cLm_bwd3
  eq_0_fwdE    : 3 * h_0_fwdE = 3 * D + h_2_fwd0 + h_4_fwd0
  eq_4_fwdE    : 2 * h_4_fwdE = 2 * D + h_0_fwd4 + h_5_fwd4
  eq_2_bwd0    : h_2_bwd0 = D
  eq_3_bwd0    : h_3_bwd0 = D + h_cLm_403
  eq_0_bwd3    : 2 * h_0_bwd3 = 2 * D + h_2_430
  eq_cLm_bwd3  : h_cLm_bwd3 = D + h_cLm2_43L
  eq_2_fwd0    : h_2_fwd0 = D
  eq_4_fwd0    : h_4_fwd0 = D + h_5_304
  eq_0_fwd4    : 2 * h_0_fwd4 = 2 * D + h_2_340
  eq_5_fwd4    : h_5_fwd4 = D + h_6_345
  eq_cLm_403   : h_cLm_403 = D + h_cLm2_03L
  eq_2_430     : h_2_430 = D
  eq_5_304     : h_5_304 = D + h_6_045
  eq_2_340     : h_2_340 = D

theorem fifo3_g_tri_unique (L : Nat) (hL : L ≥ 5) (D : Int) (S : FIFO3System L D) :
    28 * S.h_start = (24 * (L : Int) + 73) * D := by
  have hfwd := chain_telescope S.fwd D (L - 4) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - 4) S.eq_bwd_step
  rw [sub_nat_mul L 4 (by omega) D] at hfwd hbwd
  have hexp : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact fifo3_elim S.h_start D ((L : Int) * D)
    (S.fwd 0 + S.bwd 0) (S.fwd (L - 4) + S.bwd (L - 4))
    (S.h_0_bwd3 + S.h_0_fwd4) (S.h_0_bwdE + S.h_0_fwdE)
    (S.h_3_bwdE + S.h_4_fwdE) (S.h_3_0 + S.h_4_0)
    (by omega)
    (by have := S.eq_0_bwd3; have := S.eq_0_fwd4; have := S.eq_2_430; have := S.eq_2_340; omega)
    (by have := S.eq_0_bwdE; have := S.eq_0_fwdE; have := S.eq_2_bwd0; have := S.eq_2_fwd0
        have := S.eq_3_bwd0; have := S.eq_4_fwd0; have := S.eq_cLm_403; have := S.eq_5_304
        have := S.eq_cLm2_03L; have := S.eq_6_045; omega)
    (by have := S.eq_3_bwdE; have := S.eq_4_fwdE; have := S.eq_cLm_bwd3; have := S.eq_5_fwd4
        have := S.eq_cLm2_43L; have := S.eq_6_345; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by have := S.eq_3_0; have := S.eq_4_0; have := S.eq_4_03; have := S.eq_cLm_03
        have := S.eq_3_04; have := S.eq_5_04; have := S.eq_5_034; have := S.eq_cLm2_03L
        have := S.eq_cLm_043; have := S.eq_6_045; have := S.eq_6_345; have := S.eq_cLm2_43L; omega)
    (by have := S.eq_start; have := S.eq_2_0; omega)

def fifo3_g_tri_witness (L : Nat) (hL : L ≥ 5) : FIFO3System L 28 where
  h_start     := 24 * (L : Int) + 73
  h_2_0       := 28
  h_3_0       := 48 * (L : Int) + 76
  h_4_0       := 48 * (L : Int) + 76
  h_4_03      := 48 * (L : Int) + 62
  h_cLm_03    := 48 * (L : Int) + 34
  h_3_04      := 48 * (L : Int) + 62
  h_5_04      := 48 * (L : Int) + 34
  h_5_034     := 48 * (L : Int) + 34
  h_cLm2_03L  := 48 * (L : Int) + 6
  h_cLm_043   := 48 * (L : Int) + 34
  h_6_045     := 48 * (L : Int) + 6
  h_6_345     := 48 * (L : Int) + 6
  h_cLm2_43L  := 48 * (L : Int) + 6
  fwd k       := 48 * (L : Int) - 22 - 28 * (k : Int)
  bwd k       := 48 * (L : Int) - 22 - 28 * (k : Int)
  h_0_bwdE    := 16 * (L : Int) + 58
  h_3_bwdE    := 24 * (L : Int) + 66
  h_0_fwdE    := 16 * (L : Int) + 58
  h_4_fwdE    := 24 * (L : Int) + 66
  h_2_bwd0    := 28
  h_3_bwd0    := 48 * (L : Int) + 62
  h_0_bwd3    := 42
  h_cLm_bwd3  := 48 * (L : Int) + 34
  h_2_fwd0    := 28
  h_4_fwd0    := 48 * (L : Int) + 62
  h_0_fwd4    := 42
  h_5_fwd4    := 48 * (L : Int) + 34
  h_cLm_403   := 48 * (L : Int) + 34
  h_2_430     := 28
  h_5_304     := 48 * (L : Int) + 34
  h_2_340     := 28
  eq_start    := by omega
  eq_2_0      := by omega
  eq_3_0      := by omega
  eq_4_0      := by omega
  eq_4_03     := by omega
  eq_cLm_03   := by omega
  eq_3_04     := by omega
  eq_5_04     := by omega
  eq_5_034    := by omega
  eq_cLm2_03L := by simp; omega
  eq_cLm_043  := by omega
  eq_6_045    := by simp; omega
  eq_6_345    := by simp; omega
  eq_cLm2_43L := by simp; omega
  eq_fwd_step := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]; omega
  eq_bwd_step := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]; omega
  eq_bwd_end  := by
    have h1 : ((L - 4 : Nat) : Int) = (L : Int) - 4 := by omega
    rw [h1]; omega
  eq_fwd_end  := by
    have h1 : ((L - 4 : Nat) : Int) = (L : Int) - 4 := by omega
    rw [h1]; omega
  eq_0_bwdE   := by omega
  eq_3_bwdE   := by omega
  eq_0_fwdE   := by omega
  eq_4_fwdE   := by omega
  eq_2_bwd0   := by omega
  eq_3_bwd0   := by omega
  eq_0_bwd3   := by omega
  eq_cLm_bwd3 := by omega
  eq_2_fwd0   := by omega
  eq_4_fwd0   := by omega
  eq_0_fwd4   := by omega
  eq_5_fwd4   := by omega
  eq_cLm_403  := by omega
  eq_2_430    := by omega
  eq_5_304    := by omega
  eq_2_340    := by omega

theorem g_tri_fifo3_equals_fifo2_plateau
    (L : Nat) (hL : L ≥ 5) (D : Int)
    (S3 : FIFO3System L D) (h2_start : Int)
    (h2 : 28 * h2_start = (24 * (L : Int) + 73) * D) :
    S3.h_start = h2_start := by
  have h3 := fifo3_g_tri_unique L hL D S3
  omega

theorem g_tri_5_n8_fifo3_exact (D : Int) (S3 : FIFO3System 5 D) :
    28 * S3.h_start = 193 * D := by
  have h3 := fifo3_g_tri_unique 5 (by omega) D S3
  have c5 : (24 * ((5 : Nat) : Int) + 73) = 193 := rfl
  rw [c5] at h3
  exact h3

theorem g_tri_6_n9_fifo3_exact (D : Int) (S3 : FIFO3System 6 D) :
    4 * S3.h_start = 31 * D := by
  have h3 := fifo3_g_tri_unique 6 (by omega) D S3
  have c6 : (24 * ((6 : Nat) : Int) + 73) = 217 := rfl
  rw [c6] at h3
  omega

/-! ## 2. Exact L = 4 (n = 7) Cycle-Wrapping Drop: H_3(4) = 179/32 < H_1(4) = 6 < H_2(4) = 169/28 -/

private theorem fifo3_l4_elim
    (h0 D s34 s43_34 s63_54 s5034_6043 s5036_6045 s6345_5436 s4365_3456 s5456_6365
     s0654_0563 s4565_3656 s6565_5656 s3540_4630 s3654_4563 s6403_5304 s0543_0634 : Int)
    (e0 : 4 * h0 = 5 * D + s34)
    (e1 : 2 * s34 = 4 * D + s43_34 + s63_54)
    (e2 : s43_34 = 2 * D + s5034_6043)
    (e3 : s63_54 = 2 * D + s5036_6045)
    (e4 : s5034_6043 = 2 * D + s6345_5436)
    (e5 : s5036_6045 = 2 * D + s4365_3456)
    (e6 : 2 * s6345_5436 = 4 * D + s4365_3456 + s5456_6365)
    (e7 : s4365_3456 = 2 * D + s0654_0563)
    (e8 : 2 * s5456_6365 = 4 * D + s4565_3656 + s6565_5656)
    (e9 : 3 * s0654_0563 = 8 * D + s3540_4630)
    (e10 : 2 * s4565_3656 = 4 * D + s0654_0563 + s3654_4563)
    (e11 : s6565_5656 = 2 * D + s4565_3656)
    (e12 : s3540_4630 = 2 * D + s6403_5304)
    (e13 : s3654_4563 = 2 * D + s0543_0634)
    (e14 : s6403_5304 = 2 * D + s5036_6045)
    (e15 : 2 * s0543_0634 = 6 * D) :
    32 * h0 = 179 * D := by omega

structure FIFO3L4System (D : Int) where
  h_start : Int
  h_2_0 : Int
  h_3_0 : Int
  h_4_0 : Int
  h_4_03 : Int
  h_6_03 : Int
  h_3_04 : Int
  h_5_04 : Int
  h_5_034 : Int
  h_5_036 : Int
  h_6_043 : Int
  h_6_045 : Int
  h_6_345 : Int
  h_4_365 : Int
  h_5_436 : Int
  h_3_456 : Int
  h_5_456 : Int
  h_0_654 : Int
  h_6_365 : Int
  h_0_563 : Int
  h_4_565 : Int
  h_6_565 : Int
  h_2_540 : Int
  h_3_540 : Int
  h_3_656 : Int
  h_5_656 : Int
  h_2_630 : Int
  h_4_630 : Int
  h_3_654 : Int
  h_6_403 : Int
  h_4_563 : Int
  h_5_304 : Int
  h_0_543 : Int
  h_0_634 : Int
  h_2_430 : Int
  h_2_340 : Int
  eq_start : 4 * h_start = 4 * D + h_2_0 + h_3_0 + h_4_0
  eq_2_0   : h_2_0 = D
  eq_3_0   : 2 * h_3_0 = 2 * D + h_4_03 + h_6_03
  eq_4_0   : 2 * h_4_0 = 2 * D + h_3_04 + h_5_04
  eq_4_03  : h_4_03 = D + h_5_034
  eq_6_03  : h_6_03 = D + h_5_036
  eq_3_04  : h_3_04 = D + h_6_043
  eq_5_04  : h_5_04 = D + h_6_045
  eq_5_034 : h_5_034 = D + h_6_345
  eq_5_036 : h_5_036 = D + h_4_365
  eq_6_043 : h_6_043 = D + h_5_436
  eq_6_045 : h_6_045 = D + h_3_456
  eq_6_345 : 2 * h_6_345 = 2 * D + h_3_456 + h_5_456
  eq_4_365 : h_4_365 = D + h_0_654
  eq_5_436 : 2 * h_5_436 = 2 * D + h_4_365 + h_6_365
  eq_3_456 : h_3_456 = D + h_0_563
  eq_5_456 : 2 * h_5_456 = 2 * D + h_4_565 + h_6_565
  eq_0_654 : 3 * h_0_654 = 3 * D + h_2_540 + h_3_540
  eq_6_365 : 2 * h_6_365 = 2 * D + h_3_656 + h_5_656
  eq_0_563 : 3 * h_0_563 = 3 * D + h_2_630 + h_4_630
  eq_4_565 : 2 * h_4_565 = 2 * D + h_0_654 + h_3_654
  eq_6_565 : h_6_565 = D + h_3_656
  eq_2_540 : h_2_540 = D
  eq_3_540 : h_3_540 = D + h_6_403
  eq_3_656 : 2 * h_3_656 = 2 * D + h_0_563 + h_4_563
  eq_5_656 : h_5_656 = D + h_4_565
  eq_2_630 : h_2_630 = D
  eq_4_630 : h_4_630 = D + h_5_304
  eq_3_654 : h_3_654 = D + h_0_543
  eq_6_403 : h_6_403 = D + h_5_036
  eq_4_563 : h_4_563 = D + h_0_634
  eq_5_304 : h_5_304 = D + h_6_045
  eq_0_543 : 2 * h_0_543 = 2 * D + h_2_430
  eq_0_634 : 2 * h_0_634 = 2 * D + h_2_340
  eq_2_430 : h_2_430 = D
  eq_2_340 : h_2_340 = D

theorem fifo3_l4_unique (D : Int) (S : FIFO3L4System D) :
    32 * S.h_start = 179 * D := by
  exact fifo3_l4_elim S.h_start D
    (S.h_3_0 + S.h_4_0) (S.h_4_03 + S.h_3_04) (S.h_6_03 + S.h_5_04)
    (S.h_5_034 + S.h_6_043) (S.h_5_036 + S.h_6_045) (S.h_6_345 + S.h_5_436)
    (S.h_4_365 + S.h_3_456) (S.h_5_456 + S.h_6_365) (S.h_0_654 + S.h_0_563)
    (S.h_4_565 + S.h_3_656) (S.h_6_565 + S.h_5_656) (S.h_3_540 + S.h_4_630)
    (S.h_3_654 + S.h_4_563) (S.h_6_403 + S.h_5_304) (S.h_0_543 + S.h_0_634)
    (by have := S.eq_start; have := S.eq_2_0; omega)
    (by have := S.eq_3_0; have := S.eq_4_0; omega)
    (by have := S.eq_4_03; have := S.eq_3_04; omega)
    (by have := S.eq_6_03; have := S.eq_5_04; omega)
    (by have := S.eq_5_034; have := S.eq_6_043; omega)
    (by have := S.eq_5_036; have := S.eq_6_045; omega)
    (by have := S.eq_6_345; have := S.eq_5_436; omega)
    (by have := S.eq_4_365; have := S.eq_3_456; omega)
    (by have := S.eq_5_456; have := S.eq_6_365; omega)
    (by have := S.eq_0_654; have := S.eq_0_563; have := S.eq_2_540; have := S.eq_2_630; omega)
    (by have := S.eq_4_565; have := S.eq_3_656; omega)
    (by have := S.eq_6_565; have := S.eq_5_656; omega)
    (by have := S.eq_3_540; have := S.eq_4_630; omega)
    (by have := S.eq_3_654; have := S.eq_4_563; omega)
    (by have := S.eq_6_403; have := S.eq_5_304; omega)
    (by have := S.eq_0_543; have := S.eq_0_634; have := S.eq_2_430; have := S.eq_2_340; omega)

def fifo3_l4_witness : FIFO3L4System 32 where
  h_start := 179
  h_2_0 := 32
  h_3_0 := 278
  h_4_0 := 278
  h_4_03 := 268
  h_6_03 := 224
  h_3_04 := 268
  h_5_04 := 224
  h_5_034 := 236
  h_5_036 := 192
  h_6_043 := 236
  h_6_045 := 192
  h_6_345 := 204
  h_4_365 := 160
  h_5_436 := 204
  h_3_456 := 160
  h_5_456 := 184
  h_0_654 := 128
  h_6_365 := 184
  h_0_563 := 128
  h_4_565 := 136
  h_6_565 := 168
  h_2_540 := 32
  h_3_540 := 256
  h_3_656 := 136
  h_5_656 := 168
  h_2_630 := 32
  h_4_630 := 256
  h_3_654 := 80
  h_6_403 := 224
  h_4_563 := 80
  h_5_304 := 224
  h_0_543 := 48
  h_0_634 := 48
  h_2_430 := 32
  h_2_340 := 32
  eq_start := by omega
  eq_2_0 := by omega
  eq_3_0 := by omega
  eq_4_0 := by omega
  eq_4_03 := by omega
  eq_6_03 := by omega
  eq_3_04 := by omega
  eq_5_04 := by omega
  eq_5_034 := by omega
  eq_5_036 := by omega
  eq_6_043 := by omega
  eq_6_045 := by omega
  eq_6_345 := by omega
  eq_4_365 := by omega
  eq_5_436 := by omega
  eq_3_456 := by omega
  eq_5_456 := by omega
  eq_0_654 := by omega
  eq_6_365 := by omega
  eq_0_563 := by omega
  eq_4_565 := by omega
  eq_6_565 := by omega
  eq_2_540 := by omega
  eq_3_540 := by omega
  eq_3_656 := by omega
  eq_5_656 := by omega
  eq_2_630 := by omega
  eq_4_630 := by omega
  eq_3_654 := by omega
  eq_6_403 := by omega
  eq_4_563 := by omega
  eq_5_304 := by omega
  eq_0_543 := by omega
  eq_0_634 := by omega
  eq_2_430 := by omega
  eq_2_340 := by omega

theorem fifo3_l4_strictly_below_fifo1_and_fifo2
    (D : Int) (hD : D > 0) (S3 : FIFO3L4System D)
    (h1_start h2_start : Int)
    (h1 : h1_start = 6 * D)
    (h2 : 28 * h2_start = 169 * D) :
    S3.h_start < h1_start ∧ h1_start < h2_start := by
  have h3 := fifo3_l4_unique D S3
  omega

#print axioms fifo3_g_tri_unique
#print axioms fifo3_g_tri_witness
#print axioms g_tri_fifo3_equals_fifo2_plateau
#print axioms g_tri_5_n8_fifo3_exact
#print axioms g_tri_6_n9_fifo3_exact
#print axioms fifo3_l4_unique
#print axioms fifo3_l4_witness
#print axioms fifo3_l4_strictly_below_fifo1_and_fifo2

end G_tri_L_fifo3_plateau
