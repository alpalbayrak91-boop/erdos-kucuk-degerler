/-
  G_tri(L) Closed-Form Hitting-Time Proofs (Lean 4.36.0, pure-Init, no decide)

  Proves existence and uniqueness (without symmetry assumptions) over the full
  reachable state space of G_tri(L) (ALL L >= 4) for:
    - SRW    (k = 0): H_0(L) = (4L + 14) / 3
    - FIFO_1 (k = 1): H_1(L) = (3L + 12) / 4
    - FIFO_2 (k = 2): H_2(L) = (24L + 73) / 28
  together with:
    - Strict paradox gap: H_2(L) - H_1(L) = (3L - 11) / 28 > 0 for all L >= 4
    - Strict hierarchy:   H_1(L) < H_2(L) < H_0(L) and H_0(L) - H_2(L) = (40L + 173) / 84
    - n = 8 (L = 5, G_tri(5) = GCQ`eo) exact specialization:
        H_0(5) = 34/3, H_1(5) = 27/4, H_2(5) = 193/28, H_2(5) - H_1(5) = 1/7
    - Negative control G_leaf(L) (ALL L >= 4): H_2(L) - H_1(L) = -1

  Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
  Package: STRAT-023F0A0F33 | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace G_tri_L_closed_form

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

theorem srw_diff_step (c : Nat → Int) (D : Int) (m : Nat)
    (hharm : ∀ k, k < m → 2 * c (k + 1) = 2 * D + c k + c (k + 2)) :
    ∀ k, k ≤ m → c (k + 1) - c k = (c 1 - c 0) - 2 * ((k : Int) * D) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have h1 := ih (Nat.le_of_lt hk_lt)
    have h2 := hharm k hk_lt
    have hcast : ((k + 1 : Nat) : Int) * D = (k : Int) * D + D := by
      have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]
    have hidx : k + 1 + 1 = k + 2 := by omega
    rw [hidx, hcast]
    omega

theorem srw_end_diff (c : Nat → Int) (D : Int) (m : Nat)
    (hharm : ∀ k, k < m → 2 * c (k + 1) = 2 * D + c k + c (k + 2)) :
    (c (m + 1) - c m) - (c 1 - c 0) = -(2 * ((m : Int) * D)) := by
  have h := srw_diff_step c D m hharm m (Nat.le_refl m)
  omega

private theorem sub_nat_mul (L a : Nat) (h : L ≥ a) (D : Int) :
    ((L - a : Nat) : Int) * D = (L : Int) * D - (a : Int) * D := by
  have hc : ((L - a : Nat) : Int) = (L : Int) - (a : Int) := by omega
  rw [hc, Int.sub_mul]

/-! ## 1. SRW (k = 0) on G_tri(L) for ALL L >= 4 -/

structure SRWSystem (L : Nat) (D : Int) where
  h0 : Int
  h2 : Int
  c  : Nat → Int
  eq_0  : 4 * h0 = 4 * D + h2 + c (L - 1) + c 0
  eq_2  : 2 * h2 = 2 * D + h0
  eq_c0 : 3 * c 0 = 3 * D + h0 + c (L - 1) + c 1
  eq_cL : 3 * c (L - 1) = 3 * D + h0 + c 0 + c (L - 2)
  eq_int : ∀ k, k < L - 2 → 2 * c (k + 1) = 2 * D + c k + c (k + 2)

theorem srw_g_tri_unique (L : Nat) (hL : L ≥ 4) (D : Int) (S : SRWSystem L D) :
    3 * S.h0 = (4 * (L : Int) + 14) * D := by
  have hdiff := srw_end_diff S.c D (L - 2) S.eq_int
  have hm1 : (L - 2) + 1 = L - 1 := by omega
  rw [hm1, sub_nat_mul L 2 (by omega) D] at hdiff
  have hexp : (4 * (L : Int) + 14) * D = 4 * ((L : Int) * D) + 14 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  have hsum : S.c 0 + S.c (L - 1) = 2 * S.h0 + 2 * ((L : Int) * D) + 2 * D := by
    have hc0 := S.eq_c0; have hcL := S.eq_cL; omega
  have h0 := S.eq_0; have h2 := S.eq_2; omega

def srw_g_tri_witness (L : Nat) (hL : L ≥ 4) : SRWSystem L 3 where
  h0 := 4 * (L : Int) + 14
  h2 := 2 * (L : Int) + 10
  c k := 7 * (L : Int) + 17 + 3 * ((k : Int) * ((L : Int) - 1 - (k : Int)))
  eq_0 := by
    have h1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
    simp [h1]; omega
  eq_2 := by omega
  eq_c0 := by
    have h1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
    simp [h1]; omega
  eq_cL := by
    have h1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
    have h2 : ((L - 2 : Nat) : Int) = (L : Int) - 2 := by omega
    simp [h1, h2]
    have hq : ((L : Int) - 2) * ((L : Int) - 1 - ((L : Int) - 2)) = (L : Int) - 2 := by
      have hsub : (L : Int) - 1 - ((L : Int) - 2) = 1 := by omega
      rw [hsub, Int.mul_one]
    rw [hq]; omega
  eq_int := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have h2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    simp [h1, h2]
    have ha : ((k : Int) + 1) * ((L : Int) - 1 - ((k : Int) + 1))
            = (k : Int) * (L : Int) - (k : Int) * (k : Int) - 3 * (k : Int) + (L : Int) - 2 := by
      have hs : (L : Int) - 1 - ((k : Int) + 1) = (L : Int) - (k : Int) - 2 := by omega
      rw [hs, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_sub]; omega
    have hb : (k : Int) * ((L : Int) - 1 - (k : Int))
            = (k : Int) * (L : Int) - (k : Int) * (k : Int) - (k : Int) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
    have hc : ((k : Int) + 2) * ((L : Int) - 1 - ((k : Int) + 2))
            = (k : Int) * (L : Int) - (k : Int) * (k : Int) - 5 * (k : Int) + 2 * (L : Int) - 6 := by
      have hs : (L : Int) - 1 - ((k : Int) + 2) = (L : Int) - (k : Int) - 3 := by omega
      rw [hs, Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [ha, hb, hc]; omega

/-! ## 2. FIFO_1 (1-NBRW, k = 1) on G_tri(L) for ALL L >= 4 -/

private theorem fifo1_elim (h_start D LD s0 s34 s03 sin sout : Int)
    (eqA : 3 * s03 = 8 * D + s0)
    (eqB : 2 * sin = 4 * D + s03 + s34)
    (eqC : sout = 2 * LD - 4 * D + sin)
    (eqD : 2 * s34 = 4 * D + s03 + sout)
    (eqE : 2 * s0 = 4 * D + s34 + sout)
    (eqF : 4 * h_start = 5 * D + s0) :
    4 * h_start = 3 * LD + 12 * D := by omega

structure FIFO1System (L : Nat) (D : Int) where
  h_start : Int
  h_2_0   : Int
  h_3_0   : Int
  h_4_0   : Int
  h_4_3   : Int
  h_3_4   : Int
  h_0_3   : Int
  h_0_4   : Int
  fwd     : Nat → Int
  bwd     : Nat → Int
  eq_start : 4 * h_start = 4 * D + h_2_0 + h_3_0 + h_4_0
  eq_2_0   : h_2_0 = D
  eq_3_0   : 2 * h_3_0 = 2 * D + h_4_3 + bwd 0
  eq_4_0   : 2 * h_4_0 = 2 * D + h_3_4 + fwd 0
  eq_4_3   : 2 * h_4_3 = 2 * D + h_0_4 + fwd 0
  eq_3_4   : 2 * h_3_4 = 2 * D + h_0_3 + bwd 0
  eq_0_3   : 3 * h_0_3 = 3 * D + h_2_0 + h_4_0
  eq_0_4   : 3 * h_0_4 = 3 * D + h_2_0 + h_3_0
  eq_fwd_step : ∀ k, k < L - 2 → fwd k = D + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 2 → bwd k = D + bwd (k + 1)
  eq_fwd_end  : 2 * fwd (L - 2) = 2 * D + h_0_3 + h_4_3
  eq_bwd_end  : 2 * bwd (L - 2) = 2 * D + h_0_4 + h_3_4

theorem fifo1_g_tri_unique (L : Nat) (hL : L ≥ 4) (D : Int) (S : FIFO1System L D) :
    4 * S.h_start = (3 * (L : Int) + 12) * D := by
  have hfwd := chain_telescope S.fwd D (L - 2) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - 2) S.eq_bwd_step
  rw [sub_nat_mul L 2 (by omega) D] at hfwd hbwd
  have hexp : (3 * (L : Int) + 12) * D = 3 * ((L : Int) * D) + 12 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact fifo1_elim S.h_start D ((L : Int) * D)
    (S.h_3_0 + S.h_4_0) (S.h_4_3 + S.h_3_4) (S.h_0_3 + S.h_0_4)
    (S.fwd (L - 2) + S.bwd (L - 2)) (S.fwd 0 + S.bwd 0)
    (by have := S.eq_0_3; have := S.eq_0_4; have := S.eq_2_0; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by omega)
    (by have := S.eq_4_3; have := S.eq_3_4; omega)
    (by have := S.eq_3_0; have := S.eq_4_0; omega)
    (by have := S.eq_start; have := S.eq_2_0; omega)

def fifo1_g_tri_witness (L : Nat) (hL : L ≥ 4) : FIFO1System L 12 where
  h_start := 9 * (L : Int) + 36
  h_2_0   := 12
  h_3_0   := 18 * (L : Int) + 42
  h_4_0   := 18 * (L : Int) + 42
  h_4_3   := 14 * (L : Int) + 38
  h_3_4   := 14 * (L : Int) + 38
  h_0_3   := 6 * (L : Int) + 30
  h_0_4   := 6 * (L : Int) + 30
  fwd k   := 22 * (L : Int) + 22 - 12 * (k : Int)
  bwd k   := 22 * (L : Int) + 22 - 12 * (k : Int)
  eq_start := by omega
  eq_2_0   := by omega
  eq_3_0   := by simp; omega
  eq_4_0   := by simp; omega
  eq_4_3   := by simp; omega
  eq_3_4   := by simp; omega
  eq_0_3   := by omega
  eq_0_4   := by omega
  eq_fwd_step := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]; omega
  eq_bwd_step := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]; omega
  eq_fwd_end := by
    have h1 : ((L - 2 : Nat) : Int) = (L : Int) - 2 := by omega
    rw [h1]; omega
  eq_bwd_end := by
    have h1 : ((L - 2 : Nat) : Int) = (L : Int) - 2 := by omega
    rw [h1]; omega

/-! ## 3. FIFO_2 (2-step vertex-avoiding tabu walk, k = 2) on G_tri(L) for ALL L >= 4 -/

private theorem fifo2_elim (h_start D LD sf0 sfE s034 s0c s4c s0 : Int)
    (eq1 : sf0 = 2 * LD - 6 * D + sfE)
    (eq2 : 2 * s034 = 6 * D)
    (eq3 : 3 * s0c = 12 * D + sf0)
    (eq4 : 2 * s4c = 6 * D + s034 + sf0)
    (eq5 : 2 * sfE = 4 * D + s0c + s4c)
    (eq6 : 2 * s0 = 10 * D + 2 * sf0)
    (eq7 : 4 * h_start = 5 * D + s0) :
    28 * h_start = 24 * LD + 73 * D := by omega

structure FIFO2System (L : Nat) (D : Int) where
  h_start    : Int
  h_2_0      : Int
  h_3_0      : Int
  h_4_0      : Int
  h_4_03     : Int
  h_3_04     : Int
  h_c2_04    : Int
  h_c2_34    : Int
  h_cLm_03   : Int
  h_cLm_43   : Int
  fwd        : Nat → Int
  bwd        : Nat → Int
  h_4_cLm3   : Int
  h_3_c24    : Int
  h_0_34     : Int
  h_0_43     : Int
  h_0_cLm3   : Int
  h_0_c24    : Int
  h_2_30     : Int
  h_2_40     : Int
  h_4_30     : Int
  h_3_40     : Int
  eq_start   : 4 * h_start = 4 * D + h_2_0 + h_3_0 + h_4_0
  eq_2_0     : h_2_0 = D
  eq_3_0     : 2 * h_3_0 = 2 * D + h_4_03 + h_cLm_03
  eq_4_0     : 2 * h_4_0 = 2 * D + h_3_04 + h_c2_04
  eq_4_03    : h_4_03 = D + h_c2_34
  eq_3_04    : h_3_04 = D + h_cLm_43
  eq_c2_04   : h_c2_04 = D + fwd 0
  eq_c2_34   : h_c2_34 = D + fwd 0
  eq_cLm_03  : h_cLm_03 = D + bwd 0
  eq_cLm_43  : h_cLm_43 = D + bwd 0
  eq_fwd_step : ∀ k, k < L - 3 → fwd k = D + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 3 → bwd k = D + bwd (k + 1)
  eq_fwd_end : 2 * fwd (L - 3) = 2 * D + h_0_cLm3 + h_4_cLm3
  eq_bwd_end : 2 * bwd (L - 3) = 2 * D + h_0_c24 + h_3_c24
  eq_4_cLm3  : 2 * h_4_cLm3 = 2 * D + h_0_34 + h_c2_34
  eq_3_c24   : 2 * h_3_c24 = 2 * D + h_0_43 + h_cLm_43
  eq_0_34    : 2 * h_0_34 = 2 * D + h_2_40
  eq_0_43    : 2 * h_0_43 = 2 * D + h_2_30
  eq_0_cLm3  : 3 * h_0_cLm3 = 3 * D + h_2_30 + h_4_30
  eq_0_c24   : 3 * h_0_c24 = 3 * D + h_2_40 + h_3_40
  eq_2_30    : h_2_30 = D
  eq_2_40    : h_2_40 = D
  eq_4_30    : h_4_30 = D + h_c2_04
  eq_3_40    : h_3_40 = D + h_cLm_03

theorem fifo2_g_tri_unique (L : Nat) (hL : L ≥ 4) (D : Int) (S : FIFO2System L D) :
    28 * S.h_start = (24 * (L : Int) + 73) * D := by
  have hfwd := chain_telescope S.fwd D (L - 3) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - 3) S.eq_bwd_step
  rw [sub_nat_mul L 3 (by omega) D] at hfwd hbwd
  have hexp : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact fifo2_elim S.h_start D ((L : Int) * D)
    (S.fwd 0 + S.bwd 0) (S.fwd (L - 3) + S.bwd (L - 3))
    (S.h_0_34 + S.h_0_43) (S.h_0_cLm3 + S.h_0_c24)
    (S.h_4_cLm3 + S.h_3_c24) (S.h_3_0 + S.h_4_0)
    (by omega)
    (by have := S.eq_0_34; have := S.eq_0_43; have := S.eq_2_30; have := S.eq_2_40; omega)
    (by have := S.eq_0_cLm3; have := S.eq_0_c24; have := S.eq_2_30; have := S.eq_2_40
        have := S.eq_4_30; have := S.eq_3_40; have := S.eq_c2_04; have := S.eq_cLm_03; omega)
    (by have := S.eq_4_cLm3; have := S.eq_3_c24; have := S.eq_c2_34; have := S.eq_cLm_43; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by have := S.eq_3_0; have := S.eq_4_0; have := S.eq_4_03; have := S.eq_3_04
        have := S.eq_c2_04; have := S.eq_c2_34; have := S.eq_cLm_03; have := S.eq_cLm_43; omega)
    (by have := S.eq_start; have := S.eq_2_0; omega)

def fifo2_g_tri_witness (L : Nat) (hL : L ≥ 4) : FIFO2System L 28 where
  h_start  := 24 * (L : Int) + 73
  h_2_0    := 28
  h_3_0    := 48 * (L : Int) + 76
  h_4_0    := 48 * (L : Int) + 76
  h_4_03   := 48 * (L : Int) + 62
  h_3_04   := 48 * (L : Int) + 62
  h_c2_04  := 48 * (L : Int) + 34
  h_c2_34  := 48 * (L : Int) + 34
  h_cLm_03 := 48 * (L : Int) + 34
  h_cLm_43 := 48 * (L : Int) + 34
  fwd k    := 48 * (L : Int) + 6 - 28 * (k : Int)
  bwd k    := 48 * (L : Int) + 6 - 28 * (k : Int)
  h_4_cLm3 := 24 * (L : Int) + 66
  h_3_c24  := 24 * (L : Int) + 66
  h_0_34   := 42
  h_0_43   := 42
  h_0_cLm3 := 16 * (L : Int) + 58
  h_0_c24  := 16 * (L : Int) + 58
  h_2_30   := 28
  h_2_40   := 28
  h_4_30   := 48 * (L : Int) + 62
  h_3_40   := 48 * (L : Int) + 62
  eq_start  := by omega
  eq_2_0    := by omega
  eq_3_0    := by omega
  eq_4_0    := by omega
  eq_4_03   := by omega
  eq_3_04   := by omega
  eq_c2_04  := by simp; omega
  eq_c2_34  := by simp; omega
  eq_cLm_03 := by simp; omega
  eq_cLm_43 := by simp; omega
  eq_fwd_step := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]; omega
  eq_bwd_step := by
    intro k _
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]; omega
  eq_fwd_end := by
    have h1 : ((L - 3 : Nat) : Int) = (L : Int) - 3 := by omega
    rw [h1]; omega
  eq_bwd_end := by
    have h1 : ((L - 3 : Nat) : Int) = (L : Int) - 3 := by omega
    rw [h1]; omega
  eq_4_cLm3 := by omega
  eq_3_c24  := by omega
  eq_0_34   := by omega
  eq_0_43   := by omega
  eq_0_cLm3 := by omega
  eq_0_c24  := by omega
  eq_2_30   := by omega
  eq_2_40   := by omega
  eq_4_30   := by omega
  eq_3_40   := by omega

/-! ## 4. Main Paradox, Hierarchy, and n = 8 (L = 5) Exact Specialization -/

theorem g_tri_fifo2_strictly_slower_than_fifo1
    (L : Nat) (hL : L ≥ 4) (D : Int) (hD : D > 0)
    (S1 : FIFO1System L D) (S2 : FIFO2System L D) :
    28 * (S2.h_start - S1.h_start) = (3 * (L : Int) - 11) * D ∧ S2.h_start > S1.h_start := by
  have h1 := fifo1_g_tri_unique L hL D S1
  have h2 := fifo2_g_tri_unique L hL D S2
  have e1 : (3 * (L : Int) + 12) * D = 3 * ((L : Int) * D) + 12 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e3 : (3 * (L : Int) - 11) * D = 3 * ((L : Int) * D) - 11 * D := by rw [Int.sub_mul, Int.mul_assoc]
  rw [e1] at h1
  rw [e2] at h2
  have heq : 28 * (S2.h_start - S1.h_start) = (3 * (L : Int) - 11) * D := by rw [e3]; omega
  have hpos : (3 * (L : Int) - 11) * D > 0 := Int.mul_pos (by omega) hD
  exact ⟨heq, by omega⟩

theorem g_tri_strict_hierarchy
    (L : Nat) (hL : L ≥ 4) (D : Int) (hD : D > 0)
    (S0 : SRWSystem L D) (S1 : FIFO1System L D) (S2 : FIFO2System L D) :
    S1.h_start < S2.h_start ∧ S2.h_start < S0.h0 ∧
    84 * (S0.h0 - S2.h_start) = (40 * (L : Int) + 173) * D := by
  have h0 := srw_g_tri_unique L hL D S0
  have h2 := fifo2_g_tri_unique L hL D S2
  have e0 : (4 * (L : Int) + 14) * D = 4 * ((L : Int) * D) + 14 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e02 : (40 * (L : Int) + 173) * D = 40 * ((L : Int) * D) + 173 * D := by rw [Int.add_mul, Int.mul_assoc]
  rw [e0] at h0
  rw [e2] at h2
  have hgap21 := (g_tri_fifo2_strictly_slower_than_fifo1 L hL D hD S1 S2).2
  have hgap02 : 84 * (S0.h0 - S2.h_start) = (40 * (L : Int) + 173) * D := by rw [e02]; omega
  have hpos02 : (40 * (L : Int) + 173) * D > 0 := Int.mul_pos (by omega) hD
  exact ⟨hgap21, by omega, hgap02⟩

private theorem div4_eq (a b : Int) (h : 28 * a = 4 * b) : 7 * a = b := by omega

theorem g_tri_5_n8_exact_values (D : Int) (hD : D > 0)
    (S0 : SRWSystem 5 D) (S1 : FIFO1System 5 D) (S2 : FIFO2System 5 D) :
    3 * S0.h0 = 34 * D ∧
    4 * S1.h_start = 27 * D ∧
    28 * S2.h_start = 193 * D ∧
    7 * (S2.h_start - S1.h_start) = D := by
  have h0 := srw_g_tri_unique 5 (by omega) D S0
  have h1 := fifo1_g_tri_unique 5 (by omega) D S1
  have h2 := fifo2_g_tri_unique 5 (by omega) D S2
  have hgap := (g_tri_fifo2_strictly_slower_than_fifo1 5 (by omega) D hD S1 S2).1
  have c0 : (4 * ((5 : Nat) : Int) + 14) = 34 := rfl
  have c1 : (3 * ((5 : Nat) : Int) + 12) = 27 := rfl
  have c2 : (24 * ((5 : Nat) : Int) + 73) = 193 := rfl
  have c3 : (3 * ((5 : Nat) : Int) - 11) = 4 := rfl
  rw [c0] at h0
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at hgap
  exact ⟨h0, h1, h2, div4_eq (S2.h_start - S1.h_start) D hgap⟩

theorem g_tri_exists_all_L_ge_4 (L : Nat) (hL : L ≥ 4) :
    ∃ (S0 : SRWSystem L 3) (S1 : FIFO1System L 12) (S2 : FIFO2System L 28),
      3 * S0.h0 = (4 * (L : Int) + 14) * 3 ∧
      4 * S1.h_start = (3 * (L : Int) + 12) * 12 ∧
      28 * S2.h_start = (24 * (L : Int) + 73) * 28 := by
  refine ⟨srw_g_tri_witness L hL, fifo1_g_tri_witness L hL, fifo2_g_tri_witness L hL, ?_, ?_, ?_⟩
  · exact srw_g_tri_unique L hL 3 (srw_g_tri_witness L hL)
  · exact fifo1_g_tri_unique L hL 12 (fifo1_g_tri_witness L hL)
  · exact fifo2_g_tri_unique L hL 28 (fifo2_g_tri_witness L hL)

/-! ## 5. Negative Control: G_leaf(L) (ALL L >= 4) -/

private theorem gleaf1_elim (h_start D LD s0 s23 s02 sin sout : Int)
    (eqA : 2 * s02 = 4 * D + s0)
    (eqB : 2 * sin = 4 * D + s02 + s23)
    (eqC : sout = 2 * LD - 4 * D + sin)
    (eqD : 2 * s23 = 4 * D + s02 + sout)
    (eqE : 2 * s0 = 4 * D + s23 + sout)
    (eqF : 3 * h_start = 3 * D + s0) :
    3 * h_start = 4 * LD + 11 * D := by omega

structure GLeafFIFO1System (L : Nat) (D : Int) where
  h_start : Int
  h_2_0   : Int
  h_3_0   : Int
  h_3_2   : Int
  h_2_3   : Int
  h_0_2   : Int
  h_0_3   : Int
  fwd     : Nat → Int
  bwd     : Nat → Int
  eq_start : 3 * h_start = 3 * D + h_2_0 + h_3_0
  eq_2_0   : 2 * h_2_0 = 2 * D + h_3_2 + bwd 0
  eq_3_0   : 2 * h_3_0 = 2 * D + h_2_3 + fwd 0
  eq_3_2   : 2 * h_3_2 = 2 * D + h_0_3 + fwd 0
  eq_2_3   : 2 * h_2_3 = 2 * D + h_0_2 + bwd 0
  eq_0_2   : 2 * h_0_2 = 2 * D + h_3_0
  eq_0_3   : 2 * h_0_3 = 2 * D + h_2_0
  eq_fwd_step : ∀ k, k < L - 2 → fwd k = D + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 2 → bwd k = D + bwd (k + 1)
  eq_fwd_end  : 2 * fwd (L - 2) = 2 * D + h_0_2 + h_3_2
  eq_bwd_end  : 2 * bwd (L - 2) = 2 * D + h_0_3 + h_2_3

theorem g_leaf_fifo1_unique (L : Nat) (hL : L ≥ 4) (D : Int) (S : GLeafFIFO1System L D) :
    3 * S.h_start = (4 * (L : Int) + 11) * D := by
  have hfwd := chain_telescope S.fwd D (L - 2) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - 2) S.eq_bwd_step
  rw [sub_nat_mul L 2 (by omega) D] at hfwd hbwd
  have hexp : (4 * (L : Int) + 11) * D = 4 * ((L : Int) * D) + 11 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact gleaf1_elim S.h_start D ((L : Int) * D)
    (S.h_2_0 + S.h_3_0) (S.h_3_2 + S.h_2_3) (S.h_0_2 + S.h_0_3)
    (S.fwd (L - 2) + S.bwd (L - 2)) (S.fwd 0 + S.bwd 0)
    (by have := S.eq_0_2; have := S.eq_0_3; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by omega)
    (by have := S.eq_3_2; have := S.eq_2_3; omega)
    (by have := S.eq_2_0; have := S.eq_3_0; omega)
    (by have := S.eq_start; omega)

private theorem gleaf2_elim (h_start D LD sf0 sfE s0c s3c s0 : Int)
    (eq1 : sf0 = 2 * LD - 6 * D + sfE)
    (eq2 : 2 * s0c = 8 * D + sf0)
    (eq3 : 2 * s3c = 8 * D + sf0)
    (eq4 : 2 * sfE = 4 * D + s0c + s3c)
    (eq5 : 2 * s0 = 10 * D + 2 * sf0)
    (eq6 : 3 * h_start = 3 * D + s0) :
    3 * h_start = 4 * LD + 8 * D := by omega

structure GLeafFIFO2System (L : Nat) (D : Int) where
  h_start  : Int
  h_2_0    : Int
  h_3_0    : Int
  h_3_02   : Int
  h_2_03   : Int
  h_c2_03  : Int
  h_c2_23  : Int
  h_cLm_02 : Int
  h_cLm_32 : Int
  fwd      : Nat → Int
  bwd      : Nat → Int
  h_3_cLm2 : Int
  h_2_c23  : Int
  h_0_23   : Int
  h_0_32   : Int
  h_0_cLm2 : Int
  h_0_c23  : Int
  h_3_20   : Int
  h_2_30   : Int
  eq_start  : 3 * h_start = 3 * D + h_2_0 + h_3_0
  eq_2_0    : 2 * h_2_0 = 2 * D + h_3_02 + h_cLm_02
  eq_3_0    : 2 * h_3_0 = 2 * D + h_2_03 + h_c2_03
  eq_3_02   : h_3_02 = D + h_c2_23
  eq_2_03   : h_2_03 = D + h_cLm_32
  eq_c2_03  : h_c2_03 = D + fwd 0
  eq_c2_23  : h_c2_23 = D + fwd 0
  eq_cLm_02 : h_cLm_02 = D + bwd 0
  eq_cLm_32 : h_cLm_32 = D + bwd 0
  eq_fwd_step : ∀ k, k < L - 3 → fwd k = D + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 3 → bwd k = D + bwd (k + 1)
  eq_fwd_end : 2 * fwd (L - 3) = 2 * D + h_0_cLm2 + h_3_cLm2
  eq_bwd_end : 2 * bwd (L - 3) = 2 * D + h_0_c23 + h_2_c23
  eq_3_cLm2  : 2 * h_3_cLm2 = 2 * D + h_0_23 + h_c2_23
  eq_2_c23   : 2 * h_2_c23 = 2 * D + h_0_32 + h_cLm_32
  eq_0_23    : h_0_23 = D
  eq_0_32    : h_0_32 = D
  eq_0_cLm2  : 2 * h_0_cLm2 = 2 * D + h_3_20
  eq_0_c23   : 2 * h_0_c23 = 2 * D + h_2_30
  eq_3_20    : h_3_20 = D + h_c2_03
  eq_2_30    : h_2_30 = D + h_cLm_02

theorem g_leaf_fifo2_unique (L : Nat) (hL : L ≥ 4) (D : Int) (S : GLeafFIFO2System L D) :
    3 * S.h_start = (4 * (L : Int) + 8) * D := by
  have hfwd := chain_telescope S.fwd D (L - 3) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - 3) S.eq_bwd_step
  rw [sub_nat_mul L 3 (by omega) D] at hfwd hbwd
  have hexp : (4 * (L : Int) + 8) * D = 4 * ((L : Int) * D) + 8 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact gleaf2_elim S.h_start D ((L : Int) * D)
    (S.fwd 0 + S.bwd 0) (S.fwd (L - 3) + S.bwd (L - 3))
    (S.h_0_cLm2 + S.h_0_c23) (S.h_3_cLm2 + S.h_2_c23) (S.h_2_0 + S.h_3_0)
    (by omega)
    (by have := S.eq_0_cLm2; have := S.eq_0_c23; have := S.eq_3_20; have := S.eq_2_30
        have := S.eq_c2_03; have := S.eq_cLm_02; omega)
    (by have := S.eq_3_cLm2; have := S.eq_2_c23; have := S.eq_0_23; have := S.eq_0_32
        have := S.eq_c2_23; have := S.eq_cLm_32; omega)
    (by have := S.eq_fwd_end; have := S.eq_bwd_end; omega)
    (by have := S.eq_2_0; have := S.eq_3_0; have := S.eq_3_02; have := S.eq_2_03
        have := S.eq_c2_03; have := S.eq_c2_23; have := S.eq_cLm_02; have := S.eq_cLm_32; omega)
    (by have := S.eq_start; omega)

theorem g_leaf_negative_control_gap
    (L : Nat) (hL : L ≥ 4) (D : Int)
    (S1 : GLeafFIFO1System L D) (S2 : GLeafFIFO2System L D) :
    S2.h_start - S1.h_start = -D := by
  have h1 := g_leaf_fifo1_unique L hL D S1
  have h2 := g_leaf_fifo2_unique L hL D S2
  have e1 : (4 * (L : Int) + 11) * D = 4 * ((L : Int) * D) + 11 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (4 * (L : Int) + 8) * D = 4 * ((L : Int) * D) + 8 * D := by rw [Int.add_mul, Int.mul_assoc]
  rw [e1] at h1
  rw [e2] at h2
  omega

#print axioms srw_g_tri_unique
#print axioms fifo1_g_tri_unique
#print axioms fifo2_g_tri_unique
#print axioms g_tri_fifo2_strictly_slower_than_fifo1
#print axioms g_tri_strict_hierarchy
#print axioms g_tri_5_n8_exact_values
#print axioms g_tri_exists_all_L_ge_4
#print axioms g_leaf_negative_control_gap

end G_tri_L_closed_form
