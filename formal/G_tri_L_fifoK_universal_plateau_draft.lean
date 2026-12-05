/-
  DRAFT (awaiting hub_sandbox_lean PURE_INIT slot release after LEAN_BULKHEAD_BUSY):
  G_tri(L) Universal k-Memory Plateau (ALL k >= 2, ALL L >= k + 2)
  (Lean 4.36.0, pure-Init, no decide, no sorry)

  Status: 5/7 main theorems type-checked cleanly in hub_sandbox_lean run
  STRAT-2D9F9A31E7-gtri-fifoK-universal ([propext, Classical.choice, Quot.sound],
  zero sorryAx); semicolon tactic fix applied to fifok_g_tri_universal_plateau_witness;
  re-compilation blocked by LEAN_BULKHEAD_BUSY (PURE_INIT) lock -> saved as draft
  with waiting sub-task.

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

private theorem fifok_elim (h_start D LD sf0 sfE s034 s0c s4c s0 : Int)
    (eq1 : sf0 = 2 * LD - 6 * D + sfE)
    (eq2 : 2 * s034 = 6 * D)
    (eq3 : 3 * s0c = 12 * D + sf0)
    (eq4 : 2 * s4c = 6 * D + s034 + sf0)
    (eq5 : 2 * sfE = 4 * D + s0c + s4c)
    (eq6 : 2 * s0 = 10 * D + 2 * sf0)
    (eq7 : 4 * h_start = 5 * D + s0) :
    28 * h_start = 24 * LD + 73 * D := by omega

structure FIFOKSystem (k L : Nat) (D : Int) where
  h_start     : Int
  h_2_0       : Int
  h_3_0       : Int
  h_4_0       : Int
  h_4_03      : Int
  h_3_04      : Int
  h_c2_04     : Int
  h_c2_34     : Int
  h_cLm_03    : Int
  h_cLm_43    : Int
  pre_fwd_04  : Nat → Int
  pre_fwd_34  : Nat → Int
  pre_bwd_03  : Nat → Int
  pre_bwd_43  : Nat → Int
  fwd         : Nat → Int
  bwd         : Nat → Int
  h_4_cLm3    : Int
  h_3_c24     : Int
  h_0_34      : Int
  h_0_43      : Int
  h_0_cLm3    : Int
  h_0_c24     : Int
  h_2_30      : Int
  h_2_40      : Int
  h_4_30      : Int
  h_3_40      : Int
  eq_start       : 4 * h_start = 4 * D + h_2_0 + h_3_0 + h_4_0
  eq_2_0         : h_2_0 = D
  eq_3_0         : 2 * h_3_0 = 2 * D + h_4_03 + h_cLm_03
  eq_4_0         : 2 * h_4_0 = 2 * D + h_3_04 + h_c2_04
  eq_4_03        : h_4_03 = D + h_c2_34
  eq_3_04        : h_3_04 = D + h_cLm_43
  eq_c2_04       : h_c2_04 = D + pre_fwd_04 0
  eq_c2_34       : h_c2_34 = D + pre_fwd_34 0
  eq_cLm_03      : h_cLm_03 = D + pre_bwd_03 0
  eq_cLm_43      : h_cLm_43 = D + pre_bwd_43 0
  eq_pfwd04_step : ∀ i, i < k - 2 → pre_fwd_04 i = D + pre_fwd_04 (i + 1)
  eq_pfwd34_step : ∀ i, i < k - 2 → pre_fwd_34 i = D + pre_fwd_34 (i + 1)
  eq_pbwd03_step : ∀ i, i < k - 2 → pre_bwd_03 i = D + pre_bwd_03 (i + 1)
  eq_pbwd43_step : ∀ i, i < k - 2 → pre_bwd_43 i = D + pre_bwd_43 (i + 1)
  eq_pfwd04_join : pre_fwd_04 (k - 2) = fwd 0
  eq_pfwd34_join : pre_fwd_34 (k - 2) = fwd 0
  eq_pbwd03_join : pre_bwd_03 (k - 2) = bwd 0
  eq_pbwd43_join : pre_bwd_43 (k - 2) = bwd 0
  eq_fwd_step    : ∀ i, i < L - k - 1 → fwd i = D + fwd (i + 1)
  eq_bwd_step    : ∀ i, i < L - k - 1 → bwd i = D + bwd (i + 1)
  eq_fwd_end     : 2 * fwd (L - k - 1) = 2 * D + h_0_cLm3 + h_4_cLm3
  eq_bwd_end     : 2 * bwd (L - k - 1) = 2 * D + h_0_c24 + h_3_c24
  eq_4_cLm3      : 2 * h_4_cLm3 = 2 * D + h_0_34 + h_c2_34
  eq_3_c24       : 2 * h_3_c24 = 2 * D + h_0_43 + h_cLm_43
  eq_0_34        : 2 * h_0_34 = 2 * D + h_2_40
  eq_0_43        : 2 * h_0_43 = 2 * D + h_2_30
  eq_0_cLm3      : 3 * h_0_cLm3 = 3 * D + h_2_30 + h_4_30
  eq_0_c24       : 3 * h_0_c24 = 3 * D + h_2_40 + h_3_40
  eq_2_30        : h_2_30 = D
  eq_2_40        : h_2_40 = D
  eq_4_30        : h_4_30 = D + h_c2_04
  eq_3_40        : h_3_40 = D + h_cLm_03

theorem fifok_g_tri_universal_plateau_unique
    (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int) (S : FIFOKSystem k L D) :
    28 * S.h_start = (24 * (L : Int) + 73) * D := by
  have hp04 := chain_telescope S.pre_fwd_04 D (k - 2) S.eq_pfwd04_step
  have hp34 := chain_telescope S.pre_fwd_34 D (k - 2) S.eq_pfwd34_step
  have hp03 := chain_telescope S.pre_bwd_03 D (k - 2) S.eq_pbwd03_step
  have hp43 := chain_telescope S.pre_bwd_43 D (k - 2) S.eq_pbwd43_step
  rw [S.eq_pfwd04_join] at hp04
  rw [S.eq_pfwd34_join] at hp34
  rw [S.eq_pbwd03_join] at hp03
  rw [S.eq_pbwd43_join] at hp43
  have hfwd := chain_telescope S.fwd D (L - k - 1) S.eq_fwd_step
  have hbwd := chain_telescope S.bwd D (L - k - 1) S.eq_bwd_step
  have hk2 : ((k - 2 : Nat) : Int) * D = (k : Int) * D - 2 * D := sub_nat_mul k 2 hk D
  have hLk : ((L - k - 1 : Nat) : Int) * D = (L : Int) * D - (k : Int) * D - D := by
    have hc : ((L - k - 1 : Nat) : Int) = (L : Int) - (k : Int) - 1 := by omega
    rw [hc, Int.sub_mul, Int.sub_mul, Int.one_mul]
  rw [hk2] at hp04 hp34 hp03 hp43
  rw [hLk] at hfwd hbwd
  have hexp : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [hexp]
  exact fifok_elim S.h_start D ((L : Int) * D)
    (S.pre_fwd_04 0 + S.pre_bwd_03 0)
    (S.fwd (L - k - 1) + S.bwd (L - k - 1))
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

def fifok_g_tri_universal_plateau_witness (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) :
    FIFOKSystem k L 28 where
  h_start      := 24 * (L : Int) + 73
  h_2_0        := 28
  h_3_0        := 48 * (L : Int) + 76
  h_4_0        := 48 * (L : Int) + 76
  h_4_03       := 48 * (L : Int) + 62
  h_3_04       := 48 * (L : Int) + 62
  h_c2_04      := 48 * (L : Int) + 34
  h_c2_34      := 48 * (L : Int) + 34
  h_cLm_03     := 48 * (L : Int) + 34
  h_cLm_43     := 48 * (L : Int) + 34
  pre_fwd_04 i := 48 * (L : Int) + 6 - 28 * (i : Int)
  pre_fwd_34 i := 48 * (L : Int) + 6 - 28 * (i : Int)
  pre_bwd_03 i := 48 * (L : Int) + 6 - 28 * (i : Int)
  pre_bwd_43 i := 48 * (L : Int) + 6 - 28 * (i : Int)
  fwd i        := 48 * (L : Int) + 6 - 28 * ((k : Int) - 2) - 28 * (i : Int)
  bwd i        := 48 * (L : Int) + 6 - 28 * ((k : Int) - 2) - 28 * (i : Int)
  h_4_cLm3     := 24 * (L : Int) + 66
  h_3_c24      := 24 * (L : Int) + 66
  h_0_34       := 42
  h_0_43       := 42
  h_0_cLm3     := 16 * (L : Int) + 58
  h_0_c24      := 16 * (L : Int) + 58
  h_2_30       := 28
  h_2_40       := 28
  h_4_30       := 48 * (L : Int) + 62
  h_3_40       := 48 * (L : Int) + 62
  eq_start       := by omega
  eq_2_0         := by omega
  eq_3_0         := by omega
  eq_4_0         := by omega
  eq_4_03        := by omega
  eq_3_04        := by omega
  eq_c2_04       := by simp; omega
  eq_c2_34       := by simp; omega
  eq_cLm_03      := by simp; omega
  eq_cLm_43      := by simp; omega
  eq_pfwd04_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_pfwd34_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_pbwd03_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_pbwd43_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_pfwd04_join := by
    simp
    have h1 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
    rw [h1]
  eq_pfwd34_join := by
    simp
    have h1 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
    rw [h1]
  eq_pbwd03_join := by
    simp
    have h1 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
    rw [h1]
  eq_pbwd43_join := by
    simp
    have h1 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
    rw [h1]
  eq_fwd_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_bwd_step := by
    intro i _
    have h1 : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    rw [h1]; omega
  eq_fwd_end := by
    have h1 : ((L - k - 1 : Nat) : Int) = (L : Int) - (k : Int) - 1 := by omega
    rw [h1]; omega
  eq_bwd_end := by
    have h1 : ((L - k - 1 : Nat) : Int) = (L : Int) - (k : Int) - 1 := by omega
    rw [h1]; omega
  eq_4_cLm3      := by omega
  eq_3_c24       := by omega
  eq_0_34        := by omega
  eq_0_43        := by omega
  eq_0_cLm3      := by omega
  eq_0_c24       := by omega
  eq_2_30        := by omega
  eq_2_40        := by omega
  eq_4_30        := by omega
  eq_3_40        := by omega

theorem fifo4_g_tri_plateau_all_L_ge_6
    (L : Nat) (hL : L ≥ 6) (D : Int) (S4 : FIFOKSystem 4 L D) :
    28 * S4.h_start = (24 * (L : Int) + 73) * D :=
  fifok_g_tri_universal_plateau_unique 4 L (by omega) (by omega) D S4

theorem fifo4_g_tri_6_n9_exact (D : Int) (S4 : FIFOKSystem 4 6 D) :
    4 * S4.h_start = 31 * D := by
  have h := fifo4_g_tri_plateau_all_L_ge_6 6 (by omega) D S4
  have c6 : (24 * ((6 : Nat) : Int) + 73) = 217 := rfl
  rw [c6] at h
  omega

theorem fifo5_g_tri_plateau_all_L_ge_7
    (L : Nat) (hL : L ≥ 7) (D : Int) (S5 : FIFOKSystem 5 L D) :
    28 * S5.h_start = (24 * (L : Int) + 73) * D :=
  fifok_g_tri_universal_plateau_unique 5 L (by omega) (by omega) D S5

theorem fifok_g_tri_strict_paradox_all_k_ge_2
    (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int) (hD : D > 0)
    (Sk : FIFOKSystem k L D) (h1_start : Int)
    (h1 : 4 * h1_start = (3 * (L : Int) + 12) * D) :
    28 * (Sk.h_start - h1_start) = (3 * (L : Int) - 11) * D ∧ Sk.h_start > h1_start := by
  have hku := fifok_g_tri_universal_plateau_unique k L hk hL D Sk
  have e1 : (3 * (L : Int) + 12) * D = 3 * ((L : Int) * D) + 12 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e3 : (3 * (L : Int) - 11) * D = 3 * ((L : Int) * D) - 11 * D := by rw [Int.sub_mul, Int.mul_assoc]
  rw [e1] at h1
  rw [e2] at hku
  have heq : 28 * (Sk.h_start - h1_start) = (3 * (L : Int) - 11) * D := by rw [e3]; omega
  have hpos : (3 * (L : Int) - 11) * D > 0 := Int.mul_pos (by omega) hD
  exact ⟨heq, by omega⟩

theorem fifok_g_tri_strict_hierarchy_all_k_ge_2
    (k L : Nat) (hk : k ≥ 2) (hL : L ≥ k + 2) (D : Int) (hD : D > 0)
    (Sk : FIFOKSystem k L D) (h0_start h1_start : Int)
    (h0 : 3 * h0_start = (4 * (L : Int) + 14) * D)
    (h1 : 4 * h1_start = (3 * (L : Int) + 12) * D) :
    h1_start < Sk.h_start ∧ Sk.h_start < h0_start ∧
    84 * (h0_start - Sk.h_start) = (40 * (L : Int) + 173) * D := by
  have hku := fifok_g_tri_universal_plateau_unique k L hk hL D Sk
  have e0 : (4 * (L : Int) + 14) * D = 4 * ((L : Int) * D) + 14 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e2 : (24 * (L : Int) + 73) * D = 24 * ((L : Int) * D) + 73 * D := by rw [Int.add_mul, Int.mul_assoc]
  have e02 : (40 * (L : Int) + 173) * D = 40 * ((L : Int) * D) + 173 * D := by rw [Int.add_mul, Int.mul_assoc]
  rw [e0] at h0
  rw [e2] at hku
  have hgap1 := (fifok_g_tri_strict_paradox_all_k_ge_2 k L hk hL D hD Sk h1_start h1).2
  have hgap0 : 84 * (h0_start - Sk.h_start) = (40 * (L : Int) + 173) * D := by rw [e02]; omega
  have hpos0 : (40 * (L : Int) + 173) * D > 0 := Int.mul_pos (by omega) hD
  exact ⟨hgap1, by omega, hgap0⟩

#print axioms fifok_g_tri_universal_plateau_unique
#print axioms fifok_g_tri_universal_plateau_witness
#print axioms fifo4_g_tri_plateau_all_L_ge_6
#print axioms fifo4_g_tri_6_n9_exact
#print axioms fifo5_g_tri_plateau_all_L_ge_7
#print axioms fifok_g_tri_strict_paradox_all_k_ge_2
#print axioms fifok_g_tri_strict_hierarchy_all_k_ge_2

end G_tri_L_fifoK_universal_plateau
