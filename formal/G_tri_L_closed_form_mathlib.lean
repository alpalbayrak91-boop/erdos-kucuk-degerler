import Mathlib.Tactic

/-!
# G_tri(L) Closed-Form Hitting-Time Proofs over ℚ (Lean 4 + Mathlib)

Symbolic Mathlib proofs directly over `ℚ` (no denominator-clearing scaling factor,
no `sorry`, no `decide`) for the family `G_tri(L)` (`L ≥ 4`, `n = L + 3` vertices)
and negative control `G_leaf(L)`:
  * SRW    (k = 0): `H₀(L) = (4L + 14) / 3`
  * FIFO₁  (k = 1): `H₁(L) = (3L + 12) / 4`
  * FIFO₂  (k = 2): `H₂(L) = (24L + 73) / 28`
  * FIFO_k (k ≥ 2, L ≥ k + 2): universal plateau `H_k(L) = (24L + 73) / 28`
  * Strict paradox gap: `H₂(L) - H₁(L) = (3L - 11) / 28 > 0` for all `L ≥ 4`
  * Strict hierarchy: `H₁(L) < H₂(L) < H₀(L)` and `H₀(L) - H₂(L) = (40L + 173) / 84`
  * Exact `n = 8 (L = 5)` specialization: `H₀(5) = 34/3`, `H₁(5) = 27/4`, `H₂(5) = 193/28`, `H₂(5) - H₁(5) = 1/7`
  * Negative control `G_leaf(L)`: `H₂(L) - H₁(L) = -1` for all `L ≥ 4`

Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
Package: STRAT-B9B4361E77 | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace G_tri_L_closed_form_mathlib

theorem chain_telescope_q (f : ℕ → ℚ) (m : ℕ)
    (hstep : ∀ k, k < m → f k = 1 + f (k + 1)) :
    f 0 = (m : ℚ) + f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast := hstep m (Nat.lt_succ_self m)
    push_cast
    linarith

theorem srw_diff_step_q (c : ℕ → ℚ) (m : ℕ)
    (hharm : ∀ k, k < m → 2 * c (k + 1) = 2 + c k + c (k + 2)) :
    ∀ k, k ≤ m → c (k + 1) - c k = (c 1 - c 0) - 2 * (k : ℚ) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have h1 := ih (Nat.le_of_lt hk_lt)
    have h2 := hharm k hk_lt
    push_cast
    linarith

theorem srw_end_diff_q (c : ℕ → ℚ) (m : ℕ)
    (hharm : ∀ k, k < m → 2 * c (k + 1) = 2 + c k + c (k + 2)) :
    (c (m + 1) - c m) - (c 1 - c 0) = -(2 * (m : ℚ)) := by
  have h := srw_diff_step_q c m hharm m (le_refl m)
  linarith

/-! ## 1. SRW (k = 0) on G_tri(L) over ℚ for ALL L ≥ 4 -/

structure SRWSystemQ (L : ℕ) where
  h0 : ℚ
  h2 : ℚ
  c  : ℕ → ℚ
  eq_0   : 4 * h0 = 4 + h2 + c (L - 1) + c 0
  eq_2   : 2 * h2 = 2 + h0
  eq_c0  : 3 * c 0 = 3 + h0 + c (L - 1) + c 1
  eq_cL  : 3 * c (L - 1) = 3 + h0 + c 0 + c (L - 2)
  eq_int : ∀ k, k < L - 2 → 2 * c (k + 1) = 2 + c k + c (k + 2)

theorem srw_g_tri_unique_q (L : ℕ) (hL : 4 ≤ L) (S : SRWSystemQ L) :
    S.h0 = (4 * (L : ℚ) + 14) / 3 := by
  have hdiff := srw_end_diff_q S.c (L - 2) S.eq_int
  have hm1 : L - 2 + 1 = L - 1 := by omega
  rw [hm1] at hdiff
  have hcast : ((L - 2 : ℕ) : ℚ) = (L : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at hdiff
  have h0 := S.eq_0; have h2 := S.eq_2; have hc0 := S.eq_c0; have hcL := S.eq_cL
  linarith

def srw_g_tri_witness_q (L : ℕ) (hL : 4 ≤ L) : SRWSystemQ L where
  h0 := (4 * (L : ℚ) + 14) / 3
  h2 := (2 * (L : ℚ) + 10) / 3
  c k := (7 * (L : ℚ) + 17) / 3 + (k : ℚ) * ((L : ℚ) - 1 - (k : ℚ))
  eq_0 := by
    have h1 : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp [h1]; ring
  eq_2 := by ring
  eq_c0 := by
    have h1 : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp [h1]; ring
  eq_cL := by
    have h1 : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((L - 2 : ℕ) : ℚ) = (L : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp [h1, h2]; ring
  eq_int := by
    intro k _
    push_cast
    ring

/-! ## 2. FIFO₁ (1-NBRW, k = 1) on G_tri(L) over ℚ for ALL L ≥ 4 -/

structure FIFO1SystemQ (L : ℕ) where
  h_start : ℚ
  h_2_0   : ℚ
  h_3_0   : ℚ
  h_4_0   : ℚ
  h_4_3   : ℚ
  h_3_4   : ℚ
  h_0_3   : ℚ
  h_0_4   : ℚ
  fwd     : ℕ → ℚ
  bwd     : ℕ → ℚ
  eq_start    : 4 * h_start = 4 + h_2_0 + h_3_0 + h_4_0
  eq_2_0      : h_2_0 = 1
  eq_3_0      : 2 * h_3_0 = 2 + h_4_3 + bwd 0
  eq_4_0      : 2 * h_4_0 = 2 + h_3_4 + fwd 0
  eq_4_3      : 2 * h_4_3 = 2 + h_0_4 + fwd 0
  eq_3_4      : 2 * h_3_4 = 2 + h_0_3 + bwd 0
  eq_0_3      : 3 * h_0_3 = 3 + h_2_0 + h_4_0
  eq_0_4      : 3 * h_0_4 = 3 + h_2_0 + h_3_0
  eq_fwd_step : ∀ k, k < L - 2 → fwd k = 1 + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 2 → bwd k = 1 + bwd (k + 1)
  eq_fwd_end  : 2 * fwd (L - 2) = 2 + h_0_3 + h_4_3
  eq_bwd_end  : 2 * bwd (L - 2) = 2 + h_0_4 + h_3_4

theorem fifo1_g_tri_unique_q (L : ℕ) (hL : 4 ≤ L) (S : FIFO1SystemQ L) :
    S.h_start = (3 * (L : ℚ) + 12) / 4 := by
  have hfwd := chain_telescope_q S.fwd (L - 2) S.eq_fwd_step
  have hbwd := chain_telescope_q S.bwd (L - 2) S.eq_bwd_step
  have hcast : ((L - 2 : ℕ) : ℚ) = (L : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at hfwd hbwd
  have := S.eq_start; have := S.eq_2_0; have := S.eq_3_0; have := S.eq_4_0
  have := S.eq_4_3; have := S.eq_3_4; have := S.eq_0_3; have := S.eq_0_4
  have := S.eq_fwd_end; have := S.eq_bwd_end
  linarith

def fifo1_g_tri_witness_q (L : ℕ) (hL : 4 ≤ L) : FIFO1SystemQ L where
  h_start := (3 * (L : ℚ) + 12) / 4
  h_2_0   := 1
  h_3_0   := (3 * (L : ℚ) + 7) / 2
  h_4_0   := (3 * (L : ℚ) + 7) / 2
  h_4_3   := (7 * (L : ℚ) + 19) / 6
  h_3_4   := (7 * (L : ℚ) + 19) / 6
  h_0_3   := ((L : ℚ) + 5) / 2
  h_0_4   := ((L : ℚ) + 5) / 2
  fwd k   := (11 * (L : ℚ) + 11) / 6 - (k : ℚ)
  bwd k   := (11 * (L : ℚ) + 11) / 6 - (k : ℚ)
  eq_start    := by ring
  eq_2_0      := rfl
  eq_3_0      := by simp; ring
  eq_4_0      := by simp; ring
  eq_4_3      := by simp; ring
  eq_3_4      := by simp; ring
  eq_0_3      := by ring
  eq_0_4      := by ring
  eq_fwd_step := by intro k _; push_cast; ring
  eq_bwd_step := by intro k _; push_cast; ring
  eq_fwd_end  := by
    have h1 : ((L - 2 : ℕ) : ℚ) = (L : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1]; ring
  eq_bwd_end  := by
    have h1 : ((L - 2 : ℕ) : ℚ) = (L : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1]; ring

/-! ## 3. FIFO₂ (k = 2) on G_tri(L) over ℚ for ALL L ≥ 4 -/

structure FIFO2SystemQ (L : ℕ) where
  h_start    : ℚ
  h_2_0      : ℚ
  h_3_0      : ℚ
  h_4_0      : ℚ
  h_4_03     : ℚ
  h_3_04     : ℚ
  h_c2_04    : ℚ
  h_c2_34    : ℚ
  h_cLm_03   : ℚ
  h_cLm_43   : ℚ
  fwd        : ℕ → ℚ
  bwd        : ℕ → ℚ
  h_4_cLm3   : ℚ
  h_3_c24    : ℚ
  h_0_34     : ℚ
  h_0_43     : ℚ
  h_0_cLm3   : ℚ
  h_0_c24    : ℚ
  h_2_30     : ℚ
  h_2_40     : ℚ
  h_4_30     : ℚ
  h_3_40     : ℚ
  eq_start    : 4 * h_start = 4 + h_2_0 + h_3_0 + h_4_0
  eq_2_0      : h_2_0 = 1
  eq_3_0      : 2 * h_3_0 = 2 + h_4_03 + h_cLm_03
  eq_4_0      : 2 * h_4_0 = 2 + h_3_04 + h_c2_04
  eq_4_03     : h_4_03 = 1 + h_c2_34
  eq_3_04     : h_3_04 = 1 + h_cLm_43
  eq_c2_04    : h_c2_04 = 1 + fwd 0
  eq_c2_34    : h_c2_34 = 1 + fwd 0
  eq_cLm_03   : h_cLm_03 = 1 + bwd 0
  eq_cLm_43   : h_cLm_43 = 1 + bwd 0
  eq_fwd_step : ∀ k, k < L - 3 → fwd k = 1 + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 3 → bwd k = 1 + bwd (k + 1)
  eq_fwd_end  : 2 * fwd (L - 3) = 2 + h_0_cLm3 + h_4_cLm3
  eq_bwd_end  : 2 * bwd (L - 3) = 2 + h_0_c24 + h_3_c24
  eq_4_cLm3   : 2 * h_4_cLm3 = 2 + h_0_34 + h_c2_34
  eq_3_c24    : 2 * h_3_c24 = 2 + h_0_43 + h_cLm_43
  eq_0_34     : 2 * h_0_34 = 2 + h_2_40
  eq_0_43     : 2 * h_0_43 = 2 + h_2_30
  eq_0_cLm3   : 3 * h_0_cLm3 = 3 + h_2_30 + h_4_30
  eq_0_c24    : 3 * h_0_c24 = 3 + h_2_40 + h_3_40
  eq_2_30     : h_2_30 = 1
  eq_2_40     : h_2_40 = 1
  eq_4_30     : h_4_30 = 1 + h_c2_04
  eq_3_40     : h_3_40 = 1 + h_cLm_03

theorem fifo2_g_tri_unique_q (L : ℕ) (hL : 4 ≤ L) (S : FIFO2SystemQ L) :
    S.h_start = (24 * (L : ℚ) + 73) / 28 := by
  have hfwd := chain_telescope_q S.fwd (L - 3) S.eq_fwd_step
  have hbwd := chain_telescope_q S.bwd (L - 3) S.eq_bwd_step
  have hcast : ((L - 3 : ℕ) : ℚ) = (L : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at hfwd hbwd
  have := S.eq_start; have := S.eq_2_0; have := S.eq_3_0; have := S.eq_4_0
  have := S.eq_4_03; have := S.eq_3_04; have := S.eq_c2_04; have := S.eq_c2_34
  have := S.eq_cLm_03; have := S.eq_cLm_43; have := S.eq_fwd_end; have := S.eq_bwd_end
  have := S.eq_4_cLm3; have := S.eq_3_c24; have := S.eq_0_34; have := S.eq_0_43
  have := S.eq_0_cLm3; have := S.eq_0_c24; have := S.eq_2_30; have := S.eq_2_40
  have := S.eq_4_30; have := S.eq_3_40
  linarith

def fifo2_g_tri_witness_q (L : ℕ) (hL : 4 ≤ L) : FIFO2SystemQ L where
  h_start  := (24 * (L : ℚ) + 73) / 28
  h_2_0    := 1
  h_3_0    := (48 * (L : ℚ) + 76) / 28
  h_4_0    := (48 * (L : ℚ) + 76) / 28
  h_4_03   := (48 * (L : ℚ) + 62) / 28
  h_3_04   := (48 * (L : ℚ) + 62) / 28
  h_c2_04  := (48 * (L : ℚ) + 34) / 28
  h_c2_34  := (48 * (L : ℚ) + 34) / 28
  h_cLm_03 := (48 * (L : ℚ) + 34) / 28
  h_cLm_43 := (48 * (L : ℚ) + 34) / 28
  fwd k    := (48 * (L : ℚ) + 6) / 28 - (k : ℚ)
  bwd k    := (48 * (L : ℚ) + 6) / 28 - (k : ℚ)
  h_4_cLm3 := (24 * (L : ℚ) + 66) / 28
  h_3_c24  := (24 * (L : ℚ) + 66) / 28
  h_0_34   := 3 / 2
  h_0_43   := 3 / 2
  h_0_cLm3 := (16 * (L : ℚ) + 58) / 28
  h_0_c24  := (16 * (L : ℚ) + 58) / 28
  h_2_30   := 1
  h_2_40   := 1
  h_4_30   := (48 * (L : ℚ) + 62) / 28
  h_3_40   := (48 * (L : ℚ) + 62) / 28
  eq_start    := by ring
  eq_2_0      := rfl
  eq_3_0      := by ring
  eq_4_0      := by ring
  eq_4_03     := by ring
  eq_3_04     := by ring
  eq_c2_04    := by simp; ring
  eq_c2_34    := by simp; ring
  eq_cLm_03   := by simp; ring
  eq_cLm_43   := by simp; ring
  eq_fwd_step := by intro k _; push_cast; ring
  eq_bwd_step := by intro k _; push_cast; ring
  eq_fwd_end  := by
    have h1 : ((L - 3 : ℕ) : ℚ) = (L : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1]; ring
  eq_bwd_end  := by
    have h1 : ((L - 3 : ℕ) : ℚ) = (L : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1]; ring
  eq_4_cLm3   := by ring
  eq_3_c24    := by ring
  eq_0_34     := by ring
  eq_0_43     := by ring
  eq_0_cLm3   := by ring
  eq_0_c24    := by ring
  eq_2_30     := rfl
  eq_2_40     := rfl
  eq_4_30     := by ring
  eq_3_40     := by ring

/-! ## 4. Universal FIFO_k Plateau over ℚ (ALL k ≥ 2, ALL L ≥ k + 2) -/

structure FIFOKSystemQ (k L : ℕ) where
  h_start     : ℚ
  h_2_0       : ℚ
  h_3_0       : ℚ
  h_4_0       : ℚ
  e_f0        : ℕ → ℚ
  e_f1        : ℕ → ℚ
  e_b0        : ℕ → ℚ
  e_b1        : ℕ → ℚ
  fwd         : ℕ → ℚ
  bwd         : ℕ → ℚ
  h_0_fwdE    : ℚ
  h_4_fwdE    : ℚ
  h_0_bwdE    : ℚ
  h_3_bwdE    : ℚ
  h_2_fwd0    : ℚ
  h_4_fwd0    : ℚ
  h_0_fwd4    : ℚ
  h_2_340     : ℚ
  h_2_bwd0    : ℚ
  h_3_bwd0    : ℚ
  h_0_bwd3    : ℚ
  h_2_430     : ℚ
  eq_start    : 4 * h_start = 4 + h_2_0 + h_3_0 + h_4_0
  eq_2_0      : h_2_0 = 1
  eq_3_0      : 2 * h_3_0 = 2 + e_f1 0 + e_b0 0
  eq_4_0      : 2 * h_4_0 = 2 + e_b1 0 + e_f0 0
  eq_ef0_step : ∀ i, i < k - 1 → e_f0 i = 1 + e_f0 (i + 1)
  eq_ef1_step : ∀ i, i < k     → e_f1 i = 1 + e_f1 (i + 1)
  eq_eb0_step : ∀ i, i < k - 1 → e_b0 i = 1 + e_b0 (i + 1)
  eq_eb1_step : ∀ i, i < k     → e_b1 i = 1 + e_b1 (i + 1)
  eq_ef0_join : e_f0 (k - 1) = fwd 0
  eq_ef1_join : e_f1 k = fwd 0
  eq_eb0_join : e_b0 (k - 1) = bwd 0
  eq_eb1_join : e_b1 k = bwd 0
  eq_fwd_step : ∀ i, i < L - k - 1 → fwd i = 1 + fwd (i + 1)
  eq_bwd_step : ∀ i, i < L - k - 1 → bwd i = 1 + bwd (i + 1)
  eq_fwd_end  : 2 * fwd (L - k - 1) = 2 + h_0_fwdE + h_4_fwdE
  eq_bwd_end  : 2 * bwd (L - k - 1) = 2 + h_0_bwdE + h_3_bwdE
  eq_0_fwdE   : 3 * h_0_fwdE = 3 + h_2_fwd0 + h_4_fwd0
  eq_4_fwdE   : 2 * h_4_fwdE = 2 + h_0_fwd4 + e_f1 1
  eq_0_bwdE   : 3 * h_0_bwdE = 3 + h_2_bwd0 + h_3_bwd0
  eq_3_bwdE   : 2 * h_3_bwdE = 2 + h_0_bwd3 + e_b1 1
  eq_2_fwd0   : h_2_fwd0 = 1
  eq_4_fwd0   : h_4_fwd0 = 1 + e_f0 0
  eq_0_fwd4   : 2 * h_0_fwd4 = 2 + h_2_340
  eq_2_340    : h_2_340 = 1
  eq_2_bwd0   : h_2_bwd0 = 1
  eq_3_bwd0   : h_3_bwd0 = 1 + e_b0 0
  eq_0_bwd3   : 2 * h_0_bwd3 = 2 + h_2_430
  eq_2_430    : h_2_430 = 1

theorem fifoK_g_tri_unique_q (k L : ℕ) (hk : 2 ≤ k) (hL : k + 2 ≤ L) (S : FIFOKSystemQ k L) :
    S.h_start = (24 * (L : ℚ) + 73) / 28 := by
  have hef0 := chain_telescope_q S.e_f0 (k - 1) S.eq_ef0_step
  have hef1 := chain_telescope_q S.e_f1 k S.eq_ef1_step
  have heb0 := chain_telescope_q S.e_b0 (k - 1) S.eq_eb0_step
  have heb1 := chain_telescope_q S.e_b1 k S.eq_eb1_step
  rw [S.eq_ef0_join] at hef0; rw [S.eq_ef1_join] at hef1
  rw [S.eq_eb0_join] at heb0; rw [S.eq_eb1_join] at heb1
  have hck1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hck1] at hef0 heb0
  have hf1_0 : S.e_f1 0 = 1 + S.e_f1 1 := S.eq_ef1_step 0 (by omega)
  have hb1_0 : S.e_b1 0 = 1 + S.e_b1 1 := S.eq_eb1_step 0 (by omega)
  have hfwd := chain_telescope_q S.fwd (L - k - 1) S.eq_fwd_step
  have hbwd := chain_telescope_q S.bwd (L - k - 1) S.eq_bwd_step
  have hcl : ((L - k - 1 : ℕ) : ℚ) = (L : ℚ) - (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  rw [hcl] at hfwd hbwd
  have := S.eq_start; have := S.eq_2_0; have := S.eq_3_0; have := S.eq_4_0
  have := S.eq_fwd_end; have := S.eq_bwd_end; have := S.eq_0_fwdE; have := S.eq_4_fwdE
  have := S.eq_0_bwdE; have := S.eq_3_bwdE; have := S.eq_2_fwd0; have := S.eq_4_fwd0
  have := S.eq_0_fwd4; have := S.eq_2_340; have := S.eq_2_bwd0; have := S.eq_3_bwd0
  have := S.eq_0_bwd3; have := S.eq_2_430
  linarith

/-! ## 5. Main Paradox, Strict Hierarchy, and n = 8 (L = 5) Exact Values over ℚ -/

theorem g_tri_paradox_gap_q (L : ℕ) (hL : 4 ≤ L)
    (S1 : FIFO1SystemQ L) (S2 : FIFO2SystemQ L) :
    S2.h_start - S1.h_start = (3 * (L : ℚ) - 11) / 28 ∧ S1.h_start < S2.h_start := by
  have h1 := fifo1_g_tri_unique_q L hL S1
  have h2 := fifo2_g_tri_unique_q L hL S2
  have hLq : (4 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  constructor <;> linarith

theorem g_tri_strict_hierarchy_q (L : ℕ) (hL : 4 ≤ L)
    (S0 : SRWSystemQ L) (S1 : FIFO1SystemQ L) (S2 : FIFO2SystemQ L) :
    S1.h_start < S2.h_start ∧ S2.h_start < S0.h0 ∧
    S0.h0 - S2.h_start = (40 * (L : ℚ) + 173) / 84 := by
  have h0 := srw_g_tri_unique_q L hL S0
  have h1 := fifo1_g_tri_unique_q L hL S1
  have h2 := fifo2_g_tri_unique_q L hL S2
  have hLq : (4 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  refine ⟨by linarith, by linarith, by linarith⟩

theorem g_tri_5_n8_exact_q
    (S0 : SRWSystemQ 5) (S1 : FIFO1SystemQ 5) (S2 : FIFO2SystemQ 5) :
    S0.h0 = 34 / 3 ∧ S1.h_start = 27 / 4 ∧ S2.h_start = 193 / 28 ∧
    S2.h_start - S1.h_start = 1 / 7 := by
  have h0 := srw_g_tri_unique_q 5 (by omega) S0
  have h1 := fifo1_g_tri_unique_q 5 (by omega) S1
  have h2 := fifo2_g_tri_unique_q 5 (by omega) S2
  norm_num at h0 h1 h2
  refine ⟨h0, h1, h2, by linarith⟩

theorem g_tri_exists_all_L_ge_4_q (L : ℕ) (hL : 4 ≤ L) :
    ∃ (S0 : SRWSystemQ L) (S1 : FIFO1SystemQ L) (S2 : FIFO2SystemQ L),
      S0.h0 = (4 * (L : ℚ) + 14) / 3 ∧
      S1.h_start = (3 * (L : ℚ) + 12) / 4 ∧
      S2.h_start = (24 * (L : ℚ) + 73) / 28 := by
  refine ⟨srw_g_tri_witness_q L hL, fifo1_g_tri_witness_q L hL, fifo2_g_tri_witness_q L hL,
          srw_g_tri_unique_q L hL _, fifo1_g_tri_unique_q L hL _, fifo2_g_tri_unique_q L hL _⟩

/-! ## 6. Negative Control: G_leaf(L) over ℚ (ALL L ≥ 4) -/

structure GLeafFIFO1SystemQ (L : ℕ) where
  h_start : ℚ
  h_2_0   : ℚ
  h_3_0   : ℚ
  h_3_2   : ℚ
  h_2_3   : ℚ
  h_0_2   : ℚ
  h_0_3   : ℚ
  fwd     : ℕ → ℚ
  bwd     : ℕ → ℚ
  eq_start    : 3 * h_start = 3 + h_2_0 + h_3_0
  eq_2_0      : 2 * h_2_0 = 2 + h_3_2 + bwd 0
  eq_3_0      : 2 * h_3_0 = 2 + h_2_3 + fwd 0
  eq_3_2      : 2 * h_3_2 = 2 + h_0_3 + fwd 0
  eq_2_3      : 2 * h_2_3 = 2 + h_0_2 + bwd 0
  eq_0_2      : 2 * h_0_2 = 2 + h_3_0
  eq_0_3      : 2 * h_0_3 = 2 + h_2_0
  eq_fwd_step : ∀ k, k < L - 2 → fwd k = 1 + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 2 → bwd k = 1 + bwd (k + 1)
  eq_fwd_end  : 2 * fwd (L - 2) = 2 + h_0_2 + h_3_2
  eq_bwd_end  : 2 * bwd (L - 2) = 2 + h_0_3 + h_2_3

theorem g_leaf_fifo1_unique_q (L : ℕ) (hL : 4 ≤ L) (S : GLeafFIFO1SystemQ L) :
    S.h_start = (4 * (L : ℚ) + 11) / 3 := by
  have hfwd := chain_telescope_q S.fwd (L - 2) S.eq_fwd_step
  have hbwd := chain_telescope_q S.bwd (L - 2) S.eq_bwd_step
  have hcast : ((L - 2 : ℕ) : ℚ) = (L : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at hfwd hbwd
  have := S.eq_start; have := S.eq_2_0; have := S.eq_3_0; have := S.eq_3_2
  have := S.eq_2_3; have := S.eq_0_2; have := S.eq_0_3; have := S.eq_fwd_end; have := S.eq_bwd_end
  linarith

structure GLeafFIFO2SystemQ (L : ℕ) where
  h_start  : ℚ
  h_2_0    : ℚ
  h_3_0    : ℚ
  h_3_02   : ℚ
  h_2_03   : ℚ
  h_c2_03  : ℚ
  h_c2_23  : ℚ
  h_cLm_02 : ℚ
  h_cLm_32 : ℚ
  fwd      : ℕ → ℚ
  bwd      : ℕ → ℚ
  h_3_cLm2 : ℚ
  h_2_c23  : ℚ
  h_0_23   : ℚ
  h_0_32   : ℚ
  h_0_cLm2 : ℚ
  h_0_c23  : ℚ
  h_3_20   : ℚ
  h_2_30   : ℚ
  eq_start    : 3 * h_start = 3 + h_2_0 + h_3_0
  eq_2_0      : 2 * h_2_0 = 2 + h_3_02 + h_cLm_02
  eq_3_0      : 2 * h_3_0 = 2 + h_2_03 + h_c2_03
  eq_3_02     : h_3_02 = 1 + h_c2_23
  eq_2_03     : h_2_03 = 1 + h_cLm_32
  eq_c2_03    : h_c2_03 = 1 + fwd 0
  eq_c2_23    : h_c2_23 = 1 + fwd 0
  eq_cLm_02   : h_cLm_02 = 1 + bwd 0
  eq_cLm_32   : h_cLm_32 = 1 + bwd 0
  eq_fwd_step : ∀ k, k < L - 3 → fwd k = 1 + fwd (k + 1)
  eq_bwd_step : ∀ k, k < L - 3 → bwd k = 1 + bwd (k + 1)
  eq_fwd_end  : 2 * fwd (L - 3) = 2 + h_0_cLm2 + h_3_cLm2
  eq_bwd_end  : 2 * bwd (L - 3) = 2 + h_0_c23 + h_2_c23
  eq_3_cLm2   : 2 * h_3_cLm2 = 2 + h_0_23 + h_c2_23
  eq_2_c23    : 2 * h_2_c23 = 2 + h_0_32 + h_cLm_32
  eq_0_23     : h_0_23 = 1
  eq_0_32     : h_0_32 = 1
  eq_0_cLm2   : 2 * h_0_cLm2 = 2 + h_3_20
  eq_0_c23    : 2 * h_0_c23 = 2 + h_2_30
  eq_3_20     : h_3_20 = 1 + h_c2_03
  eq_2_30     : h_2_30 = 1 + h_cLm_02

theorem g_leaf_fifo2_unique_q (L : ℕ) (hL : 4 ≤ L) (S : GLeafFIFO2SystemQ L) :
    S.h_start = (4 * (L : ℚ) + 8) / 3 := by
  have hfwd := chain_telescope_q S.fwd (L - 3) S.eq_fwd_step
  have hbwd := chain_telescope_q S.bwd (L - 3) S.eq_bwd_step
  have hcast : ((L - 3 : ℕ) : ℚ) = (L : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at hfwd hbwd
  have := S.eq_start; have := S.eq_2_0; have := S.eq_3_0; have := S.eq_3_02
  have := S.eq_2_03; have := S.eq_c2_03; have := S.eq_c2_23; have := S.eq_cLm_02
  have := S.eq_cLm_32; have := S.eq_fwd_end; have := S.eq_bwd_end; have := S.eq_3_cLm2
  have := S.eq_2_c23; have := S.eq_0_23; have := S.eq_0_32; have := S.eq_0_cLm2
  have := S.eq_0_c23; have := S.eq_3_20; have := S.eq_2_30
  linarith

theorem g_leaf_negative_control_gap_q (L : ℕ) (hL : 4 ≤ L)
    (S1 : GLeafFIFO1SystemQ L) (S2 : GLeafFIFO2SystemQ L) :
    S2.h_start - S1.h_start = -1 := by
  have h1 := g_leaf_fifo1_unique_q L hL S1
  have h2 := g_leaf_fifo2_unique_q L hL S2
  linarith

#print axioms srw_g_tri_unique_q
#print axioms fifo1_g_tri_unique_q
#print axioms fifo2_g_tri_unique_q
#print axioms fifoK_g_tri_unique_q
#print axioms g_tri_paradox_gap_q
#print axioms g_tri_strict_hierarchy_q
#print axioms g_tri_5_n8_exact_q
#print axioms g_tri_exists_all_L_ge_4_q
#print axioms g_leaf_negative_control_gap_q

end G_tri_L_closed_form_mathlib
