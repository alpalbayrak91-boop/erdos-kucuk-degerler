/-
  Erdos 585: Bipartite Hub Phase Transition, Missing-Pair Obstruction,
  and Universal Refutation of K_2 v C_k (k >= 5).
  Package: FLEX-202612120515-387E05 (KONU-10-DISIPLINLERARASI-BILIM)
  Pure-Init Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms).
-/

namespace Erdos585BipartiteHubPhase

theorem k2_join_cycle_no_4reg_universal
    (k s u eC eHC eH : Nat)
    (hk : k ≥ 5) (hu : u ≤ 2) (hmin : s + u ≥ 5)
    (hdegC : 2 * eC + eHC = 4 * s) (hdegU : 2 * eH + eHC = 4 * u)
    (heC_le : eC ≤ s) (hforest : 1 ≤ s → s < k → eC + 1 ≤ s)
    (hcross : eHC ≤ u * s) : False := by
  by_cases hs : s ≥ 5
  · omega
  · have hs_lt : s < k := by omega
    have hs_pos : 1 ≤ s := by omega
    have hf : eC + 1 ≤ s := hforest hs_pos hs_lt
    have hcross2 : eHC ≤ 2 * s := by
      calc eHC ≤ u * s := hcross
        _ ≤ 2 * s := Nat.mul_le_mul_right s hu
    omega

private theorem mul_pred_le_linear (n m : Nat) (h : n ≤ m) :
    n * (n - 1) ≤ (m - 1) * n := by
  have h1 : n - 1 ≤ m - 1 := by omega
  calc n * (n - 1) = (n - 1) * n := Nat.mul_comm n (n - 1)
    _ ≤ (m - 1) * n := Nat.mul_le_mul_right n h1

private theorem pair_sum_ge_linear
    (n eAB eU d4 d3 d2 d1 d0 : Nat)
    (hsum : d4 + d3 + d2 + d1 + d0 = n)
    (he : 4 * d4 + 3 * d3 + 2 * d2 + d1 = eAB)
    (hU : eAB + eU = 4 * n) :
    6 * n ≤ (6 * d4 + 3 * d3 + d2) + 3 * eU := by
  omega

private theorem descent_le10_to_sum4
    (a b eAB eAU eBU : Nat)
    (ha10 : a ≤ 10) (hb10 : b ≤ 10)
    (hAU : eAB + eAU = 4 * a) (hBU : eAB + eBU = 4 * b)
    (hU8 : eAU + eBU ≤ 8)
    (hP2 : 12 * b ≤ a * (a - 1) + 6 * eBU)
    (hD2 : 12 * a ≤ b * (b - 1) + 6 * eAU) :
    a + b ≤ 4 := by
  have step : ∀ m : Nat, m ≥ 3 → m ≤ 12 → a ≤ m → b ≤ m → (13 - m) * (a + b) ≤ 48 := by
    intro m hm hm12 ha hb
    have h1 : 12 * b ≤ (m - 1) * a + 6 * eBU :=
      Nat.le_trans hP2 (Nat.add_le_add_right (mul_pred_le_linear a m ha) _)
    have h2 : 12 * a ≤ (m - 1) * b + 6 * eAU :=
      Nat.le_trans hD2 (Nat.add_le_add_right (mul_pred_le_linear b m hb) _)
    have hadd : 12 * (a + b) ≤ (m - 1) * (a + b) + 6 * (eAU + eBU) := by
      have : (m - 1) * a + (m - 1) * b = (m - 1) * (a + b) := (Nat.mul_add (m - 1) a b).symm
      omega
    have h13 : (13 - m) * (a + b) + (m - 1) * (a + b) = 12 * (a + b) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have s10 := step 10 (by omega) (by omega) ha10 hb10
  have ha9 : a ≤ 9 := by omega
  have hb9 : b ≤ 9 := by omega
  have s9 := step 9 (by omega) (by omega) ha9 hb9
  have ha7 : a ≤ 7 := by omega
  have hb7 : b ≤ 7 := by omega
  have s7 := step 7 (by omega) (by omega) ha7 hb7
  have ha5 : a ≤ 5 := by omega
  have hb5 : b ≤ 5 := by omega
  have s5 := step 5 (by omega) (by omega) ha5 hb5
  have ha4 : a ≤ 4 := by omega
  have hb4 : b ≤ 4 := by omega
  have s4 := step 4 (by omega) (by omega) ha4 hb4
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  have s3 := step 3 (by omega) (by omega) ha3 hb3
  omega

private theorem small_sum4_forces_2_2
    (a b eAB eAU eBU : Nat)
    (hsum_ge : a + b ≥ 3) (hsum_le : a + b ≤ 4)
    (hSimple : eAB ≤ a * b)
    (hAU : eAB + eAU = 4 * a) (hBU : eAB + eBU = 4 * b)
    (hAU2 : eAU ≤ 2 * a) (hBU2 : eBU ≤ 2 * b) :
    a = 2 ∧ b = 2 := by
  have hA : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hB : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hA with rfl | rfl | rfl | rfl <;>
  rcases hB with rfl | rfl | rfl | rfl <;>
  omega

theorem k1_join_bipartite_deg4_min25
    (u a b eAB eAU eBU : Nat)
    (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : Nat)
    (hu : u ≤ 1) (hmin : a + b + u ≥ 5)
    (ha_sum : a4 + a3 + a2 + a1 + a0 = a) (hb_sum : b4 + b3 + b2 + b1 + b0 = b)
    (heA : 4 * a4 + 3 * a3 + 2 * a2 + a1 = eAB) (heB : 4 * b4 + 3 * b3 + 2 * b2 + b1 = eAB)
    (hAU : eAB + eAU = 4 * a) (hBU : eAB + eBU = 4 * b) (hU : eAU + eBU ≤ 4 * u)
    (hPrimal : 2 * (6 * b4 + 3 * b3 + b2) ≤ a * (a - 1))
    (hDual : 2 * (6 * a4 + 3 * a3 + a2) ≤ b * (b - 1))
    (hMissingA : a ≥ 10 → 2 * (a * (a - 1) / 2 - (6 * b4 + 3 * b3 + b2)) ≥ a3 * (a - 10) + a2 * (a - 7)) :
    a + b ≥ 25 := by
  cases Nat.lt_or_ge (a + b) 25 with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have hPA : 6 * a ≤ (6 * a4 + 3 * a3 + a2) + 3 * eAU :=
      pair_sum_ge_linear a eAB eAU a4 a3 a2 a1 a0 ha_sum heA hAU
    have hPB : 6 * b ≤ (6 * b4 + 3 * b3 + b2) + 3 * eBU :=
      pair_sum_ge_linear b eAB eBU b4 b3 b2 b1 b0 hb_sum heB hBU
    have hP2 : 12 * b ≤ a * (a - 1) + 6 * eBU := by
      have : 12 * b ≤ 2 * (6 * b4 + 3 * b3 + b2) + 6 * eBU := by omega
      exact Nat.le_trans this (Nat.add_le_add_right hPrimal (6 * eBU))
    have hD2 : 12 * a ≤ b * (b - 1) + 6 * eAU := by
      have : 12 * a ≤ 2 * (6 * a4 + 3 * a3 + a2) + 6 * eAU := by omega
      exact Nat.le_trans this (Nat.add_le_add_right hDual (6 * eAU))
    by_cases h12 : a = 12 ∧ b = 12
    · rcases h12 with ⟨ha12, hb12⟩
      subst ha12; subst hb12
      have hM := hMissingA (by omega)
      omega
    · have ha_le12 : a ≤ 12 := by omega
      have hb_le12 : b ≤ 12 := by omega
      by_cases ha12 : a = 12
      · have hb11 : b ≤ 11 := by omega
        have hDlin : 12 * a ≤ 10 * b + 6 * eAU :=
          Nat.le_trans hD2 (Nat.add_le_add_right (mul_pred_le_linear b 11 hb11) _)
        omega
      · by_cases hb12 : b = 12
        · have ha11 : a ≤ 11 := by omega
          have hPlin : 12 * b ≤ 10 * a + 6 * eBU :=
            Nat.le_trans hP2 (Nat.add_le_add_right (mul_pred_le_linear a 11 ha11) _)
          omega
        · have ha11 : a ≤ 11 := by omega
          have hb11 : b ≤ 11 := by omega
          have hPlin : 12 * b ≤ 10 * a + 6 * eBU :=
            Nat.le_trans hP2 (Nat.add_le_add_right (mul_pred_le_linear a 11 ha11) _)
          have hDlin : 12 * a ≤ 10 * b + 6 * eAU :=
            Nat.le_trans hD2 (Nat.add_le_add_right (mul_pred_le_linear b 11 hb11) _)
          have ha7 : a ≤ 7 := by omega
          have hb7 : b ≤ 7 := by omega
          have hPlin2 : 12 * b ≤ 6 * a + 6 * eBU :=
            Nat.le_trans hP2 (Nat.add_le_add_right (mul_pred_le_linear a 7 ha7) _)
          have hDlin2 : 12 * a ≤ 6 * b + 6 * eAU :=
            Nat.le_trans hD2 (Nat.add_le_add_right (mul_pred_le_linear b 7 hb7) _)
          have ha3 : a ≤ 3 := by omega
          have hb3 : b ≤ 3 := by omega
          have hPlin3 : 12 * b ≤ 2 * a + 6 * eBU :=
            Nat.le_trans hP2 (Nat.add_le_add_right (mul_pred_le_linear a 3 ha3) _)
          have hDlin3 : 12 * a ≤ 2 * b + 6 * eAU :=
            Nat.le_trans hD2 (Nat.add_le_add_right (mul_pred_le_linear b 3 hb3) _)
          omega

theorem k2_join_bipartite_deg4_elim22
    (u eAB eAU eBU eU : Nat)
    (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : Nat)
    (hu : u ≤ 2)
    (ha_sum : a4 + a3 + a2 + a1 + a0 = 11) (hb_sum : b4 + b3 + b2 + b1 + b0 = 11)
    (heA : 4 * a4 + 3 * a3 + 2 * a2 + a1 = eAB) (heB : 4 * b4 + 3 * b3 + 2 * b2 + b1 = eAB)
    (hAU : eAB + eAU = 44) (hBU : eAB + eBU = 44) (hU : 2 * eU + eAU + eBU = 4 * u)
    (hPrimal : 6 * b4 + 3 * b3 + b2 ≤ 55)
    (hMissingA : 2 * (55 - (6 * b4 + 3 * b3 + b2)) ≥ a3 + 4 * a2 + 7 * a1 + 10 * a0) :
    False := by
  omega

theorem k2_join_bipartite_deg4_min23
    (u a b eAB eAU eBU eU : Nat)
    (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : Nat)
    (hu : u ≤ 2) (hmin : a + b + u ≥ 5)
    (hSimple : eAB ≤ a * b) (hAU_le : eAU ≤ u * a) (hBU_le : eBU ≤ u * b)
    (ha_sum : a4 + a3 + a2 + a1 + a0 = a) (hb_sum : b4 + b3 + b2 + b1 + b0 = b)
    (heA : 4 * a4 + 3 * a3 + 2 * a2 + a1 = eAB) (heB : 4 * b4 + 3 * b3 + 2 * b2 + b1 = eAB)
    (hAU : eAB + eAU = 4 * a) (hBU : eAB + eBU = 4 * b) (hU : 2 * eU + eAU + eBU = 4 * u)
    (hPrimal : 2 * (6 * b4 + 3 * b3 + b2) ≤ a * (a - 1))
    (hDual : 2 * (6 * a4 + 3 * a3 + a2) ≤ b * (b - 1))
    (hMissingA : a ≥ 10 → 2 * (a * (a - 1) / 2 - (6 * b4 + 3 * b3 + b2)) ≥
        a3 * (a - 10) + a2 * (a - 7) + a1 * (a - 4) + a0 * (a - 1)) :
    a + b ≥ 23 := by
  cases Nat.lt_or_ge (a + b) 23 with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have hPA : 6 * a ≤ (6 * a4 + 3 * a3 + a2) + 3 * eAU :=
      pair_sum_ge_linear a eAB eAU a4 a3 a2 a1 a0 ha_sum heA hAU
    have hPB : 6 * b ≤ (6 * b4 + 3 * b3 + b2) + 3 * eBU :=
      pair_sum_ge_linear b eAB eBU b4 b3 b2 b1 b0 hb_sum heB hBU
    have hP2 : 12 * b ≤ a * (a - 1) + 6 * eBU := by
      have : 12 * b ≤ 2 * (6 * b4 + 3 * b3 + b2) + 6 * eBU := by omega
      exact Nat.le_trans this (Nat.add_le_add_right hPrimal (6 * eBU))
    have hD2 : 12 * a ≤ b * (b - 1) + 6 * eAU := by
      have : 12 * a ≤ 2 * (6 * a4 + 3 * a3 + a2) + 6 * eAU := by omega
      exact Nat.le_trans this (Nat.add_le_add_right hDual (6 * eAU))
    by_cases h11 : a = 11 ∧ b = 11
    · rcases h11 with ⟨ha11, hb11⟩
      subst ha11; subst hb11
      have hM := hMissingA (by omega)
      omega
    · by_cases ha11 : a ≥ 11
      · have hb10 : b ≤ 10 := by omega
        have hDlin : 12 * a ≤ 9 * b + 6 * eAU :=
          Nat.le_trans hD2 (Nat.add_le_add_right (mul_pred_le_linear b 10 hb10) _)
        omega
      · by_cases hb11 : b ≥ 11
        · have ha10 : a ≤ 10 := by omega
          have hPlin : 12 * b ≤ 9 * a + 6 * eBU :=
            Nat.le_trans hP2 (Nat.add_le_add_right (mul_pred_le_linear a 10 ha10) _)
          omega
        · have hsum4 : a + b ≤ 4 :=
            descent_le10_to_sum4 a b eAB eAU eBU (by omega) (by omega) hAU hBU (by omega) hP2 hD2
          have hAU2 : eAU ≤ 2 * a := Nat.le_trans hAU_le (Nat.mul_le_mul_right a hu)
          have hBU2 : eBU ≤ 2 * b := Nat.le_trans hBU_le (Nat.mul_le_mul_right b hu)
          have h22 := small_sum4_forces_2_2 a b eAB eAU eBU (by omega) hsum4 hSimple hAU hBU hAU2 hBU2
          rcases h22 with ⟨rfl, rfl⟩
          clear hP2 hD2 hMissingA hDual hSimple hAU_le hBU_le hsum4
          omega

def degOf {n : Nat} (adj : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => adj v u)

def adjK3K2 (i j : Fin 5) : Bool := i != j

theorem witness_u3_clique_K3_join_K2 :
    (∀ i : Fin 5, adjK3K2 i i = false) ∧
    (∀ i j : Fin 5, adjK3K2 i j = adjK3K2 j i) ∧
    (∀ i : Fin 5, degOf adjK3K2 i = 4) := by
  decide

def adjI3_2K2 (i j : Fin 7) : Bool :=
  let a := i.val
  let b := j.val
  if a == b then false
  else if a ≥ 4 && b ≥ 4 then false
  else if a ≥ 4 || b ≥ 4 then true
  else (a == 0 && b == 2) || (a == 2 && b == 0) || (a == 1 && b == 3) || (a == 3 && b == 1)

theorem witness_u3_indep_I3_join_2K2 :
    (∀ i : Fin 7, adjI3_2K2 i i = false) ∧
    (∀ i j : Fin 7, adjI3_2K2 i j = adjI3_2K2 j i) ∧
    (∀ i j : Fin 7, i.val ≥ 4 → j.val ≥ 4 → adjI3_2K2 i j = false) ∧
    (∀ i : Fin 7, degOf adjI3_2K2 i = 4) := by
  decide

def pgPts : Array (Nat × Nat × Nat) :=
  #[ (0,0,1), (0,1,0), (0,1,1), (0,1,2),
     (1,0,0), (1,0,1), (1,0,2), (1,1,0),
     (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2) ]

def pgInc (pIdx lIdx : Nat) : Bool :=
  let p := pgPts.getD pIdx (0,0,0)
  let l := pgPts.getD lIdx (0,0,0)
  (p.1 * l.1 + p.2.1 * l.2.1 + p.2.2 * l.2.2) % 3 == 0

def adjK1PG23Minus1Pt (i j : Fin 26) : Bool :=
  let a := i.val
  let b := j.val
  if a < 12 && 12 ≤ b && b < 25 then pgInc (a + 1) (b - 12)
  else if 12 ≤ a && a < 25 && b < 12 then pgInc (b + 1) (a - 12)
  else if a == 25 && 12 ≤ b && b < 25 then pgInc 0 (b - 12)
  else if 12 ≤ a && a < 25 && b == 25 then pgInc 0 (a - 12)
  else false

def isC4FreeH : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      if i.val < j.val then
        let common := (List.finRange 13).countP (fun l =>
          pgInc (i.val + 1) l.val && pgInc (j.val + 1) l.val)
        common ≤ 1
      else true

theorem witness_u1_d4_K1_join_PG23_minus_1pt :
    (∀ i : Fin 26, adjK1PG23Minus1Pt i i = false) ∧
    (∀ i j : Fin 26, adjK1PG23Minus1Pt i j = adjK1PG23Minus1Pt j i) ∧
    isC4FreeH = true ∧
    (∀ i : Fin 26, degOf adjK1PG23Minus1Pt i = 4) := by
  decide

#print axioms k2_join_cycle_no_4reg_universal
#print axioms k1_join_bipartite_deg4_min25
#print axioms k2_join_bipartite_deg4_elim22
#print axioms k2_join_bipartite_deg4_min23
#print axioms witness_u3_clique_K3_join_K2
#print axioms witness_u3_indep_I3_join_2K2
#print axioms witness_u1_d4_K1_join_PG23_minus_1pt

end Erdos585BipartiteHubPhase
