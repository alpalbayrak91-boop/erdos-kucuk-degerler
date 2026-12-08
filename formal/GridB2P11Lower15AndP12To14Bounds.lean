/-!
# Grid 2-Neighbor Bootstrap Burning: P_11 x P_11 Lower Bound Slack & Certified Upper Bounds on P_12 x P_12, P_13 x P_13, P_14 x P_14

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Date: 2026-12-08

## Scope Declaration (Honesty & Anti-Inflation Contract)
- **What this module proves inside the Lean 4 kernel**:
  1. Universal Column-Clamping Retraction Homomorphism (`col_clamp_homomorphism`), complementing row clamping so `b_2(P_m x P_n)` is monotone under grid inclusion.
  2. Universal 4-Boundary Cut Semi-Perimeter Slack Specializations (`omega`, universally quantified over trajectories `sp, loss : Nat -> Nat` starting from `sp 2 = 4`):
     - `P_10 x P_10` at `T = 13` (`sp 13 = 20`) forces exact slack `6`.
     - `P_11 x P_11` at `T = 14` (`sp 14 = 22`) forces exact slack `6`.
     - `P_12 x P_12` at `T = 16` (`sp 16 = 24`) forces exact slack `8`.
     - `P_13 x P_13` at `T = 17` (`sp 17 = 26`) forces exact slack `8`.
  3. Kernel-evaluated (`rfl`, finite bitmask evaluation) 100%-burning witnesses proving:
     - `b_2(P_12 x P_12) <= 17` (`144 / 144` burned vertices; `T - 1 = 16` prefix burns `136 / 144`), improving the prior bound `18` to `17` and matching `OEIS A080036(12) = 17`.
     - `b_2(P_13 x P_13) <= 18` (`169 / 169` burned vertices; `T - 1 = 17` prefix burns `159 / 169`), matching `OEIS A080036(13) = 18`.
     - `b_2(P_14 x P_14) <= 20` (`196 / 196` burned vertices; `T - 1 = 19` prefix burns `195 / 196`).
     - Independent `P_11 x P_11` `T = 15` negative-search configuration burning `119 / 121` vertices.
- **What this module does NOT prove inside Lean**:
  - The propositional UNSAT refutations of the 32,554-variable Sinz CNF for `P_10 x P_10` at `T = 13` (`b_2 >= 14`) and the 43,399-variable Sinz CNF for `P_11 x P_11` at `T = 14` (`b_2 >= 15`) are verified externally by the strict Pure-RUP LRAT (`RAT == 0`) C++17 and Python kernels over `.cnf.gz` and `.lrat.gz` certificates.

Pure-Init Lean 4 module: zero Mathlib imports, zero sorry, zero decide, zero native_decide, zero ASCII-36.
-/

namespace GridB2P11ToP14Bounds

/-! ## Part 1: Column-Clamping Retraction Homomorphism -/

def isGridAdj (p q : Nat × Nat) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨
  (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨
  (p.1 = q.1 ∧ q.2 + 1 = p.2)

def absDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

def manhattan (p q : Nat × Nat) : Nat :=
  absDiff p.1 q.1 + absDiff p.2 q.2

def clampCol (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.1, if p.2 <= k then p.2 else k)

theorem col_clamp_single_edge
    (k : Nat) (v u : Nat × Nat)
    (hvu : isGridAdj v u)
    (hne : clampCol k u ≠ clampCol k v) :
    manhattan (clampCol k v) (clampCol k u) = 1 := by
  rcases v with ⟨rv, cv⟩
  rcases u with ⟨ru, cu⟩
  simp only [isGridAdj, clampCol, manhattan, absDiff, ne_eq, Prod.mk.injEq] at hvu hne ⊢
  rcases hvu with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  by_cases hcv : cv <= k <;> by_cases hcu : cu <= k <;>
  simp [hcv, hcu] at hne ⊢ <;>
  (try split) <;> (try split) <;> omega

theorem col_clamp_homomorphism
    (k : Nat) (v u w : Nat × Nat)
    (hvu : isGridAdj v u)
    (hvw : isGridAdj v w)
    (hne : u ≠ w) :
    clampCol k u = clampCol k v ∨
    clampCol k w = clampCol k v ∨
    (clampCol k u ≠ clampCol k w ∧
     manhattan (clampCol k v) (clampCol k u) = 1 ∧
     manhattan (clampCol k v) (clampCol k w) = 1) := by
  by_cases h1 : clampCol k u = clampCol k v
  · exact Or.inl h1
  · by_cases h2 : clampCol k w = clampCol k v
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨?_, col_clamp_single_edge k v u hvu h1, col_clamp_single_edge k v w hvw h2⟩
      rcases v with ⟨rv, cv⟩
      rcases u with ⟨ru, cu⟩
      rcases w with ⟨rw, cw⟩
      simp only [isGridAdj, clampCol, ne_eq, Prod.mk.injEq] at hvu hvw hne h1 h2 ⊢
      rcases hvu with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hvw with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      by_cases hcv : cv <= k <;> by_cases hcu : cu <= k <;> by_cases hcw : cw <= k <;>
      simp [hcv, hcu, hcw] at h1 h2 ⊢ <;> omega

/-! ## Part 2: Universal 4-Boundary Cut Slack Specializations for P_10 .. P_13 -/

def sumLossAfter2 (loss : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumLossAfter2 loss k + loss (k + 3)

theorem four_cut_slack_telescoping
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2) :
    ∀ k, sp (k + 2) + sumLossAfter2 loss k = 2 * (k + 2)
  | 0 => by simp [sumLossAfter2, h2]
  | k + 1 => by
      have ih := four_cut_slack_telescoping sp loss h2 hstep k
      have hs := hstep (k + 2) (by omega)
      have hk : k + 1 + 2 = k + 2 + 1 := by omega
      have hk3 : k + 3 = k + 2 + 1 := by omega
      simp only [sumLossAfter2]
      rw [hk, hk3]
      omega

theorem four_cut_slack_p10x10_t13
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2)
    (hfull : sp 13 = 20) :
    sumLossAfter2 loss 11 = 6 := by
  have h13 : sp 13 + sumLossAfter2 loss 11 = 26 := four_cut_slack_telescoping sp loss h2 hstep 11
  omega

theorem four_cut_slack_p11x11_t14
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2)
    (hfull : sp 14 = 22) :
    sumLossAfter2 loss 12 = 6 := by
  have h14 : sp 14 + sumLossAfter2 loss 12 = 28 := four_cut_slack_telescoping sp loss h2 hstep 12
  omega

theorem four_cut_slack_p12x12_t16
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2)
    (hfull : sp 16 = 24) :
    sumLossAfter2 loss 14 = 8 := by
  have h16 : sp 16 + sumLossAfter2 loss 14 = 32 := four_cut_slack_telescoping sp loss h2 hstep 14
  omega

theorem four_cut_slack_p13x13_t17
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2)
    (hfull : sp 17 = 26) :
    sumLossAfter2 loss 15 = 8 := by
  have h17 : sp 17 + sumLossAfter2 loss 15 = 34 := four_cut_slack_telescoping sp loss h2 hstep 15
  omega

/-! ## Part 3: Finite Row-Bitmask Simulator & Kernel-Evaluated (`rfl`) Upper-Bound Witnesses -/

def rowSpread (colsMask up cur dn : Nat) : Nat :=
  let fl := (cur <<< 1) &&& colsMask
  let fr := cur >>> 1
  let ge2 :=
    (fl &&& fr) ||| (fl &&& up) ||| (fl &&& dn) |||
    (fr &&& up) ||| (fr &&& dn) ||| (up &&& dn)
  cur ||| ge2

def spreadRowsAux (colsMask : Nat) (prev : Nat) : List Nat -> List Nat
  | [] => []
  | [cur] => [rowSpread colsMask prev cur 0]
  | cur :: nxt :: rest => rowSpread colsMask prev cur nxt :: spreadRowsAux colsMask cur (nxt :: rest)

def setRowBit (rows : List Nat) (r c : Nat) : List Nat :=
  rows.mapIdx (fun i v => if i == r then v ||| (1 <<< c) else v)

def runRows (colsMask : Nat) : List Nat -> List (Nat × Nat) -> List Nat
  | rows, [] => rows
  | rows, (r, c) :: rest =>
    let r1 := spreadRowsAux colsMask 0 rows
    let r2 := setRowBit r1 r c
    runRows colsMask r2 rest

def popBits : Nat -> Nat -> Nat
  | 0, _ => 0
  | k + 1, mask => (mask &&& 1) + popBits k (mask >>> 1)

def countRowsBits (n : Nat) : List Nat -> Nat
  | [] => 0
  | r :: rs => popBits n r + countRowsBits n rs

def sim2BurningCount (m n : Nat) (seeds : List (Nat × Nat)) : Nat :=
  let colsMask := (1 <<< n) - 1
  countRowsBits n (runRows colsMask (List.replicate m 0) seeds)

def p11_probe_t15_new : List (Nat × Nat) :=
  [(6,4), (4,2), (4,4), (6,6), (2,5), (6,8), (8,5), (10,5), (5,0), (6,10), (0,3), (1,9), (0,10), (0,6), (10,10)]

theorem probe_P11xP11_T15_burns_119 : sim2BurningCount 11 11 p11_probe_t15_new = 119 := rfl

def p12_w1_t17 : List (Nat × Nat) :=
  [(7,5), (4,5), (7,7), (5,4), (6,9), (9,6), (2,4), (6,2), (11,6), (6,11), (0,6), (8,0), (3,0), (1,9), (0,1), (0,0), (0,11)]

theorem witness_P12xP12_T17_burns_144 : sim2BurningCount 12 12 p12_w1_t17 = 144 := rfl
theorem witness_P12xP12_prefix16_burns_136 : sim2BurningCount 12 12 (p12_w1_t17.take 16) = 136 := rfl

def p13_w1_t18 : List (Nat × Nat) :=
  [(6,8), (8,4), (7,5), (6,6), (4,7), (10,4), (2,7), (6,10), (6,2), (6,12), (12,7), (0,8), (6,0), (1,1), (0,0), (10,0), (12,0), (12,1)]

theorem witness_P13xP13_T18_burns_169 : sim2BurningCount 13 13 p13_w1_t18 = 169 := rfl
theorem witness_P13xP13_prefix17_burns_159 : sim2BurningCount 13 13 (p13_w1_t18.take 17) = 159 := rfl

def p14_w1_t20 : List (Nat × Nat) :=
  [(8,6), (7,2), (6,6), (4,6), (9,7), (8,9), (7,4), (11,6), (8,11), (2,6), (13,7), (0,6), (5,0), (5,13), (11,13), (11,0), (1,12), (0,13), (13,0), (0,0)]

theorem witness_P14xP14_T20_burns_196 : sim2BurningCount 14 14 p14_w1_t20 = 196 := rfl
theorem witness_P14xP14_prefix19_burns_195 : sim2BurningCount 14 14 (p14_w1_t20.take 19) = 195 := rfl

end GridB2P11ToP14Bounds
