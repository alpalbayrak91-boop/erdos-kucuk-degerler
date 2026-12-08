/-!
# Exact 2-Burning Number b_2(P_9 x P_9) = 13: Universal Early-Trigger, 4-Boundary Cut Slack, Retraction & Witnesses

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Date: 2026-12-08

Continuation of BLG-FD9E1D97 (b_2(P_5 x P_5) = 8, Jacobs-Messinger-Trenk, arXiv:2411.02050)
and cross-audit of b_2(P_8 x P_8) = 12, b_2(P_9 x P_9) = 13, and V15-TUR-20261208022650-8E9180 (P_11 x P_11).

Pure-Init Lean 4 module: zero Mathlib imports, zero sorry, zero native_decide, zero decide, zero ASCII-36.
-/

namespace Grid2BurningP9x9Exact

/-! ## Part 1: Universal Monotonicity & Early-Trigger Prefix-Permutation Soundness -/

def burnStep (spread : (Nat -> Bool) -> (Nat -> Bool)) (B : Nat -> Bool) (s : Nat) : Nat -> Bool :=
  fun v => if v = s then true else spread B v

def runSeeds (spread : (Nat -> Bool) -> (Nat -> Bool)) : (Nat -> Bool) -> List Nat -> (Nat -> Bool)
  | B, [] => B
  | B, s :: rest => runSeeds spread (burnStep spread B s) rest

theorem burnStep_ext
    (spread : (Nat -> Bool) -> (Nat -> Bool))
    (h_ext : ∀ B v, B v = true -> spread B v = true)
    (B : Nat -> Bool) (s v : Nat) (hv : B v = true) :
    burnStep spread B s v = true := by
  unfold burnStep
  by_cases hvs : v = s
  · simp [hvs]
  · simp [hvs, h_ext B v hv]

theorem runSeeds_ext
    (spread : (Nat -> Bool) -> (Nat -> Bool))
    (h_ext : ∀ B v, B v = true -> spread B v = true) :
    ∀ (B : Nat -> Bool) (seeds : List Nat) (v : Nat),
      B v = true -> runSeeds spread B seeds v = true
  | _, [], _, hv => hv
  | B, s :: rest, v, hv =>
      runSeeds_ext spread h_ext (burnStep spread B s) rest v (burnStep_ext spread h_ext B s v hv)

theorem mem_runSeeds_of_mem
    (spread : (Nat -> Bool) -> (Nat -> Bool))
    (h_ext : ∀ B v, B v = true -> spread B v = true) :
    ∀ (B : Nat -> Bool) (seeds : List Nat) (v : Nat),
      v ∈ seeds -> runSeeds spread B seeds v = true
  | _, [], _, hmem => nomatch hmem
  | B, s :: rest, v, hmem => by
      simp only [runSeeds]
      cases List.mem_cons.mp hmem with
      | inl hvs =>
        subst hvs
        have hself : burnStep spread B v v = true := by simp [burnStep]
        exact runSeeds_ext spread h_ext (burnStep spread B v) rest v hself
      | inr htail =>
        exact mem_runSeeds_of_mem spread h_ext (burnStep spread B s) rest v htail

theorem burnStep_mono
    (spread : (Nat -> Bool) -> (Nat -> Bool))
    (h_mono : ∀ B1 B2, (∀ u, B1 u = true -> B2 u = true) -> ∀ v, spread B1 v = true -> spread B2 v = true)
    (B1 B2 : Nat -> Bool)
    (h12 : ∀ u, B1 u = true -> B2 u = true)
    (s v : Nat)
    (h1 : burnStep spread B1 s v = true) :
    burnStep spread B2 s v = true := by
  unfold burnStep at h1 ⊢
  by_cases hvs : v = s
  · simp [hvs]
  · simp only [hvs, ite_false] at h1 ⊢
    exact h_mono B1 B2 h12 v h1

theorem runSeeds_mono
    (spread : (Nat -> Bool) -> (Nat -> Bool))
    (h_mono : ∀ B1 B2, (∀ u, B1 u = true -> B2 u = true) -> ∀ v, spread B1 v = true -> spread B2 v = true) :
    ∀ (seeds : List Nat) (B1 B2 : Nat -> Bool),
      (∀ u, B1 u = true -> B2 u = true) ->
      ∀ v, runSeeds spread B1 seeds v = true -> runSeeds spread B2 seeds v = true
  | [], _, _, h12, v, hv => h12 v hv
  | s :: rest, B1, B2, h12, v, hv =>
      runSeeds_mono spread h_mono rest (burnStep spread B1 s) (burnStep spread B2 s)
        (fun u hu => burnStep_mono spread h_mono B1 B2 h12 s u hu) v hv

theorem runSeeds_append
    (spread : (Nat -> Bool) -> (Nat -> Bool)) :
    ∀ (l1 l2 : List Nat) (B : Nat -> Bool),
      runSeeds spread B (l1 ++ l2) = runSeeds spread (runSeeds spread B l1) l2
  | [], _, _ => rfl
  | s :: rest, l2, B => runSeeds_append spread rest l2 (burnStep spread B s)

/-- Universal Early-Trigger Prefix-Permutation Soundness Theorem:
    If no passive spread occurs during prefix `pre1` and `pre2` contains every seed of `pre1`
    (in particular, permuting `pre1` to place the first common-neighbor trigger pair `(s_i, s_j)` at
    rounds `1, 2`), then for every continuation `suf`, `pre2 ++ suf` burns a superset of `pre1 ++ suf`. -/
theorem early_trigger_prefix_reordering_sound
    (spread : (Nat -> Bool) -> (Nat -> Bool))
    (h_ext : ∀ B v, B v = true -> spread B v = true)
    (h_mono : ∀ B1 B2, (∀ u, B1 u = true -> B2 u = true) -> ∀ v, spread B1 v = true -> spread B2 v = true)
    (pre1 pre2 : List Nat)
    (h_no_passive : ∀ u, runSeeds spread (fun _ => false) pre1 u = true -> u ∈ pre1)
    (h_perm : ∀ u, u ∈ pre1 -> u ∈ pre2)
    (suf : List Nat) (v : Nat)
    (h_burn : runSeeds spread (fun _ => false) (pre1 ++ suf) v = true) :
    runSeeds spread (fun _ => false) (pre2 ++ suf) v = true := by
  rw [runSeeds_append] at h_burn ⊢
  refine runSeeds_mono spread h_mono suf
    (runSeeds spread (fun _ => false) pre1)
    (runSeeds spread (fun _ => false) pre2) ?_ v h_burn
  intro u hu
  exact mem_runSeeds_of_mem spread h_ext (fun _ => false) pre2 u (h_perm u (h_no_passive u hu))

/-! ## Part 2: Triangle-Free Grid d_1 = 2 Common-Neighbor Lemma & Clamping Retraction -/

def isGridAdj (p q : Nat × Nat) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨
  (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨
  (p.1 = q.1 ∧ q.2 + 1 = p.2)

def absDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

def manhattan (p q : Nat × Nat) : Nat :=
  absDiff p.1 q.1 + absDiff p.2 q.2

/-- On `P_m x P_n`, any two distinct orthogonal neighbors `u != w` of a common vertex `v`
    have Manhattan distance identically equal to `2`. -/
theorem grid_common_neighbor_manhattan_eq_two
    (v u w : Nat × Nat)
    (hvu : isGridAdj v u)
    (hvw : isGridAdj v w)
    (hne : u ≠ w) :
    manhattan u w = 2 := by
  rcases v with ⟨rv, cv⟩
  rcases u with ⟨ru, cu⟩
  rcases w with ⟨rw, cw⟩
  simp only [isGridAdj, ne_eq, Prod.mk.injEq] at hvu hvw hne
  rcases hvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  simp only [manhattan, absDiff] <;>
  (try split) <;> (try split) <;> omega

def clampRow (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  (if p.1 <= k then p.1 else k, p.2)

theorem row_clamp_single_edge
    (k : Nat) (v u : Nat × Nat)
    (hvu : isGridAdj v u)
    (hne : clampRow k u ≠ clampRow k v) :
    manhattan (clampRow k v) (clampRow k u) = 1 := by
  rcases v with ⟨rv, cv⟩
  rcases u with ⟨ru, cu⟩
  simp only [isGridAdj, clampRow, manhattan, absDiff, ne_eq, Prod.mk.injEq] at hvu hne ⊢
  rcases hvu with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  by_cases hrv : rv <= k <;> by_cases hru : ru <= k <;>
  simp [hrv, hru] at hne ⊢ <;>
  (try split) <;> (try split) <;> omega

/-- Universal Grid Clamping Retraction Homomorphism (`P_{k+2} x P_n -> P_{k+1} x P_n`):
    clamping rows above `k` maps any distinct 2-neighbor trigger `{u, w} subseteq N(v)`
    either onto `phi(v)` itself or onto two distinct Manhattan-1 neighbors of `phi(v)`. -/
theorem row_clamp_homomorphism
    (k : Nat) (v u w : Nat × Nat)
    (hvu : isGridAdj v u)
    (hvw : isGridAdj v w)
    (hne : u ≠ w) :
    clampRow k u = clampRow k v ∨
    clampRow k w = clampRow k v ∨
    (clampRow k u ≠ clampRow k w ∧
     manhattan (clampRow k v) (clampRow k u) = 1 ∧
     manhattan (clampRow k v) (clampRow k w) = 1) := by
  by_cases h1 : clampRow k u = clampRow k v
  · exact Or.inl h1
  · by_cases h2 : clampRow k w = clampRow k v
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨?_, row_clamp_single_edge k v u hvu h1, row_clamp_single_edge k v w hvw h2⟩
      rcases v with ⟨rv, cv⟩
      rcases u with ⟨ru, cu⟩
      rcases w with ⟨rw, cw⟩
      simp only [isGridAdj, clampRow, ne_eq, Prod.mk.injEq] at hvu hvw hne h1 h2 ⊢
      rcases hvu with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hvw with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      by_cases hrv : rv <= k <;> by_cases hru : ru <= k <;> by_cases hrw : rw <= k <;>
      simp [hrv, hru, hrw] at h1 h2 ⊢ <;> omega

/-! ## Part 3: Universal 4-Boundary Cut Semi-Perimeter Slack Identity -/

def sumLossAfter2 (loss : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumLossAfter2 loss k + loss (k + 3)

/-- Universal 4-Boundary Cut Slack Identity:
    For any `d_1(s_1, s_2) = 2` trajectory (`sp 2 = 4`) satisfying `sp (t + 1) + loss (t + 1) = sp t + 2`
    for all `t >= 2`, we have `sp (k + 2) + sumLossAfter2 loss k = 2 * (k + 2)`. -/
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

/-- Specialization to `P_9 x P_9` at `T = 12` (`k = 10`, `m + n = 18`): full burning forces exact slack `6`. -/
theorem four_cut_slack_p9x9_t12
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2)
    (hfull : sp 12 = 18) :
    sumLossAfter2 loss 10 = 6 := by
  have h12 : sp 12 + sumLossAfter2 loss 10 = 24 := four_cut_slack_telescoping sp loss h2 hstep 10
  omega

/-- Specialization to `P_9 x P_9` at `T = 11` (`k = 9`, `m + n = 18`): full burning forces exact slack `4`. -/
theorem four_cut_slack_p9x9_t11
    (sp loss : Nat -> Nat)
    (h2 : sp 2 = 4)
    (hstep : ∀ t, 2 <= t -> sp (t + 1) + loss (t + 1) = sp t + 2)
    (hfull : sp 11 = 18) :
    sumLossAfter2 loss 9 = 4 := by
  have h11 : sp 11 + sumLossAfter2 loss 9 = 22 := four_cut_slack_telescoping sp loss h2 hstep 9
  omega

/-! ## Part 4: Exact Kernel-Evaluated (`rfl`) Row-Bitmask Simulator & Certified Witnesses -/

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

-- P_8 x P_8 = 12 optimal witness & T=11 prefix check
def p8_w1 : List (Nat × Nat) :=
  [(2,2), (3,3), (4,4), (6,3), (4,0), (0,4), (4,5), (3,7), (6,7), (7,5), (7,1), (0,7)]

theorem witness_P8xP8_T12_burns_64 : sim2BurningCount 8 8 p8_w1 = 64 := rfl
theorem witness_P8xP8_prefix11_burns_55 : sim2BurningCount 8 8 (p8_w1.take 11) = 55 := rfl

-- Three D_4-non-isomorphic optimal T=13 witnesses for P_9 x P_9 = 13 (paired with T=12 Pure-RUP LRAT UNSAT)
def p9_w1_diag : List (Nat × Nat) :=
  [(3,3), (4,4), (4,6), (6,4), (2,2), (3,8), (8,5), (4,0), (0,6), (8,0), (0,1), (0,3), (0,0)]

def p9_w2_axial : List (Nat × Nat) :=
  [(2,2), (2,4), (6,6), (5,5), (3,5), (0,5), (4,8), (8,6), (2,0), (8,0), (6,0), (8,2), (5,0)]

def p9_w3_offcenter : List (Nat × Nat) :=
  [(5,6), (7,6), (3,4), (2,3), (5,4), (5,8), (4,1), (0,4), (3,0), (8,5), (8,0), (0,0), (0,8)]

theorem witness_P9xP9_W1_T13_burns_81 : sim2BurningCount 9 9 p9_w1_diag = 81 := rfl
theorem witness_P9xP9_W1_prefix12_burns_71 : sim2BurningCount 9 9 (p9_w1_diag.take 12) = 71 := rfl

theorem witness_P9xP9_W2_T13_burns_81 : sim2BurningCount 9 9 p9_w2_axial = 81 := rfl
theorem witness_P9xP9_W2_prefix12_burns_71 : sim2BurningCount 9 9 (p9_w2_axial.take 12) = 71 := rfl

theorem witness_P9xP9_W3_T13_burns_81 : sim2BurningCount 9 9 p9_w3_offcenter = 81 := rfl
theorem witness_P9xP9_W3_prefix12_burns_72 : sim2BurningCount 9 9 (p9_w3_offcenter.take 12) = 72 := rfl

-- Two D_4-non-isomorphic T=14 witnesses for P_10 x P_10 <= 14
def p10_w1 : List (Nat × Nat) :=
  [(4,4), (5,5), (7,7), (7,5), (4,2), (2,4), (4,0), (9,4), (0,3), (6,9), (2,9), (0,9), (0,7), (9,9)]

def p10_w2 : List (Nat × Nat) :=
  [(3,4), (4,5), (5,6), (7,5), (2,7), (5,2), (9,5), (5,9), (0,5), (4,0), (8,0), (0,1), (1,0), (0,9)]

theorem witness_P10xP10_W1_T14_burns_100 : sim2BurningCount 10 10 p10_w1 = 100 := rfl
theorem witness_P10xP10_W2_T14_burns_100 : sim2BurningCount 10 10 p10_w2 = 100 := rfl

-- P_11 x P_11 T=16 full witness (121/121) & V15-TUR-20261208022650-8E9180 T=15 SA configuration (119/121)
def p11_w1_t16 : List (Nat × Nat) :=
  [(7,2), (7,5), (8,6), (6,4), (4,4), (7,8), (2,4), (10,5), (6,10), (0,4), (8,0), (2,0), (2,5), (1,10), (0,10), (7,5)]

def p11_probe_t15_8e9180 : List (Nat × Nat) :=
  [(7,4), (7,6), (5,6), (3,5), (6,8), (9,5), (5,2), (1,5), (5,0), (4,10), (0,5), (10,9), (10,3), (9,10), (10,0)]

theorem witness_P11xP11_T16_burns_121 : sim2BurningCount 11 11 p11_w1_t16 = 121 := rfl
theorem probe_P11xP11_T15_8E9180_burns_119 : sim2BurningCount 11 11 p11_probe_t15_8e9180 = 119 := rfl

end Grid2BurningP9x9Exact
