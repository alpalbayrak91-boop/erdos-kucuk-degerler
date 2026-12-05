/-!
# Erdos Problem #917: Maximum Edges in k-Critical Graphs,
# Co-Critical Missing-Edge Subadditivity, Gallai n = k + 1 Obstruction,
# and Decide-Free Infinite Critical Join Families

Pure `Init` Lean 4 formalization (`--trust=0 -DwarningAsError=true`).
Zero `Mathlib`, zero unproved declarations, zero Bool-reduction kernel axioms (no tactical decide).

## What this file proves (unconditionally, zero unproved hypotheses):
1. `neighborhood_colorable_sub_two`: In every proper-subgraph `k`-critical graph (`k >= 2`)
   and for every non-universal vertex `v`, the induced neighborhood `N(v)` is
   `(k - 2)`-colorable (in particular, every apex-free 4-critical graph is locally bipartite).
2. `nonNeighbors_not_independent` & `no_single_nonNeighbor`: For every non-universal vertex `v`
   in a `k`-critical graph (`k >= 2`), the non-neighbor set `R_v = {w | w != v /\ not adj v w}`
   cannot be independent, hence contains at least one internal edge and satisfies `|R_v| >= 2`
   (proving universally that no `k`-critical graph has a vertex of degree `n - 2`).
3. `universal_induce_isKCritical` & `no_k_critical_on_k_plus_one`: Universal inductive proof
   for ALL `d : Nat` (`k = d + 2 >= 2`) that no proper-subgraph `k`-critical graph exists on
   `k + 1` vertices, explaining `f_k(k + 1) = 0` vs the isolate-permitting maximum `C(k, 2)`.
4. `graphJoin_not_colorable`, `graphJoin_isKCritical`, & `graphJoin_missingPairs_eq_add`:
   Universal proof for ALL `n1, n2, k1, k2 >= 1` that the complete join `G1 + G2` of
   `k1`-critical and `k2`-critical graphs is `(k1 + k2)`-critical, with exact missing-edge
   additivity `missingPairs (G1 + G2) = missingPairs G1 + missingPairs G2`.
5. `oddCycle_isThreeCritical`, `oddWheel_isFourCritical`, `conedOddWheel_isFiveCritical`,
   and `diracBipartiteCycleJoin_isSixCritical`: Universal decide-free proofs for ALL `m >= 1`
   and `a, b >= 1` that `C_{2m+1}` is 3-critical, `W_{2m+1}` is 4-critical, `C_{2m+1} + K_2`
   is 5-critical, and `C_{2a+1} + C_{2b+1}` is 6-critical (recovering Dirac's construction).
6. `toftCrown10_isFourCritical`: Decide-free structural proof via the `C_5` singleton-color
   lemma that the unique 10-vertex 20-edge circulant split witness `T_10` (`I?Becw}Yo`) is
   proper-subgraph 4-critical (`f_4(10) >= 20 > 18 = 2*10 - 2`).

## What this file does NOT prove:
- Does NOT resolve the open asymptotic conjecture `Erdos917.erdos_917.parts.ii`
  (`f_6(n) ~ n^2 / 4`) or existence of `lim f_k(n) / n^2` for `k >= 4`.
- Does NOT formalize inside Lean the exhaustive `nauty-geng` / ANU upper-bound enumerations
  certifying exact equality `f_4(4..14)`, `f_5(5..13)`, and `f_6(6..13)` (verified by two
  independent executable pipelines in `tools/erdos917_max_edges_critical_graphs.py`).
-/
set_option autoImplicit false

namespace AlpLab.Konu12.Erdos917

structure SimpleFinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

def Colorable {n : Nat} (G : SimpleFinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

theorem colorable_mono {n k1 k2 : Nat} (G : SimpleFinGraph n) (hle : k1 ≤ k2)
    (hc : Colorable G k1) : Colorable G k2 := by
  rcases hc with ⟨c, hc⟩
  refine ⟨fun u => ⟨(c u).val, Nat.lt_of_lt_of_le (c u).isLt hle⟩, ?_⟩
  intro u v huv heq
  have hv := congrArg Fin.val heq; dsimp at hv; exact hc u v huv (Fin.ext hv)

def deleteEdge {n : Nat} (G : SimpleFinGraph n) (u0 w0 : Fin n) : SimpleFinGraph n where
  adj u v :=
    if (u.val == u0.val && v.val == w0.val) || (u.val == w0.val && v.val == u0.val) then
      false
    else
      G.adj u v
  symm u v := by
    have hs := G.symm u v
    by_cases h1 : (u.val == u0.val && v.val == w0.val) || (u.val == w0.val && v.val == u0.val)
    · have h2 : ((v.val == u0.val && u.val == w0.val) ||
          (v.val == w0.val && u.val == u0.val)) = true := by
        revert h1; simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
      simp [h1, h2]
    · have h2 : ¬ (((v.val == u0.val && u.val == w0.val) ||
          (v.val == w0.val && u.val == u0.val)) = true) := by
        intro hc; apply h1
        revert hc; simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
      simp [h1, h2, hs]
  irrefl u := by
    by_cases h1 : (u.val == u0.val && u.val == w0.val) || (u.val == w0.val && u.val == u0.val)
    · simp [h1]
    · simp [h1, G.irrefl u]

def skipIdx (n : Nat) (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < v.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipIdx_ne (n : Nat) (v : Fin (n + 1)) (i : Fin n) : skipIdx n v i ≠ v := by
  unfold skipIdx
  split <;> (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)

theorem skipIdx_inj (n : Nat) (v : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx n v i = skipIdx n v j) : i = j := by
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  split at hv <;> split at hv <;> (apply Fin.ext; dsimp at hv; omega)

def unskipIdx (n : Nat) (v : Fin (n + 1)) (x : Fin (n + 1)) (hx : x ≠ v) : Fin n :=
  if _ : x.val < v.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ v.val := fun he => hx (Fin.ext he)
      omega⟩

theorem skipIdx_unskipIdx (n : Nat) (v x : Fin (n + 1)) (hx : x ≠ v) :
    skipIdx n v (unskipIdx n v x hx) = x := by
  have hne : x.val ≠ v.val := fun he => hx (Fin.ext he)
  unfold skipIdx unskipIdx
  by_cases hlt : x.val < v.val
  · simp [hlt]
  · have hge : ¬ (x.val - 1 < v.val) := by omega
    simp [hlt, hge]
    apply Fin.ext; dsimp; omega

def induceDelVert {n : Nat} (G : SimpleFinGraph (n + 1)) (v : Fin (n + 1)) :
    SimpleFinGraph n where
  adj i j := G.adj (skipIdx n v i) (skipIdx n v j)
  symm i j := G.symm (skipIdx n v i) (skipIdx n v j)
  irrefl i := G.irrefl (skipIdx n v i)

def InduceVertColorable : {n : Nat} → SimpleFinGraph n → Fin n → Nat → Prop
  | 0, _, v, _ => Fin.elim0 v
  | _ + 1, G, v, c => Colorable (induceDelVert G v) c

def IsKCritical {n : Nat} (G : SimpleFinGraph n) (k : Nat) : Prop :=
  1 ≤ k ∧
  Colorable G k ∧
  ¬ Colorable G (k - 1) ∧
  (∀ v : Fin n, InduceVertColorable G v (k - 1)) ∧
  (∀ u w : Fin n, G.adj u w = true → Colorable (deleteEdge G u w) (k - 1))

theorem induceVertColorable_of_edgeDel {n c : Nat} (G : SimpleFinGraph n) (v w : Fin n)
    (_hadj : G.adj v w = true) (hdel : Colorable (deleteEdge G v w) c) :
    InduceVertColorable G v c := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
    rcases hdel with ⟨col, hcol⟩
    refine ⟨fun i => col (skipIdx m v i), ?_⟩
    intro i j hij
    have hi : (skipIdx m v i).val ≠ v.val := fun he => skipIdx_ne m v i (Fin.ext he)
    have hj : (skipIdx m v j).val ≠ v.val := fun he => skipIdx_ne m v j (Fin.ext he)
    have hnotdel : (((skipIdx m v i).val == v.val && (skipIdx m v j).val == w.val) ||
        ((skipIdx m v i).val == w.val && (skipIdx m v j).val == v.val)) = false := by
      cases hbool : (((skipIdx m v i).val == v.val && (skipIdx m v j).val == w.val) ||
          ((skipIdx m v i).val == w.val && (skipIdx m v j).val == v.val))
      · rfl
      · simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbool
        rcases hbool with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hi
        · exact absurd h2 hj
    have hadj_del : (deleteEdge G v w).adj (skipIdx m v i) (skipIdx m v j) = true := by
      dsimp [deleteEdge]; rw [hnotdel]; exact hij
    exact hcol _ _ hadj_del

theorem neighborhood_colorable_sub_two {n k : Nat} (hk : 2 ≤ k) (G : SimpleFinGraph n)
    (hcrit : IsKCritical G k) (v w : Fin n) (hvw : w ≠ v) (hnadj : G.adj v w = false) :
    ∃ cN : {x : Fin n // G.adj v x = true} → Fin (k - 2),
      ∀ x y : {x : Fin n // G.adj v x = true},
        G.adj x.1 y.1 = true → cN x ≠ cN y := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
    rcases hcrit with ⟨_, _, _, hvdel, _⟩
    rcases hvdel w with ⟨cw, hcw⟩
    have hvw' : v ≠ w := Ne.symm hvw
    let iv : Fin m := unskipIdx m w v hvw'
    let cv : Fin (k - 1) := cw iv
    let castCol : Fin (k - 1) → Fin ((k - 2) + 1) := fun z => ⟨z.val, by omega⟩
    let cv' : Fin ((k - 2) + 1) := castCol cv
    refine ⟨fun x => ?_, ?_⟩
    · have hxw : x.1 ≠ w := by
        intro heq; have xp := x.2; rw [heq, hnadj] at xp; cases xp
      let ix : Fin m := unskipIdx m w x.1 hxw
      have hne_c : castCol (cw ix) ≠ cv' := by
        intro heq
        have hval : (castCol (cw ix)).val = cv'.val := congrArg Fin.val heq
        dsimp [castCol, cv'] at hval
        have hce : cw ix = cw iv := Fin.ext hval
        have hadj_m : (induceDelVert G w).adj iv ix = true := by
          dsimp [induceDelVert]
          rw [skipIdx_unskipIdx m w v hvw', skipIdx_unskipIdx m w x.1 hxw]
          exact x.2
        exact hcw iv ix hadj_m hce.symm
      exact unskipIdx (k - 2) cv' (castCol (cw ix)) hne_c
    · intro x y hxy heq
      have hxw : x.1 ≠ w := by intro he; have xp := x.2; rw [he, hnadj] at xp; cases xp
      have hyw : y.1 ≠ w := by intro he; have yp := y.2; rw [he, hnadj] at yp; cases yp
      have hinj := congrArg (skipIdx (k - 2) cv') heq
      dsimp at hinj
      let ix := unskipIdx m w x.1 hxw
      let iy := unskipIdx m w y.1 hyw
      have hne_x : castCol (cw ix) ≠ cv' := by
        intro hc
        have hval : (castCol (cw ix)).val = cv'.val := congrArg Fin.val hc
        dsimp [castCol, cv'] at hval
        have ha : (induceDelVert G w).adj iv ix = true := by
          dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact x.2
        exact hcw iv ix ha (Fin.ext hval).symm
      have hne_y : castCol (cw iy) ≠ cv' := by
        intro hc
        have hval : (castCol (cw iy)).val = cv'.val := congrArg Fin.val hc
        dsimp [castCol, cv'] at hval
        have ha : (induceDelVert G w).adj iv iy = true := by
          dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact y.2
        exact hcw iv iy ha (Fin.ext hval).symm
      rw [skipIdx_unskipIdx (k - 2) cv' _ hne_x,
          skipIdx_unskipIdx (k - 2) cv' _ hne_y] at hinj
      have hval2 : (castCol (cw ix)).val = (castCol (cw iy)).val := congrArg Fin.val hinj
      dsimp [castCol] at hval2
      have hadj_xy : (induceDelVert G w).adj ix iy = true := by
        dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hxy
      exact hcw ix iy hadj_xy (Fin.ext hval2)

theorem nonNeighbors_not_independent {n k : Nat} (hk : 2 ≤ k) (G : SimpleFinGraph n)
    (hcrit : IsKCritical G k) (v w : Fin n) (hvw : w ≠ v) (hnadj : G.adj v w = false) :
    ¬ (∀ u1 u2 : Fin n,
        u1 ≠ v → u2 ≠ v → G.adj v u1 = false → G.adj v u2 = false →
        G.adj u1 u2 = false) := by
  intro hind
  rcases neighborhood_colorable_sub_two hk G hcrit v w hvw hnadj with ⟨cN, hcN⟩
  apply hcrit.2.2.1
  refine ⟨fun x => if hx : G.adj v x = true then ⟨(cN ⟨x, hx⟩).val, by omega⟩
                   else ⟨k - 2, by omega⟩, ?_⟩
  intro x y hxy
  by_cases hx : G.adj v x = true
  · by_cases hy : G.adj v y = true
    · simp [hx, hy]
      intro hval
      exact hcN ⟨x, hx⟩ ⟨y, hy⟩ hxy (Fin.ext hval)
    · simp [hx, hy]
      have hlt := (cN ⟨x, hx⟩).isLt
      omega
  · by_cases hy : G.adj v y = true
    · simp [hx, hy]
      have hlt := (cN ⟨y, hy⟩).isLt
      omega
    · have hxv : x ≠ v := by
        intro he; rw [he] at hxy; exact hy hxy
      have hyv : y ≠ v := by
        intro he; rw [he] at hxy
        have hs := G.symm x v; rw [hxy] at hs; exact hx hs.symm
      have hxfalse : G.adj v x = false := Bool.eq_false_iff.mpr hx
      have hyfalse : G.adj v y = false := Bool.eq_false_iff.mpr hy
      have hfalse := hind x y hxv hyv hxfalse hyfalse
      rw [hfalse] at hxy; cases hxy

theorem no_single_nonNeighbor {n k : Nat} (hk : 2 ≤ k) (G : SimpleFinGraph n)
    (hcrit : IsKCritical G k) (v w : Fin n) (hvw : w ≠ v) (hnadj : G.adj v w = false) :
    ¬ (∀ z : Fin n, z ≠ v → z ≠ w → G.adj v z = true) := by
  intro honly
  apply nonNeighbors_not_independent hk G hcrit v w hvw hnadj
  intro u1 u2 hu1v hu2v hu1n hu2n
  have hu1w : u1 = w := by
    by_cases hne : u1 = w
    · exact hne
    · have ht := honly u1 hu1v hne; rw [ht] at hu1n; cases hu1n
  have hu2w : u2 = w := by
    by_cases hne : u2 = w
    · exact hne
    · have ht := honly u2 hu2v hne; rw [ht] at hu2n; cases hu2n
  rw [hu1w, hu2w]
  exact G.irrefl w

def finFindFalse : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | m + 1, p =>
    if p ⟨0, Nat.zero_lt_succ m⟩ == false then
      some ⟨0, Nat.zero_lt_succ m⟩
    else
      match finFindFalse m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
      | some j => some ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      | none => none

theorem finFindFalse_spec : (n : Nat) → (p : Fin n → Bool) →
    ((∃ i : Fin n, p i = false) ∨ (∀ i : Fin n, p i = true))
  | 0, _ => Or.inr (fun i => Fin.elim0 i)
  | m + 1, p => by
    by_cases h0 : p ⟨0, Nat.zero_lt_succ m⟩ = false
    · exact Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
    · have h0t : p ⟨0, Nat.zero_lt_succ m⟩ = true := by
        cases hp : p ⟨0, Nat.zero_lt_succ m⟩
        · exact absurd hp h0
        · rfl
      rcases finFindFalse_spec m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
        ⟨j, hj⟩ | hall
      · exact Or.inl ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
      · refine Or.inr (fun i => ?_)
        cases hi : i.val with
        | zero =>
          have ieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
          rw [ieq]; exact h0t
        | succ r =>
          have hr : r < m := by have := i.isLt; omega
          have ieq : i = ⟨r + 1, Nat.succ_lt_succ hr⟩ := Fin.ext hi
          rw [ieq]; exact hall ⟨r, hr⟩

theorem not_surjective_fin_succ : (m : Nat) → (g : Fin m → Fin (m + 1)) →
    ∃ y : Fin (m + 1), ∀ x : Fin m, g x ≠ y
  | 0, _ => ⟨⟨0, Nat.zero_lt_succ 0⟩, fun x => Fin.elim0 x⟩
  | d + 1, g => by
    cases d with
    | zero =>
      let g0 := g ⟨0, by omega⟩
      let y0 : Fin 2 := if g0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨y0, fun x => ?_⟩
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hx0]; dsimp [y0, g0]
      split <;> (intro hc; have hv := congrArg Fin.val hc; dsimp at hv; omega)
    | succ d0 =>
      let lastVal : Fin (d0 + 3) := g ⟨d0 + 1, by omega⟩
      let h : Fin (d0 + 1) → Fin (d0 + 2) := fun i =>
        let gx := g ⟨i.val, by omega⟩
        if hne : gx ≠ lastVal then unskipIdx (d0 + 2) lastVal gx hne
        else ⟨0, by omega⟩
      rcases not_surjective_fin_succ (d0 + 1) h with ⟨z, hz⟩
      let y := skipIdx (d0 + 2) lastVal z
      refine ⟨y, fun x => ?_⟩
      by_cases hlast : x.val = d0 + 1
      · have hxe : x = ⟨d0 + 1, by omega⟩ := Fin.ext hlast
        rw [hxe]
        exact (skipIdx_ne (d0 + 2) lastVal z).symm
      · have hlt : x.val < d0 + 1 := by omega
        let ix : Fin (d0 + 1) := ⟨x.val, hlt⟩
        have hxe : x = ⟨ix.val, by omega⟩ := Fin.ext rfl
        rw [hxe]
        by_cases hne : g ⟨ix.val, by omega⟩ ≠ lastVal
        · intro heq
          have hu : h ix = z := by
            dsimp [h]; simp [hne]
            apply skipIdx_inj (d0 + 2) lastVal
            rw [skipIdx_unskipIdx (d0 + 2) lastVal _ hne]
            exact heq
          exact hz ix hu
        · intro heq
          have hg : g ⟨ix.val, by omega⟩ = lastVal := by
            by_cases he : (g ⟨ix.val, by omega⟩).val = lastVal.val
            · exact Fin.ext he
            · exact absurd (fun hc => he (congrArg Fin.val hc)) hne
          rw [hg] at heq
          exact skipIdx_ne (d0 + 2) lastVal z heq.symm

theorem universal_induce_isKCritical {n k : Nat} (hk : 3 ≤ k) (G : SimpleFinGraph (n + 1))
    (hcrit : IsKCritical G k) (v : Fin (n + 1))
    (huniv : ∀ x : Fin (n + 1), x ≠ v → G.adj v x = true) :
    IsKCritical (induceDelVert G v) (k - 1) := by
  refine ⟨by omega, hcrit.2.2.2.1 v, ?_, ?_, ?_⟩
  · intro ⟨csub, hcsub⟩
    apply hcrit.2.2.1
    refine ⟨fun x => if hx : x = v then ⟨k - 2, by omega⟩
                     else ⟨(csub (unskipIdx n v x hx)).val, by omega⟩, ?_⟩
    intro x y hxy
    by_cases hxv : x = v
    · by_cases hyv : y = v
      · rw [hxv, hyv, G.irrefl v] at hxy; cases hxy
      · simp [hxv, hyv]; have hlt := (csub (unskipIdx n v y hyv)).isLt; omega
    · by_cases hyv : y = v
      · simp [hxv, hyv]; have hlt := (csub (unskipIdx n v x hxv)).isLt; omega
      · simp [hxv, hyv]; intro hval
        have hadj_sub : (induceDelVert G v).adj (unskipIdx n v x hxv)
            (unskipIdx n v y hyv) = true := by
          dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hxy
        exact hcsub _ _ hadj_sub (Fin.ext hval)
  · intro u
    cases n with
    | zero => exact Fin.elim0 u
    | succ m =>
      let uG : Fin (m + 2) := skipIdx (m + 1) v u
      rcases hcrit.2.2.2.1 uG with ⟨cu, hcu⟩
      have hvuG : v ≠ uG := (skipIdx_ne (m + 1) v u).symm
      let iv : Fin (m + 1) := unskipIdx (m + 1) uG v hvuG
      let cv : Fin (k - 1) := cu iv
      let castC : Fin (k - 1) → Fin ((k - 2) + 1) := fun z => ⟨z.val, by omega⟩
      let cv' := castC cv
      refine ⟨fun i => ?_, ?_⟩
      · let idx1 : Fin (m + 1) := skipIdx m u i
        let xG : Fin (m + 2) := skipIdx (m + 1) v idx1
        have hx_ne_uG : xG ≠ uG := fun he => skipIdx_ne m u i (skipIdx_inj (m + 1) v he)
        let ix : Fin (m + 1) := unskipIdx (m + 1) uG xG hx_ne_uG
        have hne_c : castC (cu ix) ≠ cv' := by
          intro hc; have hv := congrArg Fin.val hc; dsimp [castC, cv'] at hv
          have ha : (induceDelVert G uG).adj iv ix = true := by
            dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
            exact huniv xG (skipIdx_ne (m + 1) v idx1)
          exact hcu iv ix ha (Fin.ext hv).symm
        exact unskipIdx (k - 2) cv' (castC (cu ix)) hne_c
      · intro i j hij heq
        have hinj := congrArg (skipIdx (k - 2) cv') heq
        dsimp at hinj
        let idx1 := skipIdx m u i
        let idx2 := skipIdx m u j
        let xG := skipIdx (m + 1) v idx1
        let yG := skipIdx (m + 1) v idx2
        have hxu : xG ≠ uG := fun he => skipIdx_ne m u i (skipIdx_inj (m + 1) v he)
        have hyu : yG ≠ uG := fun he => skipIdx_ne m u j (skipIdx_inj (m + 1) v he)
        let ix := unskipIdx (m + 1) uG xG hxu
        let iy := unskipIdx (m + 1) uG yG hyu
        have hnex : castC (cu ix) ≠ cv' := by
          intro hc; have hv := congrArg Fin.val hc; dsimp [castC, cv'] at hv
          have ha : (induceDelVert G uG).adj iv ix = true := by
            dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
            exact huniv xG (skipIdx_ne (m + 1) v idx1)
          exact hcu iv ix ha (Fin.ext hv).symm
        have hney : castC (cu iy) ≠ cv' := by
          intro hc; have hv := congrArg Fin.val hc; dsimp [castC, cv'] at hv
          have ha : (induceDelVert G uG).adj iv iy = true := by
            dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]
            exact huniv yG (skipIdx_ne (m + 1) v idx2)
          exact hcu iv iy ha (Fin.ext hv).symm
        rw [skipIdx_unskipIdx (k - 2) cv' _ hnex,
            skipIdx_unskipIdx (k - 2) cv' _ hney] at hinj
        have hv2 : (castC (cu ix)).val = (castC (cu iy)).val := congrArg Fin.val hinj
        dsimp [castC] at hv2
        have hadj_xy : (induceDelVert G uG).adj ix iy = true := by
          dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hij
        exact hcu ix iy hadj_xy (Fin.ext hv2)
  · intro u w huw
    let uG := skipIdx n v u
    let wG := skipIdx n v w
    rcases hcrit.2.2.2.2 uG wG huw with ⟨ce, hce⟩
    let cv := ce v
    let castC : Fin (k - 1) → Fin ((k - 2) + 1) := fun z => ⟨z.val, by omega⟩
    let cv' := castC cv
    have hnot_vw : ∀ z : Fin n,
        (((v.val == uG.val && (skipIdx n v z).val == wG.val) ||
          (v.val == wG.val && (skipIdx n v z).val == uG.val)) = false) := by
      intro z
      cases hb : ((v.val == uG.val && (skipIdx n v z).val == wG.val) ||
          (v.val == wG.val && (skipIdx n v z).val == uG.val))
      · rfl
      · simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (Fin.ext h1.symm) (skipIdx_ne n v u)
        · exact absurd (Fin.ext h1.symm) (skipIdx_ne n v w)
    refine ⟨fun i => ?_, ?_⟩
    · let xG := skipIdx n v i
      have hne_c : castC (ce xG) ≠ cv' := by
        intro hc; have hv := congrArg Fin.val hc; dsimp [castC, cv'] at hv
        have hadj_vx : (deleteEdge G uG wG).adj v xG = true := by
          dsimp [deleteEdge]; rw [hnot_vw i]; exact huniv xG (skipIdx_ne n v i)
        exact hce v xG hadj_vx (Fin.ext hv).symm
      exact unskipIdx (k - 2) cv' (castC (ce xG)) hne_c
    · intro i j hij heq
      have hinj := congrArg (skipIdx (k - 2) cv') heq
      dsimp at hinj
      let xG := skipIdx n v i
      let yG := skipIdx n v j
      have hnex : castC (ce xG) ≠ cv' := by
        intro hc; have hv := congrArg Fin.val hc; dsimp [castC, cv'] at hv
        have ha : (deleteEdge G uG wG).adj v xG = true := by
          dsimp [deleteEdge]; rw [hnot_vw i]; exact huniv xG (skipIdx_ne n v i)
        exact hce v xG ha (Fin.ext hv).symm
      have hney : castC (ce yG) ≠ cv' := by
        intro hc; have hv := congrArg Fin.val hc; dsimp [castC, cv'] at hv
        have ha : (deleteEdge G uG wG).adj v yG = true := by
          dsimp [deleteEdge]; rw [hnot_vw j]; exact huniv yG (skipIdx_ne n v j)
        exact hce v yG ha (Fin.ext hv).symm
      rw [skipIdx_unskipIdx (k - 2) cv' _ hnex,
          skipIdx_unskipIdx (k - 2) cv' _ hney] at hinj
      have hv2 : (castC (ce xG)).val = (castC (ce yG)).val := congrArg Fin.val hinj
      dsimp [castC] at hv2
      have hadj_del : (deleteEdge G uG wG).adj xG yG = true := by
        dsimp [deleteEdge] at hij ⊢
        by_cases hdel_ij : (i.val == u.val && j.val == w.val) || (i.val == w.val && j.val == u.val)
        · simp [hdel_ij] at hij
        · have hdel_xy : ¬ (((xG.val == uG.val && yG.val == wG.val) ||
              (xG.val == wG.val && yG.val == uG.val)) = true) := by
            intro hc; apply hdel_ij
            revert hc; simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨congrArg Fin.val (skipIdx_inj n v (Fin.ext h1)),
                           congrArg Fin.val (skipIdx_inj n v (Fin.ext h2))⟩
            · right; exact ⟨congrArg Fin.val (skipIdx_inj n v (Fin.ext h1)),
                            congrArg Fin.val (skipIdx_inj n v (Fin.ext h2))⟩
          simp [hdel_ij] at hij
          simp [hdel_xy]; exact hij
      exact hce xG yG hadj_del (Fin.ext hv2)

theorem no_two_critical_on_three (G : SimpleFinGraph 3) : ¬ IsKCritical G 2 := by
  intro hcrit
  let v0 : Fin 3 := ⟨0, by omega⟩
  let v1 : Fin 3 := ⟨1, by omega⟩
  let v2 : Fin 3 := ⟨2, by omega⟩
  by_cases h01 : G.adj v0 v1 = true
  · by_cases h02 : G.adj v0 v2 = true
    · rcases hcrit.2.2.2.2 v0 v1 h01 with ⟨ce, hce⟩
      have hadj02 : (deleteEdge G v0 v1).adj v0 v2 = true := by
        dsimp [deleteEdge, v0, v1, v2]; exact h02
      have hsame : ce v0 = ce v2 := Fin.ext (by have := (ce v0).isLt; have := (ce v2).isLt; omega)
      exact hce v0 v2 hadj02 hsame
    · have h02f : G.adj v0 v2 = false := Bool.eq_false_iff.mpr h02
      have hv2ne : v2 ≠ v0 := by intro h; have hv := congrArg Fin.val h; dsimp [v0, v2] at hv; omega
      apply no_single_nonNeighbor (by omega : 2 ≤ 2) G hcrit v0 v2 hv2ne h02f
      intro z hzv0 hzv2
      have hz1 : z = v1 := Fin.ext (by
        have := z.isLt
        have h1 : z.val ≠ 0 := fun h => hzv0 (Fin.ext h)
        have h2 : z.val ≠ 2 := fun h => hzv2 (Fin.ext h)
        dsimp [v1]; omega)
      rw [hz1]; exact h01
  · have h01f : G.adj v0 v1 = false := Bool.eq_false_iff.mpr h01
    have hv1ne : v1 ≠ v0 := by intro h; have hv := congrArg Fin.val h; dsimp [v0, v1] at hv; omega
    by_cases h02 : G.adj v0 v2 = true
    · apply no_single_nonNeighbor (by omega : 2 ≤ 2) G hcrit v0 v1 hv1ne h01f
      intro z hzv0 hzv1
      have hz2 : z = v2 := Fin.ext (by
        have := z.isLt
        have h1 : z.val ≠ 0 := fun h => hzv0 (Fin.ext h)
        have h2 : z.val ≠ 1 := fun h => hzv1 (Fin.ext h)
        dsimp [v2]; omega)
      rw [hz2]; exact h02
    · have h02f : G.adj v0 v2 = false := Bool.eq_false_iff.mpr h02
      rcases hcrit.2.2.2.1 v0 with ⟨c0, hc0⟩
      apply hcrit.2.2.1
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro x y hxy
      by_cases hx0 : x = v0
      · rw [hx0] at hxy
        have hy_cases : y = v0 ∨ y = v1 ∨ y = v2 := by
          have := y.isLt
          if h : y.val = 0 then left; exact Fin.ext h
          else if h' : y.val = 1 then right; left; exact Fin.ext h'
          else right; right; exact Fin.ext (by dsimp [v2]; omega)
        rcases hy_cases with rfl | rfl | rfl
        · rw [G.irrefl v0] at hxy; cases hxy
        · rw [h01f] at hxy; cases hxy
        · rw [h02f] at hxy; cases hxy
      · by_cases hy0 : y = v0
        · rw [hy0] at hxy
          have hs := G.symm x v0; rw [hxy] at hs
          have hx_cases : x = v1 ∨ x = v2 := by
            have := x.isLt
            have hne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
            if h' : x.val = 1 then left; exact Fin.ext h'
            else right; exact Fin.ext (by dsimp [v2]; omega)
          rcases hx_cases with rfl | rfl
          · rw [h01f] at hs; cases hs
          · rw [h02f] at hs; cases hs
        · let ix := unskipIdx 2 v0 x hx0
          let iy := unskipIdx 2 v0 y hy0
          have hadj_sub : (induceDelVert G v0).adj ix iy = true := by
            dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hxy
          have hsame : c0 ix = c0 iy := Fin.ext (by
            have := (c0 ix).isLt; have := (c0 iy).isLt; omega)
          exact False.elim (hc0 ix iy hadj_sub hsame)

theorem no_k_critical_on_k_plus_one : ∀ (d : Nat) (G : SimpleFinGraph (d + 3)),
    ¬ IsKCritical G (d + 2)
  | 0, G => no_two_critical_on_three G
  | d + 1, G => by
    intro hcrit
    let v0 : Fin (d + 4) := ⟨0, by omega⟩
    rcases finFindFalse_spec (d + 3) (fun i => G.adj v0 (skipIdx (d + 3) v0 i)) with
      ⟨i1, hi1⟩ | hall_univ
    · let w1 := skipIdx (d + 3) v0 i1
      have hw1 : w1 ≠ v0 := skipIdx_ne (d + 3) v0 i1
      have hnot_only := no_single_nonNeighbor (by omega : 2 ≤ d + 3) G hcrit v0 w1 hw1 hi1
      rcases finFindFalse_spec (d + 2)
        (fun j => G.adj v0 (skipIdx (d + 3) v0 (skipIdx (d + 2) i1 j))) with ⟨j2, hj2⟩ | hall2
      · rcases hcrit.2.2.2.1 v0 with ⟨c0, hc0⟩
        let emb : Fin (d + 1) → Fin (d + 3) := fun t =>
          skipIdx (d + 2) i1 (skipIdx (d + 1) j2 t)
        let g : Fin (d + 1) → Fin (d + 2) := fun t => c0 (emb t)
        rcases not_surjective_fin_succ (d + 1) g with ⟨cfree, hcfree⟩
        apply hcrit.2.2.1
        refine ⟨fun x => if hx : x = v0 then cfree else c0 (unskipIdx (d + 3) v0 x hx), ?_⟩
        intro x y hxy
        by_cases hx0 : x = v0
        · by_cases hy0 : y = v0
          · rw [hx0, hy0, G.irrefl v0] at hxy; cases hxy
          · simp [hx0, hy0]
            let iy : Fin (d + 3) := unskipIdx (d + 3) v0 y hy0
            have hy_adj : G.adj v0 (skipIdx (d + 3) v0 iy) = true := by
              rw [skipIdx_unskipIdx]; rw [← hx0]; exact hxy
            have hne_i1 : iy ≠ i1 := by
              intro he; rw [he, hi1] at hy_adj; cases hy_adj
            let jy : Fin (d + 2) := unskipIdx (d + 2) i1 iy hne_i1
            have hne_j2 : jy ≠ j2 := by
              intro he
              have hy2 : skipIdx (d + 2) i1 jy = iy := skipIdx_unskipIdx (d + 2) i1 iy hne_i1
              rw [he] at hy2; rw [← hy2, hj2] at hy_adj; cases hy_adj
            let ty : Fin (d + 1) := unskipIdx (d + 1) j2 jy hne_j2
            have hemb : emb ty = iy := by
              dsimp [emb]
              rw [skipIdx_unskipIdx (d + 1) j2 jy hne_j2,
                  skipIdx_unskipIdx (d + 2) i1 iy hne_i1]
            intro heq; apply hcfree ty; dsimp [g]; rw [hemb]; exact heq.symm
        · by_cases hy0 : y = v0
          · simp [hx0, hy0]
            let ix : Fin (d + 3) := unskipIdx (d + 3) v0 x hx0
            have hs := G.symm x y; rw [hxy] at hs
            have hx_adj : G.adj v0 (skipIdx (d + 3) v0 ix) = true := by
              rw [skipIdx_unskipIdx]; rw [← hy0]; exact hs.symm
            have hne_i1 : ix ≠ i1 := by
              intro he; rw [he, hi1] at hx_adj; cases hx_adj
            let jx : Fin (d + 2) := unskipIdx (d + 2) i1 ix hne_i1
            have hne_j2 : jx ≠ j2 := by
              intro he
              have hx2 : skipIdx (d + 2) i1 jx = ix := skipIdx_unskipIdx (d + 2) i1 ix hne_i1
              rw [he] at hx2; rw [← hx2, hj2] at hx_adj; cases hx_adj
            let tx : Fin (d + 1) := unskipIdx (d + 1) j2 jx hne_j2
            have hemb : emb tx = ix := by
              dsimp [emb]
              rw [skipIdx_unskipIdx (d + 1) j2 jx hne_j2,
                  skipIdx_unskipIdx (d + 2) i1 ix hne_i1]
            intro heq; exact hcfree tx (by dsimp [g]; rw [hemb]; exact heq)
          · simp [hx0, hy0]
            have hadj_sub : (induceDelVert G v0).adj (unskipIdx (d + 3) v0 x hx0)
                (unskipIdx (d + 3) v0 y hy0) = true := by
              dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hxy
            exact hc0 _ _ hadj_sub
      · exfalso; apply hnot_only
        intro z hzv0 hzw1
        let iz := unskipIdx (d + 3) v0 z hzv0
        have hizi1 : iz ≠ i1 := by
          intro he
          have hz2 : skipIdx (d + 3) v0 iz = z := skipIdx_unskipIdx (d + 3) v0 z hzv0
          rw [he] at hz2; exact hzw1 hz2.symm
        let jz := unskipIdx (d + 2) i1 iz hizi1
        have ht := hall2 jz
        rw [skipIdx_unskipIdx (d + 2) i1 iz hizi1,
            skipIdx_unskipIdx (d + 3) v0 z hzv0] at ht
        exact ht
    · have huniv : ∀ x : Fin (d + 4), x ≠ v0 → G.adj v0 x = true := by
        intro x hx
        let ix := unskipIdx (d + 3) v0 x hx
        have ht := hall_univ ix
        rw [skipIdx_unskipIdx] at ht; exact ht
      have hsub := universal_induce_isKCritical (by omega : 3 ≤ d + 3) G hcrit v0 huniv
      exact no_k_critical_on_k_plus_one d (induceDelVert G v0) hsub


-- 3. Complete Graph Join Criticality & Missing-Edge Additivity
def finExists : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | m + 1, p => p (0 : Fin (m + 1)) ||
      finExists m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finExists_true_of_witness : {n : Nat} → (p : Fin n → Bool) → (i : Fin n) →
    p i = true → finExists n p = true
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, p, i, hi => by
    dsimp [finExists]
    cases hval : i.val with
    | zero =>
      have ieq : i = (0 : Fin (m + 1)) := Fin.ext hval
      rw [← ieq, hi]; rfl
    | succ r =>
      have hr : r < m := by have := i.isLt; omega
      have ieq : i = ⟨r + 1, Nat.succ_lt_succ hr⟩ := Fin.ext hval
      rw [ieq] at hi
      have hrec := finExists_true_of_witness
        (fun j : Fin m => p ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨r, hr⟩ hi
      rw [hrec, Bool.or_true]

theorem finExists_witness_of_true : {n : Nat} → (p : Fin n → Bool) →
    finExists n p = true → ∃ i : Fin n, p i = true
  | 0, _, h => by cases h
  | m + 1, p, h => by
    dsimp [finExists] at h
    cases h0 : p (0 : Fin (m + 1))
    · rw [h0, Bool.false_or] at h
      rcases finExists_witness_of_true _ h with ⟨j, hj⟩
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
    · exact ⟨(0 : Fin (m + 1)), h0⟩

def b2n : Bool → Nat
  | true => 1
  | false => 0

def countPredTrue : (K : Nat) → (Fin K → Bool) → Nat
  | 0, _ => 0
  | m + 1, p =>
    b2n (p (0 : Fin (m + 1))) +
    countPredTrue m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem countPredTrue_part : ∀ (M : Nat) (q : Fin M → Bool),
    countPredTrue M q + countPredTrue M (fun x => !(q x)) = M
  | 0, _ => rfl
  | m + 1, q => by
    dsimp [countPredTrue]
    have ih := countPredTrue_part m (fun i => q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    cases q (0 : Fin (m + 1)) <;> simp only [b2n, Bool.not_false, Bool.not_true] <;> omega

def compressTrue : (K : Nat) → (p : Fin K → Bool) → (x : Fin K) →
    p x = true → Fin (countPredTrue K p)
  | 0, _, x, _ => Fin.elim0 x
  | m + 1, p, x, hx =>
    if hx0 : x.val = 0 then
      have h0 : p (0 : Fin (m + 1)) = true := by
        have xe : x = (0 : Fin (m + 1)) := Fin.ext hx0
        rw [← xe]; exact hx
      ⟨0, by dsimp [countPredTrue]; rw [h0]; dsimp [b2n]; omega⟩
    else
      have hr : x.val - 1 < m := by have := x.isLt; omega
      have hxr : (fun i : Fin m => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨x.val - 1, hr⟩ = true := by
        have xe : (⟨(x.val - 1) + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) = x :=
          Fin.ext (by dsimp; omega)
        dsimp; rw [xe]; exact hx
      let sub := compressTrue m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨x.val - 1, hr⟩ hxr
      ⟨b2n (p (0 : Fin (m + 1))) + sub.val, by
        dsimp [countPredTrue]; have := sub.isLt
        cases p (0 : Fin (m + 1)) <;> (dsimp [b2n]; omega)⟩

theorem compressTrue_inj : (K : Nat) → (p : Fin K → Bool) → (x y : Fin K) →
    (hx : p x = true) → (hy : p y = true) →
    compressTrue K p x hx = compressTrue K p y hy → x = y
  | 0, _, x, _, _, _, _ => Fin.elim0 x
  | m + 1, p, x, y, hx, hy, heq => by
    have hv : (compressTrue (m + 1) p x hx).val = (compressTrue (m + 1) p y hy).val :=
      congrArg Fin.val heq
    dsimp [compressTrue] at hv
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (by omega)
    · have xe : x = (0 : Fin (m + 1)) := Fin.ext hx0
      have h0 : p (0 : Fin (m + 1)) = true := by rw [← xe]; exact hx
      simp only [hx0, hy0, ↓reduceDIte] at hv
      rw [h0] at hv; dsimp [b2n] at hv; omega
    · have ye : y = (0 : Fin (m + 1)) := Fin.ext hy0
      have h0 : p (0 : Fin (m + 1)) = true := by rw [← ye]; exact hy
      simp only [hx0, hy0, ↓reduceDIte] at hv
      rw [h0] at hv; dsimp [b2n] at hv; omega
    · simp only [hx0, hy0, ↓reduceDIte] at hv
      have hrx : x.val - 1 < m := by have := x.isLt; omega
      have hry : y.val - 1 < m := by have := y.isLt; omega
      have hpx : (fun i : Fin m => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨x.val - 1, hrx⟩ = true := by
        have xe : (⟨(x.val - 1) + 1, Nat.succ_lt_succ hrx⟩ : Fin (m + 1)) = x :=
          Fin.ext (by dsimp; omega)
        dsimp; rw [xe]; exact hx
      have hpy : (fun i : Fin m => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨y.val - 1, hry⟩ = true := by
        have ye : (⟨(y.val - 1) + 1, Nat.succ_lt_succ hry⟩ : Fin (m + 1)) = y :=
          Fin.ext (by dsimp; omega)
        dsimp; rw [ye]; exact hy
      have hsub : compressTrue m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨x.val - 1, hrx⟩ hpx =
          compressTrue m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨y.val - 1, hry⟩ hpy := by
        apply Fin.ext
        cases hp0 : p (0 : Fin (m + 1)) <;> (rw [hp0] at hv; dsimp [b2n] at hv; omega)
      have ih := compressTrue_inj m (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        ⟨x.val - 1, hrx⟩ ⟨y.val - 1, hry⟩ hpx hpy hsub
      have hre : x.val - 1 = y.val - 1 := congrArg Fin.val ih
      exact Fin.ext (by omega)
def graphJoin {n1 n2 : Nat} (G1 : SimpleFinGraph n1) (G2 : SimpleFinGraph n2) :
    SimpleFinGraph (n1 + n2) where
  adj u v :=
    if h1 : u.val < n1 then
      if h2 : v.val < n1 then G1.adj ⟨u.val, h1⟩ ⟨v.val, h2⟩ else true
    else
      if _ : v.val < n1 then true
      else G2.adj ⟨u.val - n1, by omega⟩ ⟨v.val - n1, by omega⟩
  symm u v := by
    by_cases hu : u.val < n1 <;> by_cases hv : v.val < n1
    · simp only [hu, hv, ↓reduceDIte]; exact G1.symm _ _
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]; exact G2.symm _ _
  irrefl u := by
    by_cases hu : u.val < n1
    · simp only [hu, ↓reduceDIte]; exact G1.irrefl _
    · simp only [hu, ↓reduceDIte]; exact G2.irrefl _

theorem graphJoin_colorable {n1 n2 k1 k2 : Nat}
    (G1 : SimpleFinGraph n1) (G2 : SimpleFinGraph n2)
    (hc1 : Colorable G1 k1) (hc2 : Colorable G2 k2) :
    Colorable (graphJoin G1 G2) (k1 + k2) := by
  rcases hc1 with ⟨c1, hc1⟩
  rcases hc2 with ⟨c2, hc2⟩
  let f : Fin (n1 + n2) → Fin (k1 + k2) := fun u =>
    if hu : u.val < n1 then ⟨(c1 ⟨u.val, hu⟩).val, by omega⟩
    else ⟨k1 + (c2 ⟨u.val - n1, by omega⟩).val, by omega⟩
  refine ⟨f, fun u v huv heq => ?_⟩
  have hval : (f u).val = (f v).val := congrArg Fin.val heq
  dsimp [f] at hval
  by_cases hu : u.val < n1 <;> by_cases hv : v.val < n1
  · simp only [hu, hv, ↓reduceDIte] at hval
    dsimp [graphJoin] at huv; simp only [hu, hv, ↓reduceDIte] at huv
    exact hc1 _ _ huv (Fin.ext hval)
  · simp only [hu, hv, ↓reduceDIte] at hval
    have := (c1 ⟨u.val, hu⟩).isLt; omega
  · simp only [hu, hv, ↓reduceDIte] at hval
    have := (c1 ⟨v.val, hv⟩).isLt; omega
  · simp only [hu, hv, ↓reduceDIte] at hval
    dsimp [graphJoin] at huv; simp only [hu, hv, ↓reduceDIte] at huv
    exact hc2 _ _ huv (Fin.ext (by omega))

theorem graphJoin_not_colorable {n1 n2 k1 k2 : Nat} (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (G1 : SimpleFinGraph n1) (G2 : SimpleFinGraph n2)
    (hn1 : ¬ Colorable G1 (k1 - 1)) (hn2 : ¬ Colorable G2 (k2 - 1)) :
    ¬ Colorable (graphJoin G1 G2) (k1 + k2 - 1) := by
  rintro ⟨c, hc⟩
  let K := k1 + k2 - 1
  let p : Fin K → Bool := fun col =>
    finExists n1 (fun u1 => c ⟨u1.val, by omega⟩ == col)
  let pNot : Fin K → Bool := fun col => !(p col)
  have htot : countPredTrue K p + countPredTrue K pNot = K := countPredTrue_part K p
  have hcol1 : Colorable G1 (countPredTrue K p) := by
    refine ⟨fun u1 => compressTrue K p (c ⟨u1.val, by omega⟩) ?_, ?_⟩
    · exact finExists_true_of_witness
        (fun w : Fin n1 => c ⟨w.val, by omega⟩ == c ⟨u1.val, by omega⟩) u1 (by simp)
    · intro u1 v1 huv heq
      have hce := compressTrue_inj K p _ _ _ _ heq
      have hadjJ : (graphJoin G1 G2).adj ⟨u1.val, by omega⟩ ⟨v1.val, by omega⟩ = true := by
        dsimp [graphJoin]; simp only [u1.isLt, v1.isLt, ↓reduceDIte]; exact huv
      exact hc _ _ hadjJ hce
  have hcol2 : Colorable G2 (countPredTrue K pNot) := by
    refine ⟨fun u2 => compressTrue K pNot (c ⟨n1 + u2.val, by omega⟩) ?_, ?_⟩
    · dsimp [pNot]
      cases hp : p (c ⟨n1 + u2.val, by omega⟩)
      · rfl
      · rcases finExists_witness_of_true _ hp with ⟨u1, hu1⟩
        simp [beq_iff_eq] at hu1
        have hadjJ : (graphJoin G1 G2).adj ⟨u1.val, by omega⟩ ⟨n1 + u2.val, by omega⟩ = true := by
          dsimp [graphJoin]; have hnot : ¬ (n1 + u2.val < n1) := by omega
          simp only [u1.isLt, hnot, ↓reduceDIte]
        exact False.elim (hc _ _ hadjJ hu1)
    · intro u2 v2 huv heq
      have hce := compressTrue_inj K pNot _ _ _ _ heq
      have hadjJ : (graphJoin G1 G2).adj ⟨n1 + u2.val, by omega⟩ ⟨n1 + v2.val, by omega⟩ = true := by
        dsimp [graphJoin]
        have hnu : ¬ (n1 + u2.val < n1) := by omega
        have hnv : ¬ (n1 + v2.val < n1) := by omega
        simp only [hnu, hnv, ↓reduceDIte]
        have he1 : (⟨n1 + u2.val - n1, by omega⟩ : Fin n2) = u2 := Fin.ext (by dsimp; omega)
        have he2 : (⟨n1 + v2.val - n1, by omega⟩ : Fin n2) = v2 := Fin.ext (by dsimp; omega)
        rw [he1, he2]; exact huv
      exact hc _ _ hadjJ hce
  by_cases hle1 : countPredTrue K p ≤ k1 - 1
  · exact hn1 (colorable_mono G1 hle1 hcol1)
  · have hle2 : countPredTrue K pNot ≤ k2 - 1 := by omega
    exact hn2 (colorable_mono G2 hle2 hcol2)

theorem deleteEdge_comm_colorable {n c : Nat} (G : SimpleFinGraph n) (u w : Fin n)
    (hc : Colorable (deleteEdge G u w) c) : Colorable (deleteEdge G w u) c := by
  rcases hc with ⟨col, hcol⟩
  refine ⟨col, fun x y hxy => hcol x y ?_⟩
  dsimp [deleteEdge] at hxy ⊢
  by_cases h1 : (x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val)
  · have h2 : ((x.val == w.val && y.val == u.val) ||
        (x.val == u.val && y.val == w.val)) = true := by
      revert h1; simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
    rw [h2] at hxy; cases hxy
  · have h2 : ¬ (((x.val == w.val && y.val == u.val) ||
        (x.val == u.val && y.val == w.val)) = true) := by
      intro hc2; apply h1; revert hc2
      simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
    simp [h2] at hxy; simp [h1]; exact hxy

theorem graphJoin_crossEdge_del_colorable {p1 p2 k1 k2 : Nat}
    (G1 : SimpleFinGraph (p1 + 1)) (G2 : SimpleFinGraph (p2 + 1))
    (h1 : IsKCritical G1 k1) (h2 : IsKCritical G2 k2)
    (u w : Fin ((p1 + 1) + (p2 + 1)))
    (hu : u.val < p1 + 1) (hv : ¬ (w.val < p1 + 1)) :
    Colorable (deleteEdge (graphJoin G1 G2) u w) (k1 + k2 - 1) := by
  have hk1 := h1.1; have hk2 := h2.1
  let u1 : Fin (p1 + 1) := ⟨u.val, hu⟩
  let w2 : Fin (p2 + 1) := ⟨w.val - (p1 + 1), by omega⟩
  rcases h1.2.2.2.1 u1 with ⟨c1, hc1⟩
  rcases h2.2.2.2.1 w2 with ⟨c2, hc2⟩
  let f : Fin ((p1 + 1) + (p2 + 1)) → Fin (k1 + k2 - 1) := fun x =>
    if hx : x.val < p1 + 1 then
      if hxu : (⟨x.val, hx⟩ : Fin (p1 + 1)) = u1 then ⟨k1 + k2 - 2, by omega⟩
      else ⟨(c1 (unskipIdx p1 u1 ⟨x.val, hx⟩ hxu)).val, by omega⟩
    else
      if hxw : (⟨x.val - (p1 + 1), by omega⟩ : Fin (p2 + 1)) = w2 then ⟨k1 + k2 - 2, by omega⟩
      else ⟨(k1 - 1) + (c2 (unskipIdx p2 w2 ⟨x.val - (p1 + 1), by omega⟩ hxw)).val, by omega⟩
  refine ⟨f, fun x y hxy heq => ?_⟩
  have hval : (f x).val = (f y).val := congrArg Fin.val heq
  dsimp [f] at hval
  have hnot_del : (((x.val == u.val && y.val == w.val) ||
      (x.val == w.val && y.val == u.val)) = false) := by
    dsimp [deleteEdge] at hxy
    cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
    · rfl
    · rw [hb] at hxy; cases hxy
  have hadjJ : (graphJoin G1 G2).adj x y = true := by
    dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
  by_cases hx : x.val < p1 + 1 <;> by_cases hy : y.val < p1 + 1
  · simp only [hx, hy, ↓reduceDIte] at hval
    dsimp [graphJoin] at hadjJ; simp only [hx, hy, ↓reduceDIte] at hadjJ
    by_cases hxu : (⟨x.val, hx⟩ : Fin (p1 + 1)) = u1 <;>
      by_cases hyu : (⟨y.val, hy⟩ : Fin (p1 + 1)) = u1
    · rw [hxu, hyu, G1.irrefl u1] at hadjJ; cases hadjJ
    · simp only [hxu, hyu, ↓reduceDIte] at hval
      have := (c1 (unskipIdx p1 u1 ⟨y.val, hy⟩ hyu)).isLt; omega
    · simp only [hxu, hyu, ↓reduceDIte] at hval
      have := (c1 (unskipIdx p1 u1 ⟨x.val, hx⟩ hxu)).isLt; omega
    · simp only [hxu, hyu, ↓reduceDIte] at hval
      have hsub : (induceDelVert G1 u1).adj (unskipIdx p1 u1 ⟨x.val, hx⟩ hxu)
          (unskipIdx p1 u1 ⟨y.val, hy⟩ hyu) = true := by
        dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hadjJ
      exact hc1 _ _ hsub (Fin.ext hval)
  · simp only [hx, hy, ↓reduceDIte] at hval
    by_cases hxu : (⟨x.val, hx⟩ : Fin (p1 + 1)) = u1 <;>
      by_cases hyw : (⟨y.val - (p1 + 1), by omega⟩ : Fin (p2 + 1)) = w2
    · have hxe : x.val = u.val := by have := congrArg Fin.val hxu; dsimp [u1] at this; exact this
      have hye : y.val = w.val := by have := congrArg Fin.val hyw; dsimp [w2] at this; omega
      rw [hxe, hye] at hnot_del; simp at hnot_del
    · simp only [hxu, hyw, ↓reduceDIte] at hval
      have := (c2 (unskipIdx p2 w2 ⟨y.val - (p1 + 1), by omega⟩ hyw)).isLt; omega
    · simp only [hxu, hyw, ↓reduceDIte] at hval
      have := (c1 (unskipIdx p1 u1 ⟨x.val, hx⟩ hxu)).isLt; omega
    · simp only [hxu, hyw, ↓reduceDIte] at hval
      have := (c1 (unskipIdx p1 u1 ⟨x.val, hx⟩ hxu)).isLt; omega
  · simp only [hx, hy, ↓reduceDIte] at hval
    by_cases hxw : (⟨x.val - (p1 + 1), by omega⟩ : Fin (p2 + 1)) = w2 <;>
      by_cases hyu : (⟨y.val, hy⟩ : Fin (p1 + 1)) = u1
    · have hxe : x.val = w.val := by have := congrArg Fin.val hxw; dsimp [w2] at this; omega
      have hye : y.val = u.val := by have := congrArg Fin.val hyu; dsimp [u1] at this; exact this
      rw [hxe, hye] at hnot_del; simp at hnot_del
    · simp only [hxw, hyu, ↓reduceDIte] at hval
      have := (c1 (unskipIdx p1 u1 ⟨y.val, hy⟩ hyu)).isLt; omega
    · simp only [hxw, hyu, ↓reduceDIte] at hval
      have := (c2 (unskipIdx p2 w2 ⟨x.val - (p1 + 1), by omega⟩ hxw)).isLt; omega
    · simp only [hxw, hyu, ↓reduceDIte] at hval
      have := (c1 (unskipIdx p1 u1 ⟨y.val, hy⟩ hyu)).isLt; omega
  · simp only [hx, hy, ↓reduceDIte] at hval
    dsimp [graphJoin] at hadjJ; simp only [hx, hy, ↓reduceDIte] at hadjJ
    by_cases hxw : (⟨x.val - (p1 + 1), by omega⟩ : Fin (p2 + 1)) = w2 <;>
      by_cases hyw : (⟨y.val - (p1 + 1), by omega⟩ : Fin (p2 + 1)) = w2
    · rw [hxw, hyw, G2.irrefl w2] at hadjJ; cases hadjJ
    · simp only [hxw, hyw, ↓reduceDIte] at hval
      have := (c2 (unskipIdx p2 w2 ⟨y.val - (p1 + 1), by omega⟩ hyw)).isLt; omega
    · simp only [hxw, hyw, ↓reduceDIte] at hval
      have := (c2 (unskipIdx p2 w2 ⟨x.val - (p1 + 1), by omega⟩ hxw)).isLt; omega
    · simp only [hxw, hyw, ↓reduceDIte] at hval
      have hsub : (induceDelVert G2 w2).adj
          (unskipIdx p2 w2 ⟨x.val - (p1 + 1), by omega⟩ hxw)
          (unskipIdx p2 w2 ⟨y.val - (p1 + 1), by omega⟩ hyw) = true := by
        dsimp [induceDelVert]; rw [skipIdx_unskipIdx, skipIdx_unskipIdx]; exact hadjJ
      exact hc2 _ _ hsub (Fin.ext (by omega))

theorem graphJoin_isKCritical {n1 n2 k1 k2 : Nat}
    (G1 : SimpleFinGraph n1) (G2 : SimpleFinGraph n2)
    (h1 : IsKCritical G1 k1) (h2 : IsKCritical G2 k2) :
    IsKCritical (graphJoin G1 G2) (k1 + k2) := by
  cases n1 with
  | zero => exfalso; exact h1.2.2.1 ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  | succ p1 =>
    cases n2 with
    | zero => exfalso; exact h2.2.2.1 ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
    | succ p2 =>
      have hk1 := h1.1; have hk2 := h2.1
      have hedge_del : ∀ u w : Fin ((p1 + 1) + (p2 + 1)),
          (graphJoin G1 G2).adj u w = true →
          Colorable (deleteEdge (graphJoin G1 G2) u w) (k1 + k2 - 1) := by
        intro u w huw
        by_cases hu : u.val < p1 + 1 <;> by_cases hv : w.val < p1 + 1
        · dsimp [graphJoin] at huw; simp only [hu, hv, ↓reduceDIte] at huw
          rcases h1.2.2.2.2 ⟨u.val, hu⟩ ⟨w.val, hv⟩ huw with ⟨c1, hc1⟩
          rcases h2.2.1 with ⟨c2, hc2⟩
          let f : Fin ((p1 + 1) + (p2 + 1)) → Fin (k1 + k2 - 1) := fun x =>
            if hx : x.val < p1 + 1 then ⟨(c1 ⟨x.val, hx⟩).val, by omega⟩
            else ⟨(k1 - 1) + (c2 ⟨x.val - (p1 + 1), by omega⟩).val, by omega⟩
          refine ⟨f, fun x y hxy heq => ?_⟩
          have hval : (f x).val = (f y).val := congrArg Fin.val heq
          dsimp [f] at hval
          have hnot_del : (((x.val == u.val && y.val == w.val) ||
              (x.val == w.val && y.val == u.val)) = false) := by
            dsimp [deleteEdge] at hxy
            cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
            · rfl
            · rw [hb] at hxy; cases hxy
          have hadjJ : (graphJoin G1 G2).adj x y = true := by
            dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
          by_cases hx : x.val < p1 + 1 <;> by_cases hy : y.val < p1 + 1
          · simp only [hx, hy, ↓reduceDIte] at hval
            dsimp [graphJoin] at hadjJ; simp only [hx, hy, ↓reduceDIte] at hadjJ
            have hadj1 : (deleteEdge G1 ⟨u.val, hu⟩ ⟨w.val, hv⟩).adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ = true := by
              dsimp [deleteEdge]; rw [hnot_del]; exact hadjJ
            exact hc1 _ _ hadj1 (Fin.ext hval)
          · simp only [hx, hy, ↓reduceDIte] at hval
            have := (c1 ⟨x.val, hx⟩).isLt; omega
          · simp only [hx, hy, ↓reduceDIte] at hval
            have := (c1 ⟨y.val, hy⟩).isLt; omega
          · simp only [hx, hy, ↓reduceDIte] at hval
            dsimp [graphJoin] at hadjJ; simp only [hx, hy, ↓reduceDIte] at hadjJ
            exact hc2 _ _ hadjJ (Fin.ext (by omega))
        · exact graphJoin_crossEdge_del_colorable G1 G2 h1 h2 u w hu hv
        · exact deleteEdge_comm_colorable (graphJoin G1 G2) w u
            (graphJoin_crossEdge_del_colorable G1 G2 h1 h2 w u hv hu)
        · dsimp [graphJoin] at huw; simp only [hu, hv, ↓reduceDIte] at huw
          rcases h1.2.1 with ⟨c1, hc1⟩
          rcases h2.2.2.2.2 ⟨u.val - (p1 + 1), by omega⟩ ⟨w.val - (p1 + 1), by omega⟩ huw with
            ⟨c2, hc2⟩
          let f : Fin ((p1 + 1) + (p2 + 1)) → Fin (k1 + k2 - 1) := fun x =>
            if hx : x.val < p1 + 1 then ⟨(c1 ⟨x.val, hx⟩).val, by omega⟩
            else ⟨k1 + (c2 ⟨x.val - (p1 + 1), by omega⟩).val, by omega⟩
          refine ⟨f, fun x y hxy heq => ?_⟩
          have hval : (f x).val = (f y).val := congrArg Fin.val heq
          dsimp [f] at hval
          have hnot_del : (((x.val == u.val && y.val == w.val) ||
              (x.val == w.val && y.val == u.val)) = false) := by
            dsimp [deleteEdge] at hxy
            cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
            · rfl
            · rw [hb] at hxy; cases hxy
          have hadjJ : (graphJoin G1 G2).adj x y = true := by
            dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
          by_cases hx : x.val < p1 + 1 <;> by_cases hy : y.val < p1 + 1
          · simp only [hx, hy, ↓reduceDIte] at hval
            dsimp [graphJoin] at hadjJ; simp only [hx, hy, ↓reduceDIte] at hadjJ
            exact hc1 _ _ hadjJ (Fin.ext hval)
          · simp only [hx, hy, ↓reduceDIte] at hval
            have := (c1 ⟨x.val, hx⟩).isLt; omega
          · simp only [hx, hy, ↓reduceDIte] at hval
            have := (c1 ⟨y.val, hy⟩).isLt; omega
          · simp only [hx, hy, ↓reduceDIte] at hval
            dsimp [graphJoin] at hadjJ; simp only [hx, hy, ↓reduceDIte] at hadjJ
            have hnot_del2 : (((x.val - (p1 + 1) == u.val - (p1 + 1) &&
                y.val - (p1 + 1) == w.val - (p1 + 1)) ||
                (x.val - (p1 + 1) == w.val - (p1 + 1) &&
                y.val - (p1 + 1) == u.val - (p1 + 1))) = false) := by
              cases hb2 : ((x.val - (p1 + 1) == u.val - (p1 + 1) &&
                  y.val - (p1 + 1) == w.val - (p1 + 1)) ||
                  (x.val - (p1 + 1) == w.val - (p1 + 1) &&
                  y.val - (p1 + 1) == u.val - (p1 + 1)))
              · rfl
              · have htrue : (((x.val == u.val && y.val == w.val) ||
                    (x.val == w.val && y.val == u.val)) = true) := by
                  revert hb2; simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
                rw [hnot_del] at htrue; cases htrue
            have hadj2 : (deleteEdge G2 ⟨u.val - (p1 + 1), by omega⟩
                ⟨w.val - (p1 + 1), by omega⟩).adj
                ⟨x.val - (p1 + 1), by omega⟩ ⟨y.val - (p1 + 1), by omega⟩ = true := by
              dsimp [deleteEdge]; rw [hnot_del2]; exact hadjJ
            exact hc2 _ _ hadj2 (Fin.ext (by omega))
      refine ⟨by omega, graphJoin_colorable G1 G2 h1.2.1 h2.2.1,
              graphJoin_not_colorable hk1 hk2 G1 G2 h1.2.2.1 h2.2.2.1, ?_, hedge_del⟩
      intro v
      by_cases hv : v.val < p1 + 1
      · let w : Fin ((p1 + 1) + (p2 + 1)) := ⟨p1 + 1, by omega⟩
        have hadj : (graphJoin G1 G2).adj v w = true := by
          dsimp [graphJoin]; have hnw : ¬ (w.val < p1 + 1) := by dsimp [w]; omega
          simp only [hv, hnw, ↓reduceDIte]
        exact induceVertColorable_of_edgeDel (graphJoin G1 G2) v w hadj (hedge_del v w hadj)
      · let w : Fin ((p1 + 1) + (p2 + 1)) := ⟨0, by omega⟩
        have hadj : (graphJoin G1 G2).adj v w = true := by
          dsimp [graphJoin]; have hw : w.val < p1 + 1 := by dsimp [w]; omega
          simp only [hv, hw, ↓reduceDIte]
        exact induceVertColorable_of_edgeDel (graphJoin G1 G2) v w hadj (hedge_del v w hadj)

-- Missing-Edge Additivity under Complete Graph Join
def countInnerMissing (f : Nat → Nat → Bool) (u : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => countInnerMissing f u v + (if f v u == false then 1 else 0)

def countMissingBelow (f : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | u + 1 => countMissingBelow f u + countInnerMissing f u u

def missingPairs {n : Nat} (G : SimpleFinGraph n) : Nat :=
  countMissingBelow (fun i j =>
    if hi : i < n then if hj : j < n then G.adj ⟨i, hi⟩ ⟨j, hj⟩ else true else true) n

theorem countInnerMissing_congr (f g : Nat → Nat → Bool) (u k : Nat)
    (hfg : ∀ v < k, f v u = g v u) :
    countInnerMissing f u k = countInnerMissing g u k := by
  induction k with
  | zero => rfl
  | succ v ih =>
    dsimp [countInnerMissing]
    rw [ih (fun x hx => hfg x (Nat.lt_trans hx (Nat.lt_succ_self v))),
        hfg v (Nat.lt_succ_self v)]

theorem countInnerMissing_shift (f : Nat → Nat → Bool) (n1 j : Nat)
    (hcross : ∀ v < n1, f v (n1 + j) = true) :
    ∀ k : Nat, countInnerMissing f (n1 + j) (n1 + k) =
      countInnerMissing (fun a b => f (n1 + a) (n1 + b)) j k := by
  have hbase : ∀ r ≤ n1, countInnerMissing f (n1 + j) r = 0 := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ v ih =>
      intro hle
      dsimp [countInnerMissing]
      rw [ih (by omega), hcross v (by omega)]; rfl
  intro k; induction k with
  | zero => simp [Nat.add_zero]; exact hbase n1 (Nat.le_refl n1)
  | succ r ih =>
    rw [Nat.add_succ]
    dsimp [countInnerMissing]
    rw [ih]

theorem graphJoin_missingPairs_eq_add {n1 n2 : Nat}
    (G1 : SimpleFinGraph n1) (G2 : SimpleFinGraph n2) :
    missingPairs (graphJoin G1 G2) = missingPairs G1 + missingPairs G2 := by
  let fJ : Nat → Nat → Bool := fun i j =>
    if hi : i < n1 + n2 then
      if hj : j < n1 + n2 then (graphJoin G1 G2).adj ⟨i, hi⟩ ⟨j, hj⟩ else true
    else true
  let f1 : Nat → Nat → Bool := fun i j =>
    if hi : i < n1 then if hj : j < n1 then G1.adj ⟨i, hi⟩ ⟨j, hj⟩ else true else true
  let f2 : Nat → Nat → Bool := fun i j =>
    if hi : i < n2 then if hj : j < n2 then G2.adj ⟨i, hi⟩ ⟨j, hj⟩ else true else true
  have hpart1 : ∀ k ≤ n1, countMissingBelow fJ k = countMissingBelow f1 k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ u ih =>
      intro hle
      dsimp [countMissingBelow]
      rw [ih (by omega)]
      have hinner : countInnerMissing fJ u u = countInnerMissing f1 u u := by
        apply countInnerMissing_congr
        intro v hvu
        have hu1 : u < n1 := by omega
        have hv1 : v < n1 := by omega
        have huJ : u < n1 + n2 := by omega
        have hvJ : v < n1 + n2 := by omega
        dsimp [fJ, f1, graphJoin]
        simp only [hvJ, huJ, hv1, hu1, ↓reduceDIte]
      rw [hinner]
  have hpart2 : ∀ k ≤ n2, countMissingBelow fJ (n1 + k) =
      countMissingBelow f1 n1 + countMissingBelow f2 k := by
    intro k; induction k with
    | zero => intro _; simp [Nat.add_zero]; exact hpart1 n1 (Nat.le_refl n1)
    | succ j ih =>
      intro hle
      rw [Nat.add_succ]
      dsimp [countMissingBelow]
      rw [ih (by omega), Nat.add_assoc]
      have hcross : ∀ v < n1, fJ v (n1 + j) = true := by
        intro v hv
        have hvJ : v < n1 + n2 := by omega
        have hjJ : n1 + j < n1 + n2 := by omega
        have hnj : ¬ (n1 + j < n1) := by omega
        dsimp [fJ, graphJoin]
        simp only [hvJ, hjJ, hv, hnj, ↓reduceDIte]
      rw [countInnerMissing_shift fJ n1 j hcross j]
      have hcongr2 : countInnerMissing (fun a b => fJ (n1 + a) (n1 + b)) j j =
          countInnerMissing f2 j j := by
        apply countInnerMissing_congr
        intro v hvj
        have hv2 : v < n2 := by omega
        have hj2 : j < n2 := by omega
        have hvJ : n1 + v < n1 + n2 := by omega
        have hjJ : n1 + j < n1 + n2 := by omega
        have hnv : ¬ (n1 + v < n1) := by omega
        have hnj : ¬ (n1 + j < n1) := by omega
        dsimp [fJ, f2, graphJoin]
        simp only [hvJ, hjJ, hnv, hnj, hv2, hj2, ↓reduceDIte]
        have he1 : (⟨n1 + v - n1, by omega⟩ : Fin n2) = ⟨v, hv2⟩ := Fin.ext (by dsimp; omega)
        have he2 : (⟨n1 + j - n1, by omega⟩ : Fin n2) = ⟨j, hj2⟩ := Fin.ext (by dsimp; omega)
        rw [he1, he2]
      rw [hcongr2]
  exact hpart2 n2 (Nat.le_refl n2)

-- 4. Constructive Infinite Critical Families: K_1, Odd Cycles C_{2m+3}, Wheels, Dirac Joins
def K1Graph : SimpleFinGraph 1 where
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl

theorem K1_isOneCritical : IsKCritical K1Graph 1 := by
  refine ⟨by omega, ⟨fun _ => ⟨0, by omega⟩, fun _ _ h => by cases h⟩, ?_, ?_, ?_⟩
  · rintro ⟨c, _⟩; exact Fin.elim0 (c ⟨0, by omega⟩)
  · intro _; refine ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  · intro _ _ h; cases h

def oddCycleAdj (m u v : Nat) : Bool :=
  (u + 1 == v) || (v + 1 == u) || (u == 0 && v == 2 * m + 2) || (v == 0 && u == 2 * m + 2)

def oddCycle (m : Nat) : SimpleFinGraph (2 * m + 3) where
  adj u v := oddCycleAdj m u.val v.val
  symm u v := by
    dsimp [oddCycleAdj]
    by_cases h1 : (u.val + 1 == v.val) || (v.val + 1 == u.val) ||
        (u.val == 0 && v.val == 2 * m + 2) || (v.val == 0 && u.val == 2 * m + 2)
    · have h2 : ((v.val + 1 == u.val) || (u.val + 1 == v.val) ||
          (v.val == 0 && u.val == 2 * m + 2) || (u.val == 0 && v.val == 2 * m + 2)) = true := by
        revert h1; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
      simp [h1, h2]
    · have h2 : ¬ (((v.val + 1 == u.val) || (u.val + 1 == v.val) ||
          (v.val == 0 && u.val == 2 * m + 2) || (u.val == 0 && v.val == 2 * m + 2)) = true) := by
        intro hc; apply h1; revert hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
      simp [h1, h2]
  irrefl u := by
    dsimp [oddCycleAdj]
    cases hb : ((u.val + 1 == u.val) || (u.val + 1 == u.val) ||
        (u.val == 0 && u.val == 2 * m + 2) || (u.val == 0 && u.val == 2 * m + 2))
    · rfl
    · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb; omega

theorem oddCycle_isThreeCritical (m : Nat) : IsKCritical (oddCycle m) 3 := by
  have hcol3 : Colorable (oddCycle m) 3 := by
    let f : Fin (2 * m + 3) → Fin 3 := fun x =>
      if x.val = 2 * m + 2 then ⟨2, by omega⟩ else ⟨x.val % 2, by omega⟩
    refine ⟨f, fun u v huv heq => ?_⟩
    have hval : (f u).val = (f v).val := congrArg Fin.val heq
    dsimp [f] at hval
    dsimp [oddCycle, oddCycleAdj] at huv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
    by_cases hu : u.val = 2 * m + 2 <;> by_cases hv : v.val = 2 * m + 2 <;>
      (simp only [hu, hv, ↓reduceIte] at hval; omega)
  have hnot2 : ¬ Colorable (oddCycle m) 2 := by
    rintro ⟨c, hc⟩
    have hstep : ∀ k : Nat, (hk : k ≤ 2 * m + 2) →
        (c ⟨k, by omega⟩).val = ((c ⟨0, by omega⟩).val + k) % 2 := by
      intro k; induction k with
      | zero => intro _; have := (c ⟨0, by omega⟩).isLt; omega
      | succ r ih =>
        intro hr
        have ih0 := ih (by omega)
        have hadj : (oddCycle m).adj ⟨r, by omega⟩ ⟨r + 1, by omega⟩ = true := by
          dsimp [oddCycle, oddCycleAdj]; simp
        have hne := hc ⟨r, by omega⟩ ⟨r + 1, by omega⟩ hadj
        have hval_ne : (c ⟨r, by omega⟩).val ≠ (c ⟨r + 1, by omega⟩).val :=
          fun h => hne (Fin.ext h)
        have hr_lt := (c ⟨r, by omega⟩).isLt
        have hr1_lt := (c ⟨r + 1, by omega⟩).isLt
        omega
    have hend := hstep (2 * m + 2) (Nat.le_refl _)
    have hwrap : (oddCycle m).adj ⟨0, by omega⟩ ⟨2 * m + 2, by omega⟩ = true := by
      dsimp [oddCycle, oddCycleAdj]; simp
    have hne := hc ⟨0, by omega⟩ ⟨2 * m + 2, by omega⟩ hwrap
    apply hne; apply Fin.ext
    have := (c ⟨0, by omega⟩).isLt; omega
  have hedge_del : ∀ u w : Fin (2 * m + 3), (oddCycle m).adj u w = true →
      Colorable (deleteEdge (oddCycle m) u w) 2 := by
    intro u w huw
    dsimp [oddCycle, oddCycleAdj] at huw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huw
    rcases huw with ((h1 | h2) | h3) | h4
    · let f : Fin (2 * m + 3) → Fin 2 := fun x =>
        if x.val ≤ u.val then ⟨(x.val + 1) % 2, by omega⟩ else ⟨x.val % 2, by omega⟩
      refine ⟨f, fun x y hxy heq => ?_⟩
      have hval : (f x).val = (f y).val := congrArg Fin.val heq
      dsimp [f] at hval
      have hnot_del : (((x.val == u.val && y.val == w.val) ||
          (x.val == w.val && y.val == u.val)) = false) := by
        dsimp [deleteEdge] at hxy
        cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
        · rfl
        · rw [hb] at hxy; cases hxy
      have hadjC : (oddCycle m).adj x y = true := by
        dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
      dsimp [oddCycle, oddCycleAdj] at hadjC
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadjC
      have hne_pair : ¬ ((x.val = u.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = u.val)) := by
        intro hp; revert hnot_del; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hxlt := x.isLt; have hylt := y.isLt
      by_cases hxu : x.val ≤ u.val <;> by_cases hyu : y.val ≤ u.val <;>
        (simp only [hxu, hyu, ↓reduceIte] at hval; omega)
    · let f : Fin (2 * m + 3) → Fin 2 := fun x =>
        if x.val ≤ w.val then ⟨(x.val + 1) % 2, by omega⟩ else ⟨x.val % 2, by omega⟩
      refine ⟨f, fun x y hxy heq => ?_⟩
      have hval : (f x).val = (f y).val := congrArg Fin.val heq
      dsimp [f] at hval
      have hnot_del : (((x.val == u.val && y.val == w.val) ||
          (x.val == w.val && y.val == u.val)) = false) := by
        dsimp [deleteEdge] at hxy
        cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
        · rfl
        · rw [hb] at hxy; cases hxy
      have hadjC : (oddCycle m).adj x y = true := by
        dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
      dsimp [oddCycle, oddCycleAdj] at hadjC
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadjC
      have hne_pair : ¬ ((x.val = u.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = u.val)) := by
        intro hp; revert hnot_del; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      have hxlt := x.isLt; have hylt := y.isLt
      by_cases hxw : x.val ≤ w.val <;> by_cases hyw : y.val ≤ w.val <;>
        (simp only [hxw, hyw, ↓reduceIte] at hval; omega)
    · let f : Fin (2 * m + 3) → Fin 2 := fun x => ⟨x.val % 2, by omega⟩
      refine ⟨f, fun x y hxy heq => ?_⟩
      have hval : (f x).val = (f y).val := congrArg Fin.val heq
      dsimp [f] at hval
      have hnot_del : (((x.val == u.val && y.val == w.val) ||
          (x.val == w.val && y.val == u.val)) = false) := by
        dsimp [deleteEdge] at hxy
        cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
        · rfl
        · rw [hb] at hxy; cases hxy
      have hadjC : (oddCycle m).adj x y = true := by
        dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
      dsimp [oddCycle, oddCycleAdj] at hadjC
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadjC
      have hne_pair : ¬ ((x.val = u.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = u.val)) := by
        intro hp; revert hnot_del; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      omega
    · let f : Fin (2 * m + 3) → Fin 2 := fun x => ⟨x.val % 2, by omega⟩
      refine ⟨f, fun x y hxy heq => ?_⟩
      have hval : (f x).val = (f y).val := congrArg Fin.val heq
      dsimp [f] at hval
      have hnot_del : (((x.val == u.val && y.val == w.val) ||
          (x.val == w.val && y.val == u.val)) = false) := by
        dsimp [deleteEdge] at hxy
        cases hb : ((x.val == u.val && y.val == w.val) || (x.val == w.val && y.val == u.val))
        · rfl
        · rw [hb] at hxy; cases hxy
      have hadjC : (oddCycle m).adj x y = true := by
        dsimp [deleteEdge] at hxy; rw [hnot_del] at hxy; exact hxy
      dsimp [oddCycle, oddCycleAdj] at hadjC
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadjC
      have hne_pair : ¬ ((x.val = u.val ∧ y.val = w.val) ∨ (x.val = w.val ∧ y.val = u.val)) := by
        intro hp; revert hnot_del; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
      omega
  refine ⟨by omega, hcol3, hnot2, ?_, hedge_del⟩
  intro v
  by_cases hv : v.val = 2 * m + 2
  · let w : Fin (2 * m + 3) := ⟨0, by omega⟩
    have hadj : (oddCycle m).adj v w = true := by
      dsimp [oddCycle, oddCycleAdj, w]; simp [hv]
    exact induceVertColorable_of_edgeDel (oddCycle m) v w hadj (hedge_del v w hadj)
  · let w : Fin (2 * m + 3) := ⟨v.val + 1, by have := v.isLt; omega⟩
    have hadj : (oddCycle m).adj v w = true := by
      dsimp [oddCycle, oddCycleAdj, w]; simp
    exact induceVertColorable_of_edgeDel (oddCycle m) v w hadj (hedge_del v w hadj)

theorem oddWheel_isFourCritical (m : Nat) :
    IsKCritical (graphJoin (oddCycle m) K1Graph) 4 :=
  graphJoin_isKCritical (oddCycle m) K1Graph (oddCycle_isThreeCritical m) K1_isOneCritical

theorem conedOddWheel_isFiveCritical (m : Nat) :
    IsKCritical (graphJoin (graphJoin (oddCycle m) K1Graph) K1Graph) 5 :=
  graphJoin_isKCritical _ K1Graph (oddWheel_isFourCritical m) K1_isOneCritical

theorem diracBipartiteCycleJoin_isSixCritical (a b : Nat) :
    IsKCritical (graphJoin (oddCycle a) (oddCycle b)) 6 :=
  graphJoin_isKCritical (oddCycle a) (oddCycle b)
    (oddCycle_isThreeCritical a) (oddCycle_isThreeCritical b)

theorem threeFoldOddCycleJoin_isNineCritical (a b c : Nat) :
    IsKCritical (graphJoin (graphJoin (oddCycle a) (oddCycle b)) (oddCycle c)) 9 :=
  graphJoin_isKCritical _ (oddCycle c)
    (diracBipartiteCycleJoin_isSixCritical a b) (oddCycle_isThreeCritical c)

-- 5. Decide-Free Proof for Unique 10-Vertex 20-Edge 4-Critical Witness T_10 (I?Becw}Yo)
def natAllBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => natAllBelow p m && p m

theorem natAllBelow_spec (p : Nat → Bool) :
    ∀ (n : Nat), natAllBelow p n = true → ∀ i < n, p i = true
  | 0, _, _, hi => by omega
  | m + 1, hall, i, hi => by
    dsimp [natAllBelow] at hall
    simp only [Bool.and_eq_true] at hall
    by_cases him : i = m
    · rw [him]; exact hall.2
    · exact natAllBelow_spec p m hall.1 i (by omega)

def checkProperColNat (n k : Nat) (adj : Nat → Nat → Bool) (c : Nat → Nat) : Bool :=
  natAllBelow (fun x => Nat.ble (c x + 1) k) n &&
  natAllBelow (fun u => natAllBelow (fun v => !(adj u v) || !(c u == c v)) n) n

theorem checkProperColNat_sound {n k : Nat} (G : SimpleFinGraph n)
    (adjN : Nat → Nat → Bool) (hadj : ∀ u v : Fin n, G.adj u v = adjN u.val v.val)
    (c : Nat → Nat) (hok : checkProperColNat n k adjN c = true) : Colorable G k := by
  dsimp [checkProperColNat] at hok
  simp only [Bool.and_eq_true] at hok
  have hlt : ∀ u : Fin n, c u.val < k := by
    intro u
    have h1 := natAllBelow_spec (fun x => Nat.ble (c x + 1) k) n hok.1 u.val u.isLt
    exact Nat.le_of_ble_eq_true h1
  refine ⟨fun u => ⟨c u.val, hlt u⟩, fun u v huv heq => ?_⟩
  have hval : c u.val = c v.val := congrArg Fin.val heq
  have hu := natAllBelow_spec _ n hok.2 u.val u.isLt
  have hv := natAllBelow_spec _ n hu v.val v.isLt
  rw [hadj u v] at huv
  rw [huv, hval] at hv
  simp at hv

def toftCrownAdjNat (u v : Nat) : Bool :=
  if u < 5 then
    if v < 5 then
      (u + 1 == v) || (v + 1 == u) || (u == 0 && v == 4) || (v == 0 && u == 4)
    else if v < 10 then
      let i := v - 5
      (u == i) || (u == (i + 1) % 5) || (u == (i + 3) % 5)
    else false
  else if u < 10 then
    if v < 5 then
      let i := u - 5
      (v == i) || (v == (i + 1) % 5) || (v == (i + 3) % 5)
    else false
  else false

def toftCrown10 : SimpleFinGraph 10 where
  adj u v := toftCrownAdjNat u.val v.val
  symm u v := by
    have hu10 := u.isLt; have hv10 := v.isLt
    dsimp [toftCrownAdjNat]
    by_cases hu : u.val < 5 <;> by_cases hv : v.val < 5
    · simp only [hu, hv, ↓reduceIte]
      by_cases h1 : (u.val + 1 == v.val) || (v.val + 1 == u.val) ||
          (u.val == 0 && v.val == 4) || (v.val == 0 && u.val == 4)
      · have h2 : ((v.val + 1 == u.val) || (u.val + 1 == v.val) ||
            (v.val == 0 && u.val == 4) || (u.val == 0 && v.val == 4)) = true := by
          revert h1; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
        simp [h1, h2]
      · have h2 : ¬ (((v.val + 1 == u.val) || (u.val + 1 == v.val) ||
            (v.val == 0 && u.val == 4) || (u.val == 0 && v.val == 4)) = true) := by
          intro hc; apply h1; revert hc
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
        simp [h1, h2]
    · simp only [hu, hv, hv10, ↓reduceIte]
    · simp only [hu, hv, hu10, ↓reduceIte]
    · simp only [hu, hv, hu10, hv10, ↓reduceIte]
  irrefl u := by
    have hu10 := u.isLt
    dsimp [toftCrownAdjNat]
    by_cases hu : u.val < 5
    · simp only [hu, ↓reduceIte]
      cases hb : ((u.val + 1 == u.val) || (u.val + 1 == u.val) ||
          (u.val == 0 && u.val == 4) || (u.val == 0 && u.val == 4))
      · rfl
      · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb; omega
    · simp only [hu, hu10, ↓reduceIte]

theorem c5_singleton_rainbow_lemma (a0 a1 a2 a3 a4 : Nat)
    (_b0 : a0 < 3) (_b1 : a1 < 3) (_b2 : a2 < 3) (_b3 : a3 < 3) (_b4 : a4 < 3)
    (h01 : a0 ≠ a1) (h12 : a1 ≠ a2) (h23 : a2 ≠ a3) (h34 : a3 ≠ a4) (h40 : a4 ≠ a0) :
    (a0 ≠ a3 ∧ a1 ≠ a3) ∨ (a1 ≠ a4 ∧ a2 ≠ a4) ∨ (a2 ≠ a0 ∧ a3 ≠ a0) ∨
    (a3 ≠ a1 ∧ a4 ≠ a1) ∨ (a4 ≠ a2 ∧ a0 ≠ a2) := by
  by_cases h03 : a0 = a3 <;> by_cases h14 : a1 = a4 <;> by_cases h20 : a2 = a0 <;> omega

theorem toftCrown10_not_three_colorable : ¬ Colorable toftCrown10 3 := by
  rintro ⟨c, hc⟩
  have eC : ∀ a b : Nat, (ha : a < 10) → (hb : b < 10) →
      toftCrownAdjNat a b = true → (c ⟨a, ha⟩).val ≠ (c ⟨b, hb⟩).val := by
    intro a b ha hb hadj heq
    exact hc ⟨a, ha⟩ ⟨b, hb⟩ hadj (Fin.ext heq)
  have h01 := eC 0 1 (by omega) (by omega) rfl
  have h12 := eC 1 2 (by omega) (by omega) rfl
  have h23 := eC 2 3 (by omega) (by omega) rfl
  have h34 := eC 3 4 (by omega) (by omega) rfl
  have h40 := eC 4 0 (by omega) (by omega) rfl
  have hsing := c5_singleton_rainbow_lemma
    (c ⟨0, by omega⟩).val (c ⟨1, by omega⟩).val (c ⟨2, by omega⟩).val
    (c ⟨3, by omega⟩).val (c ⟨4, by omega⟩).val
    (c ⟨0, by omega⟩).isLt (c ⟨1, by omega⟩).isLt (c ⟨2, by omega⟩).isLt
    (c ⟨3, by omega⟩).isLt (c ⟨4, by omega⟩).isLt
    h01 h12 h23 h34 h40
  rcases hsing with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
  · have := eC 5 0 (by omega) (by omega) rfl; have := eC 5 1 (by omega) (by omega) rfl
    have := eC 5 3 (by omega) (by omega) rfl
    have := (c ⟨0, by omega⟩).isLt; have := (c ⟨1, by omega⟩).isLt
    have := (c ⟨3, by omega⟩).isLt; have := (c ⟨5, by omega⟩).isLt; omega
  · have := eC 6 1 (by omega) (by omega) rfl; have := eC 6 2 (by omega) (by omega) rfl
    have := eC 6 4 (by omega) (by omega) rfl
    have := (c ⟨1, by omega⟩).isLt; have := (c ⟨2, by omega⟩).isLt
    have := (c ⟨4, by omega⟩).isLt; have := (c ⟨6, by omega⟩).isLt; omega
  · have := eC 7 2 (by omega) (by omega) rfl; have := eC 7 3 (by omega) (by omega) rfl
    have := eC 7 0 (by omega) (by omega) rfl
    have := (c ⟨2, by omega⟩).isLt; have := (c ⟨3, by omega⟩).isLt
    have := (c ⟨0, by omega⟩).isLt; have := (c ⟨7, by omega⟩).isLt; omega
  · have := eC 8 3 (by omega) (by omega) rfl; have := eC 8 4 (by omega) (by omega) rfl
    have := eC 8 1 (by omega) (by omega) rfl
    have := (c ⟨3, by omega⟩).isLt; have := (c ⟨4, by omega⟩).isLt
    have := (c ⟨1, by omega⟩).isLt; have := (c ⟨8, by omega⟩).isLt; omega
  · have := eC 9 4 (by omega) (by omega) rfl; have := eC 9 0 (by omega) (by omega) rfl
    have := eC 9 2 (by omega) (by omega) rfl
    have := (c ⟨4, by omega⟩).isLt; have := (c ⟨0, by omega⟩).isLt
    have := (c ⟨2, by omega⟩).isLt; have := (c ⟨9, by omega⟩).isLt; omega

def toftCrownDelNat (u w x : Nat) : Nat :=
  if u < 5 && w < 5 then
    let j := if (u == 0 && w == 4) || (w == 0 && u == 4) then 4
             else if u < w then u else w
    if x < 5 then ((x + 5 - (j + 1)) % 5) % 2 else 2
  else
    let i := if u ≥ 5 then u - 5 else w - 5
    let b := if u < 5 then u else w
    if x < 5 then
      let d := (x + 5 - i) % 5
      if d == 0 then 0 else if d == 1 then 1 else if d == 2 then 0 else if d == 3 then 2 else 1
    else
      let r := (x - 5 + 5 - i) % 5
      if r == 0 then
        let db := (b + 5 - i) % 5
        if db == 0 then 0 else if db == 1 then 1 else 2
      else if r == 1 then 2 else if r == 2 then 1 else if r == 3 then 0 else 2

def toftDelAdjNat (u0 w0 a b : Nat) : Bool :=
  if (a == u0 && b == w0) || (a == w0 && b == u0) then false else toftCrownAdjNat a b

def checkAllToftEdgeDelNat : Bool :=
  natAllBelow (fun u => natAllBelow (fun w =>
    !(toftCrownAdjNat u w) ||
    checkProperColNat 10 3 (toftDelAdjNat u w) (toftCrownDelNat u w)) 10) 10

theorem checkAllToftEdgeDelNat_true : checkAllToftEdgeDelNat = true := rfl

theorem toftCrown10_isFourCritical : IsKCritical toftCrown10 4 := by
  have hcol4 : Colorable toftCrown10 4 := by
    apply checkProperColNat_sound toftCrown10 toftCrownAdjNat (fun _ _ => rfl)
      (fun x => if x == 4 then 2 else if x < 5 then x % 2 else 3)
    rfl
  have hedge_del : ∀ u w : Fin 10, toftCrown10.adj u w = true →
      Colorable (deleteEdge toftCrown10 u w) 3 := by
    intro u w huw
    have h1 := natAllBelow_spec _ 10 checkAllToftEdgeDelNat_true u.val u.isLt
    have h2 := natAllBelow_spec _ 10 h1 w.val w.isLt
    dsimp [toftCrown10] at huw
    rw [huw] at h2; simp at h2
    exact checkProperColNat_sound (deleteEdge toftCrown10 u w)
      (toftDelAdjNat u.val w.val) (fun _ _ => rfl) (toftCrownDelNat u.val w.val) h2
  refine ⟨by omega, hcol4, toftCrown10_not_three_colorable, ?_, hedge_del⟩
  intro v
  let wNat := if v.val < 5 then (v.val + 1) % 5 else v.val - 5
  have hwLt : wNat < 10 := by dsimp [wNat]; have := v.isLt; split <;> omega
  let w : Fin 10 := ⟨wNat, hwLt⟩
  have hadj : toftCrown10.adj v w = true := by
    have hall : natAllBelow (fun z =>
        toftCrownAdjNat z (if z < 5 then (z + 1) % 5 else z - 5)) 10 = true := rfl
    exact natAllBelow_spec _ 10 hall v.val v.isLt
  exact induceVertColorable_of_edgeDel toftCrown10 v w hadj (hedge_del v w hadj)

theorem toftCrown10_missingPairs : missingPairs toftCrown10 = 25 := by
  have h : countMissingBelow toftCrownAdjNat 10 = 25 := rfl
  have hcongr : missingPairs toftCrown10 = countMissingBelow toftCrownAdjNat 10 := by
    let f := fun i j =>
      if hi : i < 10 then if hj : j < 10 then toftCrown10.adj ⟨i, hi⟩ ⟨j, hj⟩ else true else true
    have step : ∀ k ≤ 10, countMissingBelow f k = countMissingBelow toftCrownAdjNat k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ u ih =>
        intro hle; dsimp [countMissingBelow]; rw [ih (by omega)]
        have hi : countInnerMissing f u u = countInnerMissing toftCrownAdjNat u u := by
          apply countInnerMissing_congr; intro v hvu
          have hu10 : u < 10 := by omega
          have hv10 : v < 10 := by omega
          dsimp [f, toftCrown10]
          simp only [hv10, hu10, ↓reduceIte]
        rw [hi]
    exact step 10 (Nat.le_refl 10)
  rw [hcongr, h]

end AlpLab.Konu12.Erdos917

#print axioms AlpLab.Konu12.Erdos917.neighborhood_colorable_sub_two
#print axioms AlpLab.Konu12.Erdos917.nonNeighbors_not_independent
#print axioms AlpLab.Konu12.Erdos917.no_single_nonNeighbor
#print axioms AlpLab.Konu12.Erdos917.universal_induce_isKCritical
#print axioms AlpLab.Konu12.Erdos917.no_k_critical_on_k_plus_one
#print axioms AlpLab.Konu12.Erdos917.graphJoin_not_colorable
#print axioms AlpLab.Konu12.Erdos917.graphJoin_isKCritical
#print axioms AlpLab.Konu12.Erdos917.graphJoin_missingPairs_eq_add
#print axioms AlpLab.Konu12.Erdos917.oddCycle_isThreeCritical
#print axioms AlpLab.Konu12.Erdos917.oddWheel_isFourCritical
#print axioms AlpLab.Konu12.Erdos917.conedOddWheel_isFiveCritical
#print axioms AlpLab.Konu12.Erdos917.diracBipartiteCycleJoin_isSixCritical
#print axioms AlpLab.Konu12.Erdos917.threeFoldOddCycleJoin_isNineCritical
#print axioms AlpLab.Konu12.Erdos917.toftCrown10_isFourCritical
#print axioms AlpLab.Konu12.Erdos917.toftCrown10_missingPairs

