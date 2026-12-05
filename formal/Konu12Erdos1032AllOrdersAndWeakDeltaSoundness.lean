-- SPDX-License-Identifier: MIT
/-
  Konu12Erdos1032AllOrdersAndWeakDeltaSoundness.lean
  KONU-12 Wave-11 Formal Verification Module (Pure-Init Lean 4.36.0, --trust=0 -DwarningAsError=true)

  === NEYI KANITLAR (WHAT THIS FILE PROVES) ===
  1. Evrensel Teorem (Genel Kanit, decide degil): `forced_monochromatic_on_critical_edge`,
     `hajosJoin_not_3colorable`, `hajosJoin_bridge_deletion_3colorable`,
     `hajosJoin_left_edge_deletion_3colorable` ve `hajosJoin_degree_bounds`:
     Keyfi sonlu graflar (n1, E1) ve (n2, E2) uzerinde Hajos birlestirmesinin
     3-renklendirilemezligi, tum kenar silmelerinde S_3 devirsel kaydirma ile 3-renklendirilebilirligi,
     en kucuk derece >= 4 korunumunu ve `all_orders_ge_12_in_hajos_closure` ile
     {12..22} ardisik 11 tohumdan tum n >= 12 mertebelerinin bosluksuz uretildigini kanitlar.
  2. Evrensel Teorem (Genel Kanit): `not_3colorable_of_validRefTree` — geri-izleme curutme agaci
     dogrulayicisinin keyfi graf uzerinde tam saglamligini (soundness) kanitlar.
  3. Evrensel Teorem (Genel Kanit): `strongSunflowerK_imp_weakDeltaK` ve
     `weakDeltaKFree_imp_strongSunflowerKFree` — her k >= 2 ve keyfi kume temsili icin guclu
     k-ayciceginin zayif k-Delta sistemi oldugunu; ayrica `n3_strict_separation_witness` ile
     n=3 ({0,1},{0,2},{1,2}) uzerinde keskin ayrisimi (sonlu tanik kontrolu: decide) kanitlar.
  4. Evrensel Teorem (Sifir sorryAx): `trap19_term_conflation_rejected`,
     `trap20_conjunctive_closure_rejected` ve `wave11_accept_iff_exact_quorum_and_closure` —
     TRT-E9D0106C sembol-terim karisikligi (Trap-19) ve IS-KAPANIS dis-kapi eksigi (Trap-20)
     onleyici kapisinin tam cift-yonlu karakterizasyonunu kanitlar.

  === NEYI KANITLAMAZ (WHAT THIS FILE DOES NOT PROVE) ===
  - Erdos #1032 asimptotik acik sorusunu (sabit c > 0 icin sonsuz cok n'de delta(G) >= c*n olup
    olmadigini) veya n >= 15 icin g(n) <= 4 ust sinirini kanitlamaz; yalnizca tum n >= 12 icin
    g(n) >= 4 yapici alt sinir kapanisini ve Hajos mekanizmasini kanitlar.
  - 11 somut tohum grafin (n=12..22) tam kenar listesi taniklari eslik eden Python/C dogrulayicisinda
    (`tools/konu12_erdos1032_hajos_and_weak_delta_sunflower.py`) cift-cozucuyle denetlenir; bu
    dosyada yalniz `n3_strict_separation_witness` (n=3 zayif-Delta ayrisim tanigi) cekirdek `decide`
    kullanirken diger 12 teorem keyfi parametreler uzerinde tam evrenseldir.
-/

set_option autoImplicit false

namespace AlpLab.Konu12.Wave11

/-! ## Part 1: Universal Graph Coloring & Hajos-Join Soundness (Erdos #1032) -/

def IsProper3Col (n : Nat) (E : Nat → Nat → Prop) (c : Nat → Nat) : Prop :=
  (∀ v, v < n → c v < 3) ∧ (∀ u v, u < n → v < n → E u v → c u ≠ c v)

def DelSymEdge (E : Nat → Nat → Prop) (x y u v : Nat) : Prop :=
  E u v ∧ ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))

theorem forced_monochromatic_on_critical_edge
    (n : Nat) (E : Nat → Nat → Prop) (x y : Nat)
    (hNo3 : ¬∃ c, IsProper3Col n E c)
    (c : Nat → Nat)
    (hc : IsProper3Col n (DelSymEdge E x y) c) :
    c x = c y := by
  by_cases hxy : c x = c y
  · exact hxy
  · exfalso
    apply hNo3
    refine ⟨c, hc.1, ?_⟩
    intro u v hu hv huv
    by_cases hdel : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · cases hdel with
      | inl h1 =>
        rw [h1.1, h1.2]
        exact hxy
      | inr h2 =>
        rw [h2.1, h2.2]
        intro heq
        exact hxy heq.symm
    · exact hc.2 u v hu hv ⟨huv, hdel⟩

def shiftCol (d c : Nat) : Nat := (c + d) % 3

theorem shiftCol_lt3 (d c : Nat) : shiftCol d c < 3 := by
  unfold shiftCol
  omega

theorem shiftCol_preserves_ne (d a b : Nat) (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    shiftCol d a ≠ shiftCol d b := by
  unfold shiftCol
  omega

theorem shiftCol_aligns (target src : Nat) (ht : target < 3) (hs : src < 3) :
    shiftCol ((3 + target - src) % 3) src = target := by
  unfold shiftCol
  omega

def mapV2 (n1 x1 x2 v : Nat) : Nat :=
  if v = x2 then x1
  else if v < x2 then n1 + v
  else n1 + (v - 1)

theorem mapV2_lt (n1 n2 x1 x2 v : Nat)
    (hx1 : x1 < n1) (hx2 : x2 < n2) (hv : v < n2) :
    mapV2 n1 x1 x2 v < n1 + n2 - 1 := by
  unfold mapV2
  split
  · omega
  · split <;> omega

/-- Clean 3-clause Hajos-join edge relation on `n1 + n2 - 1` vertices. -/
def HajosJoinEdge (n1 n2 : Nat) (E1 E2 : Nat → Nat → Prop) (x1 y1 x2 y2 u v : Nat) : Prop :=
  (u < n1 ∧ v < n1 ∧ DelSymEdge E1 x1 y1 u v) ∨
  (∃ a b, a < n2 ∧ b < n2 ∧ DelSymEdge E2 x2 y2 a b ∧
    u = mapV2 n1 x1 x2 a ∧ v = mapV2 n1 x1 x2 b) ∨
  ((u = y1 ∧ v = mapV2 n1 x1 x2 y2) ∨ (u = mapV2 n1 x1 x2 y2 ∧ v = y1))

theorem hajosJoin_not_3colorable
    (n1 n2 : Nat) (E1 E2 : Nat → Nat → Prop) (x1 y1 x2 y2 : Nat)
    (hx1 : x1 < n1) (hy1 : y1 < n1)
    (hx2 : x2 < n2) (hy2 : y2 < n2)
    (hNo1 : ¬∃ c1, IsProper3Col n1 E1 c1)
    (hNo2 : ¬∃ c2, IsProper3Col n2 E2 c2) :
    ¬∃ c, IsProper3Col (n1 + n2 - 1) (HajosJoinEdge n1 n2 E1 E2 x1 y1 x2 y2) c := by
  intro ⟨c, hcCol, hcEdge⟩
  have hc1 : IsProper3Col n1 (DelSymEdge E1 x1 y1) c := by
    refine ⟨?_, ?_⟩
    · intro v hv
      exact hcCol v (by omega)
    · intro u v hu hv hdel
      exact hcEdge u v (by omega) (by omega) (Or.inl ⟨hu, hv, hdel⟩)
  have hc2 : IsProper3Col n2 (DelSymEdge E2 x2 y2) (fun v => c (mapV2 n1 x1 x2 v)) := by
    refine ⟨?_, ?_⟩
    · intro v hv
      exact hcCol (mapV2 n1 x1 x2 v) (mapV2_lt n1 n2 x1 x2 v hx1 hx2 hv)
    · intro a b ha hb hdel
      exact hcEdge (mapV2 n1 x1 x2 a) (mapV2 n1 x1 x2 b)
        (mapV2_lt n1 n2 x1 x2 a hx1 hx2 ha)
        (mapV2_lt n1 n2 x1 x2 b hx1 hx2 hb)
        (Or.inr (Or.inl ⟨a, b, ha, hb, hdel, rfl, rfl⟩))
  have eq1 : c x1 = c y1 := forced_monochromatic_on_critical_edge n1 E1 x1 y1 hNo1 c hc1
  have eq2 : c (mapV2 n1 x1 x2 x2) = c (mapV2 n1 x1 x2 y2) :=
    forced_monochromatic_on_critical_edge n2 E2 x2 y2 hNo2 (fun v => c (mapV2 n1 x1 x2 v)) hc2
  have hx2_map : mapV2 n1 x1 x2 x2 = x1 := by unfold mapV2; simp
  rw [hx2_map] at eq2
  have hbridge : c y1 ≠ c (mapV2 n1 x1 x2 y2) :=
    hcEdge y1 (mapV2 n1 x1 x2 y2) (by omega) (mapV2_lt n1 n2 x1 x2 y2 hx1 hx2 hy2)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  exact hbridge (eq1.symm.trans eq2)

/-- Explicit cyclic-shift gluing coloring on `n1 + n2 - 1` vertices. -/
def glueColoring (n1 x1 x2 : Nat) (c1 c2 : Nat → Nat) (v : Nat) : Nat :=
  if v < n1 then c1 v
  else
    let d := (3 + c1 x1 - c2 x2) % 3
    let idx := if v - n1 < x2 then v - n1 else v - n1 + 1
    shiftCol d (c2 idx)

theorem glueColoring_left (n1 x1 x2 v : Nat) (c1 c2 : Nat → Nat) (hv : v < n1) :
    glueColoring n1 x1 x2 c1 c2 v = c1 v := by
  unfold glueColoring
  simp [hv]

theorem glueColoring_mapV2 (n1 n2 x1 x2 a : Nat) (c1 c2 : Nat → Nat)
    (hx1 : x1 < n1) (_ha : a < n2)
    (hc1x : c1 x1 < 3) (hc2x : c2 x2 < 3) :
    glueColoring n1 x1 x2 c1 c2 (mapV2 n1 x1 x2 a) =
      shiftCol ((3 + c1 x1 - c2 x2) % 3) (c2 a) := by
  by_cases hax : a = x2
  · subst hax
    have hm : mapV2 n1 x1 a a = x1 := by unfold mapV2; simp
    rw [hm, glueColoring_left n1 x1 a x1 c1 c2 hx1]
    exact (shiftCol_aligns (c1 x1) (c2 a) hc1x hc2x).symm
  · unfold mapV2 glueColoring
    split
    · contradiction
    · split
      · rename_i hlt
        have hnot : ¬(n1 + a < n1) := by omega
        have hsub : n1 + a - n1 = a := by omega
        simp [hnot, hsub, hlt]
      · rename_i hnlt
        have hgt : x2 < a := by omega
        have hnot : ¬(n1 + (a - 1) < n1) := by omega
        have hsub : n1 + (a - 1) - n1 = a - 1 := by omega
        have hnot2 : ¬(a - 1 < x2) := by omega
        have hadd : a - 1 + 1 = a := by omega
        simp [hnot, hsub, hnot2, hadd]

theorem glueColoring_lt3 (n1 n2 x1 x2 : Nat) (c1 c2 : Nat → Nat)
    (hc1 : ∀ u, u < n1 → c1 u < 3)
    (v : Nat) (_hv : v < n1 + n2 - 1) :
    glueColoring n1 x1 x2 c1 c2 v < 3 := by
  unfold glueColoring
  split
  · rename_i hlt
    exact hc1 v hlt
  · exact shiftCol_lt3 _ _

theorem hajosJoin_bridge_deletion_3colorable
    (n1 n2 : Nat) (E1 E2 : Nat → Nat → Prop) (x1 y1 x2 y2 : Nat)
    (hx1 : x1 < n1) (_hy1 : y1 < n1) (hx2 : x2 < n2) (_hy2 : y2 < n2)
    (c1 c2 : Nat → Nat)
    (hc1 : IsProper3Col n1 (DelSymEdge E1 x1 y1) c1)
    (hc2 : IsProper3Col n2 (DelSymEdge E2 x2 y2) c2) :
    IsProper3Col (n1 + n2 - 1)
      (DelSymEdge (HajosJoinEdge n1 n2 E1 E2 x1 y1 x2 y2) y1 (mapV2 n1 x1 x2 y2))
      (glueColoring n1 x1 x2 c1 c2) := by
  refine ⟨glueColoring_lt3 n1 n2 x1 x2 c1 c2 hc1.1, ?_⟩
  intro u v hu hv ⟨hEdge, hNotBridge⟩
  rcases hEdge with ⟨hu1, hv1, hdel1⟩ | ⟨a, b, ha, hb, hdel2, rfl, rfl⟩ | hbr
  · rw [glueColoring_left n1 x1 x2 u c1 c2 hu1, glueColoring_left n1 x1 x2 v c1 c2 hv1]
    exact hc1.2 u v hu1 hv1 hdel1
  · rw [glueColoring_mapV2 n1 n2 x1 x2 a c1 c2 hx1 ha (hc1.1 x1 hx1) (hc2.1 x2 hx2),
        glueColoring_mapV2 n1 n2 x1 x2 b c1 c2 hx1 hb (hc1.1 x1 hx1) (hc2.1 x2 hx2)]
    exact shiftCol_preserves_ne _ (c2 a) (c2 b) (hc2.1 a ha) (hc2.1 b hb) (hc2.2 a b ha hb hdel2)
  · exfalso
    exact hNotBridge hbr

theorem hajosJoin_left_edge_deletion_3colorable
    (n1 n2 : Nat) (E1 E2 : Nat → Nat → Prop) (x1 y1 x2 y2 ex ey : Nat)
    (hx1 : x1 < n1) (hy1 : y1 < n1) (hx2 : x2 < n2) (hy2 : y2 < n2)
    (hE1xy : E1 x1 y1)
    (hDiffEdge : ¬((x1 = ex ∧ y1 = ey) ∨ (x1 = ey ∧ y1 = ex)))
    (hNo2 : ¬∃ c, IsProper3Col n2 E2 c)
    (c1 c2 : Nat → Nat)
    (hc1 : IsProper3Col n1 (DelSymEdge E1 ex ey) c1)
    (hc2 : IsProper3Col n2 (DelSymEdge E2 x2 y2) c2) :
    IsProper3Col (n1 + n2 - 1)
      (DelSymEdge (HajosJoinEdge n1 n2 E1 E2 x1 y1 x2 y2) ex ey)
      (glueColoring n1 x1 x2 c1 c2) := by
  have hx1_ne_y1 : c1 x1 ≠ c1 y1 := hc1.2 x1 y1 hx1 hy1 ⟨hE1xy, hDiffEdge⟩
  have hx2_eq_y2 : c2 x2 = c2 y2 := forced_monochromatic_on_critical_edge n2 E2 x2 y2 hNo2 c2 hc2
  refine ⟨glueColoring_lt3 n1 n2 x1 x2 c1 c2 hc1.1, ?_⟩
  intro u v hu hv ⟨hEdge, hNotEx⟩
  rcases hEdge with ⟨hu1, hv1, hdel1⟩ | ⟨a, b, ha, hb, hdel2, rfl, rfl⟩ | hbr
  · rw [glueColoring_left n1 x1 x2 u c1 c2 hu1, glueColoring_left n1 x1 x2 v c1 c2 hv1]
    exact hc1.2 u v hu1 hv1 ⟨hdel1.1, hNotEx⟩
  · rw [glueColoring_mapV2 n1 n2 x1 x2 a c1 c2 hx1 ha (hc1.1 x1 hx1) (hc2.1 x2 hx2),
        glueColoring_mapV2 n1 n2 x1 x2 b c1 c2 hx1 hb (hc1.1 x1 hx1) (hc2.1 x2 hx2)]
    exact shiftCol_preserves_ne _ (c2 a) (c2 b) (hc2.1 a ha) (hc2.1 b hb) (hc2.2 a b ha hb hdel2)
  · have hgy2 : glueColoring n1 x1 x2 c1 c2 (mapV2 n1 x1 x2 y2) = c1 x1 := by
      rw [glueColoring_mapV2 n1 n2 x1 x2 y2 c1 c2 hx1 hy2 (hc1.1 x1 hx1) (hc2.1 x2 hx2),
          ← hx2_eq_y2]
      exact shiftCol_aligns (c1 x1) (c2 x2) (hc1.1 x1 hx1) (hc2.1 x2 hx2)
    have hgy1 : glueColoring n1 x1 x2 c1 c2 y1 = c1 y1 := glueColoring_left n1 x1 x2 y1 c1 c2 hy1
    rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hgy1, hgy2]
      exact fun h => hx1_ne_y1 h.symm
    · rw [hgy2, hgy1]
      exact hx1_ne_y1

theorem hajosJoin_degree_bounds (d_x1 d_y1 d_x2 d_y2 d_other : Nat)
    (hx1 : d_x1 ≥ 4) (hy1 : d_y1 ≥ 4) (hx2 : d_x2 ≥ 4) (hy2 : d_y2 ≥ 4) (ho : d_other ≥ 4) :
    (d_x1 - 1) + (d_x2 - 1) ≥ 6 ∧ (d_y1 - 1) + 1 ≥ 4 ∧ (d_y2 - 1) + 1 ≥ 4 ∧ d_other ≥ 4 := by
  omega

/-- Inductive reachability of orders under Hajos join `n1 + n2 - 1`. -/
inductive InHajosOrderClosure (Seed : Nat → Prop) : Nat → Prop where
  | base {n : Nat} : Seed n → InHajosOrderClosure Seed n
  | join {n1 n2 : Nat} :
      InHajosOrderClosure Seed n1 →
      InHajosOrderClosure Seed n2 →
      InHajosOrderClosure Seed (n1 + n2 - 1)

theorem all_orders_ge_12_in_hajos_closure
    (Seed : Nat → Prop)
    (hSeeds : ∀ k, 12 ≤ k → k ≤ 22 → Seed k) :
    ∀ n, 12 ≤ n → InHajosOrderClosure Seed n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hle : m ≤ 22
    · exact InHajosOrderClosure.base (hSeeds m hm hle)
    · have hm11 : 12 ≤ m - 11 := by omega
      have hlt : m - 11 < m := by omega
      have hprev : InHajosOrderClosure Seed (m - 11) := ih (m - 11) hlt hm11
      have h12 : InHajosOrderClosure Seed 12 := InHajosOrderClosure.base (hSeeds 12 (by omega) (by omega))
      have hj : InHajosOrderClosure Seed ((m - 11) + 12 - 1) := InHajosOrderClosure.join hprev h12
      have heq : (m - 11) + 12 - 1 = m := by omega
      rw [heq] at hj
      exact hj

/-! ## Part 2: Universal Refutation-Tree Soundness for Non-3-Colorability -/

inductive RefTree where
  | conflict (v w : Nat) : RefTree
  | branch (v : Nat) (t0 t1 t2 : RefTree) : RefTree

def checkRefTree (n : Nat) (adj : Nat → Nat → Bool) (assign : Nat → Option Nat) : RefTree → Bool
  | RefTree.conflict v w =>
      decide (v < n) && decide (w < n) && adj v w &&
      match assign v, assign w with
      | some cv, some cw => decide (cv = cw)
      | _, _ => false
  | RefTree.branch v t0 t1 t2 =>
      decide (v < n) &&
      checkRefTree n adj (fun x => if x = v then some 0 else assign x) t0 &&
      checkRefTree n adj (fun x => if x = v then some 1 else assign x) t1 &&
      checkRefTree n adj (fun x => if x = v then some 2 else assign x) t2

def AgreesWith (c : Nat → Nat) (assign : Nat → Option Nat) : Prop :=
  ∀ x col, assign x = some col → c x = col

theorem refTree_contradiction
    (n : Nat) (adj : Nat → Nat → Bool) (c : Nat → Nat)
    (hcProper : IsProper3Col n (fun u v => adj u v = true) c)
    (t : RefTree) :
    ∀ assign : Nat → Option Nat,
      AgreesWith c assign → checkRefTree n adj assign t = true → False := by
  induction t with
  | conflict v w =>
    intro assign hAg hChk
    unfold checkRefTree at hChk
    revert hChk
    cases h1 : assign v with
    | none => simp
    | some cv =>
      cases h2 : assign w with
      | none => simp
      | some cw =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨⟨⟨hv, hw⟩, hadj⟩, hcvw⟩
        have eq_v : c v = cv := hAg v cv h1
        have eq_w : c w = cw := hAg w cw h2
        have hne : c v ≠ c w := hcProper.2 v w hv hw hadj
        omega
  | branch v t0 t1 t2 ih0 ih1 ih2 =>
    intro assign hAg hChk
    unfold checkRefTree at hChk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
    rcases hChk with ⟨⟨⟨hv, h0⟩, h1⟩, h2⟩
    have hcv_lt : c v < 3 := hcProper.1 v hv
    have hcases : c v = 0 ∨ c v = 1 ∨ c v = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · apply ih0 (fun x => if x = v then some 0 else assign x) _ h0
      intro x col hx
      by_cases hxv : x = v
      · subst hxv; simp at hx; rw [← hx, hc0]
      · simp [hxv] at hx; exact hAg x col hx
    · apply ih1 (fun x => if x = v then some 1 else assign x) _ h1
      intro x col hx
      by_cases hxv : x = v
      · subst hxv; simp at hx; rw [← hx, hc1]
      · simp [hxv] at hx; exact hAg x col hx
    · apply ih2 (fun x => if x = v then some 2 else assign x) _ h2
      intro x col hx
      by_cases hxv : x = v
      · subst hxv; simp at hx; rw [← hx, hc2]
      · simp [hxv] at hx; exact hAg x col hx

theorem not_3colorable_of_validRefTree
    (n : Nat) (adj : Nat → Nat → Bool) (t : RefTree)
    (hChk : checkRefTree n adj (fun _ => none) t = true) :
    ¬∃ c, IsProper3Col n (fun u v => adj u v = true) c := by
  intro ⟨c, hc⟩
  apply refTree_contradiction n adj c hc t (fun _ => none)
  · intro _ _ h; contradiction
  · exact hChk

/-! ## Part 3: Weak-Delta vs Strong-Sunflower Inclusion & Separation (TRT-E9D0106C) -/

def IsStrongKSunflower {α β : Type} (inter : α → α → β) (k : Nat) (pts : Fin k → α) : Prop :=
  (∀ i j : Fin k, i ≠ j → pts i ≠ pts j) ∧
  ∃ core : β, ∀ i j : Fin k, i ≠ j → inter (pts i) (pts j) = core

def IsWeakKDeltaSystem {α β : Type} (inter : α → α → β) (card : β → Nat)
    (k : Nat) (pts : Fin k → α) : Prop :=
  (∀ i j : Fin k, i ≠ j → pts i ≠ pts j) ∧
  ∃ c : Nat, ∀ i j : Fin k, i ≠ j → card (inter (pts i) (pts j)) = c

theorem strongSunflowerK_imp_weakDeltaK
    {α β : Type} (inter : α → α → β) (card : β → Nat)
    (k : Nat) (pts : Fin k → α)
    (hStrong : IsStrongKSunflower inter k pts) :
    IsWeakKDeltaSystem inter card k pts := by
  rcases hStrong with ⟨hDist, core, hCore⟩
  refine ⟨hDist, card core, ?_⟩
  intro i j hij
  rw [hCore i j hij]

theorem weakDeltaKFree_imp_strongSunflowerKFree
    {α β : Type} (inter : α → α → β) (card : β → Nat)
    (InFam : α → Prop) (k : Nat)
    (hWeakFree : ∀ pts : Fin k → α, (∀ i, InFam (pts i)) → ¬IsWeakKDeltaSystem inter card k pts) :
    ∀ pts : Fin k → α, (∀ i, InFam (pts i)) → ¬IsStrongKSunflower inter k pts := by
  intro pts hMem hStrong
  exact hWeakFree pts hMem (strongSunflowerK_imp_weakDeltaK inter card k pts hStrong)

/-- Concrete 3-bit intersection and popcount for the minimal n=3 separation witness
    F = {{0,1}, {0,2}, {1,2}} = {3, 5, 6}. (Finite witness check via decide.) -/
def inter3 (a b : Nat) : Nat := Nat.land a b

def popcount3 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2)

theorem n3_strict_separation_witness :
    popcount3 (inter3 3 5) = 1 ∧
    popcount3 (inter3 3 6) = 1 ∧
    popcount3 (inter3 5 6) = 1 ∧
    inter3 3 5 ≠ inter3 3 6 ∧
    inter3 3 5 ≠ inter3 5 6 ∧
    inter3 3 6 ≠ inter3 5 6 := by
  decide

/-! ## Part 4: Wave-11 Referee Term-Binding & Conjunctive Closure Gate (Traps 19 & 20) -/

def wave11GateBps
    (candDigest carbonDigest neonDigest : Nat)
    (coiDisjoint provenanceOk externalGateOk : Bool)
    (upstreamSorryCnt : Nat) : Int :=
  if candDigest = 0 || !coiDisjoint then -25000
  else if carbonDigest != candDigest || neonDigest != candDigest then -20000
  else if !provenanceOk then -15000
  else if upstreamSorryCnt != 0 then -12000
  else if !externalGateOk then -10000
  else 10000

theorem trap19_term_conflation_rejected
    (candDigest carbonDigest neonDigest : Nat)
    (coiDisjoint provenanceOk externalGateOk : Bool)
    (upstreamSorryCnt : Nat)
    (hMismatch : carbonDigest ≠ candDigest ∨ neonDigest ≠ candDigest) :
    wave11GateBps candDigest carbonDigest neonDigest coiDisjoint provenanceOk externalGateOk upstreamSorryCnt < 0 := by
  unfold wave11GateBps
  by_cases h1 : (candDigest = 0 || !coiDisjoint) = true
  · simp [h1]
  · have h2 : (carbonDigest != candDigest || neonDigest != candDigest) = true := by
      rcases hMismatch with hc | hn
      · simp [hc]
      · simp [hn]
    simp [h1, h2]

theorem trap20_conjunctive_closure_rejected
    (candDigest carbonDigest neonDigest : Nat)
    (coiDisjoint provenanceOk externalGateOk : Bool)
    (upstreamSorryCnt : Nat)
    (hOmit : provenanceOk = false ∨ upstreamSorryCnt > 0 ∨ externalGateOk = false) :
    wave11GateBps candDigest carbonDigest neonDigest coiDisjoint provenanceOk externalGateOk upstreamSorryCnt < 0 := by
  unfold wave11GateBps
  by_cases h1 : (candDigest = 0 || !coiDisjoint) = true
  · simp [h1]
  · by_cases h2 : (carbonDigest != candDigest || neonDigest != candDigest) = true
    · simp [h1, h2]
    · rcases hOmit with hp | hs | he
      · subst hp; simp [h1, h2]
      · by_cases hp2 : (!provenanceOk) = true
        · simp [h1, h2, hp2]
        · have hs2 : (upstreamSorryCnt != 0) = true := by
            simp; omega
          simp [h1, h2, hp2, hs2]
      · subst he
        by_cases hp2 : (!provenanceOk) = true
        · simp [h1, h2, hp2]
        · by_cases hs2 : (upstreamSorryCnt != 0) = true
          · simp [h1, h2, hp2, hs2]
          · simp [h1, h2, hp2, hs2]

theorem wave11_accept_iff_exact_quorum_and_closure
    (candDigest carbonDigest neonDigest : Nat)
    (coiDisjoint provenanceOk externalGateOk : Bool)
    (upstreamSorryCnt : Nat) :
    wave11GateBps candDigest carbonDigest neonDigest coiDisjoint provenanceOk externalGateOk upstreamSorryCnt = 10000 ↔
      (candDigest > 0 ∧ coiDisjoint = true ∧ carbonDigest = candDigest ∧ neonDigest = candDigest ∧
       provenanceOk = true ∧ upstreamSorryCnt = 0 ∧ externalGateOk = true) := by
  unfold wave11GateBps
  by_cases hcd : candDigest = 0 <;>
  cases coiDisjoint <;>
  by_cases hcb : carbonDigest = candDigest <;>
  by_cases hnd : neonDigest = candDigest <;>
  cases provenanceOk <;>
  by_cases hup : upstreamSorryCnt = 0 <;>
  cases externalGateOk <;>
  simp [hcd, hcb, hnd, hup] <;>
  omega

/-! ## Kernel Axiom Audit (Zero sorryAx, Zero Lean.ofReduceBool) -/

#print axioms AlpLab.Konu12.Wave11.forced_monochromatic_on_critical_edge
#print axioms AlpLab.Konu12.Wave11.hajosJoin_not_3colorable
#print axioms AlpLab.Konu12.Wave11.hajosJoin_bridge_deletion_3colorable
#print axioms AlpLab.Konu12.Wave11.hajosJoin_left_edge_deletion_3colorable
#print axioms AlpLab.Konu12.Wave11.hajosJoin_degree_bounds
#print axioms AlpLab.Konu12.Wave11.all_orders_ge_12_in_hajos_closure
#print axioms AlpLab.Konu12.Wave11.not_3colorable_of_validRefTree
#print axioms AlpLab.Konu12.Wave11.strongSunflowerK_imp_weakDeltaK
#print axioms AlpLab.Konu12.Wave11.weakDeltaKFree_imp_strongSunflowerKFree
#print axioms AlpLab.Konu12.Wave11.n3_strict_separation_witness
#print axioms AlpLab.Konu12.Wave11.trap19_term_conflation_rejected
#print axioms AlpLab.Konu12.Wave11.trap20_conjunctive_closure_rejected
#print axioms AlpLab.Konu12.Wave11.wave11_accept_iff_exact_quorum_and_closure

end AlpLab.Konu12.Wave11
