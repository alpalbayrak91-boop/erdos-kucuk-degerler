module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
Scope (KANIT KURALI b):
- Proves: WrittenOnTheWallII.GraphConjecture16.conjecture16 (universal lower bound 2 * (r - 1) + maxL <= b G for every finite nontrivial connected SimpleGraph).
- Does NOT prove: equality-case characterization or extension to infinite graphs.
-/

@[expose] public section


open SimpleGraph

noncomputable def SimpleGraph.largestInducedBipartiteSubgraphSize {α : Type*}
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def SimpleGraph.b {α : Type*} (G : SimpleGraph α) : ℝ :=
  (SimpleGraph.largestInducedBipartiteSubgraphSize G : ℝ)

noncomputable def SimpleGraph.indepNeighborsCard {α : Type*} (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

namespace WrittenOnTheWallII.GraphConjecture16

section Helpers

open Classical

universe u

variable {V : Type u}

private lemma dist_eq_one_of_adj {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    G.dist a b = 1 := by
  have hle : G.dist a b ≤ 1 := by
    simpa using G.dist_le (Walk.cons h Walk.nil)
  have hne : G.dist a b ≠ 0 := by
    intro h0
    have := (G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr (Walk.cons h Walk.nil).reachable)
    exact h.ne this
  omega

private lemma dist_tri_of_reachable {G : SimpleGraph V} {a b c : V}
    (hab : G.Reachable a b) (hbc : G.Reachable b c) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨p, hp⟩ := hab.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hbc.exists_walk_length_eq_dist
  have hle := G.dist_le (p.append q)
  rw [Walk.length_append, hp, hq] at hle
  exact hle

private lemma dist_tri {G : SimpleGraph V} (hG : G.Connected) (a b c : V) :
    G.dist a c ≤ G.dist a b + G.dist b c :=
  dist_tri_of_reachable (hG a b) (hG b c)

private lemma coe_dist_eq_edist {G : SimpleGraph V} (hG : G.Connected) (a b : V) :
    (G.dist a b : ℕ∞) = G.edist a b := by
  rw [SimpleGraph.dist]
  exact ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (hG a b))

private lemma exists_dist_ge_of_le_eccent [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) {v : V} {k : ℕ} (hk : (k : ℕ∞) ≤ G.eccent v) :
    ∃ w : V, k ≤ G.dist v w := by
  by_contra h
  push Not at h
  have hle : G.eccent v ≤ (k - 1 : ℕ) := by
    rw [SimpleGraph.eccent]
    refine iSup_le fun w => ?_
    rw [← coe_dist_eq_edist hG v w]
    exact_mod_cast Nat.le_sub_one_of_lt (h w)
  have h1 : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := le_trans hk hle
  have h2 : k ≤ k - 1 := by exact_mod_cast h1
  have hk0 : k = 0 := by omega
  subst hk0
  exact absurd (Nat.zero_le (G.dist v v)) (not_le.mpr (h v))

private lemma eccent_le_of_forall_dist_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {v : V} {k : ℕ} (h : ∀ w : V, G.dist v w ≤ k) :
    G.eccent v ≤ (k : ℕ∞) := by
  rw [SimpleGraph.eccent]
  refine iSup_le fun w => ?_
  rw [← coe_dist_eq_edist hG v w]
  exact_mod_cast h w

private lemma dist_le_of_eccent_le {G : SimpleGraph V} (hG : G.Connected)
    {v w : V} {k : ℕ} (h : G.eccent v ≤ (k : ℕ∞)) : G.dist v w ≤ k := by
  have h1 : G.edist v w ≤ G.eccent v := le_iSup (fun x => G.edist v x) w
  have h2 : (G.dist v w : ℕ∞) ≤ (k : ℕ∞) := by
    rw [coe_dist_eq_edist hG v w]
    exact le_trans h1 h
  exact_mod_cast h2

private lemma exists_eccent_eq_radius [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, G.eccent v = G.radius := by
  have hne : (Set.range G.eccent).Nonempty := Set.range_nonempty _
  have hfin : (Set.range G.eccent).Finite := Set.finite_range _
  obtain ⟨m, hm, hmin⟩ := hfin.exists_minimalFor id (Set.range G.eccent) hne
  rcases hm with ⟨v, rfl⟩
  refine ⟨v, le_antisymm ?_ (iInf_le G.eccent v)⟩
  refine le_iInf fun w => ?_
  by_contra hlt
  push Not at hlt
  exact absurd (hmin ⟨w, rfl⟩ (le_of_lt hlt)) (not_le.mpr hlt)

private lemma radius_ne_top_of_connected [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) : G.radius ≠ ⊤ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hecc : G.eccent v ≤ (Fintype.card V : ℕ∞) := by
    refine eccent_le_of_forall_dist_le hG fun w => ?_
    obtain ⟨p, _⟩ := (hG v w).exists_walk_length_eq_dist
    have h1 : G.dist v w ≤ p.bypass.length := G.dist_le p.bypass
    have h2 : p.bypass.length < Fintype.card V := p.bypass_isPath.length_lt
    omega
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_trans (iInf_le G.eccent v) hecc)

private lemma radius_ge_one_of_nontrivial [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ G.radius.toNat := by
  obtain ⟨v, hv⟩ := exists_eccent_eq_radius G
  obtain ⟨w, hne⟩ := exists_ne v
  have h1 : 1 ≤ G.dist v w := by
    have h0 : G.dist v w ≠ 0 := by
      intro hz
      exact hne ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
        (not_not.mpr (hG v w))).symm
    omega
  have h2 : (1 : ℕ∞) ≤ G.radius := by
    rw [← hv]
    calc (1 : ℕ∞) ≤ (G.dist v w : ℕ∞) := by exact_mod_cast h1
      _ = G.edist v w := coe_dist_eq_edist hG v w
      _ ≤ G.eccent v := le_iSup (fun x => G.edist v x) w
  have htop := radius_ne_top_of_connected hG
  rw [← ENat.natCast_toNat htop] at h2
  exact_mod_cast h2

private lemma dist_getVert_le {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (i : ℕ) :
    G.dist a (p.getVert i) ≤ i := by
  induction p generalizing i with
  | nil => simp
  | @cons x y z h q ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [Walk.getVert_cons_succ]
      have hreach : G.Reachable y (q.getVert k) :=
        (q.takeUntil (q.getVert k) (Walk.getVert_mem_support q k)).reachable
      have htri := dist_tri_of_reachable (Walk.cons h Walk.nil).reachable hreach
      have h1 := dist_eq_one_of_adj h
      have h2 := ih k
      omega

private lemma dist_getVert_right_le {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) b ≤ p.length - i := by
  induction p generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst this; simp
  | cons h q ih =>
    cases i with
    | zero =>
      simpa using G.dist_le (Walk.cons h q)
    | succ k =>
      simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.add_sub_add_right]
      exact ih (by simpa using hi)

private lemma dist_getVert_eq_of_shortest {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) {i : ℕ} (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i ∧ G.dist (p.getVert i) b = p.length - i := by
  have h1 := dist_getVert_le p i
  have h2 := dist_getVert_right_le p hi
  have h3 := dist_tri hG a (p.getVert i) b
  omega

private lemma exists_adj_dist_pred {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (hpos : 1 ≤ G.dist a b) :
    ∃ c : V, G.Adj c b ∧ G.dist a c = G.dist a b - 1 := by
  obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
  refine ⟨p.getVert (p.length - 1), ?_, ?_⟩
  · have hstep : p.length - 1 < p.length := by omega
    have hadj := Walk.adj_getVert_succ p hstep
    have hlast : p.getVert (p.length - 1 + 1) = b := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p.length), Walk.getVert_length]
    rwa [hlast] at hadj
  · have hle : p.length - 1 ≤ p.length := Nat.sub_le p.length 1
    have h1 := (dist_getVert_eq_of_shortest hG p hp hle).1
    omega

/-! ### Contraction of closed neighborhood N[u] -/

private def contractGraph (G : SimpleGraph V) (u : V) :
    SimpleGraph (Option {v : V // 2 ≤ G.dist u v}) where
  Adj a b := match a, b with
    | none, none => False
    | none, some v => ∃ w : V, G.Adj u w ∧ G.Adj w v.1
    | some v, none => ∃ w : V, G.Adj u w ∧ G.Adj w v.1
    | some v₁, some v₂ => G.Adj v₁.1 v₂.1
  symm := ⟨fun a b h => by
    cases a with
    | none =>
      cases b with
      | none => exact h
      | some _ => exact h
    | some _ =>
      cases b with
      | none => exact h
      | some _ => exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a with
    | none => exact h
    | some _ => exact G.loopless.irrefl _ h⟩

private noncomputable def contractPot (G : SimpleGraph V) (u : V) :
    Option {v : V // 2 ≤ G.dist u v} → ℕ
  | none => 0
  | some v => G.dist u v.1 - 1

private lemma contractPot_le_of_walk {G : SimpleGraph V} (hG : G.Connected) {u : V}
    {a b : Option {v : V // 2 ≤ G.dist u v}} (p : (contractGraph G u).Walk a b) :
    contractPot G u b ≤ contractPot G u a + p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hstep : contractPot G u y ≤ contractPot G u x + 1 := by
      cases x with
      | none =>
        cases y with
        | none => exact False.elim hxy
        | some v =>
          rcases hxy with ⟨w, huw, hwv⟩
          have h1 : G.dist u v.1 ≤ 2 := by
            have := dist_tri hG u w v.1
            rw [dist_eq_one_of_adj huw, dist_eq_one_of_adj hwv] at this
            exact this
          have hv2 := v.2
          simp only [contractPot]; omega
      | some v₁ =>
        cases y with
        | none => simp only [contractPot]; omega
        | some v₂ =>
          have hxy' : G.Adj v₁.1 v₂.1 := hxy
          have h1 : G.dist u v₂.1 ≤ G.dist u v₁.1 + 1 := by
            have := dist_tri hG u v₁.1 v₂.1
            rw [dist_eq_one_of_adj hxy'] at this
            exact this
          have hv1 := v₁.2; have hv2 := v₂.2
          simp only [contractPot]; omega
    simp only [Walk.length_cons]
    omega

private lemma contract_reachable_and_dist_le {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    ∀ k : ℕ, ∀ v : {v : V // 2 ≤ G.dist u v}, G.dist u v.1 = k →
      (contractGraph G u).Reachable none (some v) ∧
      (contractGraph G u).dist none (some v) ≤ k - 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv
    have hk2 : 2 ≤ k := by omega
    by_cases hk : k = 2
    · obtain ⟨w, hwu, hwv⟩ := exists_adj_dist_pred hG (by omega : 1 ≤ G.dist u v.1)
      have hdw : G.dist u w = 1 := by omega
      obtain ⟨w0, hw0, hdw0⟩ := exists_adj_dist_pred hG (by omega : 1 ≤ G.dist u w)
      have h0 : w0 = u := by
        have hz : G.dist u w0 = 0 := by omega
        exact ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
          (not_not.mpr (hG u w0))).symm
      subst w0
      have hadj : (contractGraph G u).Adj none (some v) := ⟨w, hw0, hwu⟩
      refine ⟨(Walk.cons hadj Walk.nil).reachable, ?_⟩
      have hle := (contractGraph G u).dist_le (Walk.cons hadj Walk.nil)
      simp only [Walk.length_cons, Walk.length_nil] at hle
      omega
    · obtain ⟨w, hwv, hdw⟩ := exists_adj_dist_pred hG (by omega : 1 ≤ G.dist u v.1)
      have hw2 : 2 ≤ G.dist u w := by omega
      have hdw' : G.dist u (⟨w, hw2⟩ : {v : V // 2 ≤ G.dist u v}).1 = k - 1 := by
        dsimp only; omega
      obtain ⟨hr, hdist⟩ := ih (k - 1) (by omega) ⟨w, hw2⟩ hdw'
      have hadj : (contractGraph G u).Adj (some ⟨w, hw2⟩) (some v) := hwv
      have hr2 : (contractGraph G u).Reachable none (some v) :=
        hr.trans (Walk.cons hadj Walk.nil).reachable
      have hle := dist_tri_of_reachable hr (Walk.cons hadj Walk.nil).reachable
      have h1 := dist_eq_one_of_adj hadj
      refine ⟨hr2, ?_⟩
      calc (contractGraph G u).dist none (some v)
          ≤ (contractGraph G u).dist none (some ⟨w, hw2⟩) +
            (contractGraph G u).dist (some ⟨w, hw2⟩) (some v) := hle
        _ ≤ (k - 1 - 1) + 1 := by omega
        _ = k - 1 := by omega

private lemma contractGraph_connected {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    (contractGraph G u).Connected := by
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hnone : ∀ x, (contractGraph G u).Reachable none x := by
    intro x
    cases x with
    | none => exact Reachable.refl _
    | some v => exact (contract_reachable_and_dist_le hG u (G.dist u v.1) v rfl).1
  exact (hnone a).symm.trans (hnone b)

private lemma dist_contract_none {G : SimpleGraph V} (hG : G.Connected) (u : V)
    (v : {v : V // 2 ≤ G.dist u v}) :
    (contractGraph G u).dist none (some v) = G.dist u v.1 - 1 := by
  have hle := (contract_reachable_and_dist_le hG u (G.dist u v.1) v rfl).2
  obtain ⟨p, hp⟩ := ((contractGraph_connected hG u) none (some v)).exists_walk_length_eq_dist
  have hpot := contractPot_le_of_walk hG p
  simp only [contractPot] at hpot
  omega

private lemma contract_walk_dichotomy {G : SimpleGraph V} (hG : G.Connected) {u : V}
    {a b : {v : V // 2 ≤ G.dist u v}}
    (p : (contractGraph G u).Walk (some a) (some b)) :
    G.dist a.1 b.1 ≤ p.length ∨
    ∃ l₁ l₂ : ℕ, l₁ + l₂ = p.length ∧
      (contractGraph G u).dist (some a) none ≤ l₁ ∧
      (contractGraph G u).dist none (some b) ≤ l₂ := by
  generalize ha : (some a : Option {v : V // 2 ≤ G.dist u v}) = x at p
  generalize hb : (some b : Option {v : V // 2 ≤ G.dist u v}) = y at p
  induction p generalizing a b with
  | nil =>
    have hab : a = b := Option.some.inj (ha.trans hb.symm)
    subst hab
    left; simp
  | @cons x z y hxz q ih =>
    subst ha
    cases z with
    | none =>
      right
      refine ⟨1, q.length, by simp [Nat.add_comm], ?_, ?_⟩
      · exact (contractGraph G u).dist_le (Walk.cons hxz Walk.nil)
      · subst hb; exact (contractGraph G u).dist_le q
    | some c =>
      rcases ih rfl hb with hdirect | ⟨l₁, l₂, hsum, hl₁, hl₂⟩
      · left
        have htri := dist_tri hG a.1 c.1 b.1
        have hxz' : G.Adj a.1 c.1 := hxz
        have h1 : G.dist a.1 c.1 = 1 := dist_eq_one_of_adj hxz'
        simp only [Walk.length_cons]; omega
      · right
        refine ⟨l₁ + 1, l₂, by simp only [Walk.length_cons]; omega, ?_, hl₂⟩
        have htri := dist_tri_of_reachable (Walk.cons hxz Walk.nil).reachable
          ((contractGraph_connected hG u) (some c) none)
        have h1 := dist_eq_one_of_adj hxz
        omega

private lemma radius_contractGraph_ge [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (hr : 2 ≤ G.radius.toNat) :
    G.radius.toNat - 1 ≤ (contractGraph G u).radius.toNat := by
  have : Nonempty V := ⟨u⟩
  set H := contractGraph G u
  have hH_conn : H.Connected := contractGraph_connected hG u
  set r := G.radius.toNat
  have hr_eq : (r : ℕ∞) = G.radius := ENat.natCast_toNat (radius_ne_top_of_connected hG)
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := exists_eccent_eq_radius H
  have hH_ne_top : H.radius ≠ ⊤ := radius_ne_top_of_connected hH_conn
  have ha_le : H.eccent a ≤ ((r - 2 : ℕ) : ℕ∞) := by
    rw [ha, ← ENat.natCast_toNat hH_ne_top]
    exact_mod_cast (by omega : H.radius.toNat ≤ r - 2)
  cases a with
  | none =>
    have hu_ge : (r : ℕ∞) ≤ G.eccent u := hr_eq ▸ iInf_le G.eccent u
    obtain ⟨z, hz⟩ := exists_dist_ge_of_le_eccent hG hu_ge
    have hz2 : 2 ≤ G.dist u z := by omega
    have hdz : H.dist none (some ⟨z, hz2⟩) ≤ r - 2 := dist_le_of_eccent_le hH_conn ha_le
    rw [dist_contract_none hG u ⟨z, hz2⟩] at hdz
    dsimp only at hdz
    omega
  | some v₀ =>
    have hv₀_pos : 1 ≤ G.dist u v₀.1 := by have := v₀.2; omega
    obtain ⟨c, hcv₀, hdc⟩ := exists_adj_dist_pred hG hv₀_pos
    have hdv₀_none : H.dist (some v₀) none ≤ r - 2 := dist_le_of_eccent_le hH_conn ha_le
    have hcu : G.dist c u ≤ r - 2 := by
      rw [SimpleGraph.dist_comm, dist_contract_none hG u v₀] at hdv₀_none
      rw [SimpleGraph.dist_comm]; omega
    have hecc_c : G.eccent c ≤ ((r - 1 : ℕ) : ℕ∞) := by
      refine eccent_le_of_forall_dist_le hG fun z => ?_
      by_cases hz2 : 2 ≤ G.dist u z
      · obtain ⟨p, hp⟩ := (hH_conn (some v₀) (some ⟨z, hz2⟩)).exists_walk_length_eq_dist
        have hp_le : p.length ≤ r - 2 := by
          rw [hp]; exact dist_le_of_eccent_le hH_conn ha_le
        rcases contract_walk_dichotomy hG p with hdir | ⟨l₁, l₂, hsum, hl₁, hl₂⟩
        · dsimp only at hdir
          have htri := dist_tri hG c v₀.1 z
          have h1 := dist_eq_one_of_adj hcv₀
          omega
        · rw [SimpleGraph.dist_comm, dist_contract_none hG u v₀] at hl₁
          rw [dist_contract_none hG u ⟨z, hz2⟩] at hl₂
          dsimp only at hl₂
          have htri := dist_tri hG c u z
          rw [SimpleGraph.dist_comm (u := c) (v := u)] at htri
          omega
      · have htri := dist_tri hG c u z
        omega
    have hrad_le : (r : ℕ∞) ≤ ((r - 1 : ℕ) : ℕ∞) := by
      rw [hr_eq]
      exact le_trans (iInf_le G.eccent c) hecc_c
    have : r ≤ r - 1 := by exact_mod_cast hrad_le
    omega

private lemma card_contractGraph_lt [Fintype V] {G : SimpleGraph V} {u x y : V}
    (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y) :
    Fintype.card (Option {v : V // 2 ≤ G.dist u v}) < Fintype.card V := by
  rw [Fintype.card_option, Fintype.card_subtype]
  have hsub : (Finset.univ.filter (fun v : V => 2 ≤ G.dist u v)) ⊆
      Finset.univ \ ({u, x, y} : Finset V) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Finset.mem_univ v, ?_⟩
    rintro (rfl | rfl | rfl)
    · simp at hv
    · have := dist_eq_one_of_adj hux; omega
    · have := dist_eq_one_of_adj huy; omega
  have hle := Finset.card_le_card hsub
  have h3 : ({u, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy]
    · simp [hux.ne, huy.ne]
  have hsdiff : (Finset.univ \ ({u, x, y} : Finset V)).card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3]
  have hge3 : 3 ≤ Fintype.card V := by
    rw [← h3, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

private lemma fin2_flip_ne (c : Fin 2) : (1 - c : Fin 2) ≠ c := by
  fin_cases c <;> decide

private lemma lift_contractGraph_bipartite_indep {G : SimpleGraph V} {u : V}
    {I : Finset V} (hI_nbr : ∀ x ∈ I, G.Adj u x)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {BH : Finset (Option {v : V // 2 ≤ G.dist u v})}
    (hnone : none ∈ BH)
    (hBH_bip : ((contractGraph G u).induce BH).IsBipartite) :
    ∃ B : Finset V, u ∈ B ∧ (G.induce B).IsBipartite ∧ BH.card + I.card ≤ B.card := by
  obtain ⟨f⟩ := hBH_bip
  let c0 : Fin 2 := f ⟨none, hnone⟩
  let B_rest : Finset V :=
    (BH.erase none).biUnion (fun o => match o with
      | none => ∅
      | some v => {v.1})
  have hmem_rest : ∀ v : V, v ∈ B_rest ↔ ∃ hv : 2 ≤ G.dist u v, some ⟨v, hv⟩ ∈ BH := by
    intro v
    simp only [B_rest, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨o, ⟨hne, ho⟩, hv⟩
      cases o with
      | none => exact absurd rfl hne
      | some w =>
        rw [Finset.mem_singleton] at hv
        subst hv
        exact ⟨w.2, ho⟩
    · rintro ⟨hv, ho⟩
      refine ⟨some ⟨v, hv⟩, ⟨Option.some_ne_none _, ho⟩, Finset.mem_singleton_self _⟩
  have hcard_rest : B_rest.card = BH.card - 1 := by
    have hbij : (BH.erase none).card = B_rest.card := by
      refine Finset.card_bij (fun o ho => match o with | none => u | some v => v.1) ?_ ?_ ?_
      · intro o ho
        rcases Finset.mem_erase.mp ho with ⟨hne, hmem⟩
        cases o with
        | none => exact absurd rfl hne
        | some v => exact (hmem_rest v.1).mpr ⟨v.2, hmem⟩
      · intro o₁ ho₁ o₂ ho₂ heq
        rcases Finset.mem_erase.mp ho₁ with ⟨hne₁, _⟩
        rcases Finset.mem_erase.mp ho₂ with ⟨hne₂, _⟩
        cases o₁ with
        | none => exact absurd rfl hne₁
        | some v₁ =>
          cases o₂ with
          | none => exact absurd rfl hne₂
          | some v₂ =>
            dsimp at heq
            exact congrArg some (Subtype.ext heq)
      · intro v hv
        rcases (hmem_rest v).mp hv with ⟨hv2, hmem⟩
        exact ⟨some ⟨v, hv2⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, hmem⟩, rfl⟩
    rw [← hbij, Finset.card_erase_of_mem hnone]
  let B : Finset V := insert u (I ∪ B_rest)
  have hu_not_I : u ∉ I := fun h => G.loopless.irrefl u (hI_nbr u h)
  have hu_not_rest : u ∉ B_rest := by
    intro h
    rcases (hmem_rest u).mp h with ⟨hu2, _⟩
    simp at hu2
  have hdisj : Disjoint I B_rest := by
    rw [Finset.disjoint_left]
    intro x hxI hxR
    rcases (hmem_rest x).mp hxR with ⟨hx2, _⟩
    have := dist_eq_one_of_adj (hI_nbr x hxI)
    omega
  have hcard_B : B.card = BH.card + I.card := by
    have h1 : B.card = (I ∪ B_rest).card + 1 :=
      Finset.card_insert_of_notMem (by simp [hu_not_I, hu_not_rest])
    rw [h1, Finset.card_union_of_disjoint hdisj, hcard_rest]
    have hpos : 1 ≤ BH.card := Finset.card_pos.mpr ⟨none, hnone⟩
    omega
  have hB_bip : (G.induce B).IsBipartite := by
    let col : ↥(B : Set V) → Fin 2 := fun x =>
      if x.1 = u then 1 - c0
      else if x.1 ∈ I then c0
      else if hx : x.1 ∈ B_rest then
        let hv := ((hmem_rest x.1).mp hx).choose
        let hmem := ((hmem_rest x.1).mp hx).choose_spec
        f ⟨some ⟨x.1, hv⟩, hmem⟩
      else c0
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro a b hab
    change G.Adj a.1 b.1 at hab
    have ha_cases : a.1 = u ∨ a.1 ∈ I ∨ a.1 ∈ B_rest := by simpa [B] using a.2
    have hb_cases : b.1 = u ∨ b.1 ∈ I ∨ b.1 ∈ B_rest := by simpa [B] using b.2
    rcases ha_cases with hau | haI | haR <;> rcases hb_cases with hbu | hbI | hbR
    · rw [hau, hbu] at hab; exact False.elim (G.loopless.irrefl u hab)
    · have hnbu : b.1 ≠ u := fun h => hu_not_I (h ▸ hbI)
      simp only [col, hau, hnbu, hbI, ↓reduceIte]
      exact fin2_flip_ne c0
    · rcases (hmem_rest b.1).mp hbR with ⟨hb2, _⟩
      rw [hau] at hab
      have := dist_eq_one_of_adj hab; omega
    · have hnau : a.1 ≠ u := fun h => hu_not_I (h ▸ haI)
      simp only [col, hnau, haI, hbu, ↓reduceIte]
      exact (fin2_flip_ne c0).symm
    · exact False.elim (hI_indep a.1 haI b.1 hbI hab)
    · have hnau : a.1 ≠ u := fun h => hu_not_I (h ▸ haI)
      have hnbu : b.1 ≠ u := fun h => hu_not_rest (h ▸ hbR)
      have hnbI : b.1 ∉ I := Finset.disjoint_right.mp hdisj hbR
      simp only [col, hnau, haI, hnbu, hnbI, hbR, ↓reduceIte, ↓reduceDIte]
      set hb2 := ((hmem_rest b.1).mp hbR).choose
      set hb_memH := ((hmem_rest b.1).mp hbR).choose_spec
      have hadjH : ((contractGraph G u).induce BH).Adj ⟨none, hnone⟩ ⟨some ⟨b.1, hb2⟩, hb_memH⟩ :=
        ⟨a.1, hI_nbr a.1 haI, hab⟩
      exact f.valid hadjH
    · rcases (hmem_rest a.1).mp haR with ⟨ha2, _⟩
      rw [hbu] at hab
      have := dist_eq_one_of_adj hab.symm; omega
    · have hnau : a.1 ≠ u := fun h => hu_not_rest (h ▸ haR)
      have hnaI : a.1 ∉ I := Finset.disjoint_right.mp hdisj haR
      have hnbu : b.1 ≠ u := fun h => hu_not_I (h ▸ hbI)
      simp only [col, hnau, hnaI, haR, hnbu, hbI, ↓reduceIte, ↓reduceDIte]
      set ha2 := ((hmem_rest a.1).mp haR).choose
      set ha_memH := ((hmem_rest a.1).mp haR).choose_spec
      have hadjH : ((contractGraph G u).induce BH).Adj ⟨some ⟨a.1, ha2⟩, ha_memH⟩ ⟨none, hnone⟩ :=
        ⟨b.1, hI_nbr b.1 hbI, hab.symm⟩
      exact f.valid hadjH
    · have hnau : a.1 ≠ u := fun h => hu_not_rest (h ▸ haR)
      have hnaI : a.1 ∉ I := Finset.disjoint_right.mp hdisj haR
      have hnbu : b.1 ≠ u := fun h => hu_not_rest (h ▸ hbR)
      have hnbI : b.1 ∉ I := Finset.disjoint_right.mp hdisj hbR
      simp only [col, hnau, hnaI, haR, hnbu, hnbI, hbR, ↓reduceIte, ↓reduceDIte]
      set ha2 := ((hmem_rest a.1).mp haR).choose
      set ha_memH := ((hmem_rest a.1).mp haR).choose_spec
      set hb2 := ((hmem_rest b.1).mp hbR).choose
      set hb_memH := ((hmem_rest b.1).mp hbR).choose_spec
      have hadjH : ((contractGraph G u).induce BH).Adj
          ⟨some ⟨a.1, ha2⟩, ha_memH⟩ ⟨some ⟨b.1, hb2⟩, hb_memH⟩ := hab
      exact f.valid hadjH
  exact ⟨B, Finset.mem_insert_self u _, hB_bip, by omega⟩

/-! ### Simplicial vertex deletion & lifting -/

private lemma walk_avoid_simplicial {G : SimpleGraph V} {u : V}
    (hsimp : ∀ x y : V, G.Adj u x → G.Adj u y → x ≠ y → G.Adj x y) :
    ∀ n : ℕ, ∀ {a b : V} (ha : a ≠ u) (hb : b ≠ u) (p : G.Walk a b),
      p.length = n →
      ∃ q : (G.induce {v : V | v ≠ u}).Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length ≤ p.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b ha hb p hp
    cases p with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | @cons _ y _ hxy r =>
      by_cases hy : y = u
      · subst y
        cases r with
        | nil => exact absurd rfl hb
        | @cons _ w _ huw r' =>
          have hlt : r'.length < n := by simp only [Walk.length_cons] at hp; omega
          have hw : w ≠ u := huw.ne.symm
          rcases ne_or_eq a w with hne | rfl
          · have hadj : (G.induce {v : V | v ≠ u}).Adj ⟨a, ha⟩ ⟨w, hw⟩ :=
              hsimp a w hxy.symm huw hne
            obtain ⟨q', hq'⟩ := ih r'.length hlt hw hb r' rfl
            exact ⟨Walk.cons hadj q', by simp only [Walk.length_cons]; omega⟩
          · obtain ⟨q', hq'⟩ := ih r'.length hlt ha hb r' rfl
            exact ⟨q', by simp only [Walk.length_cons]; omega⟩
      · have hlt : r.length < n := by simp only [Walk.length_cons] at hp; omega
        obtain ⟨q', hq'⟩ := ih r.length hlt hy hb r rfl
        have hadj : (G.induce {v : V | v ≠ u}).Adj ⟨a, ha⟩ ⟨y, hy⟩ := hxy
        exact ⟨Walk.cons hadj q', by simp only [Walk.length_cons]; omega⟩

private lemma delete_simplicial_connected_and_dist {G : SimpleGraph V} (hG : G.Connected)
    {u : V} (hsimp : ∀ x y : V, G.Adj u x → G.Adj u y → x ≠ y → G.Adj x y)
    (hne : Nonempty {v : V // v ≠ u}) :
    let G' := G.induce {v : V | v ≠ u}
    G'.Connected ∧ ∀ a b : {v : V // v ≠ u}, G'.dist a b = G.dist a.1 b.1 := by
  intro G'
  have hdist : ∀ a b : {v : V // v ≠ u}, G'.Reachable a b ∧ G'.dist a b = G.dist a.1 b.1 := by
    intro a b
    obtain ⟨p, hp⟩ := (hG a.1 b.1).exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := walk_avoid_simplicial hsimp p.length a.2 b.2 p rfl
    have hle1 : G'.dist a b ≤ G.dist a.1 b.1 := by
      calc G'.dist a b ≤ q.length := G'.dist_le q
        _ ≤ p.length := hq
        _ = G.dist a.1 b.1 := hp
    have hle2 : G.dist a.1 b.1 ≤ G'.dist a b := by
      obtain ⟨r, hr⟩ := q.reachable.exists_walk_length_eq_dist
      have := G.dist_le (r.map (SimpleGraph.Embedding.induce {v : V | v ≠ u}).toHom)
      rw [Walk.length_map, hr] at this
      exact this
    exact ⟨q.reachable, le_antisymm hle1 hle2⟩
  refine ⟨SimpleGraph.Connected.mk fun a b => (hdist a b).1, fun a b => (hdist a b).2⟩

private lemma simplicial_lift_bipartite {G : SimpleGraph V} {u : V}
    (hsimp : ∀ x y : V, G.Adj u x → G.Adj u y → x ≠ y → G.Adj x y)
    {B' : Finset {v : V // v ≠ u}}
    (hB'_bip : ((G.induce {v : V | v ≠ u}).induce B').IsBipartite) :
    ∃ B : Finset V, u ∈ B ∧ (G.induce B).IsBipartite ∧ B'.card ≤ B.card := by
  obtain ⟨f⟩ := hB'_bip
  let bad : Finset {v : V // v ≠ u} :=
    B'.filter (fun x => G.Adj u x.1 ∧ ∃ hx : x ∈ B', f ⟨x, hx⟩ = 0)
  have hbad_le : bad.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases ha.2.2 with ⟨haB, hfa⟩
    rcases hb.2.2 with ⟨hbB, hfb⟩
    have hadj : ((G.induce {v : V | v ≠ u}).induce B').Adj ⟨a, haB⟩ ⟨b, hbB⟩ :=
      hsimp a.1 b.1 ha.2.1 hb.2.1 hne1
    have hval := f.valid hadj
    rw [hfa, hfb] at hval
    exact hval rfl
  let keep : Finset {v : V // v ≠ u} := B' \ bad
  have hkeep_card : B'.card - 1 ≤ keep.card := by
    have hsub : bad ⊆ B' := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  let B_sub : Finset V := keep.image Subtype.val
  have hB_sub_card : B_sub.card = keep.card :=
    Finset.card_image_of_injective keep Subtype.val_injective
  have hu_not_sub : u ∉ B_sub := by
    intro h
    rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
    exact x.2 hx
  let B : Finset V := insert u B_sub
  have hcard_B : B'.card ≤ B.card := by
    rw [Finset.card_insert_of_notMem hu_not_sub, hB_sub_card]
    omega
  have hB_bip : (G.induce B).IsBipartite := by
    let col : ↥(B : Set V) → Fin 2 := fun x =>
      if hx : x.1 = u then 0
      else if hxB : (⟨x.1, hx⟩ : {v : V // v ≠ u}) ∈ B' then f ⟨⟨x.1, hx⟩, hxB⟩
      else 1
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro a b hab
    change G.Adj a.1 b.1 at hab
    have ha_sub : ∀ hne : a.1 ≠ u, (⟨a.1, hne⟩ : {v : V // v ≠ u}) ∈ keep := by
      intro hne
      have hmem : a.1 ∈ B_sub := (Finset.mem_insert.mp a.2).resolve_left hne
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxv⟩
      have : x = ⟨a.1, hne⟩ := Subtype.ext hxv
      exact this ▸ hx
    have hb_sub : ∀ hne : b.1 ≠ u, (⟨b.1, hne⟩ : {v : V // v ≠ u}) ∈ keep := by
      intro hne
      have hmem : b.1 ∈ B_sub := (Finset.mem_insert.mp b.2).resolve_left hne
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxv⟩
      have : x = ⟨b.1, hne⟩ := Subtype.ext hxv
      exact this ▸ hx
    by_cases hau : a.1 = u
    · by_cases hbu : b.1 = u
      · rw [hau, hbu] at hab; exact False.elim (G.loopless.irrefl u hab)
      · have hbk := hb_sub hbu
        have hbB : (⟨b.1, hbu⟩ : {v : V // v ≠ u}) ∈ B' := (Finset.mem_sdiff.mp hbk).1
        have hb_nbad : (⟨b.1, hbu⟩ : {v : V // v ≠ u}) ∉ bad := (Finset.mem_sdiff.mp hbk).2
        simp only [col, hau, hbu, hbB, ↓reduceDIte]
        intro h0
        apply hb_nbad
        rw [Finset.mem_filter]
        exact ⟨hbB, by dsimp only; rw [← hau]; exact hab, hbB, h0.symm⟩
    · by_cases hbu : b.1 = u
      · have hak := ha_sub hau
        have haB : (⟨a.1, hau⟩ : {v : V // v ≠ u}) ∈ B' := (Finset.mem_sdiff.mp hak).1
        have ha_nbad : (⟨a.1, hau⟩ : {v : V // v ≠ u}) ∉ bad := (Finset.mem_sdiff.mp hak).2
        simp only [col, hau, hbu, haB, ↓reduceDIte]
        intro h0
        apply ha_nbad
        rw [Finset.mem_filter]
        exact ⟨haB, by dsimp only; rw [← hbu]; exact hab.symm, haB, h0⟩
      · have haB : (⟨a.1, hau⟩ : {v : V // v ≠ u}) ∈ B' := (Finset.mem_sdiff.mp (ha_sub hau)).1
        have hbB : (⟨b.1, hbu⟩ : {v : V // v ≠ u}) ∈ B' := (Finset.mem_sdiff.mp (hb_sub hbu)).1
        simp only [col, hau, hbu, haB, hbB, ↓reduceDIte]
        have hadj' : ((G.induce {v : V | v ≠ u}).induce B').Adj
            ⟨⟨a.1, hau⟩, haB⟩ ⟨⟨b.1, hbu⟩, hbB⟩ := hab
        exact f.valid hadj'
  exact ⟨B, Finset.mem_insert_self u _, hB_bip, hcard_B⟩

/-! ### Two-geodesic parity bipartite subgraph (Subcase 2b) -/

private lemma two_geodesic_bipartite {G : SimpleGraph V} (hG : G.Connected)
    {u c z : V} {r : ℕ} (hr : 2 ≤ r)
    (huc : G.dist u c = r)
    (hcz : G.dist c z = r - 1)
    (hp : G.Walk u c) (hp_len : hp.length = r)
    (hq : G.Walk c z) (hq_len : hq.length = r - 1)
    (hpr_z : r ≤ G.dist (hp.getVert (r - 1)) z) :
    ∃ B : Finset V, u ∈ B ∧ (G.induce B).IsBipartite ∧ 2 * r ≤ B.card := by
  have hp_dist : ∀ i ≤ r, G.dist u (hp.getVert i) = i ∧ G.dist (hp.getVert i) c = r - i := by
    intro i hi
    have hle : i ≤ hp.length := by omega
    have h := dist_getVert_eq_of_shortest hG hp (by omega) hle
    omega
  have hq_dist : ∀ j ≤ r - 1, G.dist c (hq.getVert j) = j ∧ G.dist (hq.getVert j) z = r - 1 - j := by
    intro j hj
    have hle : j ≤ hq.length := by omega
    have h := dist_getVert_eq_of_shortest hG hq (by omega) hle
    omega
  have hpr_p : ∀ i ≤ r - 1, G.dist (hp.getVert (r - 1)) (hp.getVert i) ≤ r - 1 - i := by
    intro i hi
    have hsub : ∀ {a b : V} (w : G.Walk a b) (i j : ℕ), i ≤ j → j ≤ w.length →
        G.dist (w.getVert i) (w.getVert j) ≤ j - i := by
      intro a b w
      induction w with
      | nil =>
        intro i j hij hj
        have hi0 : i = 0 := by simp at hj; omega
        have hj0 : j = 0 := by simp at hj; omega
        subst hi0; subst hj0; simp
      | cons h w' ih =>
        intro i j hij hj
        cases i with
        | zero =>
          simpa using dist_getVert_le (Walk.cons h w') j
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [Walk.getVert_cons_succ, Nat.add_sub_add_right]
            exact ih i' j' (by omega) (by simpa using hj)
    have hwalk := hsub hp i (r - 1) hi (by omega)
    rwa [SimpleGraph.dist_comm] at hwalk
  have hdisj_PQ : ∀ i ≤ r - 1, ∀ j, 1 ≤ j → j ≤ r - 1 → hp.getVert i ≠ hq.getVert j := by
    intro i hi j hj1 hj2 heq
    have h1 : G.dist (hp.getVert i) c = r - i := (hp_dist i (by omega)).2
    have h2 : G.dist c (hq.getVert j) = j := (hq_dist j hj2).1
    rw [heq, SimpleGraph.dist_comm] at h1
    have htri := dist_tri hG (hp.getVert (r - 1)) (hp.getVert i) z
    have h3 := hpr_p i hi
    have h4 : G.dist (hq.getVert j) z = r - 1 - j := (hq_dist j hj2).2
    rw [heq] at htri h3
    omega
  have hadj_PQ : ∀ i ≤ r - 1, ∀ j, 1 ≤ j → j ≤ r - 1 →
      G.Adj (hp.getVert i) (hq.getVert j) → i + j = r - 1 := by
    intro i hi j hj1 hj2 hadj
    have h1 : G.dist (hp.getVert i) c ≤ 1 + G.dist (hq.getVert j) c := by
      have := dist_tri hG (hp.getVert i) (hq.getVert j) c
      rw [dist_eq_one_of_adj hadj] at this; exact this
    have h2 : G.dist (hp.getVert i) c = r - i := (hp_dist i (by omega)).2
    have h3 : G.dist (hq.getVert j) c = j := by rw [SimpleGraph.dist_comm]; exact (hq_dist j hj2).1
    have h4 : G.dist (hp.getVert (r - 1)) z ≤
        G.dist (hp.getVert (r - 1)) (hp.getVert i) + 1 + G.dist (hq.getVert j) z := by
      have t1 := dist_tri hG (hp.getVert (r - 1)) (hp.getVert i) z
      have t2 := dist_tri hG (hp.getVert i) (hq.getVert j) z
      rw [dist_eq_one_of_adj hadj] at t2
      omega
    have h5 := hpr_p i hi
    have h6 := (hq_dist j hj2).2
    omega
  have hp_inj : ∀ i₁ ≤ r, ∀ i₂ ≤ r, hp.getVert i₁ = hp.getVert i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (hp_dist i₁ hi₁).1
    have h2 := (hp_dist i₂ hi₂).1
    rw [heq] at h1; omega
  have hq_inj : ∀ j₁ ≤ r - 1, ∀ j₂ ≤ r - 1, hq.getVert j₁ = hq.getVert j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (hq_dist j₁ hj₁).1
    have h2 := (hq_dist j₂ hj₂).1
    rw [heq] at h1; omega
  have hp_adj : ∀ i₁ ≤ r, ∀ i₂ ≤ r, G.Adj (hp.getVert i₁) (hp.getVert i₂) →
      i₁ + 1 = i₂ ∨ i₂ + 1 = i₁ := by
    intro i₁ hi₁ i₂ hi₂ hadj
    have h1 := (hp_dist i₁ hi₁).1
    have h2 := (hp_dist i₂ hi₂).1
    have t1 := dist_tri hG u (hp.getVert i₁) (hp.getVert i₂)
    have t2 := dist_tri hG u (hp.getVert i₂) (hp.getVert i₁)
    rw [dist_eq_one_of_adj hadj] at t1
    rw [dist_eq_one_of_adj hadj.symm] at t2
    have hne : i₁ ≠ i₂ := fun h => G.loopless.irrefl _ (h ▸ hadj)
    omega
  have hq_adj : ∀ j₁ ≤ r - 1, ∀ j₂ ≤ r - 1, G.Adj (hq.getVert j₁) (hq.getVert j₂) →
      j₁ + 1 = j₂ ∨ j₂ + 1 = j₁ := by
    intro j₁ hj₁ j₂ hj₂ hadj
    have h1 := (hq_dist j₁ hj₁).1
    have h2 := (hq_dist j₂ hj₂).1
    have t1 := dist_tri hG c (hq.getVert j₁) (hq.getVert j₂)
    have t2 := dist_tri hG c (hq.getVert j₂) (hq.getVert j₁)
    rw [dist_eq_one_of_adj hadj] at t1
    rw [dist_eq_one_of_adj hadj.symm] at t2
    have hne : j₁ ≠ j₂ := fun h => G.loopless.irrefl _ (h ▸ hadj)
    omega
  let SP : Finset V := (Finset.range (r + 1)).image hp.getVert
  let SQ : Finset V := (Finset.Icc 1 (r - 1)).image hq.getVert
  have hSP_card : SP.card = r + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i₁ hi₁ i₂ hi₂ heq
    exact hp_inj i₁ (by simp at hi₁; omega) i₂ (by simp at hi₂; omega) heq
  have hSQ_card : SQ.card = r - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
      exact hq_inj j₁ hj₁.2 j₂ hj₂.2 heq
  have hdisj_S : Disjoint SP SQ := by
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    rcases Finset.mem_image.mp hvP with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hvQ with ⟨j, hj, heq⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hj
    by_cases hir : i = r
    · subst i
      have hc : hp.getVert r = c := by rw [← hp_len, Walk.getVert_length]
      have h0 : hq.getVert 0 = c := Walk.getVert_zero hq
      have := hq_inj j hj.2 0 (by omega) (heq.trans (hc.trans h0.symm))
      omega
    · exact hdisj_PQ i (by omega) j hj.1 hj.2 heq.symm
  let B : Finset V := SP ∪ SQ
  have hu_mem : u ∈ B := by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, Walk.getVert_zero hp⟩)
  have hcard_B : B.card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj_S, hSP_card, hSQ_card]
    omega
  have hB_bip : (G.induce B).IsBipartite := by
    let col : ↥(B : Set V) → Fin 2 := fun x =>
      if x.1 ∈ SP then ⟨G.dist u x.1 % 2, Nat.mod_lt _ (by omega)⟩
      else ⟨(r + G.dist c x.1) % 2, Nat.mod_lt _ (by omega)⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro a b hab
    change G.Adj a.1 b.1 at hab
    have ha_cases : a.1 ∈ SP ∨ a.1 ∈ SQ := Finset.mem_union.mp a.2
    have hb_cases : b.1 ∈ SP ∨ b.1 ∈ SQ := Finset.mem_union.mp b.2
    rcases ha_cases with haP | haQ <;> rcases hb_cases with hbP | hbQ
    · rcases Finset.mem_image.mp haP with ⟨i₁, hi₁, hia⟩
      rcases Finset.mem_image.mp hbP with ⟨i₂, hi₂, hib⟩
      rw [Finset.mem_range] at hi₁ hi₂
      have h1 := (hp_dist i₁ (by omega)).1
      have h2 := (hp_dist i₂ (by omega)).1
      have hdiff := hp_adj i₁ (by omega) i₂ (by omega) (hia.symm ▸ hib.symm ▸ hab)
      dsimp only [col]
      simp only [haP, hbP, ↓reduceIte]
      rw [← hia, ← hib, h1, h2]
      intro heq; have := Fin.mk.inj heq; omega
    · have hnbP : b.1 ∉ SP := Finset.disjoint_right.mp hdisj_S hbQ
      rcases Finset.mem_image.mp haP with ⟨i, hi, hia⟩
      rcases Finset.mem_image.mp hbQ with ⟨j, hj, hjb⟩
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      have h1 := (hp_dist i (by omega)).1
      have h2 := (hq_dist j hj.2).1
      dsimp only [col]
      simp only [haP, hnbP, ↓reduceIte]
      rw [← hia, ← hjb, h1, h2]
      intro heq; have hval := Fin.mk.inj heq
      by_cases hir : i = r
      · subst i
        have hc : hp.getVert r = c := by rw [← hp_len, Walk.getVert_length]
        have h0 : hq.getVert 0 = c := Walk.getVert_zero hq
        have h0a : hq.getVert 0 = a.1 := h0.trans (hc.symm.trans hia)
        have hab0 : G.Adj (hq.getVert 0) (hq.getVert j) := by
          rw [h0a, hjb]; exact hab
        have hdiff := hq_adj 0 (by omega) j hj.2 hab0
        omega
      · have hsum := hadj_PQ i (by omega) j hj.1 hj.2 (hia.symm ▸ hjb.symm ▸ hab)
        omega
    · have hnaP : a.1 ∉ SP := Finset.disjoint_right.mp hdisj_S haQ
      rcases Finset.mem_image.mp haQ with ⟨j, hj, hja⟩
      rcases Finset.mem_image.mp hbP with ⟨i, hi, hib⟩
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      have h1 := (hq_dist j hj.2).1
      have h2 := (hp_dist i (by omega)).1
      dsimp only [col]
      simp only [hnaP, hbP, ↓reduceIte]
      rw [← hja, ← hib, h1, h2]
      intro heq; have hval := Fin.mk.inj heq
      by_cases hir : i = r
      · subst i
        have hc : hp.getVert r = c := by rw [← hp_len, Walk.getVert_length]
        have h0 : hq.getVert 0 = c := Walk.getVert_zero hq
        have h0b : hq.getVert 0 = b.1 := h0.trans (hc.symm.trans hib)
        have hab0 : G.Adj (hq.getVert 0) (hq.getVert j) := by
          rw [h0b, hja]; exact hab.symm
        have hdiff := hq_adj 0 (by omega) j hj.2 hab0
        omega
      · have hsum := hadj_PQ i (by omega) j hj.1 hj.2 (hib.symm ▸ hja.symm ▸ hab.symm)
        omega
    · have hnaP : a.1 ∉ SP := Finset.disjoint_right.mp hdisj_S haQ
      have hnbP : b.1 ∉ SP := Finset.disjoint_right.mp hdisj_S hbQ
      rcases Finset.mem_image.mp haQ with ⟨j₁, hj₁, hja⟩
      rcases Finset.mem_image.mp hbQ with ⟨j₂, hj₂, hjb⟩
      rw [Finset.mem_Icc] at hj₁ hj₂
      have h1 := (hq_dist j₁ hj₁.2).1
      have h2 := (hq_dist j₂ hj₂.2).1
      have hdiff := hq_adj j₁ hj₁.2 j₂ hj₂.2 (hja.symm ▸ hjb.symm ▸ hab)
      dsimp only [col]
      simp only [hnaP, hnbP, ↓reduceIte]
      rw [← hja, ← hjb, h1, h2]
      intro heq; have := Fin.mk.inj heq; omega
  exact ⟨B, hu_mem, hB_bip, by omega⟩

/-! ### Main inductive theorem: bipartite_ge_two_rad -/

private theorem bipartite_ge_two_rad :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → 1 ≤ G.radius.toNat → ∀ u : V,
      ∃ B : Finset V, u ∈ B ∧ (G.induce B).IsBipartite ∧ 2 * G.radius.toNat ≤ B.card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hG hr u
    have : Nonempty V := ⟨u⟩
    set r := G.radius.toNat
    have hr_eq : (r : ℕ∞) = G.radius := ENat.natCast_toNat (radius_ne_top_of_connected hG)
    by_cases hr1 : r = 1
    · have hu_ge : (1 : ℕ∞) ≤ G.eccent u := by
        calc (1 : ℕ∞) = (r : ℕ∞) := by simp [hr1]
          _ = G.radius := hr_eq
          _ ≤ G.eccent u := iInf_le G.eccent u
      obtain ⟨w, hdw⟩ := exists_dist_ge_of_le_eccent hG hu_ge
      obtain ⟨p, hp⟩ := (hG u w).exists_walk_length_eq_dist
      have hp_pos : 0 < p.length := by omega
      let w₁ := p.getVert 1
      have huw₁ : G.Adj u w₁ := by
        have := Walk.adj_getVert_succ p hp_pos
        rwa [Walk.getVert_zero] at this
      refine ⟨{u, w₁}, Finset.mem_insert_self u _, ?_, ?_⟩
      · refine ⟨SimpleGraph.Coloring.mk (fun x => if x.1 = u then (0 : Fin 2) else 1) ?_⟩
        intro a b hab
        change G.Adj a.1 b.1 at hab
        have ha : a.1 = u ∨ a.1 = w₁ := by simpa using a.2
        have hb : b.1 = u ∨ b.1 = w₁ := by simpa using b.2
        rcases ha with hau | haw <;> rcases hb with hbu | hbw
        · rw [hau, hbu] at hab; exact False.elim (G.loopless.irrefl u hab)
        · simp [hau, hbw, huw₁.ne.symm]
        · simp [haw, hbu, huw₁.ne.symm]
        · rw [haw, hbw] at hab; exact False.elim (G.loopless.irrefl w₁ hab)
      · rw [Finset.card_pair huw₁.ne, hr1]
    · have hr2 : 2 ≤ r := by omega
      by_cases hsimp : ∀ x y : V, G.Adj u x → G.Adj u y → x ≠ y → G.Adj x y
      · -- Case 2: u is simplicial
        let V' := {v : V // v ≠ u}
        let G' := G.induce {v : V | v ≠ u}
        have hu_ge : (r : ℕ∞) ≤ G.eccent u := hr_eq ▸ iInf_le G.eccent u
        obtain ⟨z0, hz0⟩ := exists_dist_ge_of_le_eccent hG hu_ge
        have hz0_ne : z0 ≠ u := fun h => by subst h; simp at hz0; omega
        have : Nonempty V' := ⟨⟨z0, hz0_ne⟩⟩
        obtain ⟨hG'_conn, hG'_dist⟩ := delete_simplicial_connected_and_dist hG hsimp ‹Nonempty V'›
        have hV'_card : Fintype.card V' < n := by
          have hsub : Fintype.card V' = Fintype.card V - 1 := by
            rw [Fintype.card_subtype]
            have hfilt : (Finset.univ.filter (fun v : V => v ≠ u)) = Finset.univ.erase u := by
              ext x; simp
            rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
          omega
        by_cases hrad' : r ≤ G'.radius.toNat
        · obtain ⟨B', _, hB'_bip, hB'_card⟩ :=
            ih (Fintype.card V') hV'_card G' rfl hG'_conn (by omega) ⟨z0, hz0_ne⟩
          obtain ⟨B, huB, hB_bip, hB_card⟩ := simplicial_lift_bipartite hsimp hB'_bip
          exact ⟨B, huB, hB_bip, by omega⟩
        · -- Subcase 2b: rad(G') ≤ r - 1
          obtain ⟨c, hc⟩ := exists_eccent_eq_radius G'
          have hG'_ne_top : G'.radius ≠ ⊤ := radius_ne_top_of_connected hG'_conn
          have hc_le : G'.eccent c ≤ ((r - 1 : ℕ) : ℕ∞) := by
            rw [hc, ← ENat.natCast_toNat hG'_ne_top]
            exact_mod_cast (by omega : G'.radius.toNat ≤ r - 1)
          have huc_ge : r ≤ G.dist u c.1 := by
            by_contra hlt
            push Not at hlt
            have hecc : G.eccent c.1 ≤ ((r - 1 : ℕ) : ℕ∞) := by
              refine eccent_le_of_forall_dist_le hG fun x => ?_
              by_cases hxu : x = u
              · subst hxu; rw [SimpleGraph.dist_comm]; omega
              · have := dist_le_of_eccent_le hG'_conn (w := ⟨x, hxu⟩) hc_le
                rwa [hG'_dist c ⟨x, hxu⟩] at this
            have hrad_le : (r : ℕ∞) ≤ ((r - 1 : ℕ) : ℕ∞) :=
              hr_eq ▸ le_trans (iInf_le G.eccent c.1) hecc
            have : r ≤ r - 1 := by exact_mod_cast hrad_le
            omega
          have huc_le : G.dist u c.1 ≤ r := by
            obtain ⟨p0, hp0⟩ := (hG u z0).exists_walk_length_eq_dist
            have hp0_pos : 0 < p0.length := by omega
            let w := p0.getVert 1
            have huw : G.Adj u w := by
              have := Walk.adj_getVert_succ p0 hp0_pos
              rwa [Walk.getVert_zero] at this
            have hw_ne : w ≠ u := huw.ne.symm
            have hcw : G.dist c.1 w ≤ r - 1 := by
              have := dist_le_of_eccent_le hG'_conn (w := ⟨w, hw_ne⟩) hc_le
              rwa [hG'_dist c ⟨w, hw_ne⟩] at this
            have htri := dist_tri hG u w c.1
            rw [dist_eq_one_of_adj huw, SimpleGraph.dist_comm (u := w) (v := c.1)] at htri
            omega
          have huc : G.dist u c.1 = r := le_antisymm huc_le huc_ge
          obtain ⟨hp, hp_len⟩ := (hG u c.1).exists_walk_length_eq_dist
          rw [huc] at hp_len
          let pr := hp.getVert (r - 1)
          have hpr_ecc : (r : ℕ∞) ≤ G.eccent pr := hr_eq ▸ iInf_le G.eccent pr
          obtain ⟨z, hpr_z⟩ := exists_dist_ge_of_le_eccent hG hpr_ecc
          have hz_ne : z ≠ u := by
            intro hzu; subst z
            have h1 := (dist_getVert_eq_of_shortest hG hp (by omega) (by omega : r - 1 ≤ hp.length)).1
            dsimp only [pr] at hpr_z
            rw [SimpleGraph.dist_comm] at hpr_z
            omega
          have hcz_le : G.dist c.1 z ≤ r - 1 := by
            have := dist_le_of_eccent_le hG'_conn (w := ⟨z, hz_ne⟩) hc_le
            rwa [hG'_dist c ⟨z, hz_ne⟩] at this
          have hpr_c : G.dist pr c.1 = 1 := by
            have h1 := (dist_getVert_eq_of_shortest hG hp (by omega) (by omega : r - 1 ≤ hp.length)).2
            dsimp only [pr]
            omega
          have hcz_ge : r - 1 ≤ G.dist c.1 z := by
            have htri := dist_tri hG pr c.1 z
            omega
          have hcz : G.dist c.1 z = r - 1 := le_antisymm hcz_le hcz_ge
          obtain ⟨hq, hq_len⟩ := (hG c.1 z).exists_walk_length_eq_dist
          rw [hcz] at hq_len
          exact two_geodesic_bipartite hG hr2 huc hcz hp hp_len hq hq_len hpr_z
      · -- Case 1: N(u) is not a clique
        push Not at hsimp
        obtain ⟨x, y, hux, huy, hxy, hnotadj⟩ := hsimp
        let W := Option {v : V // 2 ≤ G.dist u v}
        let H := contractGraph G u
        have hH_conn : H.Connected := contractGraph_connected hG u
        have hH_rad : r - 1 ≤ H.radius.toNat := radius_contractGraph_ge hG u hr2
        have hW_card : Fintype.card W < n := hcard ▸ card_contractGraph_lt hux huy hxy
        obtain ⟨BH, hnone, hBH_bip, hBH_card⟩ :=
          ih (Fintype.card W) hW_card H rfl hH_conn (by omega) none
        let I : Finset V := {x, y}
        have hI_nbr : ∀ w ∈ I, G.Adj u w := by
          intro w hw
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hux
          · exact huy
        have hI_indep : ∀ w₁ ∈ I, ∀ w₂ ∈ I, ¬ G.Adj w₁ w₂ := by
          intro w₁ hw₁ w₂ hw₂ hadj
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact hnotadj hadj
          · exact hnotadj hadj.symm
          · exact G.loopless.irrefl _ hadj
        obtain ⟨B, huB, hB_bip, hB_card⟩ :=
          lift_contractGraph_bipartite_indep hI_nbr hI_indep hnone hBH_bip
        have hI_card : I.card = 2 := Finset.card_pair hxy
        exact ⟨B, huB, hB_bip, by omega⟩

end Helpers

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
    letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    letI r := G.radius.toNat
    2 * ((r : ℝ) - 1) + (maxL : ℝ) ≤ b G := by
  classical
  set maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
  set r := G.radius.toNat
  have hr_pos : 1 ≤ r := radius_ge_one_of_nontrivial h
  have hmaxL_mem : maxL ∈ Finset.univ.image (fun v => indepNeighborsCard G v) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmaxL_mem with ⟨v, _, hv_eq⟩
  obtain ⟨S, hS_indep, hS_card⟩ :=
    SimpleGraph.exists_isNIndepSet_indepNum (G := G.induce (G.neighborSet v))
  let I : Finset α := S.image Subtype.val
  have hI_card : I.card = maxL := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hS_card, ← hv_eq]
    rfl
  have hI_nbr : ∀ x ∈ I, G.Adj v x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    have hne : x' ≠ y' := fun heq => G.loopless.irrefl _ (heq ▸ hadj)
    exact hS_indep hx' hy' hne hadj
  have hB_exists : ∃ B : Finset α, (G.induce B).IsBipartite ∧ 2 * (r - 1) + maxL ≤ B.card := by
    by_cases hr1 : r = 1
    · refine ⟨insert v I, ?_, ?_⟩
      · refine ⟨SimpleGraph.Coloring.mk (fun x => if x.1 = v then (0 : Fin 2) else 1) ?_⟩
        intro a b hab
        change G.Adj a.1 b.1 at hab
        have ha : a.1 = v ∨ a.1 ∈ I := Finset.mem_insert.mp a.2
        have hb : b.1 = v ∨ b.1 ∈ I := Finset.mem_insert.mp b.2
        rcases ha with hav | haI <;> rcases hb with hbv | hbI
        · rw [hav, hbv] at hab; exact False.elim (G.loopless.irrefl v hab)
        · have hne : b.1 ≠ v := (hI_nbr b.1 hbI).ne.symm
          simp [hav, hne]
        · have hne : a.1 ≠ v := (hI_nbr a.1 haI).ne.symm
          simp [hbv, hne]
        · exact False.elim (hI_indep a.1 haI b.1 hbI hab)
      · have hv_not_I : v ∉ I := fun hvI => G.loopless.irrefl v (hI_nbr v hvI)
        rw [Finset.card_insert_of_notMem hv_not_I, hI_card, hr1]
        omega
    · have hr2 : 2 ≤ r := by omega
      let H := contractGraph G v
      have hH_conn : H.Connected := contractGraph_connected h v
      have hH_rad : r - 1 ≤ H.radius.toNat := radius_contractGraph_ge h v hr2
      obtain ⟨BH, hnone, hBH_bip, hBH_card⟩ :=
        bipartite_ge_two_rad (Fintype.card _) H rfl hH_conn (by omega) none
      obtain ⟨B, _, hB_bip, hB_card⟩ :=
        lift_contractGraph_bipartite_indep hI_nbr hI_indep hnone hBH_bip
      exact ⟨B, hB_bip, by omega⟩
  obtain ⟨B, hB_bip, hB_card⟩ := hB_exists
  have hB_le : B.card ≤ SimpleGraph.largestInducedBipartiteSubgraphSize G := by
    refine le_csSup ?_ ⟨B, hB_bip, rfl⟩
    refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨s, _, rfl⟩
    exact Finset.card_le_univ s
  have hle_nat : 2 * (r - 1) + maxL ≤ SimpleGraph.largestInducedBipartiteSubgraphSize G :=
    le_trans hB_card hB_le
  unfold SimpleGraph.b
  have hcast : ((2 * (r - 1) + maxL : ℕ) : ℝ) ≤
      (SimpleGraph.largestInducedBipartiteSubgraphSize G : ℝ) :=
    Nat.cast_le.mpr hle_nat
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr_pos, Nat.cast_ofNat, Nat.cast_one] at hcast
  exact hcast

end WrittenOnTheWallII.GraphConjecture16

#print axioms WrittenOnTheWallII.GraphConjecture16.conjecture16
