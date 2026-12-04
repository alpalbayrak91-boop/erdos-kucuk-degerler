import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat

/-!
# Griggs-Yeh (1992) Dichotomy `Delta(T) + 1 <= lambda(T) <= Delta(T) + 2` on Mathlib `SimpleGraph.IsTree`
# and the `n = 10` Hidden Type-2 Obstruction (`T10`)

Package: STRAT-A0FEE59601 | KONU-4-ONCU-ARGE-VITRIN | Account: veira8897
-/

#eval Lean.versionString

namespace GriggsYehIsTree

/-! ## Part 1: Local Mathlib Definitions of `ValidL21`, `Delta`, and `lambda` (`l21Span`) -/

/-- A valid `L(2,1)`-labeling of `G` with span at most `k` (colors in `{0, ..., k}`). -/
structure ValidL21 {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : V → ℕ) : Prop where
  bound : ∀ v, c v ≤ k
  adj_sep : ∀ u v, G.Adj u v → c u + 2 ≤ c v ∨ c v + 2 ≤ c u
  dist2_ne : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → c u ≠ c v

/-- Maximum degree `Delta(G)` of a finite `SimpleGraph V`. -/
def Delta {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.maxDegree

/-- The `L(2,1)`-labeling number `lambda(G)` defined as the least feasible span `k : ℕ`. -/
noncomputable def l21Span {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ c : V → ℕ, ValidL21 G k c }

theorem l21Span_le_of_valid {V : Type*} {G : SimpleGraph V} {k : ℕ} {c : V → ℕ}
    (h : ValidL21 G k c) : l21Span G ≤ k :=
  Nat.sInf_le ⟨c, h⟩

theorem le_l21Span_of_not_valid {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hne : ∃ k c, ValidL21 G k c)
    (hno : ∀ k < m, ¬ ∃ c : V → ℕ, ValidL21 G k c) :
    m ≤ l21Span G := by
  apply le_csInf
  · rcases hne with ⟨k, c, hc⟩
    exact ⟨k, c, hc⟩
  · intro k hk
    by_contra hlt
    exact hno k (Nat.lt_of_not_ge hlt) hk

theorem ValidL21.mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} {c : V → ℕ}
    (h : ValidL21 G k₁ c) (hle : k₁ ≤ k₂) : ValidL21 G k₂ c where
  bound v := le_trans (h.bound v) hle
  adj_sep := h.adj_sep
  dist2_ne := h.dist2_ne

/-! ## Part 2: Leaf-Peeling Helpers for `SimpleGraph.IsTree` -/

private lemma internal_mem_path_degree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b v : V} (p : G.Walk a b) (hp : p.IsPath)
    (hav : a ≠ v) (hbv : b ≠ v) (hv : v ∈ p.support) :
    2 ≤ G.degree v := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv.symm hav
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv_rest
    · exact absurd rfl hav
    · by_cases hyv : y = v
      · subst hyv
        cases rest with
        | nil => exact absurd rfl hbv
        | @cons _ w _ hyw rest' =>
          have hnd : (x :: y :: w :: rest'.support.tail).Nodup := by
            have := hp.support_nodup
            simpa [SimpleGraph.Walk.support_cons] using this
          have hxw : x ≠ w := by
            intro h
            subst h
            have hmem : x ∈ y :: x :: rest'.support.tail :=
              List.mem_cons_of_mem _ (List.mem_cons_self ..)
            exact (List.nodup_cons.mp hnd).1 hmem
          have hsub : ({x, w} : Finset V) ⊆ G.neighborFinset y := by
            intro u hu
            rw [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [SimpleGraph.mem_neighborFinset]
            rcases hu with rfl | rfl
            · exact G.symm.symm _ _ hxy
            · exact hyw
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hxw, SimpleGraph.card_neighborFinset_eq_degree] at hcard
          exact hcard
      · have hp_rest : rest.IsPath := hp.of_cons
        exact ih hp_rest hyv hbv hv_rest

private def liftWalkToInduce {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ v) (hb : b ≠ v),
      v ∉ p.support → (G.induce {x : V | x ≠ v}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, ha, hb, _ => .nil
  | a, _, .cons (v := u) hadj rest, ha, hb, hnot =>
    have hu : u ≠ v := by
      intro huv
      subst huv
      apply hnot
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
    have hnot_rest : v ∉ rest.support := by
      intro hmem
      apply hnot
      simp [SimpleGraph.Walk.support_cons, hmem]
    have hadj' : (G.induce {x : V | x ≠ v}).Adj ⟨a, ha⟩ ⟨u, hu⟩ := hadj
    SimpleGraph.Walk.cons hadj' (liftWalkToInduce rest hu hb hnot_rest)

private lemma induce_erase_leaf_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) [Nontrivial V] {v : V} (hv1 : G.degree v = 1) :
    (G.induce {x : V | x ≠ v}).IsTree := by
  let S : Set V := {x : V | x ≠ v}
  have hne : Nonempty S := by
    rcases exists_ne v with ⟨w, hw⟩
    exact ⟨⟨w, hw⟩⟩
  have hconn : (G.induce S).Connected := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hT.1 a.1 b.1
    let q := p.bypass
    have hq_path : q.IsPath := p.bypass_isPath
    have hv_not : v ∉ q.support := by
      intro hvmem
      have hge2 := internal_mem_path_degree_ge_two q hq_path a.2 b.2 hvmem
      omega
    exact ⟨liftWalkToInduce q a.2 b.2 hv_not⟩
  have hacyc : (G.induce S).IsAcyclic := by
    intro a c hc
    have hc_map : (c.map (SimpleGraph.Embedding.induce (G := G) S).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := G) S).injective
    exact hT.2 _ hc_map
  exact ⟨hconn, hacyc⟩

private lemma induce_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : {u : V // u ≠ v}) :
    (G.induce {u : V | u ≠ v}).degree x ≤ G.degree x.1 := by
  let G' := G.induce {u : V | u ≠ v}
  have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard

/-! ## Part 3: Universal Griggs-Yeh (1992) Upper Bound `lambda(T) <= Delta(T) + 2` on `SimpleGraph.IsTree` -/

private theorem griggs_yeh_isTree_exists_coloring :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      Fintype.card V = n → G.IsTree → (∀ u : V, G.degree u ≤ D) →
      ∃ c : V → ℕ, ValidL21 G (D + 2) c
  | 0, V, _, _, G, _, D, hcard, _, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun _ => 0, ⟨fun v => isEmptyElim v, fun u => isEmptyElim u, fun x => isEmptyElim x⟩⟩
  | 1, V, _, _, G, _, D, hcard, _, _ => by
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun _ => 0, ⟨fun _ => by omega, ?_, ?_⟩⟩
    · intro u v huv
      exact absurd (Subsingleton.elim u v) (G.ne_of_adj huv)
    · intro _ u v _ _ huv
      exact absurd (Subsingleton.elim u v) huv
  | k + 2, V, _, _, G, _, D, hcard, hT, hdeg => by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hv1⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hv_card1 : (G.neighborFinset v).card = 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hv_card1
    have hadj_v_iff : ∀ w : V, G.Adj v w ↔ w = p := by
      intro w
      rw [← SimpleGraph.mem_neighborFinset, hp_eq, Finset.mem_singleton]
    have hvp : G.Adj v p := (hadj_v_iff p).mpr rfl
    have hpv : p ≠ v := (G.ne_of_adj hvp).symm
    have hv_mem_Np : v ∈ G.neighborFinset p := by
      rw [SimpleGraph.mem_neighborFinset]
      exact G.symm.symm _ _ hvp
    have hD_pos : 1 ≤ D := by
      have hp_deg : 1 ≤ G.degree p := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, hv_mem_Np⟩
      exact le_trans hp_deg (hdeg p)
    let S : Set V := {x : V | x ≠ v}
    let G' := G.induce S
    have hT' : G'.IsTree := induce_erase_leaf_isTree hT hv1
    have hdeg' : ∀ x : S, G'.degree x ≤ D := fun x =>
      le_trans (induce_degree_le G v x) (hdeg x.1)
    have hcard' : Fintype.card S = k + 1 := by
      have h1 : Fintype.card S = Fintype.card {x : V // x ≠ v} := rfl
      rw [h1, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨c', hL'⟩ := griggs_yeh_isTree_exists_coloring (k + 1) G' D hcard' hT' hdeg'
    let cp : ℕ := c' ⟨p, hpv⟩
    let A : Finset ℕ := {cp - 1, cp, cp + 1}
    let Np_other : Finset V := (G.neighborFinset p).erase v
    let B : Finset ℕ := Np_other.attach.image (fun w => c' ⟨w.1, (Finset.mem_erase.mp w.2).1⟩)
    have hA_card : A.card ≤ 3 := by
      calc A.card ≤ ({cp, cp + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({cp + 1} : Finset ℕ).card + 1 + 1 := by
            have := Finset.card_insert_le cp ({cp + 1} : Finset ℕ); omega
        _ = 3 := by simp
    have hB_card : B.card ≤ D - 1 := by
      have hNp_card : Np_other.card = G.degree p - 1 := by
        rw [Finset.card_erase_of_mem hv_mem_Np, SimpleGraph.card_neighborFinset_eq_degree]
      have hdegp : G.degree p ≤ D := hdeg p
      calc B.card ≤ Np_other.attach.card := Finset.card_image_le
        _ = Np_other.card := Finset.card_attach
        _ = G.degree p - 1 := hNp_card
        _ ≤ D - 1 := Nat.sub_le_sub_right hdegp 1
    have hAB_lt : (A ∪ B).card < (Finset.range (D + 3)).card := by
      have hu : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      rw [Finset.card_range]
      omega
    obtain ⟨col, hcol_range, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hAB_lt
    have hcol_le : col ≤ D + 2 := by
      rw [Finset.mem_range] at hcol_range; omega
    have hcol_not_A : col ∉ A := fun h => hcol_not (Finset.mem_union_left B h)
    have hcol_not_B : col ∉ B := fun h => hcol_not (Finset.mem_union_right A h)
    have hcol_sep_p : col + 2 ≤ cp ∨ cp + 2 ≤ col := by
      have h1 : col ≠ cp - 1 := fun h => hcol_not_A (by simp [A, h])
      have h2 : col ≠ cp := fun h => hcol_not_A (by simp [A, h])
      have h3 : col ≠ cp + 1 := fun h => hcol_not_A (by simp [A, h])
      omega
    let c : V → ℕ := fun x => if hx : x = v then col else c' ⟨x, hx⟩
    refine ⟨c, ⟨?_, ?_, ?_⟩⟩
    · intro x
      dsimp [c]
      split
      · exact hcol_le
      · exact hL'.bound ⟨x, _⟩
    · intro x y hxy
      by_cases hxv : x = v
      · subst hxv
        have hyp : y = p := (hadj_v_iff y).mp hxy
        subst hyp
        simp only [c, ↓reduceDIte, hpv]
        exact hcol_sep_p
      · by_cases hyv : y = v
        · subst hyv
          have hxp : x = p := (hadj_v_iff x).mp (G.symm.symm _ _ hxy)
          subst hxp
          simp only [c, ↓reduceDIte, hpv]
          exact Or.symm hcol_sep_p
        · simp only [c, hxv, hyv, ↓reduceDIte]
          exact hL'.adj_sep ⟨x, hxv⟩ ⟨y, hyv⟩ hxy
    · intro x y z hxy hxz hyz
      by_cases hxv : x = v
      · rw [hxv] at hxy hxz
        have hyp : y = p := (hadj_v_iff y).mp hxy
        have hzp : z = p := (hadj_v_iff z).mp hxz
        exact absurd (hyp.trans hzp.symm) hyz
      · by_cases hyv : y = v
        · rw [hyv] at hxy hyz ⊢
          have hxp : x = p := (hadj_v_iff x).mp (G.symm.symm _ _ hxy)
          rw [hxp] at hxz
          have hzv : z ≠ v := hyz.symm
          have hz_nb : z ∈ G.neighborFinset p := by
            rw [SimpleGraph.mem_neighborFinset]; exact hxz
          have hz_mem : z ∈ Np_other := Finset.mem_erase.mpr ⟨hzv, hz_nb⟩
          simp only [c, ↓reduceDIte, hzv]
          intro heq
          apply hcol_not_B
          rw [Finset.mem_image]
          exact ⟨⟨z, hz_mem⟩, Finset.mem_attach _ _, heq.symm⟩
        · by_cases hzv : z = v
          · rw [hzv] at hxz hyz ⊢
            have hxp : x = p := (hadj_v_iff x).mp (G.symm.symm _ _ hxz)
            rw [hxp] at hxy
            have hy_nb : y ∈ G.neighborFinset p := by
              rw [SimpleGraph.mem_neighborFinset]; exact hxy
            have hy_mem : y ∈ Np_other := Finset.mem_erase.mpr ⟨hyv, hy_nb⟩
            simp only [c, ↓reduceDIte, hyv]
            intro heq
            apply hcol_not_B
            rw [Finset.mem_image]
            exact ⟨⟨y, hy_mem⟩, Finset.mem_attach _ _, heq⟩
          · simp only [c, hyv, hzv, ↓reduceDIte]
            have hne' : (⟨y, hyv⟩ : S) ≠ ⟨z, hzv⟩ := fun h => hyz (congrArg Subtype.val h)
            exact hL'.dist2_ne ⟨x, hxv⟩ ⟨y, hyv⟩ ⟨z, hzv⟩ hxy hxz hne'

/-- **Theorem 1 (Griggs & Yeh 1992 Universal Upper Bound `lambda(T) <= Delta(T) + 2`)**:
For EVERY finite Mathlib tree `G : SimpleGraph V` (`G.IsTree`),
`l21Span G ≤ Delta G + 2`. Zero `sorry`, zero `decide`. -/
theorem griggs_yeh_isTree_upper_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    l21Span G ≤ Delta G + 2 := by
  obtain ⟨c, hc⟩ :=
    griggs_yeh_isTree_exists_coloring (Fintype.card V) G (Delta G) rfl hT
      (fun u => G.degree_le_maxDegree u)
  exact l21Span_le_of_valid hc

/-! ## Part 4: Universal Lower Bound `Delta(G) + 1 <= lambda(G)` & Griggs-Yeh Dichotomy -/

def HasDegAtLeast {V : Type*} (G : SimpleGraph V) (D : ℕ) (u : V) : Prop :=
  ∃ S : Finset V, S.card = D ∧ ∀ v ∈ S, G.Adj u v

theorem hasDegAtLeast_of_degree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {u : V} (h : D ≤ G.degree u) :
    HasDegAtLeast G D u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h
  refine ⟨S, hScard, fun v hv => ?_⟩
  have hv' := hSsub hv
  rwa [SimpleGraph.mem_neighborFinset] at hv'

theorem griggs_yeh_lower_bound_of_deg {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} (hD : 1 ≤ D) {u : V} (hu : HasDegAtLeast G D u) :
    ¬ ∃ c : V → ℕ, ValidL21 G D c := by
  rintro ⟨c, hL⟩
  rcases hu with ⟨S, hcard, hnb⟩
  have hcu : c u ≤ D := hL.bound u
  by_cases h0 : c u = 0
  · let f : V → ℕ := fun v => c v - 2
    have hsub : S.image f ⊆ Finset.range (D - 1) := by
      intro y hy
      rw [Finset.mem_image] at hy; rcases hy with ⟨v, hv, rfl⟩
      have := hL.adj_sep u v (hnb v hv); have := hL.bound v
      rw [Finset.mem_range]; dsimp [f]; omega
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      by_contra hne
      have := hL.dist2_ne u x y (hnb x hx) (hnb y hy) hne
      have := hL.adj_sep u x (hnb x hx); have := hL.adj_sep u y (hnb y hy)
      dsimp [f] at hxy; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at hle; omega
  · by_cases htop : c u = D
    · have hsub : S.image c ⊆ Finset.range (D - 1) := by
        intro y hy
        rw [Finset.mem_image] at hy; rcases hy with ⟨v, hv, rfl⟩
        have := hL.adj_sep u v (hnb v hv); have := hL.bound v
        rw [Finset.mem_range]; omega
      have hinj : Set.InjOn c S := by
        intro x hx y hy hxy
        by_contra hne
        exact hL.dist2_ne u x y (hnb x hx) (hnb y hy) hne hxy
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at hle; omega
    · let f : V → ℕ := fun v => if c v + 2 ≤ c u then c v else c v - 3
      have hsub : S.image f ⊆ Finset.range (D - 2) := by
        intro y hy
        rw [Finset.mem_image] at hy; rcases hy with ⟨v, hv, rfl⟩
        have := hL.adj_sep u v (hnb v hv); have := hL.bound v
        rw [Finset.mem_range]; dsimp [f]; split <;> omega
      have hinj : Set.InjOn f S := by
        intro x hx y hy hxy
        by_contra hne
        have := hL.dist2_ne u x y (hnb x hx) (hnb y hy) hne
        have := hL.adj_sep u x (hnb x hx); have := hL.adj_sep u y (hnb y hy)
        dsimp [f] at hxy; split at hxy <;> split at hxy <;> omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at hle; omega

theorem griggs_yeh_isTree_lower_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hD : 1 ≤ Delta G) :
    Delta G + 1 ≤ l21Span G := by
  have hne : ∃ k c, ValidL21 G k c := by
    obtain ⟨c, hc⟩ :=
      griggs_yeh_isTree_exists_coloring (Fintype.card V) G (Delta G) rfl hT
        (fun u => G.degree_le_maxDegree u)
    exact ⟨Delta G + 2, c, hc⟩
  apply le_l21Span_of_not_valid hne
  intro k hk ⟨c, hc⟩
  have hle : k ≤ Delta G := by omega
  have hcD : ValidL21 G (Delta G) c := hc.mono hle
  have : Nonempty V := hT.1.nonempty
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  have huD : HasDegAtLeast G (Delta G) u := hasDegAtLeast_of_degree_ge (le_of_eq hu)
  exact griggs_yeh_lower_bound_of_deg hD huD ⟨c, hcD⟩

theorem griggs_yeh_tree_dichotomy
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hD : 1 ≤ Delta G) :
    Delta G + 1 ≤ l21Span G ∧ l21Span G ≤ Delta G + 2 :=
  ⟨griggs_yeh_isTree_lower_bound G hT hD, griggs_yeh_isTree_upper_bound G hT⟩

/-! ## Part 5: Universal Hidden Type-2 Obstruction Family (`D >= 3`) -/

theorem simpleGraph_major_extreme_color {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} (hD : 1 ≤ D) {c : V → ℕ}
    (hL : ValidL21 G (D + 1) c) {u : V} (hu : HasDegAtLeast G D u) :
    c u = 0 ∨ c u = D + 1 := by
  by_cases h0 : c u = 0
  · exact Or.inl h0
  · by_cases htop : c u = D + 1
    · exact Or.inr htop
    · exfalso
      rcases hu with ⟨S, hcard, hnb⟩
      have hcu : c u ≤ D + 1 := hL.bound u
      let f : V → ℕ := fun v => if c v + 2 ≤ c u then c v else c v - 3
      have hsub : S.image f ⊆ Finset.range (D - 1) := by
        intro y hy
        rw [Finset.mem_image] at hy; rcases hy with ⟨v, hv, rfl⟩
        have := hL.adj_sep u v (hnb v hv); have := hL.bound v
        rw [Finset.mem_range]; dsimp [f]; split <;> omega
      have hinj : Set.InjOn f S := by
        intro x hx y hy hxy
        by_contra hne
        have := hL.dist2_ne u x y (hnb x hx) (hnb y hy) hne
        have := hL.adj_sep u x (hnb x hx); have := hL.adj_sep u y (hnb y hy)
        dsimp [f] at hxy; split at hxy <;> split at hxy <;> omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard] at hle; omega

theorem general_D_hidden_obstruction_forces_type2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} (hD : 3 ≤ D) {u0 : V} (hM0 : HasDegAtLeast G D u0)
    (B : Finset V) (hBcard : B.card = D - 1)
    (hBadj : ∀ b ∈ B, G.Adj u0 b)
    (hBbridge : ∀ b ∈ B, ∃ w : V, HasDegAtLeast G D w ∧ G.Adj b w ∧ w ≠ u0) :
    ¬ ∃ c : V → ℕ, ValidL21 G (D + 1) c := by
  rintro ⟨c, hL⟩
  have hD1 : 1 ≤ D := by omega
  have hc0 := simpleGraph_major_extreme_color hD1 hL hM0
  have hb_range : ∀ b ∈ B, 2 ≤ c b ∧ c b + 2 ≤ D + 1 := by
    intro b hb
    rcases hBbridge b hb with ⟨w, hMw, hbw, hwu⟩
    have hcw := simpleGraph_major_extreme_color hD1 hL hMw
    have hbu0 : G.Adj b u0 := G.symm.symm _ _ (hBadj b hb)
    have hne0w : c u0 ≠ c w := hL.dist2_ne b u0 w hbu0 hbw hwu.symm
    have hsb0 := hL.adj_sep b u0 hbu0
    have hsbw := hL.adj_sep b w hbw
    have hbb := hL.bound b
    omega
  let f : V → ℕ := fun b => c b - 2
  have hsub : B.image f ⊆ Finset.range (D - 2) := by
    intro y hy
    rw [Finset.mem_image] at hy; rcases hy with ⟨b, hb, rfl⟩
    have := hb_range b hb; rw [Finset.mem_range]; dsimp [f]; omega
  have hinj : Set.InjOn f B := by
    intro x hx y hy hxy
    by_contra hne
    have := hL.dist2_ne u0 x y (hBadj x hx) (hBadj y hy) hne
    have := hb_range x hx; have := hb_range y hy
    dsimp [f] at hxy; omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, hBcard] at hle; omega

/-! ## Part 6: Concrete `n = 10` Hidden Type-2 Tree `T10` + Constructive Witness Simulation -/

def t10Nbs (u : Fin 10) : List (Fin 10) :=
  match u.val with
  | 0 => [1, 5, 9]
  | 1 => [0, 2]
  | 2 => [1, 3, 4]
  | 3 => [2]
  | 4 => [2]
  | 5 => [0, 6]
  | 6 => [5, 7, 8]
  | 7 => [6]
  | 8 => [6]
  | _ => [0]

def t10AdjBool (u v : Fin 10) : Bool :=
  (t10Nbs u).contains v

def T10 : SimpleGraph (Fin 10) where
  Adj u v := t10AdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel T10.Adj :=
  fun u v => inferInstanceAs (Decidable (t10AdjBool u v = true))

private lemma t10_reach_zero (v : Fin 10) : T10.Reachable 0 v := by
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by decide : T10.Adj 0 1)
  · exact (SimpleGraph.Adj.reachable (by decide : T10.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 1 2))
  · exact ((SimpleGraph.Adj.reachable (by decide : T10.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 1 2))).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 2 3))
  · exact ((SimpleGraph.Adj.reachable (by decide : T10.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 1 2))).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 2 4))
  · exact SimpleGraph.Adj.reachable (by decide : T10.Adj 0 5)
  · exact (SimpleGraph.Adj.reachable (by decide : T10.Adj 0 5)).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 5 6))
  · exact ((SimpleGraph.Adj.reachable (by decide : T10.Adj 0 5)).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 5 6))).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 6 7))
  · exact ((SimpleGraph.Adj.reachable (by decide : T10.Adj 0 5)).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 5 6))).trans
      (SimpleGraph.Adj.reachable (by decide : T10.Adj 6 8))
  · exact SimpleGraph.Adj.reachable (by decide : T10.Adj 0 9)

theorem T10_connected : T10.Connected :=
  ⟨fun u v => (t10_reach_zero u).symm.trans (t10_reach_zero v)⟩

theorem T10_isTree : T10.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T10_connected, ?_⟩
  have hsum : ∑ v : Fin 10, T10.degree v = 18 := by decide
  have hhs := T10.sum_degrees_eq_twice_card_edges
  have hcardV : Nat.card (Fin 10) = 10 := Nat.card_fin 10
  have hcardE : Nat.card ↑T10.edgeSet = T10.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  omega

theorem T10_delta_eq_three : Delta T10 = 3 := by
  decide

theorem n10_hidden_obstruction_no_span4 : ¬ ∃ c : Fin 10 → ℕ, ValidL21 T10 4 c := by
  have hM0 : HasDegAtLeast T10 3 (0 : Fin 10) := ⟨{(1 : Fin 10), 5, 9}, by decide, by decide⟩
  have hM2 : HasDegAtLeast T10 3 (2 : Fin 10) := ⟨{(1 : Fin 10), 3, 4}, by decide, by decide⟩
  have hM6 : HasDegAtLeast T10 3 (6 : Fin 10) := ⟨{(5 : Fin 10), 7, 8}, by decide, by decide⟩
  apply general_D_hidden_obstruction_forces_type2 (D := 3) (by omega) hM0 {(1 : Fin 10), 5}
  · decide
  · intro b hb
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> decide
  · intro b hb
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨2, hM2, by decide, by decide⟩
    · exact ⟨6, hM6, by decide, by decide⟩

def canColorList (nbs : Fin 10 → List (Fin 10)) (col : List (Option ℕ))
    (u : Fin 10) (k : ℕ) : Bool :=
  (nbs u).all (fun v =>
    match (col[v.val]?).join with
    | none => true
    | some cv => decide (k + 2 ≤ cv ∨ cv + 2 ≤ k))
  &&
  (nbs u).all (fun x =>
    (nbs x).all (fun v =>
      if u != v then
        match (col[v.val]?).join with
        | none => true
        | some cv => decide (k ≠ cv)
      else true))

def greedySimStep (nbs : Fin 10 → List (Fin 10)) (span : ℕ)
    (col : List (Option ℕ)) (u : Fin 10) : List (Option ℕ) :=
  let chosen := ((List.range (span + 1)).find? (canColorList nbs col u)).getD 0
  col.set u.val (some chosen)

def greedySimL21 (nbs : Fin 10 → List (Fin 10)) (order : List (Fin 10)) (span : ℕ) :
    List ℕ :=
  let init : List (Option ℕ) := List.replicate 10 none
  let finalCol := order.foldl (greedySimStep nbs span) init
  finalCol.map (fun o => o.getD 0)

def t10BfsOrder : List (Fin 10) := [0, 1, 5, 9, 2, 6, 3, 4, 7, 8]

def t10SimList : List ℕ := greedySimL21 t10Nbs t10BfsOrder 5

def t10SimColoring (v : Fin 10) : ℕ := (t10SimList[v.val]?).getD 0

def t10ExplicitColor (v : Fin 10) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 0
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | 7 => 4
  | 8 => 5
  | _ => 4

#eval t10SimList

theorem t10SimList_eq : t10SimList = [0, 2, 4, 0, 1, 3, 1, 4, 5, 4] := by
  decide

theorem t10SimColoring_eq_explicit : t10SimColoring = t10ExplicitColor := by
  funext v
  simp only [t10SimColoring, t10SimList_eq]
  fin_cases v <;> rfl

theorem t10SimColoring_valid : ValidL21 T10 5 t10SimColoring := by
  rw [t10SimColoring_eq_explicit]
  exact ⟨by decide, by decide, by decide⟩

theorem T10_l21Span_eq_five : l21Span T10 = 5 := by
  apply le_antisymm
  · exact l21Span_le_of_valid t10SimColoring_valid
  · apply le_l21Span_of_not_valid ⟨5, t10SimColoring, t10SimColoring_valid⟩
    intro k hk ⟨c, hc⟩
    exact n10_hidden_obstruction_no_span4 ⟨c, hc.mono (by omega)⟩

theorem t10_deg_eq_three_iff (u : Fin 10) :
    T10.degree u = 3 ↔ u = 0 ∨ u = 2 ∨ u = 6 := by
  fin_cases u <;> decide

theorem T10_avoids_local_obstructions :
    (∀ u v : Fin 10, T10.Adj u v → ¬ (T10.degree u = 3 ∧ T10.degree v = 3)) ∧
    (∀ x u1 u2 u3 : Fin 10,
      T10.Adj x u1 → T10.Adj x u2 → T10.Adj x u3 →
      T10.degree u1 = 3 → T10.degree u2 = 3 → T10.degree u3 = 3 →
      u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → False) := by
  constructor
  · intro u v huv ⟨hu, hv⟩
    rw [t10_deg_eq_three_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> exact absurd huv (by decide)
  · intro x u1 u2 u3 h1 h2 h3 hm1 hm2 hm3 h12 h13 h23
    rw [t10_deg_eq_three_iff] at hm1 hm2 hm3
    rcases hm1 with rfl | rfl | rfl <;>
    rcases hm2 with rfl | rfl | rfl <;>
    rcases hm3 with rfl | rfl | rfl <;>
    first
    | exact h12 rfl
    | exact h13 rfl
    | exact h23 rfl
    | (fin_cases x <;> simp_all [T10, t10AdjBool, t10Nbs])

end GriggsYehIsTree

#print axioms GriggsYehIsTree.griggs_yeh_isTree_upper_bound
#print axioms GriggsYehIsTree.griggs_yeh_isTree_lower_bound
#print axioms GriggsYehIsTree.griggs_yeh_tree_dichotomy
#print axioms GriggsYehIsTree.general_D_hidden_obstruction_forces_type2
#print axioms GriggsYehIsTree.T10_isTree
#print axioms GriggsYehIsTree.T10_delta_eq_three
#print axioms GriggsYehIsTree.n10_hidden_obstruction_no_span4
#print axioms GriggsYehIsTree.t10SimColoring_valid
#print axioms GriggsYehIsTree.T10_l21Span_eq_five
#print axioms GriggsYehIsTree.T10_avoids_local_obstructions
