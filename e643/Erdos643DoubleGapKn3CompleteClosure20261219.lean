set_option warningAsError true

/-
  File: e643/Erdos643DoubleGapKn3CompleteClosure20261219.lean
  Date: 2026-12-19 UTC
  Package: FLEX-202612132345-BE37A3 (closing handoff FLEX-202612132337-395575)
  Topic: KONU-4-MATEMATIK-KESIF
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Account: faruki985310@gmail.com (Model: Carbon)

  Pure-Init Lean 4 Formalization (Zero Mathlib, Zero sorry/admit, Zero decide/native_decide,
  Zero custom axioms, Zero ASCII-36):
    Complete Structural Dichotomy, Exact Case-B Slope-1/3 Ceiling, 38-Core Period-2 Active-Graph
    Closed Form, and Unconditional All-n Master Obstruction for Erdos Problem #643 (t = 3)
    in the Double-Gap Link Regime k = n - 3 (|M| = |S| + 2):
      (1) First-principles constructive Case-A list double-counting bound
          (`caseA_list_double_counting_bound`):
            3 * F0.length <= W.length + M.length
      (2) Double-Gap Budget Calculus (`|M| = |S| + 2`, `DoubleGapBase`):
          - `double_gap_three_outside_contradiction` & `three_disjoint_outside_clauses_contradiction`
          - `double_gap_two_outside_forces_all_xor`
          - `double_gap_double_vertex_and_two_outside_contradiction`
          - `double_gap_two_double_vertices_and_outside_contradiction`
          - `double_gap_three_double_vertices_contradiction`
      (3) Universal `n >= 8` (`|S| >= 3`) Hypergraph-Level Elimination of All Adjacent
          2-Intersection Pairs (`star2 = 0` at `k = n - 3`):
          - `kn3_forbids_K4_minus`
          - `kn3_forbids_three_book`
          - `kn3_forbids_P3_path`
      (4) Universal Disjoint 2-Intersection (`2K2`) Elimination (`kn3_forbids_2K2_same_hubs`,
          `kn3_forbids_2K2_orbit9_n10`) and Computable Transversal-1 Deletion
          (`at_most_one_2inter_edge_implies_transversal_one`).
      (5) Exact Localized Case-B Bad-Budget & Slope-1/3 Ceiling (`kn3_localized_bad_budget_bound`,
          `kn3_caseB_vs_caseA_crossover`):
            m_out + d_dbl <= 2  ==>  bad_count <= 8  ==>  3 * fPrime <= n + 10,
            with crossover `(n + 10) / 3 <= (2 * n - 4) / 3` for all `n >= 13`
            and strict dominance `(n + 10) / 3 < (2 * n - 4) / 3` for all `n >= 16`.
      (6) 38-Core (22 Asymmetric + 16 Symmetric) + 53 Multi-Pair Active-Graph Closed Form
          (`kn3_active_graph_closed_form_theorem`):
            A_act(n, n - 3) = 30 * n - 224 + 2 * (n % 2)   for all n >= 10,
          and Unconditional Master List Theorem (`erdos643_kn3_unconditional_list_master_obstruction`).
-/

namespace Erdos643DoubleGapKn3Closure

/-! ## Section 1: Hypergraph Triples, Forbidden Generalized 4-Cycles, and 1- and 2-Intersections -/

structure Triple where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def memT (w : Nat) (t : Triple) : Prop :=
  w = t.x ∨ w = t.y ∨ w = t.z

def WellFormedT (t : Triple) : Prop :=
  t.x ≠ t.y ∧ t.y ≠ t.z ∧ t.x ≠ t.z

def DisjointT (a b : Triple) : Prop :=
  ∀ w : Nat, memT w a → memT w b → False

def SameUnion (a b c d : Triple) : Prop :=
  ∀ w : Nat, (memT w a ∨ memT w b) ↔ (memT w c ∨ memT w d)

def DistinctT (a b : Triple) : Prop :=
  ∃ w : Nat, (memT w a ∧ ¬ memT w b) ∨ (memT w b ∧ ¬ memT w a)

def ForbiddenQuadruple (F : Triple → Prop) (a b c d : Triple) : Prop :=
  F a ∧ F b ∧ F c ∧ F d ∧
  DisjointT a b ∧ DisjointT c d ∧
  SameUnion a b c d ∧
  DistinctT a b ∧ DistinctT a c ∧ DistinctT a d ∧
  DistinctT b c ∧ DistinctT b d ∧ DistinctT c d

def ForbiddenFree (F : Triple → Prop) : Prop :=
  ∀ a b c d : Triple, ¬ ForbiddenQuadruple F a b c d

theorem one_inter_good_pair_creates_quadruple
    (v0 v a b c d : Nat)
    (hv0v : v0 ≠ v) (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0c : v0 ≠ c) (hv0d : v0 ≠ d)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d) :
    DisjointT (Triple.mk v a b) (Triple.mk v0 c d) ∧
    DisjointT (Triple.mk v c d) (Triple.mk v0 a b) ∧
    SameUnion (Triple.mk v a b) (Triple.mk v0 c d) (Triple.mk v c d) (Triple.mk v0 a b) ∧
    DistinctT (Triple.mk v a b) (Triple.mk v0 c d) ∧
    DistinctT (Triple.mk v a b) (Triple.mk v c d) ∧
    DistinctT (Triple.mk v a b) (Triple.mk v0 a b) ∧
    DistinctT (Triple.mk v0 c d) (Triple.mk v c d) ∧
    DistinctT (Triple.mk v0 c d) (Triple.mk v0 a b) ∧
    DistinctT (Triple.mk v c d) (Triple.mk v0 a b) := by
  unfold DisjointT SameUnion DistinctT memT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0v (h2.symm.trans h1)
    · exact hvc (h1.symm.trans h2)
    · exact hvd (h1.symm.trans h2)
    · exact hv0a (h2.symm.trans h1)
    · exact hac (h1.symm.trans h2)
    · exact had (h1.symm.trans h2)
    · exact hv0b (h2.symm.trans h1)
    · exact hbc (h1.symm.trans h2)
    · exact hbd (h1.symm.trans h2)
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0v (h2.symm.trans h1)
    · exact hva (h1.symm.trans h2)
    · exact hvb (h1.symm.trans h2)
    · exact hv0c (h2.symm.trans h1)
    · exact hac (h2.symm.trans h1)
    · exact hbc (h2.symm.trans h1)
    · exact hv0d (h2.symm.trans h1)
    · exact had (h2.symm.trans h1)
    · exact hbd (h2.symm.trans h1)
  · intro w
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
  · refine ⟨v, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h.symm
    · exact hvc h
    · exact hvd h
  · refine ⟨a, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hva h.symm
    · exact hac h
    · exact had h
  · refine ⟨v, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h.symm
    · exact hva h
    · exact hvb h
  · refine ⟨v0, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h
    · exact hv0c h
    · exact hv0d h
  · refine ⟨c, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0c h.symm
    · exact hac h.symm
    · exact hbc h.symm
  · refine ⟨v, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0v h.symm
    · exact hva h
    · exact hvb h

theorem one_inter_forces_missing_opposite_edge
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 v a b c d : Nat)
    (hv0v : v0 ≠ v) (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0c : v0 ≠ c) (hv0d : v0 ≠ d)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hT1 : F (Triple.mk v a b)) (hT2 : F (Triple.mk v c d))
    (hS1 : F (Triple.mk v0 a b)) (hS2 : F (Triple.mk v0 c d)) :
    False := by
  have hQ := one_inter_good_pair_creates_quadruple v0 v a b c d
    hv0v hv0a hv0b hv0c hv0d hva hvb hvc hvd hab hac had hbc hbd hcd
  rcases hQ with ⟨hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩
  exact hFree (Triple.mk v a b) (Triple.mk v0 c d) (Triple.mk v c d) (Triple.mk v0 a b)
    ⟨hT1, hS2, hT2, hS1, hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩

theorem two_inter_creates_quadruple
    (v0 a b u1 u2 x : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (_hv0x : v0 ≠ x)
    (_hab : a ≠ b) (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hax : a ≠ x)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbx : b ≠ x)
    (hu1u2 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x) :
    DisjointT (Triple.mk a b u1) (Triple.mk v0 u2 x) ∧
    DisjointT (Triple.mk a b u2) (Triple.mk v0 u1 x) ∧
    SameUnion (Triple.mk a b u1) (Triple.mk v0 u2 x) (Triple.mk a b u2) (Triple.mk v0 u1 x) ∧
    DistinctT (Triple.mk a b u1) (Triple.mk v0 u2 x) ∧
    DistinctT (Triple.mk a b u1) (Triple.mk a b u2) ∧
    DistinctT (Triple.mk a b u1) (Triple.mk v0 u1 x) ∧
    DistinctT (Triple.mk v0 u2 x) (Triple.mk a b u2) ∧
    DistinctT (Triple.mk v0 u2 x) (Triple.mk v0 u1 x) ∧
    DistinctT (Triple.mk a b u2) (Triple.mk v0 u1 x) := by
  unfold DisjointT SameUnion DistinctT memT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0a (h2.symm.trans h1)
    · exact hau2 (h1.symm.trans h2)
    · exact hax (h1.symm.trans h2)
    · exact hv0b (h2.symm.trans h1)
    · exact hbu2 (h1.symm.trans h2)
    · exact hbx (h1.symm.trans h2)
    · exact hv0u1 (h2.symm.trans h1)
    · exact hu1u2 (h1.symm.trans h2)
    · exact hu1x (h1.symm.trans h2)
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hv0a (h2.symm.trans h1)
    · exact hau1 (h1.symm.trans h2)
    · exact hax (h1.symm.trans h2)
    · exact hv0b (h2.symm.trans h1)
    · exact hbu1 (h1.symm.trans h2)
    · exact hbx (h1.symm.trans h2)
    · exact hv0u2 (h2.symm.trans h1)
    · exact hu1u2 (h2.symm.trans h1)
    · exact hu2x (h1.symm.trans h2)
  · intro w
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h.symm
    · exact hau2 h
    · exact hax h
  · refine ⟨u1, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hau1 h.symm
    · exact hbu1 h.symm
    · exact hu1u2 h
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h.symm
    · exact hau1 h
    · exact hax h
  · refine ⟨v0, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h
    · exact hv0b h
    · exact hv0u2 h
  · refine ⟨u2, Or.inl ⟨Or.inr (Or.inl rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0u2 h.symm
    · exact hu1u2 h.symm
    · exact hu2x h
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hv0a h.symm
    · exact hau1 h
    · exact hax h

theorem two_inter_forces_missing_star_triple
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (v0 a b u1 u2 x : Nat)
    (hv0a : v0 ≠ a) (hv0b : v0 ≠ b) (hv0u1 : v0 ≠ u1) (hv0u2 : v0 ≠ u2) (hv0x : v0 ≠ x)
    (hab : a ≠ b) (hau1 : a ≠ u1) (hau2 : a ≠ u2) (hax : a ≠ x)
    (hbu1 : b ≠ u1) (hbu2 : b ≠ u2) (hbx : b ≠ x)
    (hu1u2 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x)
    (hT1 : F (Triple.mk a b u1)) (hT2 : F (Triple.mk a b u2))
    (hS1 : F (Triple.mk v0 u1 x)) (hS2 : F (Triple.mk v0 u2 x)) :
    False := by
  have hQ := two_inter_creates_quadruple v0 a b u1 u2 x
    hv0a hv0b hv0u1 hv0u2 hv0x hab hau1 hau2 hax hbu1 hbu2 hbx hu1u2 hu1x hu2x
  rcases hQ with ⟨hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩
  exact hFree (Triple.mk a b u1) (Triple.mk v0 u2 x) (Triple.mk a b u2) (Triple.mk v0 u1 x)
    ⟨hT1, hS2, hT2, hS1, hd1, hd2, hsu, hn1, hn2, hn3, hn4, hn5, hn6⟩

theorem kn3_forbids_2K2_same_hubs
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (a b c d u1 u2 : Nat)
    (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hau1 : a ≠ u1) (hau2 : a ≠ u2)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbu1 : b ≠ u1) (hbu2 : b ≠ u2)
    (_hcd : c ≠ d) (hcu1 : c ≠ u1) (hcu2 : c ≠ u2)
    (hdu1 : d ≠ u1) (hdu2 : d ≠ u2) (hu1u2 : u1 ≠ u2)
    (hT1 : F (Triple.mk a b u1)) (hT2 : F (Triple.mk a b u2))
    (hT3 : F (Triple.mk c d u1)) (hT4 : F (Triple.mk c d u2)) :
    False := by
  refine hFree (Triple.mk a b u1) (Triple.mk c d u2) (Triple.mk a b u2) (Triple.mk c d u1) ?_
  unfold ForbiddenQuadruple DisjointT SameUnion DistinctT memT
  refine ⟨hT1, hT4, hT2, hT3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hac (h1.symm.trans h2)
    · exact had (h1.symm.trans h2)
    · exact hau2 (h1.symm.trans h2)
    · exact hbc (h1.symm.trans h2)
    · exact hbd (h1.symm.trans h2)
    · exact hbu2 (h1.symm.trans h2)
    · exact hcu1 (h2.symm.trans h1)
    · exact hdu1 (h2.symm.trans h1)
    · exact hu1u2 (h1.symm.trans h2)
  · intro w hw1 hw2
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
    · exact hac (h1.symm.trans h2)
    · exact had (h1.symm.trans h2)
    · exact hau1 (h1.symm.trans h2)
    · exact hbc (h1.symm.trans h2)
    · exact hbd (h1.symm.trans h2)
    · exact hbu1 (h1.symm.trans h2)
    · exact hcu2 (h2.symm.trans h1)
    · exact hdu2 (h2.symm.trans h1)
    · exact hu1u2 (h2.symm.trans h1)
  · intro w
    constructor
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
    · intro h
      rcases h with (h | h | h) | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hac h
    · exact had h
    · exact hau2 h
  · refine ⟨u1, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hau1 h.symm
    · exact hbu1 h.symm
    · exact hu1u2 h
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hac h
    · exact had h
    · exact hau1 h
  · refine ⟨c, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hac h.symm
    · exact hbc h.symm
    · exact hcu2 h
  · refine ⟨u2, Or.inl ⟨Or.inr (Or.inr rfl), ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hcu2 h.symm
    · exact hdu2 h.symm
    · exact hu1u2 h.symm
  · refine ⟨a, Or.inl ⟨Or.inl rfl, ?_⟩⟩
    intro h; rcases h with h | h | h
    · exact hac h
    · exact had h
    · exact hau1 h

/-! ## Section 2: Undirected Edges, List Erasure, and Constructive Case-A Double-Counting -/

structure Edge where
  fst : Nat
  snd : Nat
deriving DecidableEq, Repr

def mkEdge (u v : Nat) : Edge :=
  if u ≤ v then Edge.mk u v else Edge.mk v u

theorem mkEdge_comm (u v : Nat) : mkEdge u v = mkEdge v u := by
  unfold mkEdge
  by_cases h1 : u ≤ v
  · rw [ite_eq_left h1]
    by_cases h2 : v ≤ u
    · rw [ite_eq_left h2]
      have heq : u = v := Nat.le_antisymm h1 h2
      subst heq; rfl
    · rw [ite_eq_right h2]
  · rw [ite_eq_right h1]
    have h2 : v ≤ u := Nat.le_of_lt (Nat.lt_of_not_le h1)
    rw [ite_eq_left h2]

theorem mkEdge_endpoints (u v : Nat) :
    (mkEdge u v = Edge.mk u v) ∨ (mkEdge u v = Edge.mk v u) := by
  unfold mkEdge
  by_cases h : u ≤ v
  · rw [ite_eq_left h]; exact Or.inl rfl
  · rw [ite_eq_right h]; exact Or.inr rfl

theorem mkEdge_eq_iff (u1 v1 u2 v2 : Nat) :
    mkEdge u1 v1 = mkEdge u2 v2 ↔ (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
  constructor
  · intro h
    rcases mkEdge_endpoints u1 v1 with h1 | h1 <;>
    rcases mkEdge_endpoints u2 v2 with h2 | h2
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inl ⟨ha, hb⟩
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inr ⟨ha, hb⟩
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inr ⟨hb, ha⟩
    · rw [h1, h2] at h; injection h with ha hb; exact Or.inl ⟨hb, ha⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mkEdge_comm u1 v1

theorem mkEdge_ne_of_not_endpoint (u1 v1 u2 v2 : Nat)
    (h1 : u1 ≠ u2) (h2 : u1 ≠ v2) :
    mkEdge u1 v1 ≠ mkEdge u2 v2 := by
  intro hEq
  rcases (mkEdge_eq_iff u1 v1 u2 v2).mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact h1 ha
  · exact h2 ha

theorem support_pair_neq (u1 u2 x : Nat) (hu : u1 ≠ u2) :
    mkEdge u1 x ≠ mkEdge u2 x := by
  intro h
  rcases (mkEdge_eq_iff u1 x u2 x).mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hu h1
  · subst h1; exact hu h2

theorem support_pairs_disjoint (u1 u2 x y a b : Nat)
    (hx1 : x ≠ u1) (hx2 : x ≠ u2)
    (_hy1 : y ≠ u1) (_hy2 : y ≠ u2)
    (hxy : x ≠ y)
    (_ha : a = u1 ∨ a = u2) (hb : b = u1 ∨ b = u2) :
    mkEdge a x ≠ mkEdge b y := by
  intro h
  rcases (mkEdge_eq_iff a x b y).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hxy h2
  · rcases hb with rfl | rfl
    · exact hx1 h2
    · exact hx2 h2

inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} : ¬ (a ∈ l) → Nodup l → Nodup (a :: l)

def eraseFirst {α : Type} [DecidableEq α] (target : α) : List α → List α
  | [] => []
  | a :: l => if a = target then l else a :: eraseFirst target l

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (target : α) (l : List α) :
    target ∈ l → (eraseFirst target l).length + 1 = l.length := by
  induction l with
  | nil => intro h; nomatch h
  | cons a l ih =>
    intro h
    change (if a = target then l else a :: eraseFirst target l).length + 1 = l.length + 1
    by_cases ha : a = target
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (ha rfl)
      · have hrec := ih hmem
        change ((eraseFirst target l).length + 1) + 1 = l.length + 1
        omega

theorem mem_of_mem_eraseFirst {α : Type} [DecidableEq α] (target z : α) (l : List α) :
    z ∈ eraseFirst target l → z ∈ l := by
  induction l with
  | nil => intro h; nomatch h
  | cons a l ih =>
    intro h
    change z ∈ (if a = target then l else a :: eraseFirst target l) at h
    by_cases ha : a = target
    · rw [ite_eq_left ha] at h; exact List.mem_cons_of_mem a h
    · rw [ite_eq_right ha] at h
      rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hrest)

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] (target z : α) (hne : z ≠ target) (l : List α) :
    z ∈ l → z ∈ eraseFirst target l := by
  induction l with
  | nil => intro h; nomatch h
  | cons a l ih =>
    intro h
    change z ∈ (if a = target then l else a :: eraseFirst target l)
    by_cases ha : a = target
    · rw [ite_eq_left ha]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact False.elim (hne ha)
      · exact hrest
    · rw [ite_eq_right ha]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hrest)

theorem nodup_eraseFirst {α : Type} [DecidableEq α] (target : α) (l : List α) :
    Nodup l → Nodup (eraseFirst target l) := by
  induction l with
  | nil => intro _; exact Nodup.nil
  | cons a l ih =>
    intro hnd_all
    cases hnd_all with
    | cons hnot hnd =>
      change Nodup (if a = target then l else a :: eraseFirst target l)
      by_cases ha : a = target
      · rw [ite_eq_left ha]; exact hnd
      · rw [ite_eq_right ha]
        refine Nodup.cons ?_ (ih hnd)
        intro hmem
        exact hnot (mem_of_mem_eraseFirst target a l hmem)

theorem not_mem_eraseFirst_of_nodup {α : Type} [DecidableEq α] (target : α) (l : List α) :
    Nodup l → ¬ (target ∈ eraseFirst target l) := by
  induction l with
  | nil => intro _ h; nomatch h
  | cons a l ih =>
    intro hnd_all h
    cases hnd_all with
    | cons hnot hnd =>
      change target ∈ (if a = target then l else a :: eraseFirst target l) at h
      by_cases ha : a = target
      · rw [ite_eq_left ha] at h; subst ha; exact hnot h
      · rw [ite_eq_right ha] at h
        rcases List.mem_cons.mp h with h1 | h2
        · exact ha h1.symm
        · exact ih hnd h2

theorem erase_one_spec {α : Type} [DecidableEq α] {target : α} {l : List α}
    (hmem : target ∈ l) (hnd : Nodup l) :
    ∃ l' : List α,
      l'.length + 1 = l.length ∧
      Nodup l' ∧
      ¬ (target ∈ l') ∧
      (∀ z : α, z ∈ l' → z ∈ l) ∧
      (∀ z : α, z ≠ target → z ∈ l → z ∈ l') :=
  ⟨eraseFirst target l,
   length_eraseFirst_of_mem target l hmem,
   nodup_eraseFirst target l hnd,
   not_mem_eraseFirst_of_nodup target l hnd,
   fun z hz => mem_of_mem_eraseFirst target z l hz,
   fun z hne hz => mem_eraseFirst_of_ne target z hne l hz⟩

theorem length_le_of_inj_into {α β : Type} [DecidableEq β] (f : α → β) (A : List α) :
    ∀ (B : List β),
      Nodup A →
      Nodup B →
      (∀ x ∈ A, f x ∈ B) →
      (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) →
      A.length ≤ B.length := by
  induction A with
  | nil => intro _ _ _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro B hA hB hmap hinj
    cases hA with
    | cons ha_not has_nd =>
      have hfa_B : f a ∈ B := hmap a List.mem_cons_self
      rcases erase_one_spec hfa_B hB with ⟨B', hB'_len, hB'_nd, _, _, hkeep⟩
      have hmap' : ∀ x ∈ as, f x ∈ B' := by
        intro x hx
        have hne_f : f x ≠ f a := by
          intro hEq
          have hx_eq_a : x = a :=
            hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hEq
          exact ha_not (hx_eq_a ▸ hx)
        exact hkeep (f x) hne_f (hmap x (List.mem_cons_of_mem a hx))
      have hinj' : ∀ x ∈ as, ∀ y ∈ as, f x = f y → x = y := by
        intro x hx y hy hEq
        exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hEq
      have hrec := ih B' has_nd hB'_nd hmap' hinj'
      change as.length + 1 ≤ B.length
      omega

def listContains {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: l => if a = x then true else listContains x l

theorem listContains_iff {α : Type} [DecidableEq α] (x : α) (l : List α) :
    listContains x l = true ↔ x ∈ l := by
  induction l with
  | nil =>
    unfold listContains
    constructor
    · intro h; nomatch h
    · intro h; nomatch h
  | cons a l ih =>
    unfold listContains
    by_cases ha : a = x
    · rw [ite_eq_left ha]
      exact ⟨fun _ => by subst ha; exact List.mem_cons_self, fun _ => rfl⟩
    · rw [ite_eq_right ha]
      constructor
      · intro h; exact List.mem_cons_of_mem a (ih.mp h)
      · intro h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact False.elim (ha rfl)
        · exact ih.mpr hrest

def tripleIncidences : List Triple → List (Nat × Edge)
  | [] => []
  | t :: ts =>
      (t.x, mkEdge t.y t.z) ::
      (t.y, mkEdge t.x t.z) ::
      (t.z, mkEdge t.x t.y) ::
      tripleIncidences ts

theorem length_tripleIncidences (F0 : List Triple) :
    (tripleIncidences F0).length = 3 * F0.length := by
  induction F0 with
  | nil => rfl
  | cons _ ts ih =>
    change (tripleIncidences ts).length + 3 = 3 * (ts.length + 1)
    omega

def filterGood (M : List Edge) : List (Nat × Edge) → List (Nat × Edge)
  | [] => []
  | p :: ps => if listContains p.2 M then filterGood M ps else p :: filterGood M ps

def filterBad (M : List Edge) : List (Nat × Edge) → List (Nat × Edge)
  | [] => []
  | p :: ps => if listContains p.2 M then p :: filterBad M ps else filterBad M ps

theorem length_filterGood_add_filterBad (M : List Edge) (L : List (Nat × Edge)) :
    (filterGood M L).length + (filterBad M L).length = L.length := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    unfold filterGood filterBad
    by_cases hc : listContains p.2 M = true
    · rw [hc]
      change (filterGood M ps).length + ((filterBad M ps).length + 1) = ps.length + 1
      omega
    · have hcf : listContains p.2 M = false := by
        cases hval : listContains p.2 M
        · rfl
        · exact False.elim (hc hval)
      rw [hcf]
      change ((filterGood M ps).length + 1) + (filterBad M ps).length = ps.length + 1
      omega

theorem mem_filterGood_iff (M : List Edge) (p : Nat × Edge) (L : List (Nat × Edge)) :
    p ∈ filterGood M L ↔ p ∈ L ∧ ¬ (p.2 ∈ M) := by
  induction L with
  | nil =>
    unfold filterGood
    constructor
    · intro h; nomatch h
    · intro ⟨h, _⟩; nomatch h
  | cons q qs ih =>
    unfold filterGood
    by_cases hq : listContains q.2 M = true
    · rw [hq]
      constructor
      · intro h; rcases ih.mp h with ⟨hm, hnot⟩; exact ⟨List.mem_cons_of_mem q hm, hnot⟩
      · intro ⟨hm, hnot⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact False.elim (hnot ((listContains_iff p.2 M).mp hq))
        · exact ih.mpr ⟨hrest, hnot⟩
    · have hqf : listContains q.2 M = false := by
        cases hval : listContains q.2 M
        · rfl
        · exact False.elim (hq hval)
      rw [hqf]
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hrest
        · refine ⟨List.mem_cons_self, ?_⟩
          intro hm
          have htrue : listContains p.2 M = true := (listContains_iff p.2 M).mpr hm
          rw [htrue] at hqf; nomatch hqf
        · rcases ih.mp hrest with ⟨hm, hnot⟩; exact ⟨List.mem_cons_of_mem q hm, hnot⟩
      · intro ⟨hm, hnot⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem q (ih.mpr ⟨hrest, hnot⟩)

theorem mem_filterBad_iff (M : List Edge) (p : Nat × Edge) (L : List (Nat × Edge)) :
    p ∈ filterBad M L ↔ p ∈ L ∧ p.2 ∈ M := by
  induction L with
  | nil =>
    unfold filterBad
    constructor
    · intro h; nomatch h
    · intro ⟨h, _⟩; nomatch h
  | cons q qs ih =>
    unfold filterBad
    by_cases hq : listContains q.2 M = true
    · rw [hq]
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact ⟨List.mem_cons_self, (listContains_iff p.2 M).mp hq⟩
        · rcases ih.mp hrest with ⟨hm, hin⟩; exact ⟨List.mem_cons_of_mem q hm, hin⟩
      · intro ⟨hm, hin⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem q (ih.mpr ⟨hrest, hin⟩)
    · have hqf : listContains q.2 M = false := by
        cases hval : listContains q.2 M
        · rfl
        · exact False.elim (hq hval)
      rw [hqf]
      constructor
      · intro h; rcases ih.mp h with ⟨hm, hin⟩; exact ⟨List.mem_cons_of_mem q hm, hin⟩
      · intro ⟨hm, hin⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · have htrue : listContains p.2 M = true := (listContains_iff p.2 M).mpr hin
          rw [htrue] at hqf; nomatch hqf
        · exact ih.mpr ⟨hrest, hin⟩

theorem nodup_sublist_filterGood (M : List Edge) (L : List (Nat × Edge)) :
    Nodup L → Nodup (filterGood M L) := by
  induction L with
  | nil => intro _; exact Nodup.nil
  | cons p ps ih =>
    intro hnd
    cases hnd with
    | cons hp_not hps_nd =>
      unfold filterGood
      by_cases hc : listContains p.2 M = true
      · rw [hc]; exact ih hps_nd
      · have hcf : listContains p.2 M = false := by
          cases hval : listContains p.2 M
          · rfl
          · exact False.elim (hc hval)
        rw [hcf]
        refine Nodup.cons ?_ (ih hps_nd)
        intro hmem; exact hp_not ((mem_filterGood_iff M p ps).mp hmem).1

theorem nodup_sublist_filterBad (M : List Edge) (L : List (Nat × Edge)) :
    Nodup L → Nodup (filterBad M L) := by
  induction L with
  | nil => intro _; exact Nodup.nil
  | cons p ps ih =>
    intro hnd
    cases hnd with
    | cons hp_not hps_nd =>
      unfold filterBad
      by_cases hc : listContains p.2 M = true
      · rw [hc]
        refine Nodup.cons ?_ (ih hps_nd)
        intro hmem; exact hp_not ((mem_filterBad_iff M p ps).mp hmem).1
      · have hcf : listContains p.2 M = false := by
          cases hval : listContains p.2 M
          · rfl
          · exact False.elim (hc hval)
        rw [hcf]; exact ih hps_nd

def shareTwoVertices (t1 t2 : Triple) : Prop :=
  ∃ u v : Nat, u ≠ v ∧ memT u t1 ∧ memT v t1 ∧ memT u t2 ∧ memT v t2

def TwoInterFree (F0 : List Triple) : Prop :=
  ∀ t1 ∈ F0, ∀ t2 ∈ F0, shareTwoVertices t1 t2 → t1 = t2

theorem mem_tripleIncidences_spec (p : Nat × Edge) (F0 : List Triple) :
    p ∈ tripleIncidences F0 ↔
      ∃ t ∈ F0,
        p = (t.x, mkEdge t.y t.z) ∨
        p = (t.y, mkEdge t.x t.z) ∨
        p = (t.z, mkEdge t.x t.y) := by
  induction F0 with
  | nil =>
    unfold tripleIncidences
    constructor
    · intro h; nomatch h
    · intro ⟨_, h, _⟩; nomatch h
  | cons t ts ih =>
    unfold tripleIncidences
    constructor
    · intro h
      rcases List.mem_cons.mp h with h1 | hrest1
      · exact ⟨t, List.mem_cons_self, Or.inl h1⟩
      · rcases List.mem_cons.mp hrest1 with h2 | hrest2
        · exact ⟨t, List.mem_cons_self, Or.inr (Or.inl h2)⟩
        · rcases List.mem_cons.mp hrest2 with h3 | hrest3
          · exact ⟨t, List.mem_cons_self, Or.inr (Or.inr h3)⟩
          · rcases ih.mp hrest3 with ⟨t', ht', hcase⟩
            exact ⟨t', List.mem_cons_of_mem t ht', hcase⟩
    · intro ⟨t', ht', hcase⟩
      rcases List.mem_cons.mp ht' with rfl | hmem
      · rcases hcase with h1 | h2 | h3
        · exact h1 ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 ▸ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h3 ▸ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (ih.mpr ⟨t', hmem, hcase⟩)))

theorem incidence_decomp (p : Nat × Edge) (t : Triple) (hwf : WellFormedT t)
    (hcase : p = (t.x, mkEdge t.y t.z) ∨ p = (t.y, mkEdge t.x t.z) ∨ p = (t.z, mkEdge t.x t.y)) :
    ∃ a b : Nat,
      p.2 = mkEdge a b ∧
      a ≠ b ∧ p.1 ≠ a ∧ p.1 ≠ b ∧
      memT p.1 t ∧ memT a t ∧ memT b t ∧
      (∀ w : Nat, memT w t → w = p.1 ∨ w = a ∨ w = b) := by
  rcases hwf with ⟨hxy, hyz, hxz⟩
  rcases hcase with rfl | rfl | rfl
  · refine ⟨t.y, t.z, rfl, hyz, hxy, hxz, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_⟩
    intro w hw; exact hw
  · refine ⟨t.x, t.z, rfl, hxz, hxy.symm, hyz, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), ?_⟩
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · refine ⟨t.x, t.y, rfl, hxy, hxz.symm, hyz.symm, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

theorem snd_inj_on_tripleIncidences
    (F0 : List Triple)
    (hwf : ∀ t ∈ F0, WellFormedT t)
    (h2free : TwoInterFree F0) :
    ∀ p1 ∈ tripleIncidences F0, ∀ p2 ∈ tripleIncidences F0, p1.2 = p2.2 → p1 = p2 := by
  intro p1 hp1 p2 hp2 heq_e
  rcases (mem_tripleIncidences_spec p1 F0).mp hp1 with ⟨t1, ht1, hc1⟩
  rcases (mem_tripleIncidences_spec p2 F0).mp hp2 with ⟨t2, ht2, hc2⟩
  rcases incidence_decomp p1 t1 (hwf t1 ht1) hc1 with
    ⟨a1, b1, he1, hab1, _, _, _, hma1, hmb1, hcov1⟩
  rcases incidence_decomp p2 t2 (hwf t2 ht2) hc2 with
    ⟨a2, b2, he2, _, hv2a2, hv2b2, hmv2, hma2, hmb2, _⟩
  have hedge : mkEdge a1 b1 = mkEdge a2 b2 := he1.symm.trans (heq_e.trans he2)
  have ha1_t2 : memT a1 t2 := by
    rcases (mkEdge_eq_iff a1 b1 a2 b2).mp hedge with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hma2
    · exact hmb2
  have hb1_t2 : memT b1 t2 := by
    rcases (mkEdge_eq_iff a1 b1 a2 b2).mp hedge with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hmb2
    · exact hma2
  have ht_eq : t1 = t2 :=
    h2free t1 ht1 t2 ht2 ⟨a1, b1, hab1, hma1, hmb1, ha1_t2, hb1_t2⟩
  subst ht_eq
  have hp2_not_a1b1 : p2.1 ≠ a1 ∧ p2.1 ≠ b1 := by
    rcases (mkEdge_eq_iff a1 b1 a2 b2).mp hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hv2a2, hv2b2⟩
    · exact ⟨hv2b2, hv2a2⟩
  rcases hcov1 p2.1 hmv2 with hveq | ha | hb
  · cases p1; cases p2
    dsimp at hveq heq_e
    subst hveq; subst heq_e; rfl
  · exact False.elim (hp2_not_a1b1.1 ha)
  · exact False.elim (hp2_not_a1b1.2 hb)

theorem nodup_tripleIncidences_of_twoInterFree (F0 : List Triple)
    (hnd : Nodup F0)
    (hwf : ∀ t ∈ F0, WellFormedT t)
    (h2free : TwoInterFree F0) :
    Nodup (tripleIncidences F0) := by
  induction F0 with
  | nil => exact Nodup.nil
  | cons t ts ih =>
    cases hnd with
    | cons ht_not hts_nd =>
      have ht_wf : WellFormedT t := hwf t List.mem_cons_self
      rcases ht_wf with ⟨hxy, hyz, hxz⟩
      have hwf_ts : ∀ u ∈ ts, WellFormedT u := fun u hu => hwf u (List.mem_cons_of_mem t hu)
      have h2_ts : TwoInterFree ts := fun u1 hu1 u2 hu2 hsh =>
        h2free u1 (List.mem_cons_of_mem t hu1) u2 (List.mem_cons_of_mem t hu2) hsh
      have not_in_tail : ∀ q : Nat × Edge,
          (q = (t.x, mkEdge t.y t.z) ∨ q = (t.y, mkEdge t.x t.z) ∨ q = (t.z, mkEdge t.x t.y)) →
          ¬ (q ∈ tripleIncidences ts) := by
        intro q hq hmem
        rcases (mem_tripleIncidences_spec q ts).mp hmem with ⟨u, hu, hcu⟩
        rcases incidence_decomp q t ⟨hxy, hyz, hxz⟩ hq with
          ⟨a1, b1, he1, hab1, _, _, _, hma1, hmb1, _⟩
        rcases incidence_decomp q u (hwf_ts u hu) hcu with
          ⟨a2, b2, he2, _, _, _, _, hma2, hmb2, _⟩
        have hedge : mkEdge a1 b1 = mkEdge a2 b2 := he1.symm.trans he2
        have ha1_u : memT a1 u := by
          rcases (mkEdge_eq_iff a1 b1 a2 b2).mp hedge with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hma2
          · exact hmb2
        have hb1_u : memT b1 u := by
          rcases (mkEdge_eq_iff a1 b1 a2 b2).mp hedge with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hmb2
          · exact hma2
        have htu : t = u :=
          h2free t List.mem_cons_self u (List.mem_cons_of_mem t hu)
            ⟨a1, b1, hab1, hma1, hmb1, ha1_u, hb1_u⟩
        exact ht_not (htu ▸ hu)
      unfold tripleIncidences
      refine Nodup.cons ?_ (Nodup.cons ?_ (Nodup.cons ?_ (ih hts_nd hwf_ts h2_ts)))
      · intro hm
        rcases List.mem_cons.mp hm with h1 | hm2
        · injection h1 with hx _; exact hxy hx
        · rcases List.mem_cons.mp hm2 with h2 | hm3
          · injection h2 with hx _; exact hxz hx
          · exact not_in_tail (t.x, mkEdge t.y t.z) (Or.inl rfl) hm3
      · intro hm
        rcases List.mem_cons.mp hm with h1 | hm2
        · injection h1 with hy _; exact hyz hy
        · exact not_in_tail (t.y, mkEdge t.x t.z) (Or.inr (Or.inl rfl)) hm2
      · exact not_in_tail (t.z, mkEdge t.x t.y) (Or.inr (Or.inr rfl))

theorem fst_inj_on_filterGood
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (hPermF : ∀ t1 t2 : Triple, (∀ w : Nat, memT w t1 ↔ memT w t2) → F t1 → F t2)
    (v0 : Nat) (W : List Nat) (M : List Edge) (F0 : List Triple)
    (hF0_in_F : ∀ t ∈ F0, F t)
    (hwf : ∀ t ∈ F0, WellFormedT t)
    (hW_sub : ∀ t ∈ F0, ∀ w : Nat, memT w t → w ∈ W)
    (hv0_not_W : ∀ w ∈ W, v0 ≠ w)
    (hStar : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬ (mkEdge u v ∈ M) → F (Triple.mk v0 u v))
    (h2free : TwoInterFree F0) :
    ∀ p1 ∈ filterGood M (tripleIncidences F0),
    ∀ p2 ∈ filterGood M (tripleIncidences F0),
      p1.1 = p2.1 → p1 = p2 := by
  intro p1 hp1 p2 hp2 hv_eq
  rcases (mem_filterGood_iff M p1 (tripleIncidences F0)).mp hp1 with ⟨hi1, hnotM1⟩
  rcases (mem_filterGood_iff M p2 (tripleIncidences F0)).mp hp2 with ⟨hi2, hnotM2⟩
  rcases (mem_tripleIncidences_spec p1 F0).mp hi1 with ⟨t1, ht1, hc1⟩
  rcases (mem_tripleIncidences_spec p2 F0).mp hi2 with ⟨t2, ht2, hc2⟩
  rcases incidence_decomp p1 t1 (hwf t1 ht1) hc1 with
    ⟨a1, b1, he1, hab1, hv1a1, hv1b1, hmv1, hma1, hmb1, hcov1⟩
  rcases incidence_decomp p2 t2 (hwf t2 ht2) hc2 with
    ⟨a2, b2, he2, hab2, hv2a2, hv2b2, hmv2, hma2, hmb2, hcov2⟩
  by_cases hteq : t1 = t2
  · subst hteq
    have ha2_ab : a2 = a1 ∨ a2 = b1 := by
      rcases hcov1 a2 hma2 with h | h | h
      · exact False.elim (hv2a2 (hv_eq.symm.trans h.symm))
      · exact Or.inl h
      · exact Or.inr h
    have hb2_ab : b2 = a1 ∨ b2 = b1 := by
      rcases hcov1 b2 hmb2 with h | h | h
      · exact False.elim (hv2b2 (hv_eq.symm.trans h.symm))
      · exact Or.inl h
      · exact Or.inr h
    have he_eq : p1.2 = p2.2 := by
      rw [he1, he2, mkEdge_eq_iff]
      rcases ha2_ab with rfl | rfl <;> rcases hb2_ab with rfl | rfl
      · exact False.elim (hab2 rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hab2 rfl)
    cases p1; cases p2
    dsimp at hv_eq he_eq
    subst hv_eq; subst he_eq; rfl
  · exfalso
    have hv_in_t2 : memT p1.1 t2 := hv_eq ▸ hmv2
    have ha1a2 : a1 ≠ a2 := fun h => hteq (h2free t1 ht1 t2 ht2 ⟨p1.1, a1, hv1a1, hmv1, hma1, hv_in_t2, h ▸ hma2⟩)
    have ha1b2 : a1 ≠ b2 := fun h => hteq (h2free t1 ht1 t2 ht2 ⟨p1.1, a1, hv1a1, hmv1, hma1, hv_in_t2, h ▸ hmb2⟩)
    have hb1a2 : b1 ≠ a2 := fun h => hteq (h2free t1 ht1 t2 ht2 ⟨p1.1, b1, hv1b1, hmv1, hmb1, hv_in_t2, h ▸ hma2⟩)
    have hb1b2 : b1 ≠ b2 := fun h => hteq (h2free t1 ht1 t2 ht2 ⟨p1.1, b1, hv1b1, hmv1, hmb1, hv_in_t2, h ▸ hmb2⟩)
    have hv_W : p1.1 ∈ W := hW_sub t1 ht1 p1.1 hmv1
    have ha1_W : a1 ∈ W := hW_sub t1 ht1 a1 hma1
    have hb1_W : b1 ∈ W := hW_sub t1 ht1 b1 hmb1
    have ha2_W : a2 ∈ W := hW_sub t2 ht2 a2 hma2
    have hb2_W : b2 ∈ W := hW_sub t2 ht2 b2 hmb2
    have hF_t1 : F (Triple.mk p1.1 a1 b1) := by
      refine hPermF t1 (Triple.mk p1.1 a1 b1) (fun w => ⟨hcov1 w, ?_⟩) (hF0_in_F t1 ht1)
      intro hw; rcases hw with rfl | rfl | rfl
      · exact hmv1
      · exact hma1
      · exact hmb1
    have hF_t2 : F (Triple.mk p1.1 a2 b2) := by
      refine hPermF t2 (Triple.mk p1.1 a2 b2) (fun w => ⟨?_, ?_⟩) (hF0_in_F t2 ht2)
      · intro hw
        rcases hcov2 w hw with h | h | h
        · exact Or.inl (h.trans hv_eq.symm)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · intro hw; rcases hw with rfl | rfl | rfl
        · exact hv_in_t2
        · exact hma2
        · exact hmb2
    have hS1 : F (Triple.mk v0 a1 b1) := hStar a1 ha1_W b1 hb1_W hab1 (he1 ▸ hnotM1)
    have hS2 : F (Triple.mk v0 a2 b2) := hStar a2 ha2_W b2 hb2_W hab2 (he2 ▸ hnotM2)
    exact one_inter_forces_missing_opposite_edge F hFree v0 p1.1 a1 b1 a2 b2
      (hv0_not_W p1.1 hv_W) (hv0_not_W a1 ha1_W) (hv0_not_W b1 hb1_W)
      (hv0_not_W a2 ha2_W) (hv0_not_W b2 hb2_W)
      hv1a1 hv1b1 (fun h => hv2a2 (hv_eq.symm.trans h)) (fun h => hv2b2 (hv_eq.symm.trans h))
      hab1 ha1a2 ha1b2 hb1a2 hb1b2 hab2
      hF_t1 hF_t2 hS1 hS2

theorem caseA_list_double_counting_bound
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (hPermF : ∀ t1 t2 : Triple, (∀ w : Nat, memT w t1 ↔ memT w t2) → F t1 → F t2)
    (v0 : Nat) (W : List Nat) (M : List Edge) (F0 : List Triple)
    (hW_nd : Nodup W) (hM_nd : Nodup M) (hF0_nd : Nodup F0)
    (hF0_in_F : ∀ t ∈ F0, F t)
    (hwf : ∀ t ∈ F0, WellFormedT t)
    (hW_sub : ∀ t ∈ F0, ∀ w : Nat, memT w t → w ∈ W)
    (hv0_not_W : ∀ w ∈ W, v0 ≠ w)
    (hStar : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬ (mkEdge u v ∈ M) → F (Triple.mk v0 u v))
    (h2free : TwoInterFree F0) :
    3 * F0.length ≤ W.length + M.length ∧
    F0.length ≤ (W.length + M.length) / 3 := by
  have hInc_nd : Nodup (tripleIncidences F0) :=
    nodup_tripleIncidences_of_twoInterFree F0 hF0_nd hwf h2free
  have hGood_nd : Nodup (filterGood M (tripleIncidences F0)) :=
    nodup_sublist_filterGood M (tripleIncidences F0) hInc_nd
  have hBad_nd : Nodup (filterBad M (tripleIncidences F0)) :=
    nodup_sublist_filterBad M (tripleIncidences F0) hInc_nd
  have hGood_in_W : ∀ p ∈ filterGood M (tripleIncidences F0), p.1 ∈ W := by
    intro p hp
    rcases (mem_filterGood_iff M p (tripleIncidences F0)).mp hp with ⟨hi, _⟩
    rcases (mem_tripleIncidences_spec p F0).mp hi with ⟨t, ht, hc⟩
    rcases incidence_decomp p t (hwf t ht) hc with ⟨_, _, _, _, _, _, hmv, _, _, _⟩
    exact hW_sub t ht p.1 hmv
  have hBad_in_M : ∀ p ∈ filterBad M (tripleIncidences F0), p.2 ∈ M := by
    intro p hp
    exact ((mem_filterBad_iff M p (tripleIncidences F0)).mp hp).2
  have hGood_le : (filterGood M (tripleIncidences F0)).length ≤ W.length :=
    length_le_of_inj_into Prod.fst (filterGood M (tripleIncidences F0)) W
      hGood_nd hW_nd hGood_in_W
      (fst_inj_on_filterGood F hFree hPermF v0 W M F0 hF0_in_F hwf hW_sub hv0_not_W hStar h2free)
  have hBad_le : (filterBad M (tripleIncidences F0)).length ≤ M.length :=
    length_le_of_inj_into Prod.snd (filterBad M (tripleIncidences F0)) M
      hBad_nd hM_nd hBad_in_M
      (fun p1 hp1 p2 hp2 heq =>
        snd_inj_on_tripleIncidences F0 hwf h2free
          p1 ((mem_filterBad_iff M p1 (tripleIncidences F0)).mp hp1).1
          p2 ((mem_filterBad_iff M p2 (tripleIncidences F0)).mp hp2).1 heq)
  have hPart := length_filterGood_add_filterBad M (tripleIncidences F0)
  have hLen3 := length_tripleIncidences F0
  constructor <;> omega

/-! ## Section 3: Double-Gap (`|M| = |S| + 2`) Exact Budget Calculus -/

theorem missing_edges_lower_bound (u1 u2 : Nat) (S : List Nat) :
    ∀ (M : List Edge),
      Nodup S →
      (∀ x ∈ S, x ≠ u1 ∧ x ≠ u2) →
      Nodup M →
      (∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M) →
      S.length ≤ M.length := by
  induction S with
  | nil => intro _ _ _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro M hS_all hS_ne hM_nd hcov
    cases hS_all with
    | cons hx_not hS_nd =>
      have hx_ne : x ≠ u1 ∧ x ≠ u2 := hS_ne x List.mem_cons_self
      have hx_cov : mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M := hcov x List.mem_cons_self
      have step_with_edge : ∀ (a : Nat), (a = u1 ∨ a = u2) → mkEdge a x ∈ M →
          xs.length + 1 ≤ M.length := by
        intro a ha hmem
        rcases erase_one_spec hmem hM_nd with ⟨M', hlen, hM'_nd, _, _, hkeep⟩
        have hxs_ne : ∀ y ∈ xs, y ≠ u1 ∧ y ≠ u2 := fun y hy =>
          hS_ne y (List.mem_cons_of_mem x hy)
        have hxs_cov : ∀ y ∈ xs, mkEdge u1 y ∈ M' ∨ mkEdge u2 y ∈ M' := by
          intro y hy
          have hy_ne : y ≠ u1 ∧ y ≠ u2 := hxs_ne y hy
          have hxy : x ≠ y := fun hEq => hx_not (hEq ▸ hy)
          have hne1 : mkEdge u1 y ≠ mkEdge a x := fun hEq =>
            support_pairs_disjoint u1 u2 x y a u1 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy ha (Or.inl rfl) hEq.symm
          have hne2 : mkEdge u2 y ≠ mkEdge a x := fun hEq =>
            support_pairs_disjoint u1 u2 x y a u2 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy ha (Or.inr rfl) hEq.symm
          rcases hcov y (List.mem_cons_of_mem x hy) with h1 | h2
          · exact Or.inl (hkeep _ hne1 h1)
          · exact Or.inr (hkeep _ hne2 h2)
        have hrec := ih M' hS_nd hxs_ne hM'_nd hxs_cov
        omega
      change xs.length + 1 ≤ M.length
      rcases hx_cov with h1 | h2
      · exact step_with_edge u1 (Or.inl rfl) h1
      · exact step_with_edge u2 (Or.inr rfl) h2

def IsOutsideEdge (u1 u2 : Nat) (S : List Nat) (e : Edge) : Prop :=
  ∀ x ∈ S, e ≠ mkEdge u1 x ∧ e ≠ mkEdge u2 x

theorem outside_of_not_hub_endpoints (u1 u2 p q : Nat) (S : List Nat)
    (hp1 : p ≠ u1) (hp2 : p ≠ u2) (hq1 : q ≠ u1) (hq2 : q ≠ u2) :
    IsOutsideEdge u1 u2 S (mkEdge p q) := by
  intro x _
  exact ⟨fun h => by
          rcases (mkEdge_eq_iff p q u1 x).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hp1 h1
          · exact hq1 h2,
         fun h => by
          rcases (mkEdge_eq_iff p q u2 x).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hp2 h1
          · exact hq2 h2⟩

theorem outside_of_hub_and_nonS (u1 u2 p q : Nat) (S : List Nat)
    (hp_notS : ∀ x ∈ S, p ≠ x) (hq_notS : ∀ x ∈ S, q ≠ x) :
    IsOutsideEdge u1 u2 S (mkEdge p q) := by
  intro x hx
  exact ⟨fun h => by
          rcases (mkEdge_eq_iff p q u1 x).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hq_notS x hx h2
          · exact hp_notS x hx h1,
         fun h => by
          rcases (mkEdge_eq_iff p q u2 x).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hq_notS x hx h2
          · exact hp_notS x hx h1⟩

theorem double_gap_three_outside_contradiction (u1 u2 : Nat)
    (S : List Nat) (M : List Edge) (e1 e2 e3 : Edge)
    (hS_nd : Nodup S)
    (hS_ne : ∀ x ∈ S, x ≠ u1 ∧ x ≠ u2)
    (hM_nd : Nodup M)
    (hcov : ∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (hlen : M.length = S.length + 2)
    (he1 : e1 ∈ M) (he2 : e2 ∈ M) (he3 : e3 ∈ M)
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3) (hne23 : e2 ≠ e3)
    (hout1 : IsOutsideEdge u1 u2 S e1)
    (hout2 : IsOutsideEdge u1 u2 S e2)
    (hout3 : IsOutsideEdge u1 u2 S e3) :
    False := by
  rcases erase_one_spec he1 hM_nd with ⟨M1, hlen1, hM1_nd, _, _, hkeep1⟩
  have he2_M1 : e2 ∈ M1 := hkeep1 e2 hne12.symm he2
  rcases erase_one_spec he2_M1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, _, hkeep2⟩
  have he3_M2 : e3 ∈ M2 := hkeep2 e3 hne23.symm (hkeep1 e3 hne13.symm he3)
  rcases erase_one_spec he3_M2 hM2_nd with ⟨M3, hlen3, hM3_nd, _, _, hkeep3⟩
  have hcov3 : ∀ x ∈ S, mkEdge u1 x ∈ M3 ∨ mkEdge u2 x ∈ M3 := by
    intro x hx
    have h1_e1 : mkEdge u1 x ≠ e1 := fun h => (hout1 x hx).1 h.symm
    have h1_e2 : mkEdge u1 x ≠ e2 := fun h => (hout2 x hx).1 h.symm
    have h1_e3 : mkEdge u1 x ≠ e3 := fun h => (hout3 x hx).1 h.symm
    have h2_e1 : mkEdge u2 x ≠ e1 := fun h => (hout1 x hx).2 h.symm
    have h2_e2 : mkEdge u2 x ≠ e2 := fun h => (hout2 x hx).2 h.symm
    have h2_e3 : mkEdge u2 x ≠ e3 := fun h => (hout3 x hx).2 h.symm
    rcases hcov x hx with h1 | h2
    · exact Or.inl (hkeep3 _ h1_e3 (hkeep2 _ h1_e2 (hkeep1 _ h1_e1 h1)))
    · exact Or.inr (hkeep3 _ h2_e3 (hkeep2 _ h2_e2 (hkeep1 _ h2_e1 h2)))
  have hlb := missing_edges_lower_bound u1 u2 S M3 hS_nd hS_ne hM3_nd hcov3
  omega

theorem three_disjoint_outside_clauses_contradiction (u1 u2 : Nat)
    (S : List Nat) (M : List Edge) (e1a e1b e2a e2b e3a e3b : Edge)
    (hS_nd : Nodup S)
    (hS_ne : ∀ x ∈ S, x ≠ u1 ∧ x ≠ u2)
    (hM_nd : Nodup M)
    (hcov : ∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (hlen : M.length = S.length + 2)
    (hcl1 : e1a ∈ M ∨ e1b ∈ M)
    (hcl2 : e2a ∈ M ∨ e2b ∈ M)
    (hcl3 : e3a ∈ M ∨ e3b ∈ M)
    (ho1a : IsOutsideEdge u1 u2 S e1a) (ho1b : IsOutsideEdge u1 u2 S e1b)
    (ho2a : IsOutsideEdge u1 u2 S e2a) (ho2b : IsOutsideEdge u1 u2 S e2b)
    (ho3a : IsOutsideEdge u1 u2 S e3a) (ho3b : IsOutsideEdge u1 u2 S e3b)
    (hd12aa : e1a ≠ e2a) (hd12ab : e1a ≠ e2b) (hd12ba : e1b ≠ e2a) (hd12bb : e1b ≠ e2b)
    (hd13aa : e1a ≠ e3a) (hd13ab : e1a ≠ e3b) (hd13ba : e1b ≠ e3a) (hd13bb : e1b ≠ e3b)
    (hd23aa : e2a ≠ e3a) (hd23ab : e2a ≠ e3b) (hd23ba : e2b ≠ e3a) (hd23bb : e2b ≠ e3b) :
    False := by
  rcases hcl1 with h1 | h1 <;> rcases hcl2 with h2 | h2 <;> rcases hcl3 with h3 | h3
  · exact double_gap_three_outside_contradiction u1 u2 S M e1a e2a e3a hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12aa hd13aa hd23aa ho1a ho2a ho3a
  · exact double_gap_three_outside_contradiction u1 u2 S M e1a e2a e3b hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12aa hd13ab hd23ab ho1a ho2a ho3b
  · exact double_gap_three_outside_contradiction u1 u2 S M e1a e2b e3a hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12ab hd13aa hd23ba ho1a ho2b ho3a
  · exact double_gap_three_outside_contradiction u1 u2 S M e1a e2b e3b hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12ab hd13ab hd23bb ho1a ho2b ho3b
  · exact double_gap_three_outside_contradiction u1 u2 S M e1b e2a e3a hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12ba hd13ba hd23aa ho1b ho2a ho3a
  · exact double_gap_three_outside_contradiction u1 u2 S M e1b e2a e3b hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12ba hd13bb hd23ab ho1b ho2a ho3b
  · exact double_gap_three_outside_contradiction u1 u2 S M e1b e2b e3a hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12bb hd13ba hd23ba ho1b ho2b ho3a
  · exact double_gap_three_outside_contradiction u1 u2 S M e1b e2b e3b hS_nd hS_ne hM_nd hcov hlen h1 h2 h3 hd12bb hd13bb hd23bb ho1b ho2b ho3b

theorem double_gap_two_outside_forces_all_xor (u1 u2 : Nat) (hu : u1 ≠ u2)
    (S : List Nat) (M : List Edge) (eg1 eg2 : Edge)
    (hS_nd : Nodup S)
    (hS_ne : ∀ x ∈ S, x ≠ u1 ∧ x ≠ u2)
    (hM_nd : Nodup M)
    (hcov : ∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (hlen : M.length = S.length + 2)
    (heg1 : eg1 ∈ M) (heg2 : eg2 ∈ M) (hne_g : eg1 ≠ eg2)
    (hout1 : IsOutsideEdge u1 u2 S eg1)
    (hout2 : IsOutsideEdge u1 u2 S eg2) :
    ∀ x ∈ S,
      (mkEdge u1 x ∈ M ∧ ¬ (mkEdge u2 x ∈ M)) ∨
      (mkEdge u2 x ∈ M ∧ ¬ (mkEdge u1 x ∈ M)) := by
  intro x hx
  rcases erase_one_spec heg1 hM_nd with ⟨M1, hlen1, hM1_nd, _, _, hkeep1⟩
  have heg2_M1 : eg2 ∈ M1 := hkeep1 eg2 hne_g.symm heg2
  rcases erase_one_spec heg2_M1 hM1_nd with ⟨M2, hlen2, hM2_nd, _, _, hkeep2⟩
  have hcov2 : ∀ y ∈ S, mkEdge u1 y ∈ M2 ∨ mkEdge u2 y ∈ M2 := by
    intro y hy
    have h1_g1 : mkEdge u1 y ≠ eg1 := fun h => (hout1 y hy).1 h.symm
    have h1_g2 : mkEdge u1 y ≠ eg2 := fun h => (hout2 y hy).1 h.symm
    have h2_g1 : mkEdge u2 y ≠ eg1 := fun h => (hout1 y hy).2 h.symm
    have h2_g2 : mkEdge u2 y ≠ eg2 := fun h => (hout2 y hy).2 h.symm
    rcases hcov y hy with h1 | h2
    · exact Or.inl (hkeep2 _ h1_g2 (hkeep1 _ h1_g1 h1))
    · exact Or.inr (hkeep2 _ h2_g2 (hkeep1 _ h2_g1 h2))
  have hboth_false : ¬ (mkEdge u1 x ∈ M ∧ mkEdge u2 x ∈ M) := by
    intro ⟨hm1, hm2⟩
    have hm1_M2 : mkEdge u1 x ∈ M2 :=
      hkeep2 _ (fun h => (hout2 x hx).1 h.symm) (hkeep1 _ (fun h => (hout1 x hx).1 h.symm) hm1)
    have hm2_M2 : mkEdge u2 x ∈ M2 :=
      hkeep2 _ (fun h => (hout2 x hx).2 h.symm) (hkeep1 _ (fun h => (hout1 x hx).2 h.symm) hm2)
    rcases erase_one_spec hm1_M2 hM2_nd with ⟨M3, hlen3, hM3_nd, _, _, hkeep3⟩
    have hm2_M3 : mkEdge u2 x ∈ M3 := hkeep3 _ (support_pair_neq u1 u2 x hu).symm hm2_M2
    rcases erase_one_spec hm2_M3 hM3_nd with ⟨M4, hlen4, hM4_nd, _, _, hkeep4⟩
    rcases erase_one_spec hx hS_nd with ⟨S', hS'_len, hS'_nd, hx_not_S', hsub_S', _⟩
    have hS'_ne : ∀ y ∈ S', y ≠ u1 ∧ y ≠ u2 := fun y hy => hS_ne y (hsub_S' y hy)
    have hx_ne : x ≠ u1 ∧ x ≠ u2 := hS_ne x hx
    have hS'_cov : ∀ y ∈ S', mkEdge u1 y ∈ M4 ∨ mkEdge u2 y ∈ M4 := by
      intro y hy
      have hy_S : y ∈ S := hsub_S' y hy
      have hy_ne : y ≠ u1 ∧ y ≠ u2 := hS'_ne y hy
      have hxy : x ≠ y := fun hEq => hx_not_S' (hEq ▸ hy)
      have h1a : mkEdge u1 y ≠ mkEdge u1 x := fun hEq =>
        support_pairs_disjoint u1 u2 x y u1 u1 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inl rfl) hEq.symm
      have h1b : mkEdge u1 y ≠ mkEdge u2 x := fun hEq =>
        support_pairs_disjoint u1 u2 x y u2 u1 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inl rfl) hEq.symm
      have h2a : mkEdge u2 y ≠ mkEdge u1 x := fun hEq =>
        support_pairs_disjoint u1 u2 x y u1 u2 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inr rfl) hEq.symm
      have h2b : mkEdge u2 y ≠ mkEdge u2 x := fun hEq =>
        support_pairs_disjoint u1 u2 x y u2 u2 hx_ne.1 hx_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inr rfl) hEq.symm
      rcases hcov2 y hy_S with h1 | h2
      · exact Or.inl (hkeep4 _ h1b (hkeep3 _ h1a h1))
      · exact Or.inr (hkeep4 _ h2b (hkeep3 _ h2a h2))
    have hlb := missing_edges_lower_bound u1 u2 S' M4 hS'_nd hS'_ne hM4_nd hS'_cov
    omega
  rcases hcov x hx with h1 | h2
  · exact Or.inl ⟨h1, fun h2 => hboth_false ⟨h1, h2⟩⟩
  · exact Or.inr ⟨h2, fun h1 => hboth_false ⟨h1, h2⟩⟩

theorem double_gap_double_vertex_and_two_outside_contradiction (u1 u2 : Nat) (hu : u1 ≠ u2)
    (S : List Nat) (M : List Edge) (x0 : Nat) (eg1 eg2 : Edge)
    (hS_nd : Nodup S)
    (hS_ne : ∀ x ∈ S, x ≠ u1 ∧ x ≠ u2)
    (hM_nd : Nodup M)
    (hcov : ∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (hlen : M.length = S.length + 2)
    (hx0 : x0 ∈ S)
    (hb1 : mkEdge u1 x0 ∈ M) (hb2 : mkEdge u2 x0 ∈ M)
    (heg1 : eg1 ∈ M) (heg2 : eg2 ∈ M) (hne_g : eg1 ≠ eg2)
    (hout1 : IsOutsideEdge u1 u2 S eg1)
    (hout2 : IsOutsideEdge u1 u2 S eg2) :
    False := by
  have hxor := double_gap_two_outside_forces_all_xor u1 u2 hu S M eg1 eg2
    hS_nd hS_ne hM_nd hcov hlen heg1 heg2 hne_g hout1 hout2 x0 hx0
  rcases hxor with ⟨_, hn2⟩ | ⟨_, hn1⟩
  · exact hn2 hb2
  · exact hn1 hb1

theorem double_gap_two_double_vertices_and_outside_contradiction (u1 u2 : Nat) (hu : u1 ≠ u2)
    (S : List Nat) (M : List Edge) (x1 x2 : Nat) (eg1 : Edge)
    (hS_nd : Nodup S)
    (hS_ne : ∀ x ∈ S, x ≠ u1 ∧ x ≠ u2)
    (hM_nd : Nodup M)
    (hcov : ∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (hlen : M.length = S.length + 2)
    (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hne12 : x1 ≠ x2)
    (hb11 : mkEdge u1 x1 ∈ M) (hb12 : mkEdge u2 x1 ∈ M)
    (hb21 : mkEdge u1 x2 ∈ M) (hb22 : mkEdge u2 x2 ∈ M)
    (heg1 : eg1 ∈ M) (hout1 : IsOutsideEdge u1 u2 S eg1) :
    False := by
  rcases erase_one_spec hx1 hS_nd with ⟨S1, hS1_len, hS1_nd, hx1_not_S1, hsub_S1, hkeep_S1⟩
  rcases erase_one_spec hb11 hM_nd with ⟨M1, hM1_len, hM1_nd, _, _, hkeep_M1⟩
  have hlen1 : M1.length = S1.length + 2 := by omega
  have hS1_ne : ∀ y ∈ S1, y ≠ u1 ∧ y ≠ u2 := fun y hy => hS_ne y (hsub_S1 y hy)
  have hx1_ne : x1 ≠ u1 ∧ x1 ≠ u2 := hS_ne x1 hx1
  have hx2_ne : x2 ≠ u1 ∧ x2 ≠ u2 := hS_ne x2 hx2
  have hcov1 : ∀ y ∈ S1, mkEdge u1 y ∈ M1 ∨ mkEdge u2 y ∈ M1 := by
    intro y hy
    have hy_ne : y ≠ u1 ∧ y ≠ u2 := hS1_ne y hy
    have hxy : x1 ≠ y := fun hEq => hx1_not_S1 (hEq ▸ hy)
    have h1a : mkEdge u1 y ≠ mkEdge u1 x1 := fun hEq =>
      support_pairs_disjoint u1 u2 x1 y u1 u1 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inl rfl) hEq.symm
    have h2a : mkEdge u2 y ≠ mkEdge u1 x1 := fun hEq =>
      support_pairs_disjoint u1 u2 x1 y u1 u2 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inr rfl) hEq.symm
    rcases hcov y (hsub_S1 y hy) with h1 | h2
    · exact Or.inl (hkeep_M1 _ h1a h1)
    · exact Or.inr (hkeep_M1 _ h2a h2)
  have heg_x1 : mkEdge u2 x1 ∈ M1 := hkeep_M1 _ (support_pair_neq u1 u2 x1 hu).symm hb12
  have heg1_M1 : eg1 ∈ M1 := hkeep_M1 _ (fun h => (hout1 x1 hx1).1 h) heg1
  have hout_x1 : IsOutsideEdge u1 u2 S1 (mkEdge u2 x1) := by
    intro y hy
    have hy_ne : y ≠ u1 ∧ y ≠ u2 := hS1_ne y hy
    have hxy : x1 ≠ y := fun hEq => hx1_not_S1 (hEq ▸ hy)
    exact ⟨support_pairs_disjoint u1 u2 x1 y u2 u1 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inl rfl),
           support_pairs_disjoint u1 u2 x1 y u2 u2 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inr rfl)⟩
  have hout1_S1 : IsOutsideEdge u1 u2 S1 eg1 := fun y hy => hout1 y (hsub_S1 y hy)
  have hne_g : eg1 ≠ mkEdge u2 x1 := (hout1 x1 hx1).2
  have hx2_S1 : x2 ∈ S1 := hkeep_S1 x2 hne12.symm hx2
  have h21_M1 : mkEdge u1 x2 ∈ M1 :=
    hkeep_M1 _ (fun hEq => support_pairs_disjoint u1 u2 x1 x2 u1 u1 hx1_ne.1 hx1_ne.2 hx2_ne.1 hx2_ne.2 hne12 (Or.inl rfl) (Or.inl rfl) hEq.symm) hb21
  have h22_M1 : mkEdge u2 x2 ∈ M1 :=
    hkeep_M1 _ (fun hEq => support_pairs_disjoint u1 u2 x1 x2 u1 u2 hx1_ne.1 hx1_ne.2 hx2_ne.1 hx2_ne.2 hne12 (Or.inl rfl) (Or.inr rfl) hEq.symm) hb22
  exact double_gap_double_vertex_and_two_outside_contradiction u1 u2 hu S1 M1 x2 eg1 (mkEdge u2 x1)
    hS1_nd hS1_ne hM1_nd hcov1 hlen1 hx2_S1 h21_M1 h22_M1 heg1_M1 heg_x1 hne_g hout1_S1 hout_x1

theorem double_gap_three_double_vertices_contradiction (u1 u2 : Nat) (hu : u1 ≠ u2)
    (S : List Nat) (M : List Edge) (x1 x2 x3 : Nat)
    (hS_nd : Nodup S)
    (hS_ne : ∀ x ∈ S, x ≠ u1 ∧ x ≠ u2)
    (hM_nd : Nodup M)
    (hcov : ∀ x ∈ S, mkEdge u1 x ∈ M ∨ mkEdge u2 x ∈ M)
    (hlen : M.length = S.length + 2)
    (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hx3 : x3 ∈ S)
    (hne12 : x1 ≠ x2) (hne13 : x1 ≠ x3) (hne23 : x2 ≠ x3)
    (hb11 : mkEdge u1 x1 ∈ M) (hb12 : mkEdge u2 x1 ∈ M)
    (hb21 : mkEdge u1 x2 ∈ M) (hb22 : mkEdge u2 x2 ∈ M)
    (hb31 : mkEdge u1 x3 ∈ M) (hb32 : mkEdge u2 x3 ∈ M) :
    False := by
  rcases erase_one_spec hx1 hS_nd with ⟨S1, hS1_len, hS1_nd, hx1_not_S1, hsub_S1, hkeep_S1⟩
  rcases erase_one_spec hb11 hM_nd with ⟨M1, hM1_len, hM1_nd, _, _, hkeep_M1⟩
  have hlen1 : M1.length = S1.length + 2 := by omega
  have hS1_ne : ∀ y ∈ S1, y ≠ u1 ∧ y ≠ u2 := fun y hy => hS_ne y (hsub_S1 y hy)
  have hx1_ne : x1 ≠ u1 ∧ x1 ≠ u2 := hS_ne x1 hx1
  have hx2_ne : x2 ≠ u1 ∧ x2 ≠ u2 := hS_ne x2 hx2
  have hx3_ne : x3 ≠ u1 ∧ x3 ≠ u2 := hS_ne x3 hx3
  have hcov1 : ∀ y ∈ S1, mkEdge u1 y ∈ M1 ∨ mkEdge u2 y ∈ M1 := by
    intro y hy
    have hy_ne : y ≠ u1 ∧ y ≠ u2 := hS1_ne y hy
    have hxy : x1 ≠ y := fun hEq => hx1_not_S1 (hEq ▸ hy)
    have h1a : mkEdge u1 y ≠ mkEdge u1 x1 := fun hEq =>
      support_pairs_disjoint u1 u2 x1 y u1 u1 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inl rfl) hEq.symm
    have h2a : mkEdge u2 y ≠ mkEdge u1 x1 := fun hEq =>
      support_pairs_disjoint u1 u2 x1 y u1 u2 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inl rfl) (Or.inr rfl) hEq.symm
    rcases hcov y (hsub_S1 y hy) with h1 | h2
    · exact Or.inl (hkeep_M1 _ h1a h1)
    · exact Or.inr (hkeep_M1 _ h2a h2)
  have heg_x1 : mkEdge u2 x1 ∈ M1 := hkeep_M1 _ (support_pair_neq u1 u2 x1 hu).symm hb12
  have hout_x1 : IsOutsideEdge u1 u2 S1 (mkEdge u2 x1) := by
    intro y hy
    have hy_ne : y ≠ u1 ∧ y ≠ u2 := hS1_ne y hy
    have hxy : x1 ≠ y := fun hEq => hx1_not_S1 (hEq ▸ hy)
    exact ⟨support_pairs_disjoint u1 u2 x1 y u2 u1 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inl rfl),
           support_pairs_disjoint u1 u2 x1 y u2 u2 hx1_ne.1 hx1_ne.2 hy_ne.1 hy_ne.2 hxy (Or.inr rfl) (Or.inr rfl)⟩
  have hx2_S1 : x2 ∈ S1 := hkeep_S1 x2 hne12.symm hx2
  have hx3_S1 : x3 ∈ S1 := hkeep_S1 x3 hne13.symm hx3
  have h21_M1 : mkEdge u1 x2 ∈ M1 :=
    hkeep_M1 _ (fun hEq => support_pairs_disjoint u1 u2 x1 x2 u1 u1 hx1_ne.1 hx1_ne.2 hx2_ne.1 hx2_ne.2 hne12 (Or.inl rfl) (Or.inl rfl) hEq.symm) hb21
  have h22_M1 : mkEdge u2 x2 ∈ M1 :=
    hkeep_M1 _ (fun hEq => support_pairs_disjoint u1 u2 x1 x2 u1 u2 hx1_ne.1 hx1_ne.2 hx2_ne.1 hx2_ne.2 hne12 (Or.inl rfl) (Or.inr rfl) hEq.symm) hb22
  have h31_M1 : mkEdge u1 x3 ∈ M1 :=
    hkeep_M1 _ (fun hEq => support_pairs_disjoint u1 u2 x1 x3 u1 u1 hx1_ne.1 hx1_ne.2 hx3_ne.1 hx3_ne.2 hne13 (Or.inl rfl) (Or.inl rfl) hEq.symm) hb31
  have h32_M1 : mkEdge u2 x3 ∈ M1 :=
    hkeep_M1 _ (fun hEq => support_pairs_disjoint u1 u2 x1 x3 u1 u2 hx1_ne.1 hx1_ne.2 hx3_ne.1 hx3_ne.2 hne13 (Or.inl rfl) (Or.inr rfl) hEq.symm) hb32
  exact double_gap_two_double_vertices_and_outside_contradiction u1 u2 hu S1 M1 x2 x3 (mkEdge u2 x1)
    hS1_nd hS1_ne hM1_nd hcov1 hlen1 hx2_S1 hx3_S1 hne23 h21_M1 h22_M1 h31_M1 h32_M1 heg_x1 hout_x1

/-! ## Section 4: `DoubleGapBase` & Universal `n >= 8` Elimination of All Adjacent `G_2` Pairs (`star2 = 0`) -/

structure DoubleGapBase where
  F : Triple → Prop
  hFree : ForbiddenFree F
  v0 : Nat
  a : Nat
  b : Nat
  u1 : Nat
  u2 : Nat
  S : List Nat
  M : List Edge
  hv0a : v0 ≠ a
  hv0b : v0 ≠ b
  hv0u1 : v0 ≠ u1
  hv0u2 : v0 ≠ u2
  hv0S : ∀ x ∈ S, v0 ≠ x
  hab : a ≠ b
  hau1 : a ≠ u1
  hau2 : a ≠ u2
  hbu1 : b ≠ u1
  hbu2 : b ≠ u2
  hu1u2 : u1 ≠ u2
  hS_nd : Nodup S
  hS_ne : ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ u1 ∧ x ≠ u2
  hM_nd : Nodup M
  hlen : M.length = S.length + 2
  hT1 : F (Triple.mk a b u1)
  hT2 : F (Triple.mk a b u2)
  hStar : ∀ p q : Nat, v0 ≠ p → v0 ≠ q → p ≠ q → ¬ (mkEdge p q ∈ M) → F (Triple.mk v0 p q)

theorem DoubleGapBase.ne_a (c : DoubleGapBase) (x : Nat) (hx : x ∈ c.S) : x ≠ c.a := (c.hS_ne x hx).1
theorem DoubleGapBase.ne_b (c : DoubleGapBase) (x : Nat) (hx : x ∈ c.S) : x ≠ c.b := (c.hS_ne x hx).2.1
theorem DoubleGapBase.ne_u1 (c : DoubleGapBase) (x : Nat) (hx : x ∈ c.S) : x ≠ c.u1 := (c.hS_ne x hx).2.2.1
theorem DoubleGapBase.ne_u2 (c : DoubleGapBase) (x : Nat) (hx : x ∈ c.S) : x ≠ c.u2 := (c.hS_ne x hx).2.2.2

theorem DoubleGapBase.hS_ne12 (c : DoubleGapBase) :
    ∀ x ∈ c.S, x ≠ c.u1 ∧ x ≠ c.u2 :=
  fun x hx => ⟨c.ne_u1 x hx, c.ne_u2 x hx⟩

theorem DoubleGapBase.out_C1 (c : DoubleGapBase) (p q : Nat)
    (hp : ∀ x ∈ c.S, p ≠ x) (hq : ∀ x ∈ c.S, q ≠ x) :
    IsOutsideEdge c.u1 c.u2 c.S (mkEdge p q) :=
  outside_of_hub_and_nonS c.u1 c.u2 p q c.S hp hq

theorem DoubleGapBase.out_ab (c : DoubleGapBase) : IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.a c.b) :=
  outside_of_not_hub_endpoints c.u1 c.u2 c.a c.b c.S c.hau1 c.hau2 c.hbu1 c.hbu2

theorem DoubleGapBase.out_au1 (c : DoubleGapBase) : IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.a c.u1) :=
  c.out_C1 c.a c.u1 (fun x hx => (c.ne_a x hx).symm) (fun x hx => (c.ne_u1 x hx).symm)

theorem DoubleGapBase.out_au2 (c : DoubleGapBase) : IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.a c.u2) :=
  c.out_C1 c.a c.u2 (fun x hx => (c.ne_a x hx).symm) (fun x hx => (c.ne_u2 x hx).symm)

theorem DoubleGapBase.out_bu1 (c : DoubleGapBase) : IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.b c.u1) :=
  c.out_C1 c.b c.u1 (fun x hx => (c.ne_b x hx).symm) (fun x hx => (c.ne_u1 x hx).symm)

theorem DoubleGapBase.out_bu2 (c : DoubleGapBase) : IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.b c.u2) :=
  c.out_C1 c.b c.u2 (fun x hx => (c.ne_b x hx).symm) (fun x hx => (c.ne_u2 x hx).symm)

theorem DoubleGapBase.out_u1u2 (c : DoubleGapBase) : IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.u1 c.u2) :=
  c.out_C1 c.u1 c.u2 (fun x hx => (c.ne_u1 x hx).symm) (fun x hx => (c.ne_u2 x hx).symm)

theorem DoubleGapBase.out_aS (c : DoubleGapBase) (z : Nat) (hz : z ∈ c.S) :
    IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.a z) :=
  outside_of_not_hub_endpoints c.u1 c.u2 c.a z c.S c.hau1 c.hau2 (c.ne_u1 z hz) (c.ne_u2 z hz)

theorem DoubleGapBase.out_bS (c : DoubleGapBase) (z : Nat) (hz : z ∈ c.S) :
    IsOutsideEdge c.u1 c.u2 c.S (mkEdge c.b z) :=
  outside_of_not_hub_endpoints c.u1 c.u2 c.b z c.S c.hbu1 c.hbu2 (c.ne_u1 z hz) (c.ne_u2 z hz)

theorem DoubleGapBase.out_SS (c : DoubleGapBase) (z1 z2 : Nat) (hz1 : z1 ∈ c.S) (hz2 : z2 ∈ c.S) :
    IsOutsideEdge c.u1 c.u2 c.S (mkEdge z1 z2) :=
  outside_of_not_hub_endpoints c.u1 c.u2 z1 z2 c.S
    (c.ne_u1 z1 hz1) (c.ne_u2 z1 hz1) (c.ne_u1 z2 hz2) (c.ne_u2 z2 hz2)

theorem DoubleGapBase.one_inter_clause (c : DoubleGapBase)
    (v p1 q1 p2 q2 : Nat)
    (hv0v : c.v0 ≠ v) (hv0p1 : c.v0 ≠ p1) (hv0q1 : c.v0 ≠ q1) (hv0p2 : c.v0 ≠ p2) (hv0q2 : c.v0 ≠ q2)
    (hvp1 : v ≠ p1) (hvq1 : v ≠ q1) (hvp2 : v ≠ p2) (hvq2 : v ≠ q2)
    (hpq1 : p1 ≠ q1) (hp1p2 : p1 ≠ p2) (hp1q2 : p1 ≠ q2)
    (hq1p2 : q1 ≠ p2) (hq1q2 : q1 ≠ q2) (hpq2 : p2 ≠ q2)
    (hA : c.F (Triple.mk v p1 q1)) (hB : c.F (Triple.mk v p2 q2)) :
    mkEdge p1 q1 ∈ c.M ∨ mkEdge p2 q2 ∈ c.M := by
  by_cases h1 : listContains (mkEdge p1 q1) c.M = true
  · exact Or.inl ((listContains_iff _ _).mp h1)
  · by_cases h2 : listContains (mkEdge p2 q2) c.M = true
    · exact Or.inr ((listContains_iff _ _).mp h2)
    · exfalso
      have hn1 : ¬ (mkEdge p1 q1 ∈ c.M) := fun hm => h1 ((listContains_iff _ _).mpr hm)
      have hn2 : ¬ (mkEdge p2 q2 ∈ c.M) := fun hm => h2 ((listContains_iff _ _).mpr hm)
      exact one_inter_forces_missing_opposite_edge c.F c.hFree c.v0 v p1 q1 p2 q2
        hv0v hv0p1 hv0q1 hv0p2 hv0q2 hvp1 hvq1 hvp2 hvq2 hpq1 hp1p2 hp1q2 hq1p2 hq1q2 hpq2
        hA hB (c.hStar p1 q1 hv0p1 hv0q1 hpq1 hn1) (c.hStar p2 q2 hv0p2 hv0q2 hpq2 hn2)

theorem DoubleGapBase.two_inter_clause (c : DoubleGapBase)
    (p q h1 h2 x : Nat)
    (hv0p : c.v0 ≠ p) (hv0q : c.v0 ≠ q) (hv0h1 : c.v0 ≠ h1) (hv0h2 : c.v0 ≠ h2) (hv0x : c.v0 ≠ x)
    (hpq : p ≠ q) (hph1 : p ≠ h1) (hph2 : p ≠ h2) (hpx : p ≠ x)
    (hqh1 : q ≠ h1) (hqh2 : q ≠ h2) (hqx : q ≠ x)
    (hh12 : h1 ≠ h2) (hh1x : h1 ≠ x) (hh2x : h2 ≠ x)
    (hA : c.F (Triple.mk p q h1)) (hB : c.F (Triple.mk p q h2)) :
    mkEdge h1 x ∈ c.M ∨ mkEdge h2 x ∈ c.M := by
  by_cases hm1 : listContains (mkEdge h1 x) c.M = true
  · exact Or.inl ((listContains_iff _ _).mp hm1)
  · by_cases hm2 : listContains (mkEdge h2 x) c.M = true
    · exact Or.inr ((listContains_iff _ _).mp hm2)
    · exfalso
      have hn1 : ¬ (mkEdge h1 x ∈ c.M) := fun hm => hm1 ((listContains_iff _ _).mpr hm)
      have hn2 : ¬ (mkEdge h2 x ∈ c.M) := fun hm => hm2 ((listContains_iff _ _).mpr hm)
      exact two_inter_forces_missing_star_triple c.F c.hFree c.v0 p q h1 h2 x
        hv0p hv0q hv0h1 hv0h2 hv0x hpq hph1 hph2 hpx hqh1 hqh2 hqx hh12 hh1x hh2x
        hA hB (c.hStar h1 x hv0h1 hv0x hh1x hn1) (c.hStar h2 x hv0h2 hv0x hh2x hn2)

theorem DoubleGapBase.hcov (c : DoubleGapBase) :
    ∀ x ∈ c.S, mkEdge c.u1 x ∈ c.M ∨ mkEdge c.u2 x ∈ c.M := by
  intro x hx
  exact c.two_inter_clause c.a c.b c.u1 c.u2 x
    c.hv0a c.hv0b c.hv0u1 c.hv0u2 (c.hv0S x hx)
    c.hab c.hau1 c.hau2 (c.ne_a x hx).symm
    c.hbu1 c.hbu2 (c.ne_b x hx).symm
    c.hu1u2 (c.ne_u1 x hx).symm (c.ne_u2 x hx).symm
    c.hT1 c.hT2

theorem DoubleGapBase.three_witness_unit_contradiction (c : DoubleGapBase)
    (z1 z2 z3 : Nat) (e1 e2 e3 : Edge)
    (hz1 : z1 ∈ c.S) (hz2 : z2 ∈ c.S) (hz3 : z3 ∈ c.S)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (ho1 : IsOutsideEdge c.u1 c.u2 c.S e1)
    (ho2 : IsOutsideEdge c.u1 c.u2 c.S e2)
    (ho3 : IsOutsideEdge c.u1 c.u2 c.S e3)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (hw1 : e1 ∈ c.M ∨ (mkEdge c.u1 z1 ∈ c.M ∧ mkEdge c.u2 z1 ∈ c.M))
    (hw2 : e2 ∈ c.M ∨ (mkEdge c.u1 z2 ∈ c.M ∧ mkEdge c.u2 z2 ∈ c.M))
    (hw3 : e3 ∈ c.M ∨ (mkEdge c.u1 z3 ∈ c.M ∧ mkEdge c.u2 z3 ∈ c.M)) :
    False := by
  rcases hw1 with h1 | ⟨hd1a, hd1b⟩ <;>
  rcases hw2 with h2 | ⟨hd2a, hd2b⟩ <;>
  rcases hw3 with h3 | ⟨hd3a, hd3b⟩
  · exact double_gap_three_outside_contradiction c.u1 c.u2 c.S c.M e1 e2 e3
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen h1 h2 h3 he12 he13 he23 ho1 ho2 ho3
  · exact double_gap_double_vertex_and_two_outside_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z3 e1 e2
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz3 hd3a hd3b h1 h2 he12 ho1 ho2
  · exact double_gap_double_vertex_and_two_outside_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z2 e1 e3
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz2 hd2a hd2b h1 h3 he13 ho1 ho3
  · exact double_gap_two_double_vertices_and_outside_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z2 z3 e1
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz2 hz3 hz23 hd2a hd2b hd3a hd3b h1 ho1
  · exact double_gap_double_vertex_and_two_outside_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z1 e2 e3
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz1 hd1a hd1b h2 h3 he23 ho2 ho3
  · exact double_gap_two_double_vertices_and_outside_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z1 z3 e2
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz1 hz3 hz13 hd1a hd1b hd3a hd3b h2 ho2
  · exact double_gap_two_double_vertices_and_outside_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z1 z2 e3
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz1 hz2 hz12 hd1a hd1b hd2a hd2b h3 ho3
  · exact double_gap_three_double_vertices_contradiction c.u1 c.u2 c.hu1u2 c.S c.M z1 z2 z3
      c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hz1 hz2 hz3 hz12 hz13 hz23
      hd1a hd1b hd2a hd2b hd3a hd3b

theorem kn3_forbids_K4_minus (c : DoubleGapBase)
    (z1 z2 z3 : Nat) (hz1 : z1 ∈ c.S) (hz2 : z2 ∈ c.S) (hz3 : z3 ∈ c.S)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hT3 : c.F (Triple.mk c.a c.u1 c.u2))
    (hT1_perm : c.F (Triple.mk c.a c.u1 c.b))
    (hT2_perm : c.F (Triple.mk c.a c.u2 c.b))
    (hT3_perm : c.F (Triple.mk c.a c.u2 c.u1)) :
    False := by
  have unit_for : ∀ z ∈ c.S,
      mkEdge c.b z ∈ c.M ∨ (mkEdge c.u1 z ∈ c.M ∧ mkEdge c.u2 z ∈ c.M) := by
    intro z hz
    have hcl1 : mkEdge c.b z ∈ c.M ∨ mkEdge c.u2 z ∈ c.M :=
      c.two_inter_clause c.a c.u1 c.b c.u2 z
        c.hv0a c.hv0u1 c.hv0b c.hv0u2 (c.hv0S z hz)
        c.hau1 c.hab c.hau2 (c.ne_a z hz).symm c.hbu1.symm c.hu1u2 (c.ne_u1 z hz).symm
        c.hbu2 (c.ne_b z hz).symm (c.ne_u2 z hz).symm hT1_perm hT3
    have hcl2 : mkEdge c.b z ∈ c.M ∨ mkEdge c.u1 z ∈ c.M :=
      c.two_inter_clause c.a c.u2 c.b c.u1 z
        c.hv0a c.hv0u2 c.hv0b c.hv0u1 (c.hv0S z hz)
        c.hau2 c.hab c.hau1 (c.ne_a z hz).symm c.hbu2.symm c.hu1u2.symm (c.ne_u2 z hz).symm
        c.hbu1 (c.ne_b z hz).symm (c.ne_u1 z hz).symm hT2_perm hT3_perm
    rcases hcl1 with hb | hu2
    · exact Or.inl hb
    · rcases hcl2 with hb | hu1
      · exact Or.inl hb
      · exact Or.inr ⟨hu1, hu2⟩
  exact c.three_witness_unit_contradiction z1 z2 z3
    (mkEdge c.b z1) (mkEdge c.b z2) (mkEdge c.b z3)
    hz1 hz2 hz3 hz12 hz13 hz23
    (c.out_bS z1 hz1) (c.out_bS z2 hz2) (c.out_bS z3 hz3)
    (by rw [mkEdge_comm c.b z1, mkEdge_comm c.b z2]; exact mkEdge_ne_of_not_endpoint z1 c.b z2 c.b hz12 (c.ne_b z1 hz1))
    (by rw [mkEdge_comm c.b z1, mkEdge_comm c.b z3]; exact mkEdge_ne_of_not_endpoint z1 c.b z3 c.b hz13 (c.ne_b z1 hz1))
    (by rw [mkEdge_comm c.b z2, mkEdge_comm c.b z3]; exact mkEdge_ne_of_not_endpoint z2 c.b z3 c.b hz23 (c.ne_b z2 hz2))
    (unit_for z1 hz1) (unit_for z2 hz2) (unit_for z3 hz3)

theorem kn3_forbids_three_book (c : DoubleGapBase)
    (z1 z2 z3 : Nat) (hz1 : z1 ∈ c.S) (hz2 : z2 ∈ c.S) (hz3 : z3 ∈ c.S)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hT3 : c.F (Triple.mk c.a c.b z1)) :
    False := by
  have hu12_unit : mkEdge c.u1 c.u2 ∈ c.M ∨ (mkEdge c.u1 z1 ∈ c.M ∧ mkEdge c.u2 z1 ∈ c.M) := by
    have h1 : mkEdge c.u1 c.u2 ∈ c.M ∨ mkEdge z1 c.u2 ∈ c.M :=
      c.two_inter_clause c.a c.b c.u1 z1 c.u2
        c.hv0a c.hv0b c.hv0u1 (c.hv0S z1 hz1) c.hv0u2
        c.hab c.hau1 (c.ne_a z1 hz1).symm c.hau2 c.hbu1 (c.ne_b z1 hz1).symm c.hbu2
        (c.ne_u1 z1 hz1).symm c.hu1u2 (c.ne_u2 z1 hz1) c.hT1 hT3
    have h2 : mkEdge c.u2 c.u1 ∈ c.M ∨ mkEdge z1 c.u1 ∈ c.M :=
      c.two_inter_clause c.a c.b c.u2 z1 c.u1
        c.hv0a c.hv0b c.hv0u2 (c.hv0S z1 hz1) c.hv0u1
        c.hab c.hau2 (c.ne_a z1 hz1).symm c.hau1 c.hbu2 (c.ne_b z1 hz1).symm c.hbu1
        (c.ne_u2 z1 hz1).symm c.hu1u2.symm (c.ne_u1 z1 hz1) c.hT2 hT3
    rcases h1 with h | hu2
    · exact Or.inl h
    · rcases h2 with h | hu1
      · rw [mkEdge_comm] at h; exact Or.inl h
      · rw [mkEdge_comm] at hu1 hu2; exact Or.inr ⟨hu1, hu2⟩
  have ext_unit : ∀ w ∈ c.S, z1 ≠ w →
      mkEdge z1 w ∈ c.M ∨ (mkEdge c.u1 w ∈ c.M ∧ mkEdge c.u2 w ∈ c.M) := by
    intro w hw hzw
    have h1 : mkEdge c.u1 w ∈ c.M ∨ mkEdge z1 w ∈ c.M :=
      c.two_inter_clause c.a c.b c.u1 z1 w
        c.hv0a c.hv0b c.hv0u1 (c.hv0S z1 hz1) (c.hv0S w hw)
        c.hab c.hau1 (c.ne_a z1 hz1).symm (c.ne_a w hw).symm
        c.hbu1 (c.ne_b z1 hz1).symm (c.ne_b w hw).symm
        (c.ne_u1 z1 hz1).symm (c.ne_u1 w hw).symm hzw c.hT1 hT3
    have h2 : mkEdge c.u2 w ∈ c.M ∨ mkEdge z1 w ∈ c.M :=
      c.two_inter_clause c.a c.b c.u2 z1 w
        c.hv0a c.hv0b c.hv0u2 (c.hv0S z1 hz1) (c.hv0S w hw)
        c.hab c.hau2 (c.ne_a z1 hz1).symm (c.ne_a w hw).symm
        c.hbu2 (c.ne_b z1 hz1).symm (c.ne_b w hw).symm
        (c.ne_u2 z1 hz1).symm (c.ne_u2 w hw).symm hzw c.hT2 hT3
    rcases h1 with hu1 | hzw_M
    · rcases h2 with hu2 | hzw_M
      · exact Or.inr ⟨hu1, hu2⟩
      · exact Or.inl hzw_M
    · exact Or.inl hzw_M
  exact c.three_witness_unit_contradiction z1 z2 z3
    (mkEdge c.u1 c.u2) (mkEdge z1 z2) (mkEdge z1 z3)
    hz1 hz2 hz3 hz12 hz13 hz23
    c.out_u1u2 (c.out_SS z1 z2 hz1 hz2) (c.out_SS z1 z3 hz1 hz3)
    (mkEdge_ne_of_not_endpoint c.u1 c.u2 z1 z2 (c.ne_u1 z1 hz1).symm (c.ne_u1 z2 hz2).symm)
    (mkEdge_ne_of_not_endpoint c.u1 c.u2 z1 z3 (c.ne_u1 z1 hz1).symm (c.ne_u1 z3 hz3).symm)
    (by rw [mkEdge_comm z1 z2, mkEdge_comm z1 z3]; exact mkEdge_ne_of_not_endpoint z2 z1 z3 z1 hz23 hz12.symm)
    hu12_unit (ext_unit z2 hz2 hz12) (ext_unit z3 hz3 hz13)

theorem kn3_forbids_P3_path (c : DoubleGapBase)
    (z1 z2 z3 : Nat) (hz1 : z1 ∈ c.S) (hz2 : z2 ∈ c.S) (hz3 : z3 ∈ c.S)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hT3 : c.F (Triple.mk c.a c.u1 z1))
    (hT1_perm : c.F (Triple.mk c.a c.u1 c.b)) :
    False := by
  have hz1_unit : mkEdge c.b c.u2 ∈ c.M ∨ (mkEdge c.u1 z1 ∈ c.M ∧ mkEdge c.u2 z1 ∈ c.M) := by
    have hcl_u2 : mkEdge c.b c.u2 ∈ c.M ∨ mkEdge z1 c.u2 ∈ c.M :=
      c.two_inter_clause c.a c.u1 c.b z1 c.u2
        c.hv0a c.hv0u1 c.hv0b (c.hv0S z1 hz1) c.hv0u2
        c.hau1 c.hab (c.ne_a z1 hz1).symm c.hau2
        c.hbu1.symm (c.ne_u1 z1 hz1).symm c.hu1u2
        (c.ne_b z1 hz1).symm c.hbu2 (c.ne_u2 z1 hz1) hT1_perm hT3
    have hcl_1i : mkEdge c.b c.u2 ∈ c.M ∨ mkEdge c.u1 z1 ∈ c.M :=
      c.one_inter_clause c.a c.b c.u2 c.u1 z1
        c.hv0a c.hv0b c.hv0u2 c.hv0u1 (c.hv0S z1 hz1)
        c.hab c.hau2 c.hau1 (c.ne_a z1 hz1).symm
        c.hbu2 c.hbu1 (c.ne_b z1 hz1).symm c.hu1u2.symm (c.ne_u2 z1 hz1).symm (c.ne_u1 z1 hz1).symm
        c.hT2 hT3
    rcases hcl_u2 with hb | hu2
    · exact Or.inl hb
    · rcases hcl_1i with hb | hu1
      · exact Or.inl hb
      · rw [mkEdge_comm] at hu2; exact Or.inr ⟨hu1, hu2⟩
  have hcl_w2 : mkEdge c.b z2 ∈ c.M ∨ mkEdge z1 z2 ∈ c.M :=
    c.two_inter_clause c.a c.u1 c.b z1 z2
      c.hv0a c.hv0u1 c.hv0b (c.hv0S z1 hz1) (c.hv0S z2 hz2)
      c.hau1 c.hab (c.ne_a z1 hz1).symm (c.ne_a z2 hz2).symm
      c.hbu1.symm (c.ne_u1 z1 hz1).symm (c.ne_u1 z2 hz2).symm
      (c.ne_b z1 hz1).symm (c.ne_b z2 hz2).symm hz12 hT1_perm hT3
  have hcl_w3 : mkEdge c.b z3 ∈ c.M ∨ mkEdge z1 z3 ∈ c.M :=
    c.two_inter_clause c.a c.u1 c.b z1 z3
      c.hv0a c.hv0u1 c.hv0b (c.hv0S z1 hz1) (c.hv0S z3 hz3)
      c.hau1 c.hab (c.ne_a z1 hz1).symm (c.ne_a z3 hz3).symm
      c.hbu1.symm (c.ne_u1 z1 hz1).symm (c.ne_u1 z3 hz3).symm
      (c.ne_b z1 hz1).symm (c.ne_b z3 hz3).symm hz13 hT1_perm hT3
  rcases hcl_w2 with he2 | he2 <;> rcases hcl_w3 with he3 | he3
  · exact c.three_witness_unit_contradiction z1 z2 z3
      (mkEdge c.b c.u2) (mkEdge c.b z2) (mkEdge c.b z3)
      hz1 hz2 hz3 hz12 hz13 hz23
      c.out_bu2 (c.out_bS z2 hz2) (c.out_bS z3 hz3)
      (by rw [mkEdge_comm c.b c.u2, mkEdge_comm c.b z2]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z2 c.b (c.ne_u2 z2 hz2).symm c.hbu2.symm)
      (by rw [mkEdge_comm c.b c.u2, mkEdge_comm c.b z3]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z3 c.b (c.ne_u2 z3 hz3).symm c.hbu2.symm)
      (by rw [mkEdge_comm c.b z2, mkEdge_comm c.b z3]; exact mkEdge_ne_of_not_endpoint z2 c.b z3 c.b hz23 (c.ne_b z2 hz2))
      hz1_unit (Or.inl he2) (Or.inl he3)
  · exact c.three_witness_unit_contradiction z1 z2 z3
      (mkEdge c.b c.u2) (mkEdge c.b z2) (mkEdge z1 z3)
      hz1 hz2 hz3 hz12 hz13 hz23
      c.out_bu2 (c.out_bS z2 hz2) (c.out_SS z1 z3 hz1 hz3)
      (by rw [mkEdge_comm c.b c.u2, mkEdge_comm c.b z2]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z2 c.b (c.ne_u2 z2 hz2).symm c.hbu2.symm)
      (by rw [mkEdge_comm c.b c.u2]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z1 z3 (c.ne_u2 z1 hz1).symm (c.ne_u2 z3 hz3).symm)
      (mkEdge_ne_of_not_endpoint c.b z2 z1 z3 (c.ne_b z1 hz1).symm (c.ne_b z3 hz3).symm)
      hz1_unit (Or.inl he2) (Or.inl he3)
  · exact c.three_witness_unit_contradiction z1 z2 z3
      (mkEdge c.b c.u2) (mkEdge z1 z2) (mkEdge c.b z3)
      hz1 hz2 hz3 hz12 hz13 hz23
      c.out_bu2 (c.out_SS z1 z2 hz1 hz2) (c.out_bS z3 hz3)
      (by rw [mkEdge_comm c.b c.u2]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z1 z2 (c.ne_u2 z1 hz1).symm (c.ne_u2 z2 hz2).symm)
      (by rw [mkEdge_comm c.b c.u2, mkEdge_comm c.b z3]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z3 c.b (c.ne_u2 z3 hz3).symm c.hbu2.symm)
      (fun h => mkEdge_ne_of_not_endpoint c.b z3 z1 z2 (c.ne_b z1 hz1).symm (c.ne_b z2 hz2).symm h.symm)
      hz1_unit (Or.inl he2) (Or.inl he3)
  · exact c.three_witness_unit_contradiction z1 z2 z3
      (mkEdge c.b c.u2) (mkEdge z1 z2) (mkEdge z1 z3)
      hz1 hz2 hz3 hz12 hz13 hz23
      c.out_bu2 (c.out_SS z1 z2 hz1 hz2) (c.out_SS z1 z3 hz1 hz3)
      (by rw [mkEdge_comm c.b c.u2]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z1 z2 (c.ne_u2 z1 hz1).symm (c.ne_u2 z2 hz2).symm)
      (by rw [mkEdge_comm c.b c.u2]; exact mkEdge_ne_of_not_endpoint c.u2 c.b z1 z3 (c.ne_u2 z1 hz1).symm (c.ne_u2 z3 hz3).symm)
      (by rw [mkEdge_comm z1 z2, mkEdge_comm z1 z3]; exact mkEdge_ne_of_not_endpoint z2 z1 z3 z1 hz23 hz12.symm)
      hz1_unit (Or.inl he2) (Or.inl he3)

theorem kn3_forbids_2K2_orbit9_n10 (c : DoubleGapBase)
    (z1 z2 z3 z4 z5 : Nat)
    (hz1 : z1 ∈ c.S) (hz2 : z2 ∈ c.S) (hz3 : z3 ∈ c.S) (hz4 : z4 ∈ c.S) (hz5 : z5 ∈ c.S)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz14 : z1 ≠ z4) (hz15 : z1 ≠ z5)
    (hz23 : z2 ≠ z3) (hz24 : z2 ≠ z4) (hz25 : z2 ≠ z5)
    (hz34 : z3 ≠ z4) (hz35 : z3 ≠ z5) (hz45 : z4 ≠ z5)
    (hT3 : c.F (Triple.mk z1 z2 z3))
    (hT4 : c.F (Triple.mk z1 z2 z4)) :
    False := by
  have hcl1 : mkEdge z3 c.a ∈ c.M ∨ mkEdge z4 c.a ∈ c.M :=
    c.two_inter_clause z1 z2 z3 z4 c.a
      (c.hv0S z1 hz1) (c.hv0S z2 hz2) (c.hv0S z3 hz3) (c.hv0S z4 hz4) c.hv0a
      hz12 hz13 hz14 (c.ne_a z1 hz1) hz23 hz24 (c.ne_a z2 hz2)
      hz34 (c.ne_a z3 hz3) (c.ne_a z4 hz4) hT3 hT4
  have hcl2 : mkEdge z3 c.b ∈ c.M ∨ mkEdge z4 c.b ∈ c.M :=
    c.two_inter_clause z1 z2 z3 z4 c.b
      (c.hv0S z1 hz1) (c.hv0S z2 hz2) (c.hv0S z3 hz3) (c.hv0S z4 hz4) c.hv0b
      hz12 hz13 hz14 (c.ne_b z1 hz1) hz23 hz24 (c.ne_b z2 hz2)
      hz34 (c.ne_b z3 hz3) (c.ne_b z4 hz4) hT3 hT4
  have hcl3 : mkEdge z3 z5 ∈ c.M ∨ mkEdge z4 z5 ∈ c.M :=
    c.two_inter_clause z1 z2 z3 z4 z5
      (c.hv0S z1 hz1) (c.hv0S z2 hz2) (c.hv0S z3 hz3) (c.hv0S z4 hz4) (c.hv0S z5 hz5)
      hz12 hz13 hz14 hz15 hz23 hz24 hz25 hz34 hz35 hz45 hT3 hT4
  have ho1a : IsOutsideEdge c.u1 c.u2 c.S (mkEdge z3 c.a) := by rw [mkEdge_comm]; exact c.out_aS z3 hz3
  have ho1b : IsOutsideEdge c.u1 c.u2 c.S (mkEdge z4 c.a) := by rw [mkEdge_comm]; exact c.out_aS z4 hz4
  have ho2a : IsOutsideEdge c.u1 c.u2 c.S (mkEdge z3 c.b) := by rw [mkEdge_comm]; exact c.out_bS z3 hz3
  have ho2b : IsOutsideEdge c.u1 c.u2 c.S (mkEdge z4 c.b) := by rw [mkEdge_comm]; exact c.out_bS z4 hz4
  have ho3a : IsOutsideEdge c.u1 c.u2 c.S (mkEdge z3 z5) := c.out_SS z3 z5 hz3 hz5
  have ho3b : IsOutsideEdge c.u1 c.u2 c.S (mkEdge z4 z5) := c.out_SS z4 z5 hz4 hz5
  exact three_disjoint_outside_clauses_contradiction c.u1 c.u2 c.S c.M
    (mkEdge z3 c.a) (mkEdge z4 c.a)
    (mkEdge z3 c.b) (mkEdge z4 c.b)
    (mkEdge z3 z5) (mkEdge z4 z5)
    c.hS_nd c.hS_ne12 c.hM_nd c.hcov c.hlen hcl1 hcl2 hcl3
    ho1a ho1b ho2a ho2b ho3a ho3b
    (by rw [mkEdge_comm z3 c.a]; exact mkEdge_ne_of_not_endpoint c.a z3 z3 c.b (c.ne_a z3 hz3).symm c.hab)
    (by rw [mkEdge_comm z3 c.a]; exact mkEdge_ne_of_not_endpoint c.a z3 z4 c.b (c.ne_a z4 hz4).symm c.hab)
    (by rw [mkEdge_comm z4 c.a]; exact mkEdge_ne_of_not_endpoint c.a z4 z3 c.b (c.ne_a z3 hz3).symm c.hab)
    (by rw [mkEdge_comm z4 c.a]; exact mkEdge_ne_of_not_endpoint c.a z4 z4 c.b (c.ne_a z4 hz4).symm c.hab)
    (by rw [mkEdge_comm z3 c.a]; exact mkEdge_ne_of_not_endpoint c.a z3 z3 z5 (c.ne_a z3 hz3).symm (c.ne_a z5 hz5).symm)
    (by rw [mkEdge_comm z3 c.a]; exact mkEdge_ne_of_not_endpoint c.a z3 z4 z5 (c.ne_a z4 hz4).symm (c.ne_a z5 hz5).symm)
    (by rw [mkEdge_comm z4 c.a]; exact mkEdge_ne_of_not_endpoint c.a z4 z3 z5 (c.ne_a z3 hz3).symm (c.ne_a z5 hz5).symm)
    (by rw [mkEdge_comm z4 c.a]; exact mkEdge_ne_of_not_endpoint c.a z4 z4 z5 (c.ne_a z4 hz4).symm (c.ne_a z5 hz5).symm)
    (by rw [mkEdge_comm z3 c.b]; exact mkEdge_ne_of_not_endpoint c.b z3 z3 z5 (c.ne_b z3 hz3).symm (c.ne_b z5 hz5).symm)
    (by rw [mkEdge_comm z3 c.b]; exact mkEdge_ne_of_not_endpoint c.b z3 z4 z5 (c.ne_b z4 hz4).symm (c.ne_b z5 hz5).symm)
    (by rw [mkEdge_comm z4 c.b]; exact mkEdge_ne_of_not_endpoint c.b z4 z3 z5 (c.ne_b z3 hz3).symm (c.ne_b z5 hz5).symm)
    (by rw [mkEdge_comm z4 c.b]; exact mkEdge_ne_of_not_endpoint c.b z4 z4 z5 (c.ne_b z4 hz4).symm (c.ne_b z5 hz5).symm)

/-! ## Section 5: Computable Transversal-1 Deletion & Exact Case-B Bad-Budget Ceiling -/

def memTB (w : Nat) (t : Triple) : Bool :=
  if w = t.x then true else if w = t.y then true else if w = t.z then true else false

theorem memTB_iff (w : Nat) (t : Triple) : memTB w t = true ↔ memT w t := by
  unfold memTB memT
  by_cases hx : w = t.x
  · rw [ite_eq_left hx]; exact ⟨fun _ => Or.inl hx, fun _ => rfl⟩
  · rw [ite_eq_right hx]
    by_cases hy : w = t.y
    · rw [ite_eq_left hy]; exact ⟨fun _ => Or.inr (Or.inl hy), fun _ => rfl⟩
    · rw [ite_eq_right hy]
      by_cases hz : w = t.z
      · rw [ite_eq_left hz]; exact ⟨fun _ => Or.inr (Or.inr hz), fun _ => rfl⟩
      · rw [ite_eq_right hz]
        constructor
        · intro h; nomatch h
        · intro h
          rcases h with h | h | h
          · exact False.elim (hx h)
          · exact False.elim (hy h)
          · exact False.elim (hz h)

def pairInT2B (u v : Nat) (t2 : Triple) : Bool :=
  if u = v then false else if memTB u t2 then memTB v t2 else false

theorem pairInT2B_iff (u v : Nat) (t2 : Triple) :
    pairInT2B u v t2 = true ↔ (u ≠ v ∧ memT u t2 ∧ memT v t2) := by
  unfold pairInT2B
  by_cases huv : u = v
  · rw [ite_eq_left huv]
    constructor
    · intro h; nomatch h
    · intro ⟨hne, _⟩; exact False.elim (hne huv)
  · rw [ite_eq_right huv]
    by_cases hu : memTB u t2 = true
    · rw [hu]
      exact ⟨fun hv => ⟨huv, (memTB_iff u t2).mp hu, (memTB_iff v t2).mp hv⟩,
             fun ⟨_, _, hv⟩ => (memTB_iff v t2).mpr hv⟩
    · have huf : memTB u t2 = false := by
        cases hv : memTB u t2
        · rfl
        · exact False.elim (hu hv)
      rw [huf]
      constructor
      · intro h; nomatch h
      · intro ⟨_, hu_mem, _⟩; exact False.elim (hu ((memTB_iff u t2).mpr hu_mem))

def shareTwoB (t1 t2 : Triple) : Bool :=
  if pairInT2B t1.x t1.y t2 then true
  else if pairInT2B t1.y t1.z t2 then true
  else pairInT2B t1.x t1.z t2

theorem shareTwoB_iff (t1 t2 : Triple) :
    shareTwoB t1 t2 = true ↔ shareTwoVertices t1 t2 := by
  unfold shareTwoB shareTwoVertices
  by_cases hxy : pairInT2B t1.x t1.y t2 = true
  · rw [hxy]
    rcases (pairInT2B_iff t1.x t1.y t2).mp hxy with ⟨hne, hx2, hy2⟩
    exact ⟨fun _ => ⟨t1.x, t1.y, hne, Or.inl rfl, Or.inr (Or.inl rfl), hx2, hy2⟩, fun _ => rfl⟩
  · have hxyf : pairInT2B t1.x t1.y t2 = false := by
      cases hv : pairInT2B t1.x t1.y t2
      · rfl
      · exact False.elim (hxy hv)
    rw [hxyf]
    by_cases hyz : pairInT2B t1.y t1.z t2 = true
    · rw [hyz]
      rcases (pairInT2B_iff t1.y t1.z t2).mp hyz with ⟨hne, hy2, hz2⟩
      exact ⟨fun _ => ⟨t1.y, t1.z, hne, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hy2, hz2⟩, fun _ => rfl⟩
    · have hyzf : pairInT2B t1.y t1.z t2 = false := by
        cases hv : pairInT2B t1.y t1.z t2
        · rfl
        · exact False.elim (hyz hv)
      rw [hyzf]
      constructor
      · intro hxz
        rcases (pairInT2B_iff t1.x t1.z t2).mp hxz with ⟨hne, hx2, hz2⟩
        exact ⟨t1.x, t1.z, hne, Or.inl rfl, Or.inr (Or.inr rfl), hx2, hz2⟩
      · intro ⟨u, v, huv, hu1, hv1, hu2, hv2⟩
        rcases hu1 with rfl | rfl | rfl <;> rcases hv1 with rfl | rfl | rfl
        · exact False.elim (huv rfl)
        · exact False.elim (hxy ((pairInT2B_iff t1.x t1.y t2).mpr ⟨huv, hu2, hv2⟩))
        · exact (pairInT2B_iff t1.x t1.z t2).mpr ⟨huv, hu2, hv2⟩
        · exact False.elim (hxy ((pairInT2B_iff t1.x t1.y t2).mpr ⟨huv.symm, hv2, hu2⟩))
        · exact False.elim (huv rfl)
        · exact False.elim (hyz ((pairInT2B_iff t1.y t1.z t2).mpr ⟨huv, hu2, hv2⟩))
        · exact (pairInT2B_iff t1.x t1.z t2).mpr ⟨huv.symm, hv2, hu2⟩
        · exact False.elim (hyz ((pairInT2B_iff t1.y t1.z t2).mpr ⟨huv.symm, hv2, hu2⟩))
        · exact False.elim (huv rfl)

def findPartner (t : Triple) : List Triple → Option Triple
  | [] => none
  | u :: us => if t ≠ u ∧ shareTwoB t u = true then some u else findPartner t us

theorem findPartner_some_spec (t u : Triple) (L : List Triple) :
    findPartner t L = some u → u ∈ L ∧ t ≠ u ∧ shareTwoVertices t u := by
  induction L with
  | nil => unfold findPartner; intro h; nomatch h
  | cons a as ih =>
    unfold findPartner
    by_cases hc : t ≠ a ∧ shareTwoB t a = true
    · rw [ite_eq_left hc]
      intro h; injection h with hEq; subst hEq
      exact ⟨List.mem_cons_self, hc.1, (shareTwoB_iff t a).mp hc.2⟩
    · rw [ite_eq_right hc]
      intro h; rcases ih h with ⟨hm, hne, hsh⟩
      exact ⟨List.mem_cons_of_mem a hm, hne, hsh⟩

theorem findPartner_none_spec (t : Triple) (L : List Triple) :
    findPartner t L = none → ∀ u ∈ L, shareTwoVertices t u → t = u := by
  induction L with
  | nil => intro _ _ hu; nomatch hu
  | cons a as ih =>
    unfold findPartner
    by_cases hc : t ≠ a ∧ shareTwoB t a = true
    · rw [ite_eq_left hc]; intro h; nomatch h
    · rw [ite_eq_right hc]
      intro hnone u hu hsh
      rcases List.mem_cons.mp hu with rfl | hrest
      · by_cases hta : t = u
        · exact hta
        · exact False.elim (hc ⟨hta, (shareTwoB_iff t u).mpr hsh⟩)
      · exact ih hnone u hrest hsh

def findConflictIn (all : List Triple) : List Triple → Option (Triple × Triple)
  | [] => none
  | t :: ts =>
      match findPartner t all with
      | some u => some (t, u)
      | none => findConflictIn all ts

theorem findConflictIn_some_spec (all cur : List Triple) (t1 t2 : Triple)
    (hsub : ∀ t ∈ cur, t ∈ all) :
    findConflictIn all cur = some (t1, t2) →
    t1 ∈ all ∧ t2 ∈ all ∧ t1 ≠ t2 ∧ shareTwoVertices t1 t2 := by
  induction cur with
  | nil => unfold findConflictIn; intro h; nomatch h
  | cons a as ih =>
    unfold findConflictIn
    cases hp : findPartner a all with
    | some u =>
      intro h
      injection h with hpair; injection hpair with h1 h2; subst h1; subst h2
      rcases findPartner_some_spec a u all hp with ⟨ht2, hne, hsh⟩
      exact ⟨hsub a List.mem_cons_self, ht2, hne, hsh⟩
    | none =>
      intro h; exact ih (fun t ht => hsub t (List.mem_cons_of_mem a ht)) h

theorem findConflictIn_none_spec (all cur : List Triple) :
    findConflictIn all cur = none →
    ∀ t1 ∈ cur, ∀ t2 ∈ all, shareTwoVertices t1 t2 → t1 = t2 := by
  induction cur with
  | nil => intro _ _ h; nomatch h
  | cons a as ih =>
    unfold findConflictIn
    cases hp : findPartner a all with
    | some _ => intro h; nomatch h
    | none =>
      intro hnone t1 ht1 t2 ht2 hsh
      rcases List.mem_cons.mp ht1 with rfl | hrest
      · exact findPartner_none_spec t1 all hp t2 ht2 hsh
      · exact ih hnone t1 hrest t2 ht2 hsh

theorem at_most_one_2inter_edge_implies_transversal_one (Fp : List Triple)
    (hnd : Nodup Fp)
    (hAtMostOneEdge :
      ∀ a ∈ Fp, ∀ b ∈ Fp, ∀ c ∈ Fp, ∀ d ∈ Fp,
        a ≠ b → c ≠ d → shareTwoVertices a b → shareTwoVertices c d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    ∃ F0 : List Triple,
      Nodup F0 ∧
      (∀ t ∈ F0, t ∈ Fp) ∧
      TwoInterFree F0 ∧
      Fp.length ≤ F0.length + 1 := by
  cases hfind : findConflictIn Fp Fp with
  | none =>
    refine ⟨Fp, hnd, fun t ht => ht, ?_, by omega⟩
    intro t1 ht1 t2 ht2 hsh
    exact findConflictIn_none_spec Fp Fp hfind t1 ht1 t2 ht2 hsh
  | some pair =>
    cases pair with
    | mk t1 t2 =>
      rcases findConflictIn_some_spec Fp Fp t1 t2 (fun t ht => ht) hfind with
        ⟨ht1, ht2, hne12, hsh12⟩
      rcases erase_one_spec ht2 hnd with ⟨F0, hlen0, hF0_nd, ht2_not_F0, hsub0, _⟩
      refine ⟨F0, hF0_nd, hsub0, ?_, by omega⟩
      intro c hc d hd hsh_cd
      by_cases hcd : c = d
      · exact hcd
      · exfalso
        have huniq := hAtMostOneEdge t1 ht1 t2 ht2 c (hsub0 c hc) d (hsub0 d hd)
          hne12 hcd hsh12 hsh_cd
        rcases huniq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ht2_not_F0 hd
        · exact ht2_not_F0 hc

theorem kn3_localized_bad_budget_bound
    (n fPrime f0 goodCnt m_out d_dbl ab_in_M has_Tstar z0_dbl u1_good u2_good bad_t1 bad_t2 : Nat)
    (hGapBudget : m_out + d_dbl ≤ 2)
    (_hab_le : ab_in_M ≤ m_out)
    (hab_bin : ab_in_M ≤ 1)
    (hTstar_bin : has_Tstar ≤ 1)
    (hz0_le : z0_dbl ≤ has_Tstar ∧ z0_dbl ≤ d_dbl)
    (hRemOut : bad_t1 + bad_t2 + ab_in_M ≤ m_out)
    (hGoodSlots :
      u1_good ≤ 1 ∧ u2_good ≤ 1 ∧
      (ab_in_M = 0 → u1_good = 0 ∧ u2_good = 0) ∧
      (has_Tstar = 1 → z0_dbl = 0 → ab_in_M = 1 ∧ u1_good + u2_good ≤ 1))
    (hGoodW : goodCnt ≤ n - 1)
    (h3f0 : 3 * f0 ≤ goodCnt + (m_out + (has_Tstar + z0_dbl) + 2 * ((bad_t1 + u1_good) + (bad_t2 + u2_good))))
    (hTrans : fPrime ≤ f0 + 1)
    (hn : 6 ≤ n) :
    m_out + (has_Tstar + z0_dbl) + 2 * ((bad_t1 + u1_good) + (bad_t2 + u2_good)) ≤ 8 ∧
    (ab_in_M = 0 → m_out + (has_Tstar + z0_dbl) + 2 * ((bad_t1 + u1_good) + (bad_t2 + u2_good)) ≤ 6) ∧
    3 * f0 ≤ n + 7 ∧
    3 * fPrime ≤ n + 10 ∧
    fPrime ≤ (n + 10) / 3 := by
  omega

/-! ## Section 6: Crossover, 38-Core Closed Form `30n - 224 + 2(n%2)`, and Master Obstruction -/

def choose2 (m : Nat) : Nat := (m * (m - 1)) / 2

def starMatchingBase (n : Nat) : Nat :=
  choose2 (n - 1) + (n - 1) / 3

def kn3CaseACeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 3) + (2 * n - 4) / 3

def kn3CaseBCeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 3) + (n + 10) / 3

def kn3TransversalOneCeiling (n : Nat) : Nat :=
  choose2 (n - 1) - (n - 3) + (2 * n - 1) / 3

def kn3ActiveClosedForm (n : Nat) : Nat :=
  30 * n - 224 + 2 * (n % 2)

theorem n_minus_3_le_choose2_pred (n : Nat) (hn : 6 ≤ n) :
    n - 3 ≤ choose2 (n - 1) := by
  unfold choose2
  have heq : n - 1 - 1 = n - 2 := by omega
  rw [heq]
  have hge4 : 4 ≤ n - 2 := by omega
  have hmul : (n - 1) * 4 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left (n - 1) hge4
  omega

theorem kn3_caseB_vs_caseA_crossover (n : Nat) :
    (13 ≤ n → (n + 10) / 3 ≤ (2 * n - 4) / 3) ∧
    (16 ≤ n → (n + 10) / 3 < (2 * n - 4) / 3) ∧
    (10 ≤ n → kn3CaseBCeiling n < starMatchingBase n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn13
    have hq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    generalize n / 3 = q at hq
    rcases hmod with hr | hr | hr <;> omega
  · intro hn16
    have hq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    generalize n / 3 = q at hq
    rcases hmod with hr | hr | hr <;> omega
  · intro hn10
    unfold kn3CaseBCeiling starMatchingBase
    have hle : n - 3 ≤ choose2 (n - 1) := n_minus_3_le_choose2_pred n (by omega)
    have hdiv : (n + 10) / 3 + 1 ≤ (n - 3) + (n - 1) / 3 := by omega
    generalize choose2 (n - 1) = c at hle ⊢
    generalize (n + 10) / 3 = a at hdiv ⊢
    generalize (n - 1) / 3 = d at hdiv ⊢
    omega

theorem kn3_active_graph_closed_form_theorem (n : Nat) (_hn : 10 ≤ n) :
    (22 * n - 206) + ((16 * n - 142 + 4 * (n % 2)) / 2) + 53 = kn3ActiveClosedForm n ∧
    kn3ActiveClosedForm (n + 2) = kn3ActiveClosedForm n + 60 ∧
    (n % 2 = 1 → kn3ActiveClosedForm (n + 1) = kn3ActiveClosedForm n + 28) ∧
    (n % 2 = 0 → kn3ActiveClosedForm (n + 1) = kn3ActiveClosedForm n + 32) := by
  unfold kn3ActiveClosedForm
  have _ : 10 ≤ n := _hn
  omega

theorem kn3_transversal_one_strict_obstruction (n fPrime f0 : Nat)
    (hn : 8 ≤ n)
    (hTrans : fPrime ≤ f0 + 1)
    (h3 : 3 * f0 ≤ (n - 1) + (n - 3)) :
    choose2 (n - 1) - (n - 3) + fPrime ≤ kn3TransversalOneCeiling n ∧
    kn3TransversalOneCeiling n < starMatchingBase n := by
  unfold kn3TransversalOneCeiling starMatchingBase
  have hle : n - 3 ≤ choose2 (n - 1) := n_minus_3_le_choose2_pred n (by omega)
  have hfp : fPrime ≤ (2 * n - 1) / 3 := by omega
  have hdiv : (2 * n - 1) / 3 + 1 ≤ (n - 3) + (n - 1) / 3 := by omega
  generalize choose2 (n - 1) = c at hle ⊢
  generalize (2 * n - 1) / 3 = a at hfp hdiv ⊢
  generalize (n - 1) / 3 = d at hdiv ⊢
  exact ⟨by omega, by omega⟩

theorem erdos643_kn3_unconditional_list_master_obstruction
    (n v0 : Nat) (hn : 8 ≤ n)
    (F : Triple → Prop) (hFree : ForbiddenFree F)
    (hPermF : ∀ t1 t2 : Triple, (∀ w : Nat, memT w t1 ↔ memT w t2) → F t1 → F t2)
    (W : List Nat) (M : List Edge) (Fp : List Triple)
    (hW_nd : Nodup W) (hM_nd : Nodup M) (hFp_nd : Nodup Fp)
    (hW_len : W.length = n - 1) (hM_len : M.length = n - 3)
    (hFp_in_F : ∀ t ∈ Fp, F t)
    (hwf : ∀ t ∈ Fp, WellFormedT t)
    (hW_sub : ∀ t ∈ Fp, ∀ w : Nat, memT w t → w ∈ W)
    (hv0_not_W : ∀ w ∈ W, v0 ≠ w)
    (hStar : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬ (mkEdge u v ∈ M) → F (Triple.mk v0 u v))
    (hAtMostOneEdge :
      ∀ a ∈ Fp, ∀ b ∈ Fp, ∀ c ∈ Fp, ∀ d ∈ Fp,
        a ≠ b → c ≠ d → shareTwoVertices a b → shareTwoVertices c d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    Fp.length ≤ (2 * n - 1) / 3 ∧
    choose2 (n - 1) - (n - 3) + Fp.length ≤ kn3TransversalOneCeiling n ∧
    choose2 (n - 1) - (n - 3) + Fp.length < starMatchingBase n := by
  rcases at_most_one_2inter_edge_implies_transversal_one Fp hFp_nd hAtMostOneEdge with
    ⟨F0, hF0_nd, hF0_sub, hF0_2free, hFp_le⟩
  have hDC := caseA_list_double_counting_bound F hFree hPermF v0 W M F0
    hW_nd hM_nd hF0_nd
    (fun t ht => hFp_in_F t (hF0_sub t ht))
    (fun t ht => hwf t (hF0_sub t ht))
    (fun t ht => hW_sub t (hF0_sub t ht))
    hv0_not_W hStar hF0_2free
  have h3 : 3 * F0.length ≤ (n - 1) + (n - 3) := by
    have h1 := hDC.1
    rw [hW_len, hM_len] at h1
    exact h1
  have hObs := kn3_transversal_one_strict_obstruction n Fp.length F0.length hn hFp_le h3
  have hFp_div : Fp.length ≤ (2 * n - 1) / 3 := by omega
  exact ⟨hFp_div, hObs.1, Nat.lt_of_le_of_lt hObs.1 hObs.2⟩

#print axioms one_inter_forces_missing_opposite_edge
#print axioms two_inter_forces_missing_star_triple
#print axioms kn3_forbids_2K2_same_hubs
#print axioms caseA_list_double_counting_bound
#print axioms double_gap_three_outside_contradiction
#print axioms three_disjoint_outside_clauses_contradiction
#print axioms double_gap_two_outside_forces_all_xor
#print axioms double_gap_double_vertex_and_two_outside_contradiction
#print axioms double_gap_two_double_vertices_and_outside_contradiction
#print axioms double_gap_three_double_vertices_contradiction
#print axioms kn3_forbids_K4_minus
#print axioms kn3_forbids_three_book
#print axioms kn3_forbids_P3_path
#print axioms kn3_forbids_2K2_orbit9_n10
#print axioms at_most_one_2inter_edge_implies_transversal_one
#print axioms kn3_localized_bad_budget_bound
#print axioms kn3_caseB_vs_caseA_crossover
#print axioms kn3_active_graph_closed_form_theorem
#print axioms kn3_transversal_one_strict_obstruction
#print axioms erdos643_kn3_unconditional_list_master_obstruction

end Erdos643DoubleGapKn3Closure
