module

/-
What this file proves:
1. `WrittenOnTheWallII.GraphConjecture90.conjecture90`:
   Exact refutation of WOWII Conjecture 90 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture90.lean`,
   upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`,
   blob SHA `c1a2af7b04b5c6166e472f80c6ca02c03c9edb1f`), proved on the 9-vertex, 16-edge
   connected counterexample `G9` (`Fin 9`, edges `0-3, 0-4, 0-7, 0-8, 1-5, 1-6, 1-8, 2-5, 2-6,
   3-4, 3-7, 3-8, 4-7, 4-8, 5-8, 7-8`), establishing:
   - `G9_connected`: `G9.Connected`
   - `G9_largestInducedBipartiteSubgraphSize` and `G9_b`: `G9.largestInducedBipartiteSubgraphSize = 6`
     (`G9.b = 6`), via 2-coloring `{0, 1, 2}` vs `{3, 5, 6}` and 5-clique `{0, 3, 4, 7, 8}` pigeonhole
   - `G9_largestInducedForestSize`: `G9.largestInducedForestSize = 5`, via `{0, 3, 4, 7, 8}`
     5-clique (`<= 2` vertices) + `{1, 2, 5, 6}` 4-cycle (`<= 3` vertices) structural decomposition
     and `{0, 1, 2, 3, 5}` leaf-cover forest witness
   - `G9_sum_indepNeighborsCard` and `G9_lamAvg`: `sum_v indepNeighborsCard G9 v = 14`, so
     `lamAvg(G9) = 14 / 9`
   - `floor_two_rpow_fourteen_div_nine`: `floor((2 : R) ^ (14 / 9)) = 2` via
     `2 ^ 14 = 16384 < 19683 = 3 ^ 9` and `Real.rpow` monotonicity.
2. Universal Structural Theorems for all finite simple graphs `G`:
   - `largestInducedBipartiteSubgraphSize_le_two_mul_largestInducedForestSize`:
     `G.largestInducedBipartiteSubgraphSize <= 2 * G.largestInducedForestSize`
   - `b_le_two_mul_largestInducedForestSize`: `G.b <= 2 * G.largestInducedForestSize`
   - `conjecture90_holds_of_two_le_lamAvg`: every finite simple graph with `lamAvg(G) >= 2`
     unconditionally satisfies WOWII Conjecture 90.

Proof hygiene:
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms;
  uses only `[propext, Classical.choice, Quot.sound]`.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture90

open SimpleGraph Finset

section CycleAndLeafHelpers

private lemma walk_end_mem_support {V' : Type*} {H : SimpleGraph V'} {a b : V'}
    (p : H.Walk a b) : b ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ q ih => simp [ih]

/-- Any graph whose vertices admit a boolean predicate `isLeaf` such that every edge has at least
one `isLeaf` endpoint and every `isLeaf` vertex has degree at most `1` is acyclic. -/
lemma isAcyclic_of_leaf_cover {V' : Type*} (H : SimpleGraph V') (isLeaf : V' → Bool)
    (hedge : ∀ a b : V', H.Adj a b → isLeaf a = true ∨ isLeaf b = true)
    (hdeg1 : ∀ x a b : V', isLeaf x = true → H.Adj x a → H.Adj x b → a = b) :
    H.IsAcyclic := by
  intro u c hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  match c with
  | .nil => simp at h3
  | .cons (v := _) h1 .nil => exact H.ne_of_adj h1 rfl
  | .cons (v := _) _ (.cons (v := _) _ .nil) => simp at h3
  | .cons (v := y) h1 (.cons (v := z) h2 (.cons (v := w) h3' p3)) =>
    have hp : (Walk.cons h2 (Walk.cons h3' p3)).IsPath :=
      ((Walk.cons_isCycle_iff _ h1).mp hc).1
    have hy_not : y ∉ (Walk.cons h3' p3).support :=
      ((Walk.cons_isPath_iff _ _).mp hp).2
    have hz_not : z ∉ p3.support :=
      ((Walk.cons_isPath_iff _ _).mp ((Walk.cons_isPath_iff _ _).mp hp).1).2
    have hu_in_p3 : u ∈ p3.support := walk_end_mem_support p3
    cases hy : isLeaf y
    · have hz : isLeaf z = true := (hedge y z h2).resolve_left (by simp [hy])
      have hyw : y = w := hdeg1 z y w hz h2.symm h3'
      have hw_in : w ∈ (Walk.cons h3' p3).support := by simp
      exact hy_not (hyw ▸ hw_in)
    · have huz : u = z := hdeg1 y u z hy h1.symm h2
      exact hz_not (huz ▸ hu_in_p3)

/-- An acyclic graph contains no triangle (`3`-cycle). -/
lemma not_triangle_of_isAcyclic {V' : Type*} {H : SimpleGraph V'} (hA : H.IsAcyclic)
    {a b c : V'} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hne_bc : b ≠ c := H.ne_of_adj hbc
  have hne_ca : c ≠ a := H.ne_of_adj hca
  let p : H.Walk b a := Walk.cons hbc (Walk.cons hca Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp [hne_ca]
    · simp [hne_bc, hne_ab.symm]
  have hedge : s(a, b) ∉ p.edges := by
    intro hmem
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨hab', _⟩ | ⟨hac', _⟩
      · exact hne_ab hab'
      · exact hne_ca.symm hac'
    · rcases Sym2.eq_iff.mp h2 with ⟨hac', _⟩ | ⟨_, hbc'⟩
      · exact hne_ca.symm hac'
      · exact hne_bc hbc'
  exact hA (Walk.cons hab p) ((Walk.cons_isCycle_iff p hab).mpr ⟨hp, hedge⟩)

/-- An acyclic graph contains no `4`-cycle. -/
lemma not_four_cycle_of_isAcyclic {V' : Type*} {H : SimpleGraph V'} (hA : H.IsAcyclic)
    {a b c d : V'} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hne_bc : b ≠ c := H.ne_of_adj hbc
  have hne_cd : c ≠ d := H.ne_of_adj hcd
  have hne_da : d ≠ a := H.ne_of_adj hda
  let p : H.Walk b a := Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩, ?_⟩
    · simp [hne_da]
    · simp [hne_cd, hac.symm]
    · simp [hne_bc, hbd, hne_ab.symm]
  have hedge : s(a, b) ∉ p.edges := by
    intro hmem
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨hab', _⟩ | ⟨hac', _⟩
      · exact hne_ab hab'
      · exact hac hac'
    · rcases Sym2.eq_iff.mp h2 with ⟨hac', _⟩ | ⟨had', _⟩
      · exact hac hac'
      · exact hne_da.symm had'
    · rcases Sym2.eq_iff.mp h3 with ⟨had', _⟩ | ⟨_, hbd'⟩
      · exact hne_da.symm had'
      · exact hbd hbd'
  exact hA (Walk.cons hab p) ((Walk.cons_isCycle_iff p hab).mpr ⟨hp, hedge⟩)

end CycleAndLeafHelpers

section UniversalStructuralTheory

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

omit [DecidableEq α] in
lemma card_le_largestInducedForestSize {s : Finset α} (hs : (G.induce (s : Set α)).IsAcyclic) :
    s.card ≤ G.largestInducedForestSize :=
  le_csSup ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨s, hs, rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma isAcyclic_induce_of_indep {X : Finset α} (hX : ∀ u ∈ X, ∀ w ∈ X, ¬ G.Adj u w) :
    (G.induce (X : Set α)).IsAcyclic := by
  have hbot : G.induce (X : Set α) = ⊥ := by
    ext ⟨u, hu⟩ ⟨w, hw⟩
    simp only [induce_adj, bot_adj, iff_false]
    exact hX u hu w hw
  rw [hbot]
  exact isAcyclic_bot

open scoped Classical in
/-- Universal structural theorem: every induced bipartite subgraph splits into two independent
color classes, and every independent set induces an edgeless (hence acyclic) forest, so
`G.largestInducedBipartiteSubgraphSize <= 2 * G.largestInducedForestSize` for all finite graphs `G`. -/
theorem largestInducedBipartiteSubgraphSize_le_two_mul_largestInducedForestSize :
    G.largestInducedBipartiteSubgraphSize ≤ 2 * G.largestInducedForestSize := by
  apply csSup_le
  · exact ⟨0, ∅, ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by intro ⟨_, h⟩; simp at h)⟩, rfl⟩
  · rintro n ⟨s, hs, rfl⟩
    rcases hs with ⟨c⟩
    let X := s.filter (fun u => ∃ hu : u ∈ s, c ⟨u, hu⟩ = 0)
    let Y := s.filter (fun u => ∃ hu : u ∈ s, c ⟨u, hu⟩ = 1)
    have hX : ∀ u ∈ X, ∀ w ∈ X, ¬ G.Adj u w := by
      intro u hu w hw hadj
      rcases (Finset.mem_filter.mp hu).2 with ⟨hu', hcu⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨hw', hcw⟩
      exact c.valid (show (G.induce (s : Set α)).Adj ⟨u, hu'⟩ ⟨w, hw'⟩ from hadj)
        (hcu.trans hcw.symm)
    have hY : ∀ u ∈ Y, ∀ w ∈ Y, ¬ G.Adj u w := by
      intro u hu w hw hadj
      rcases (Finset.mem_filter.mp hu).2 with ⟨hu', hcu⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨hw', hcw⟩
      exact c.valid (show (G.induce (s : Set α)).Adj ⟨u, hu'⟩ ⟨w, hw'⟩ from hadj)
        (hcu.trans hcw.symm)
    have hcov : s ⊆ X ∪ Y := by
      intro u hu
      rw [Finset.mem_union]
      match h : c ⟨u, hu⟩ with
      | ⟨0, _⟩ => left; exact Finset.mem_filter.mpr ⟨hu, hu, h⟩
      | ⟨1, _⟩ => right; exact Finset.mem_filter.mpr ⟨hu, hu, h⟩
    have hcard : s.card ≤ X.card + Y.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le X Y)
    have hXf : X.card ≤ G.largestInducedForestSize :=
      card_le_largestInducedForestSize G (isAcyclic_induce_of_indep G hX)
    have hYf : Y.card ≤ G.largestInducedForestSize :=
      card_le_largestInducedForestSize G (isAcyclic_induce_of_indep G hY)
    omega

/-- Real-cast form of `largestInducedBipartiteSubgraphSize_le_two_mul_largestInducedForestSize`:
`G.b <= 2 * G.largestInducedForestSize`. -/
theorem b_le_two_mul_largestInducedForestSize :
    G.b ≤ 2 * (G.largestInducedForestSize : ℝ) := by
  unfold SimpleGraph.b
  exact_mod_cast largestInducedBipartiteSubgraphSize_le_two_mul_largestInducedForestSize G

/-- Universal `lamAvg >= 2` satisfaction theorem: every finite simple graph `G` with
`2 <= (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α` unconditionally satisfies the
WOWII Conjecture 90 inequality (so any counterexample necessarily has `lamAvg < 2`). -/
theorem conjecture90_holds_of_two_le_lamAvg
    (hlam : 2 ≤ (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α) :
    let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
    G.b ≤ G.largestInducedForestSize * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := by
  intro lamAvg
  change 2 ≤ lamAvg at hlam
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ lamAvg := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam
  have hfloor : (4 : ℤ) ≤ ⌊(2 : ℝ) ^ lamAvg⌋ := Int.le_floor.mpr (by push_cast; exact hpow)
  have hfloorR : (4 : ℝ) ≤ (⌊(2 : ℝ) ^ lamAvg⌋ : ℝ) := by exact_mod_cast hfloor
  have hf : (0 : ℝ) ≤ (G.largestInducedForestSize : ℝ) := Nat.cast_nonneg _
  have hb : G.b ≤ 2 * (G.largestInducedForestSize : ℝ) :=
    b_le_two_mul_largestInducedForestSize G
  nlinarith

end UniversalStructuralTheory

section NineVertexCounterexample

/-- Directed upper-triangular edge list of the 9-vertex, 16-edge counterexample `G9`:
`0-3, 0-4, 0-7, 0-8, 1-5, 1-6, 1-8, 2-5, 2-6, 3-4, 3-7, 3-8, 4-7, 4-8, 5-8, 7-8`. -/
def g9DirEdge (u v : Fin 9) : Bool :=
  (u == 0 && (v == 3 || v == 4 || v == 7 || v == 8)) ||
  (u == 1 && (v == 5 || v == 6 || v == 8)) ||
  (u == 2 && (v == 5 || v == 6)) ||
  (u == 3 && (v == 4 || v == 7 || v == 8)) ||
  (u == 4 && (v == 7 || v == 8)) ||
  (u == 5 && v == 8) ||
  (u == 7 && v == 8)

/-- Symmetric adjacency relation of `G9` on `Fin 9`. -/
def g9Adj (u v : Fin 9) : Prop :=
  (g9DirEdge u v || g9DirEdge v u) = true

instance instDecidableG9Adj : DecidableRel g9Adj := by
  intro u v
  unfold g9Adj
  infer_instance

/-- The 9-vertex, 16-edge connected counterexample `G9` to WOWII Conjecture 90. -/
def G9 : SimpleGraph (Fin 9) where
  Adj := g9Adj
  symm := ⟨fun u v h => by
    unfold g9Adj at h ⊢
    rwa [Bool.or_comm]⟩
  loopless := ⟨by decide⟩

instance instDecidableRelG9 : DecidableRel G9.Adj := instDecidableG9Adj

/-- `G9` is connected (`G9.Connected`). -/
theorem G9_connected : G9.Connected := by
  refine ⟨fun u w => ?_⟩
  have hreach : ∀ x : Fin 9, G9.Reachable x 8 := by
    intro x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
      revert x; decide
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show G9.Adj 0 8 by decide).reachable
    · exact (show G9.Adj 1 8 by decide).reachable
    · exact ((show G9.Adj 2 5 by decide).reachable).trans ((show G9.Adj 5 8 by decide).reachable)
    · exact (show G9.Adj 3 8 by decide).reachable
    · exact (show G9.Adj 4 8 by decide).reachable
    · exact (show G9.Adj 5 8 by decide).reachable
    · exact ((show G9.Adj 6 1 by decide).reachable).trans ((show G9.Adj 1 8 by decide).reachable)
    · exact (show G9.Adj 7 8 by decide).reachable
    · exact Reachable.refl 8
  exact (hreach u).trans (hreach w).symm

/-- `K = {0, 3, 4, 7, 8}` is a 5-clique in `G9`. -/
private lemma g9_K_clique {x y : Fin 9}
    (hx : x ∈ ({0, 3, 4, 7, 8} : Finset (Fin 9)))
    (hy : y ∈ ({0, 3, 4, 7, 8} : Finset (Fin 9)))
    (hne : x ≠ y) : G9.Adj x y := by
  have hall : ∀ a ∈ ({0, 3, 4, 7, 8} : Finset (Fin 9)),
      ∀ b ∈ ({0, 3, 4, 7, 8} : Finset (Fin 9)), a ≠ b → G9.Adj a b := by decide
  exact hall x hx y hy hne

/-- Disjoint decomposition `S.card = (S ∩ {0,3,4,7,8}).card + (S ∩ {1,2,5,6}).card` on `Fin 9`. -/
private lemma g9_card_split (S : Finset (Fin 9)) :
    S.card = (S ∩ ({0, 3, 4, 7, 8} : Finset (Fin 9))).card +
      (S ∩ ({1, 2, 5, 6} : Finset (Fin 9))).card := by
  let K : Finset (Fin 9) := {0, 3, 4, 7, 8}
  let Q : Finset (Fin 9) := {1, 2, 5, 6}
  have hdisj : Disjoint (S ∩ K) (S ∩ Q) :=
    Disjoint.mono inf_le_right inf_le_right (by decide : Disjoint K Q)
  have hxKQ_all : ∀ x : Fin 9, x ∈ K ∨ x ∈ Q := by decide
  have hunion : S = (S ∩ K) ∪ (S ∩ Q) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases hxKQ_all x with hK | hQ
      · exact Or.inl ⟨hx, hK⟩
      · exact Or.inr ⟨hx, hQ⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

/-- `{0, 1, 2, 3, 5, 6}` induces a 6-vertex bipartite subgraph (`{0, 1, 2}` vs `{3, 5, 6}`),
and no induced bipartite subgraph can take more than `2` vertices from the 5-clique `{0,3,4,7,8}`,
so `G9.largestInducedBipartiteSubgraphSize = 6`. -/
theorem G9_largestInducedBipartiteSubgraphSize :
    G9.largestInducedBipartiteSubgraphSize = 6 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ∅, ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by intro ⟨_, h⟩; simp at h)⟩, rfl⟩
    · rintro n ⟨S, hS, rfl⟩
      rcases hS with ⟨c⟩
      let K : Finset (Fin 9) := {0, 3, 4, 7, 8}
      let Q : Finset (Fin 9) := {1, 2, 5, 6}
      have hsplit : S.card = (S ∩ K).card + (S ∩ Q).card := g9_card_split S
      have hQ_le : (S ∩ Q).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide : Q.card ≤ 4)
      have hK_le : (S ∩ K).card ≤ 2 := by
        let K0 : Finset (Fin 9) :=
          (S ∩ K).filter (fun u => if hu : u ∈ S then c ⟨u, hu⟩ = 0 else False)
        let K1 : Finset (Fin 9) :=
          (S ∩ K).filter (fun u => if hu : u ∈ S then c ⟨u, hu⟩ = 1 else False)
        have hcov : S ∩ K ⊆ K0 ∪ K1 := by
          intro u hu
          have huS : u ∈ S := (Finset.mem_inter.mp hu).1
          rw [Finset.mem_union]
          match hc : c ⟨u, huS⟩ with
          | ⟨0, _⟩ =>
            left
            refine Finset.mem_filter.mpr ⟨hu, ?_⟩
            simp [huS, hc]
          | ⟨1, _⟩ =>
            right
            refine Finset.mem_filter.mpr ⟨hu, ?_⟩
            simp [huS, hc]
        have hK0 : K0.card ≤ 1 := by
          by_contra hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K0.card)
          have haSK := (Finset.mem_filter.mp ha).1
          have hbSK := (Finset.mem_filter.mp hb).1
          have haS := (Finset.mem_inter.mp haSK).1
          have hbS := (Finset.mem_inter.mp hbSK).1
          have hca : c ⟨a, haS⟩ = 0 := by
            have h := (Finset.mem_filter.mp ha).2
            simpa [haS] using h
          have hcb : c ⟨b, hbS⟩ = 0 := by
            have h := (Finset.mem_filter.mp hb).2
            simpa [hbS] using h
          have hadj : G9.Adj a b :=
            g9_K_clique (Finset.mem_inter.mp haSK).2 (Finset.mem_inter.mp hbSK).2 hab
          exact c.valid (show (G9.induce (S : Set (Fin 9))).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hadj)
            (hca.trans hcb.symm)
        have hK1 : K1.card ≤ 1 := by
          by_contra hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K1.card)
          have haSK := (Finset.mem_filter.mp ha).1
          have hbSK := (Finset.mem_filter.mp hb).1
          have haS := (Finset.mem_inter.mp haSK).1
          have hbS := (Finset.mem_inter.mp hbSK).1
          have hca : c ⟨a, haS⟩ = 1 := by
            have h := (Finset.mem_filter.mp ha).2
            simpa [haS] using h
          have hcb : c ⟨b, hbS⟩ = 1 := by
            have h := (Finset.mem_filter.mp hb).2
            simpa [hbS] using h
          have hadj : G9.Adj a b :=
            g9_K_clique (Finset.mem_inter.mp haSK).2 (Finset.mem_inter.mp hbSK).2 hab
          exact c.valid (show (G9.induce (S : Set (Fin 9))).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hadj)
            (hca.trans hcb.symm)
        have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le K0 K1)
        omega
      omega
  · let B6 : Finset (Fin 9) := {0, 1, 2, 3, 5, 6}
    have hcard : B6.card = 6 := by decide
    let col : Fin 9 → Fin 2 := fun v => if v = 0 ∨ v = 1 ∨ v = 2 then 0 else 1
    have hcol : ∀ u ∈ B6, ∀ w ∈ B6, G9.Adj u w → col u ≠ col w := by decide
    have hbip : (G9.induce (B6 : Set (Fin 9))).IsBipartite :=
      ⟨SimpleGraph.Coloring.mk (fun x => col x.1) (fun {a b} hadj => hcol a.1 a.2 b.1 b.2 hadj)⟩
    exact le_csSup ⟨9, fun _ ⟨t, _, ht⟩ => ht ▸ (t.card_le_univ.trans (by simp))⟩ ⟨B6, hbip, hcard⟩

theorem G9_b : G9.b = 6 := by
  unfold SimpleGraph.b
  rw [G9_largestInducedBipartiteSubgraphSize]
  norm_num

private lemma G9_no_tri {S : Finset (Fin 9)} (hA : (G9.induce (S : Set (Fin 9))).IsAcyclic)
    {a b c : Fin 9} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G9.Adj a b) (hbc : G9.Adj b c) (hca : G9.Adj c a) : False :=
  not_triangle_of_isAcyclic hA
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hbc hca

private lemma G9_no_c4 {S : Finset (Fin 9)} (hA : (G9.induce (S : Set (Fin 9))).IsAcyclic)
    {a b c d : Fin 9} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : G9.Adj a b) (hbc : G9.Adj b c) (hcd : G9.Adj c d) (hda : G9.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False :=
  not_four_cycle_of_isAcyclic hA
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (d := ⟨d, hd⟩)
    hab hbc hcd hda (fun h => hac (congrArg Subtype.val h)) (fun h => hbd (congrArg Subtype.val h))

/-- Every induced forest in `G9` takes at most `2` vertices from the 5-clique `{0,3,4,7,8}` and at
most `3` vertices from the 4-cycle `{1,2,5,6}` (`1-5-2-6-1`), while `{0, 1, 2, 3, 5}` induces a
5-vertex forest (`{0-3}` plus `{1-5-2}`), so `G9.largestInducedForestSize = 5`. -/
theorem G9_largestInducedForestSize : G9.largestInducedForestSize = 5 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ∅, fun {v} => False.elim (Finset.notMem_empty v.1 v.2), rfl⟩
    · rintro n ⟨S, hA, rfl⟩
      let K : Finset (Fin 9) := {0, 3, 4, 7, 8}
      let Q : Finset (Fin 9) := {1, 2, 5, 6}
      have hsplit : S.card = (S ∩ K).card + (S ∩ Q).card := g9_card_split S
      have hK_le : (S ∩ K).card ≤ 2 := by
        by_contra hgt
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ K).card)
        have herase : 1 < ((S ∩ K).erase a).card := by
          have := Finset.card_erase_add_one ha
          omega
        obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp herase
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hca : c ≠ a := (Finset.mem_erase.mp hc).1
        have hb' := (Finset.mem_erase.mp hb).2
        have hc' := (Finset.mem_erase.mp hc).2
        have haS := (Finset.mem_inter.mp ha).1
        have hbS := (Finset.mem_inter.mp hb').1
        have hcS := (Finset.mem_inter.mp hc').1
        have haK := (Finset.mem_inter.mp ha).2
        have hbK := (Finset.mem_inter.mp hb').2
        have hcK := (Finset.mem_inter.mp hc').2
        exact G9_no_tri hA haS hbS hcS
          (g9_K_clique haK hbK hba.symm)
          (g9_K_clique hbK hcK hbc)
          (g9_K_clique hcK haK hca)
      have hQ_le : (S ∩ Q).card ≤ 3 := by
        by_contra hgt
        have hQeq : S ∩ Q = Q :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
            have : Q.card = 4 := by decide
            omega)
        have h1S : (1 : Fin 9) ∈ S := (Finset.mem_inter.mp (hQeq ▸ (by decide : (1 : Fin 9) ∈ Q))).1
        have h2S : (2 : Fin 9) ∈ S := (Finset.mem_inter.mp (hQeq ▸ (by decide : (2 : Fin 9) ∈ Q))).1
        have h5S : (5 : Fin 9) ∈ S := (Finset.mem_inter.mp (hQeq ▸ (by decide : (5 : Fin 9) ∈ Q))).1
        have h6S : (6 : Fin 9) ∈ S := (Finset.mem_inter.mp (hQeq ▸ (by decide : (6 : Fin 9) ∈ Q))).1
        exact G9_no_c4 hA h1S h5S h2S h6S
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      omega
  · let F5 : Finset (Fin 9) := {0, 1, 2, 3, 5}
    have hcard : F5.card = 5 := by decide
    let isLeaf9 : Fin 9 → Bool := fun v => v == 1 || v == 2 || v == 3
    have hedge9 : ∀ a ∈ F5, ∀ b ∈ F5, G9.Adj a b → isLeaf9 a = true ∨ isLeaf9 b = true := by
      decide
    have hdeg9 : ∀ x ∈ F5, ∀ a ∈ F5, ∀ b ∈ F5,
        isLeaf9 x = true → G9.Adj x a → G9.Adj x b → a = b := by
      decide
    have hAcyc : (G9.induce (F5 : Set (Fin 9))).IsAcyclic :=
      isAcyclic_of_leaf_cover (G9.induce (F5 : Set (Fin 9))) (fun x => isLeaf9 x.1)
        (fun a b hab => hedge9 a.1 a.2 b.1 b.2 hab)
        (fun x a b hx hxa hxb => Subtype.ext (hdeg9 x.1 x.2 a.1 a.2 b.1 b.2 hx hxa hxb))
    rw [← hcard]
    exact card_le_largestInducedForestSize G9 hAcyc

private lemma g9_indepNeighborsCard_le_one (v : Fin 9) (C1 : Finset (Fin 9))
    (hcov : ∀ x : Fin 9, G9.Adj v x → x ∈ C1)
    (hcliq : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → G9.Adj x y) :
    indepNeighborsCard G9 v ≤ 1 := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, rfl⟩⟩
  · rintro n ⟨T, hT⟩
    rw [← hT.card_eq]
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hne_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hadj : G9.Adj a.1 b.1 := hcliq a.1 (hcov a.1 a.2) b.1 (hcov b.1 b.2) hne_val
    exact hT.isIndepSet ha hb hab hadj

private lemma g9_indepNeighborsCard_le_two (v : Fin 9) (C1 C2 : Finset (Fin 9))
    (hcov : ∀ x : Fin 9, G9.Adj v x → x ∈ C1 ∨ x ∈ C2)
    (hcliq1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → G9.Adj x y)
    (hcliq2 : ∀ x ∈ C2, ∀ y ∈ C2, x ≠ y → G9.Adj x y) :
    indepNeighborsCard G9 v ≤ 2 := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, rfl⟩⟩
  · rintro n ⟨T, hT⟩
    rw [← hT.card_eq]
    let emb : G9.neighborSet v ↪ Fin 9 := ⟨Subtype.val, Subtype.val_injective⟩
    let I : Finset (Fin 9) := T.map emb
    have hI_card : I.card = T.card := Finset.card_map emb
    have hI_indep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G9.Adj x y := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hT.isIndepSet ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
    have hI_sub : I ⊆ (I ∩ C1) ∪ (I ∩ C2) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
      rcases hcov a.1 a.2 with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    have h1 : (I ∩ C1).card ≤ 1 := by
      by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (I ∩ C1).card)
      exact hI_indep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy
        (hcliq1 x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy)
    have h2 : (I ∩ C2).card ≤ 1 := by
      by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (I ∩ C2).card)
      exact hI_indep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy
        (hcliq2 x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy)
    have hle := (Finset.card_le_card hI_sub).trans (Finset.card_union_le _ _)
    omega

private lemma g9_indepNeighborsCard_ge_one (v w : Fin 9) (hw : G9.Adj v w) :
    1 ≤ indepNeighborsCard G9 v := by
  unfold indepNeighborsCard
  let u : G9.neighborSet v := ⟨w, hw⟩
  let S : Finset (G9.neighborSet v) := {u}
  have hScard : S.card = 1 := Finset.card_singleton u
  have hSindep : (G9.induce (G9.neighborSet v)).IsIndepSet (S : Set (G9.neighborSet v)) := by
    intro a ha b hb hne
    simp only [S, Finset.mem_coe, Finset.mem_singleton] at ha hb
    exact False.elim (hne (ha.trans hb.symm))
  rw [← hScard]
  exact hSindep.card_le_indepNum

private lemma g9_indepNeighborsCard_ge_two (v w1 w2 : Fin 9)
    (h1 : G9.Adj v w1) (h2 : G9.Adj v w2) (hne : w1 ≠ w2) (hnadj : ¬ G9.Adj w1 w2) :
    2 ≤ indepNeighborsCard G9 v := by
  unfold indepNeighborsCard
  let u1 : G9.neighborSet v := ⟨w1, h1⟩
  let u2 : G9.neighborSet v := ⟨w2, h2⟩
  have hu12 : u1 ≠ u2 := fun h => hne (congrArg Subtype.val h)
  let S : Finset (G9.neighborSet v) := {u1, u2}
  have hScard : S.card = 2 := Finset.card_pair hu12
  have hSindep : (G9.induce (G9.neighborSet v)).IsIndepSet (S : Set (G9.neighborSet v)) := by
    intro a ha b hb hab hadj
    change G9.Adj a.1 b.1 at hadj
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hnadj hadj
    · exact hnadj hadj.symm
    · exact hab rfl
  rw [← hScard]
  exact hSindep.card_le_indepNum

lemma G9_indepNeighborsCard_0 : indepNeighborsCard G9 0 = 1 :=
  le_antisymm (g9_indepNeighborsCard_le_one 0 {3, 4, 7, 8} (by decide) (by decide))
    (g9_indepNeighborsCard_ge_one 0 8 (by decide))

lemma G9_indepNeighborsCard_1 : indepNeighborsCard G9 1 = 2 :=
  le_antisymm (g9_indepNeighborsCard_le_two 1 {5, 8} {6} (by decide) (by decide) (by decide))
    (g9_indepNeighborsCard_ge_two 1 6 8 (by decide) (by decide) (by decide) (by decide))

lemma G9_indepNeighborsCard_2 : indepNeighborsCard G9 2 = 2 :=
  le_antisymm (g9_indepNeighborsCard_le_two 2 {5} {6} (by decide) (by decide) (by decide))
    (g9_indepNeighborsCard_ge_two 2 5 6 (by decide) (by decide) (by decide) (by decide))

lemma G9_indepNeighborsCard_3 : indepNeighborsCard G9 3 = 1 :=
  le_antisymm (g9_indepNeighborsCard_le_one 3 {0, 4, 7, 8} (by decide) (by decide))
    (g9_indepNeighborsCard_ge_one 3 8 (by decide))

lemma G9_indepNeighborsCard_4 : indepNeighborsCard G9 4 = 1 :=
  le_antisymm (g9_indepNeighborsCard_le_one 4 {0, 3, 7, 8} (by decide) (by decide))
    (g9_indepNeighborsCard_ge_one 4 8 (by decide))

lemma G9_indepNeighborsCard_5 : indepNeighborsCard G9 5 = 2 :=
  le_antisymm (g9_indepNeighborsCard_le_two 5 {1, 8} {2} (by decide) (by decide) (by decide))
    (g9_indepNeighborsCard_ge_two 5 2 8 (by decide) (by decide) (by decide) (by decide))

lemma G9_indepNeighborsCard_6 : indepNeighborsCard G9 6 = 2 :=
  le_antisymm (g9_indepNeighborsCard_le_two 6 {1} {2} (by decide) (by decide) (by decide))
    (g9_indepNeighborsCard_ge_two 6 1 2 (by decide) (by decide) (by decide) (by decide))

lemma G9_indepNeighborsCard_7 : indepNeighborsCard G9 7 = 1 :=
  le_antisymm (g9_indepNeighborsCard_le_one 7 {0, 3, 4, 8} (by decide) (by decide))
    (g9_indepNeighborsCard_ge_one 7 8 (by decide))

lemma G9_indepNeighborsCard_8 : indepNeighborsCard G9 8 = 2 :=
  le_antisymm (g9_indepNeighborsCard_le_two 8 {0, 3, 4, 7} {1, 5} (by decide) (by decide) (by decide))
    (g9_indepNeighborsCard_ge_two 8 5 7 (by decide) (by decide) (by decide) (by decide))

/-- The sum of neighborhood independence numbers over all 9 vertices of `G9` equals `14`. -/
theorem G9_sum_indepNeighborsCard :
    ∑ v : Fin 9, indepNeighborsCard G9 v = 14 := by
  have huniv : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv]
  simp [G9_indepNeighborsCard_0, G9_indepNeighborsCard_1, G9_indepNeighborsCard_2,
        G9_indepNeighborsCard_3, G9_indepNeighborsCard_4, G9_indepNeighborsCard_5,
        G9_indepNeighborsCard_6, G9_indepNeighborsCard_7, G9_indepNeighborsCard_8]

/-- Average neighborhood independence number of `G9`: `lamAvg(G9) = 14 / 9`. -/
theorem G9_lamAvg :
    (∑ v : Fin 9, (indepNeighborsCard G9 v : ℝ)) / Fintype.card (Fin 9) = (14 : ℝ) / 9 := by
  have hsum : (∑ v : Fin 9, (indepNeighborsCard G9 v : ℝ)) = 14 := by
    rw [← Nat.cast_sum, G9_sum_indepNeighborsCard]
    norm_num
  rw [hsum, Fintype.card_fin]
  norm_num

/-- Via `2 ^ 14 = 16384 < 19683 = 3 ^ 9` and `Real.rpow` monotonicity,
`floor((2 : ℝ) ^ (14 / 9)) = 2`. -/
theorem floor_two_rpow_fourteen_div_nine :
    ⌊(2 : ℝ) ^ ((14 : ℝ) / 9)⌋ = 2 := by
  rw [Int.floor_eq_iff]
  constructor
  · have h1 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((14 : ℝ) / 9) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    push_cast
    linarith
  · have hlt9 : ((2 : ℝ) ^ ((14 : ℝ) / 9)) ^ ((9 : ℕ) : ℝ) < (3 : ℝ) ^ ((9 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : ((14 : ℝ) / 9) * ((9 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((14 : ℝ) / 9) :=
      Real.rpow_nonneg (by norm_num) _
    have hlt3 : (2 : ℝ) ^ ((14 : ℝ) / 9) < 3 :=
      (Real.rpow_lt_rpow_iff hnonneg (by norm_num) (by norm_num : (0 : ℝ) < ((9 : ℕ) : ℝ))).mp hlt9
    push_cast
    linarith

open scoped Classical in
/--
WOWII Conjecture 90 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture90.lean`,
upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`,
blob SHA `c1a2af7b04b5c6166e472f80c6ca02c03c9edb1f`):
Refuted by the 9-vertex, 16-edge connected witness `G9` (`b(G9) = 6`,
`largestInducedForestSize G9 = 5`, `lamAvg(G9) = 14 / 9`, `floor(2 ^ (14 / 9)) = 2`,
giving `6 <= 5 * 2 / 2 = 5`, contradiction).
-/
theorem conjecture90 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      G.b ≤ G.largestInducedForestSize * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := by
  intro h
  have hnt : Nontrivial (Fin 9) := ⟨0, 1, by decide⟩
  have h9 := @h (Fin 9) inferInstance inferInstance hnt G9 instDecidableRelG9 G9_connected
  dsimp only at h9
  rw [G9_lamAvg, floor_two_rpow_fourteen_div_nine, G9_b, G9_largestInducedForestSize] at h9
  norm_num at h9

end NineVertexCounterexample

end WrittenOnTheWallII.GraphConjecture90
