module

/-
What this file proves:
1. `WrittenOnTheWallII.GraphConjecture62.conjecture62` (Part a):
   Exact refutation of WOWII Conjecture 62 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture62.lean`,
   upstream SHA `1b2e5d2db14b6e6332b20492da538c3580872cf9`), proved via the exact upstream
   9-vertex connected witness `G9` on `Fin 9` (edges `03, 04, 06, 07, 15, 16, 17, 18, 25, 26, 27,
   28, 34, 36, 38, 47, 48`), establishing `G9.Connected`, `G9.dominationNumber = 3`,
   `Finset.univ.sup (fun v => indepNeighborsCard G9 v) = 4`, and `G9.largestInducedForestSize = 5`,
   so `(3 + 4 : ℤ) - 1 = 6 > 5`.
2. Universal Local-Star Forest Lower Bound (Part b):
   - `one_add_indepNeighborsCard_le_largestInducedForestSize`: For every finite simple graph `G`
     and every vertex `v`, `v` together with a maximum independent subset of `G.neighborSet v`
     induces an acyclic star subgraph, giving `1 + indepNeighborsCard G v <= G.largestInducedForestSize`.
   - `one_add_sup_indepNeighborsCard_le_largestInducedForestSize`: When `Nonempty α`,
     `1 + Finset.univ.sup (fun v => indepNeighborsCard G v) <= G.largestInducedForestSize`.
3. Universal `gamma(G) <= 2` Satisfaction Theorem (Part c):
   - `conjecture62_holds_of_dominationNumber_le_two`: For EVERY nonempty finite simple graph `G`
     with `G.dominationNumber <= 2` (even without assuming connectivity), Conjecture 62 holds
     unconditionally:
     `(G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 <= G.largestInducedForestSize`.
4. Universal Factor-2 Sharp Repair Theorem & Infinite Unbounded Violation Family (Part d):
   - `dominationNumber_le_indepNum`: `G.dominationNumber <= G.indepNum` for every finite simple graph `G`.
   - `indepNum_le_largestInducedForestSize`: `G.indepNum <= G.largestInducedForestSize` for every finite simple graph `G`.
   - `dominationNumber_add_sup_indepNeighbors_add_one_le_two_mul_largestInducedForestSize`:
     For every nonempty finite simple graph `G`,
     `G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) + 1 <= 2 * G.largestInducedForestSize`.
   - Infinite connected bipartite Walsh-Hadamard counterexample family `H k` on `Bool × (Fin k → Bool)`
     (`2 ^ (k + 1)` vertices): `(H k).Connected`, `k + 1 <= (H k).dominationNumber`,
     `2 ^ k <= Finset.univ.sup (fun v => indepNeighborsCard (H k) v)`, and
     `(H k).largestInducedForestSize <= 2 ^ k + 6`, proving unbounded linear additive violation
     `((H k).dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard (H k) v) : ℤ) - 1 - (H k).largestInducedForestSize >= (k : ℤ) - 6`
     (strictly violating Conjecture 62 for every `k >= 7`).

What this file does NOT prove:
- It does not classify all non-isomorphic counterexamples on 9 vertices or establish whether
  9 is the minimum vertex count among `gamma(G) = 3` counterexamples (though Part c proves no
  counterexample can ever have `gamma(G) <= 2`).
- Proof hygiene: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms; `#print axioms` uses
  only `[propext, Classical.choice, Quot.sound]`. On the finite 9-vertex witness `G9`, `decide`
  is used only on concrete `Fin 9` adjacency/equality checks and fixed `Finset (Fin 9)` membership
  facts (never over powersets or subtype `Fintype.card`); all universal theorems and the infinite
  family `H k` are proved structurally without `decide` search.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SimpleGraph

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

end Domination

section IndependenceAndInduced

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

end IndependenceAndInduced

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture62

open SimpleGraph Finset

/-! ### Cycle & Star Acyclicity Helpers -/

section CycleHelpers

private lemma walk_end_mem_support {V' : Type*} {H : SimpleGraph V'} {a b : V'}
    (p : H.Walk a b) : b ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ q ih => simp [ih]

/-- Any graph in which every edge is incident to a fixed center vertex `v0` is acyclic. -/
lemma isAcyclic_of_center {V' : Type*} (H : SimpleGraph V') (v0 : V')
    (hstar : ∀ a b : V', H.Adj a b → a = v0 ∨ b = v0) : H.IsAcyclic := by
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
    rcases hstar u y h1 with rfl | rfl
    · rcases hstar y z h2 with rfl | rfl
      · exact H.ne_of_adj h1 rfl
      · exact hz_not hu_in_p3
    · rcases hstar z w h3' with rfl | rfl
      · exact hy_not (by simp)
      · exact hy_not (by simp)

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

/-- An acyclic graph contains no `5`-cycle. -/
lemma not_five_cycle_of_isAcyclic {V' : Type*} {H : SimpleGraph V'} (hA : H.IsAcyclic)
    {a b c d e : V'} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hde : H.Adj d e) (hea : H.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hne_bc : b ≠ c := H.ne_of_adj hbc
  have hne_cd : c ≠ d := H.ne_of_adj hcd
  have hne_de : d ≠ e := H.ne_of_adj hde
  have hne_ea : e ≠ a := H.ne_of_adj hea
  let p : H.Walk b a :=
    Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil)))
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [hne_ea]
    · simp [hne_de, had.symm]
    · simp [hne_cd, hce, hac.symm]
    · simp [hne_bc, hbd, hbe, hne_ab.symm]
  have hedge : s(a, b) ∉ p.edges := by
    intro hmem
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · rcases Sym2.eq_iff.mp h1 with ⟨hab', _⟩ | ⟨hac', _⟩
      · exact hne_ab hab'
      · exact hac hac'
    · rcases Sym2.eq_iff.mp h2 with ⟨hac', _⟩ | ⟨had', _⟩
      · exact hac hac'
      · exact had had'
    · rcases Sym2.eq_iff.mp h3 with ⟨had', _⟩ | ⟨hae', _⟩
      · exact had had'
      · exact hne_ea.symm hae'
    · rcases Sym2.eq_iff.mp h4 with ⟨hae', _⟩ | ⟨_, hbe'⟩
      · exact hne_ea.symm hae'
      · exact hbe hbe'
  exact hA (Walk.cons hab p) ((Walk.cons_isCycle_iff p hab).mpr ⟨hp, hedge⟩)

end CycleHelpers

/-! ### Universal Structural Theory (Parts b, c, d) -/

section UniversalTheory

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)

omit [DecidableEq α] in
lemma card_le_largestInducedForestSize {s : Finset α} (hs : (G.induce s).IsAcyclic) :
    s.card ≤ G.largestInducedForestSize :=
  le_csSup ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨s, hs, rfl⟩

/-- **Part (b) — Universal Local-Star Induced Forest Lower Bound:**
For every finite simple graph `G` and every vertex `v`, `v` together with a maximum independent
set inside `G.neighborSet v` induces a star (hence acyclic) subgraph of order
`1 + indepNeighborsCard G v`. -/
theorem one_add_indepNeighborsCard_le_largestInducedForestSize (v : α) :
    1 + indepNeighborsCard G v ≤ G.largestInducedForestSize := by
  obtain ⟨T, hT⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  let emb : G.neighborSet v ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let I : Finset α := T.map emb
  have hI_card : I.card = indepNeighborsCard G v := by
    rw [Finset.card_map, hT.card_eq]
    rfl
  have hv_not : v ∉ I := by
    intro hvI
    rcases Finset.mem_map.mp hvI with ⟨⟨w, hw⟩, _, hwv⟩
    dsimp [emb] at hwv
    subst hwv
    exact G.loopless.irrefl w hw
  let S : Finset α := insert v I
  have hS_card : S.card = 1 + indepNeighborsCard G v := by
    rw [Finset.card_insert_of_notMem hv_not, hI_card, Nat.add_comm]
  have hAcyc : (G.induce (S : Set α)).IsAcyclic := by
    apply isAcyclic_of_center (G.induce (S : Set α)) ⟨v, Finset.mem_insert_self v I⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rcases Finset.mem_insert.mp ha with rfl | haI
    · left; rfl
    · rcases Finset.mem_insert.mp hb with rfl | hbI
      · right; rfl
      · exfalso
        rcases Finset.mem_map.mp haI with ⟨a', ha'T, rfl⟩
        rcases Finset.mem_map.mp hbI with ⟨b', hb'T, rfl⟩
        have hne' : a' ≠ b' := fun h => G.ne_of_adj hab (congrArg Subtype.val h)
        exact hT.isIndepSet ha'T hb'T hne' hab
  rw [← hS_card]
  exact card_le_largestInducedForestSize G hAcyc

/-- **Part (b) Corollary — Global `λ_max` Induced Forest Lower Bound:**
For every nonempty finite simple graph `G`,
`1 + Finset.univ.sup (fun v => indepNeighborsCard G v) <= G.largestInducedForestSize`. -/
theorem one_add_sup_indepNeighborsCard_le_largestInducedForestSize [Nonempty α] :
    1 + Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.largestInducedForestSize := by
  let v₀ : α := Classical.arbitrary α
  have hpos : 1 ≤ G.largestInducedForestSize := by
    have h0 := one_add_indepNeighborsCard_le_largestInducedForestSize G v₀
    omega
  have hsup : Finset.univ.sup (fun v => indepNeighborsCard G v) ≤
      G.largestInducedForestSize - 1 := by
    apply Finset.sup_le
    intro v _
    have hv := one_add_indepNeighborsCard_le_largestInducedForestSize G v
    omega
  omega

/-- **Part (c) — Universal `γ(G) <= 2` Satisfaction Theorem:**
Every nonempty finite simple graph `G` with `G.dominationNumber <= 2` (even if disconnected)
unconditionally satisfies WOWII Conjecture 62:
`(G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 <= G.largestInducedForestSize`. -/
theorem conjecture62_holds_of_dominationNumber_le_two [Nonempty α]
    (hdom : G.dominationNumber ≤ 2) :
    (G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 ≤
      G.largestInducedForestSize := by
  have hstar : 1 + Finset.univ.sup (fun v => indepNeighborsCard G v) ≤
      G.largestInducedForestSize :=
    one_add_sup_indepNeighborsCard_le_largestInducedForestSize G
  omega

omit [DecidableEq α] in
/-- **Part (d.1) — Universal Domination-Independence Bound:**
Every maximum independent set is maximal and hence dominating, so
`G.dominationNumber <= G.indepNum` for every finite simple graph `G`. -/
theorem dominationNumber_le_indepNum : G.dominationNumber ≤ G.indepNum := by
  obtain ⟨I, hM⟩ := G.maximumIndepSet_exists
  have hcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hM
  have hMax : Maximal G.IsIndepSet (I : Set α) := hM.isMaximalIndepSet
  have hDom : G.IsDominating (I : Set α) := by
    intro v
    by_cases hv : v ∈ (I : Set α)
    · exact Or.inl hv
    · right
      by_contra hno
      push Not at hno
      have hindep_ins : G.IsIndepSet (insert v (I : Set α)) := by
        intro x hx y hy hxy hadj
        rcases Set.mem_insert_iff.mp hx with rfl | hxI
        · rcases Set.mem_insert_iff.mp hy with rfl | hyI
          · exact hxy rfl
          · exact hno y hyI hadj
        · rcases Set.mem_insert_iff.mp hy with rfl | hyI
          · exact hno x hxI hadj.symm
          · exact hM.isIndepSet hxI hyI hxy hadj
      have hsub : insert v (I : Set α) ⊆ (I : Set α) :=
        (G.isMaximalIndepSet_iff.mp hMax).2 (insert v (I : Set α)) hindep_ins
          (Set.subset_insert v _)
      exact hv (hsub (Set.mem_insert v _))
  exact Nat.sInf_le ⟨I, ⟨hDom, hcard⟩⟩

omit [DecidableEq α] in
/-- **Part (d.2) — Universal Independence-Forest Bound:**
Every independent set induces an edgeless (hence acyclic) subgraph, so
`G.indepNum <= G.largestInducedForestSize` for every finite simple graph `G`. -/
theorem indepNum_le_largestInducedForestSize : G.indepNum ≤ G.largestInducedForestSize := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hbot : G.induce (I : Set α) = ⊥ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [induce_adj, bot_adj, iff_false]
    intro hadj
    exact hI.isIndepSet ha hb (G.ne_of_adj hadj) hadj
  have hAcyc : (G.induce (I : Set α)).IsAcyclic := by
    rw [hbot]
    exact isAcyclic_bot
  rw [← hI.card_eq]
  exact card_le_largestInducedForestSize G hAcyc

/-- **Part (d.3) — Universal Factor-2 Sharp Repair Theorem:**
For every nonempty finite simple graph `G`,
`G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) + 1 <= 2 * G.largestInducedForestSize`. -/
theorem dominationNumber_add_sup_indepNeighbors_add_one_le_two_mul_largestInducedForestSize
    [Nonempty α] :
    G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) + 1 ≤
      2 * G.largestInducedForestSize := by
  have h1 : G.dominationNumber ≤ G.indepNum := dominationNumber_le_indepNum G
  have h2 : G.indepNum ≤ G.largestInducedForestSize := indepNum_le_largestInducedForestSize G
  have h3 : 1 + Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.largestInducedForestSize :=
    one_add_sup_indepNeighborsCard_le_largestInducedForestSize G
  omega

end UniversalTheory

/-! ### Part (a): Upstream 9-Vertex Witness `G9` & Exact Refutation of Conjecture 62 -/

section UpstreamNineVertexWitness

/-- Unoriented edge list of the upstream 9-vertex counterexample:
`03, 04, 06, 07, 15, 16, 17, 18, 25, 26, 27, 28, 34, 36, 38, 47, 48`. -/
def g9DirEdge (u v : Fin 9) : Bool :=
  (u == 0 && (v == 3 || v == 4 || v == 6 || v == 7)) ||
  (u == 1 && (v == 5 || v == 6 || v == 7 || v == 8)) ||
  (u == 2 && (v == 5 || v == 6 || v == 7 || v == 8)) ||
  (u == 3 && (v == 4 || v == 6 || v == 8)) ||
  (u == 4 && (v == 7 || v == 8))

/-- Symmetric adjacency relation of `G9` on `Fin 9`. -/
def g9Adj (u v : Fin 9) : Prop :=
  (g9DirEdge u v || g9DirEdge v u) = true

instance instDecidableG9Adj : DecidableRel g9Adj := by
  intro u v
  unfold g9Adj
  infer_instance

/-- The upstream 9-vertex counterexample `G9` to WOWII Conjecture 62. -/
def G9 : SimpleGraph (Fin 9) where
  Adj := g9Adj
  symm := ⟨fun u v h => by
    unfold g9Adj at h ⊢
    rwa [Bool.or_comm]⟩
  loopless := ⟨fun u => by
    fin_cases u <;> decide⟩

instance instDecidableRelG9 : DecidableRel G9.Adj := instDecidableG9Adj

/-- Explicit neighbor finsets of `G9` (each of cardinality at most `4`), avoiding kernel
`Fintype.card` reduction over subtypes. -/
def g9NbrFinset : Fin 9 → Finset (Fin 9)
  | 0 => {3, 4, 6, 7}
  | 1 => {5, 6, 7, 8}
  | 2 => {5, 6, 7, 8}
  | 3 => {0, 4, 6, 8}
  | 4 => {0, 3, 7, 8}
  | 5 => {1, 2}
  | 6 => {0, 1, 2, 3}
  | 7 => {0, 1, 2, 4}
  | 8 => {1, 2, 3, 4}

private lemma g9_mem_nbrFinset (v w : Fin 9) (h : G9.Adj v w) : w ∈ g9NbrFinset v := by
  revert h
  fin_cases v <;> fin_cases w <;> decide

private lemma g9NbrFinset_card_le (v : Fin 9) : (g9NbrFinset v).card ≤ 4 := by
  fin_cases v <;> decide

private lemma g9_indepNeighborsCard_le_four (v : Fin 9) : indepNeighborsCard G9 v ≤ 4 := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, rfl⟩⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let emb : G9.neighborSet v ↪ Fin 9 := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : s.map emb ⊆ g9NbrFinset v := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨⟨x, hx⟩, _, rfl⟩
      exact g9_mem_nbrFinset v x hx
    have hcard : s.card ≤ (g9NbrFinset v).card := by
      rw [← Finset.card_map emb]
      exact Finset.card_le_card hsub
    exact hcard.trans (g9NbrFinset_card_le v)

/-- `G9` is connected (`G9.Connected`). -/
theorem G9_connected : G9.Connected := by
  refine ⟨fun u w => ?_⟩
  have hreach : ∀ x : Fin 9, G9.Reachable x 6 := by
    intro x
    fin_cases x
    · exact (show G9.Adj 0 6 by decide).reachable
    · exact (show G9.Adj 1 6 by decide).reachable
    · exact (show G9.Adj 2 6 by decide).reachable
    · exact (show G9.Adj 3 6 by decide).reachable
    · exact ((show G9.Adj 4 0 by decide).reachable).trans ((show G9.Adj 0 6 by decide).reachable)
    · exact ((show G9.Adj 5 1 by decide).reachable).trans ((show G9.Adj 1 6 by decide).reachable)
    · exact Reachable.refl 6
    · exact ((show G9.Adj 7 1 by decide).reachable).trans ((show G9.Adj 1 6 by decide).reachable)
    · exact ((show G9.Adj 8 1 by decide).reachable).trans ((show G9.Adj 1 6 by decide).reachable)
  exact (hreach u).trans (hreach w).symm

/-- `indepNeighborsCard G9 1 = 4`, witnessed by the 4-vertex independent neighborhood `{5, 6, 7, 8}`. -/
theorem G9_indepNeighborsCard_one : indepNeighborsCard G9 1 = 4 := by
  apply le_antisymm (g9_indepNeighborsCard_le_four 1)
  unfold indepNeighborsCard
  let v5 : G9.neighborSet 1 := ⟨5, by decide⟩
  let v6 : G9.neighborSet 1 := ⟨6, by decide⟩
  let v7 : G9.neighborSet 1 := ⟨7, by decide⟩
  let v8 : G9.neighborSet 1 := ⟨8, by decide⟩
  let S : Finset (G9.neighborSet 1) := {v5, v6, v7, v8}
  have hScard : S.card = 4 := by
    have h5 : v5 ∉ ({v6, v7, v8} : Finset (G9.neighborSet 1)) := by
      simp [v5, v6, v7, v8]
    have h6 : v6 ∉ ({v7, v8} : Finset (G9.neighborSet 1)) := by
      simp [v6, v7, v8]
    have h7 : v7 ∉ ({v8} : Finset (G9.neighborSet 1)) := by
      simp [v7, v8]
    dsimp [S]
    rw [Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6,
      Finset.card_insert_of_notMem h7, Finset.card_singleton]
  have hSindep : (G9.induce (G9.neighborSet 1)).IsIndepSet (S : Set (G9.neighborSet 1)) := by
    intro a ha b hb _ hadj
    change G9.Adj a.1 b.1 at hadj
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      exact absurd hadj (by decide)
  rw [← hScard]
  exact hSindep.card_le_indepNum

/-- `λ_max(G9) = 4`. -/
theorem G9_sup_indepNeighborsCard :
    Finset.univ.sup (fun v => indepNeighborsCard G9 v) = 4 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    exact g9_indepNeighborsCard_le_four v
  · have h1 : indepNeighborsCard G9 1 ≤ Finset.univ.sup (fun v => indepNeighborsCard G9 v) :=
      Finset.le_sup (f := fun v => indepNeighborsCard G9 v) (Finset.mem_univ (1 : Fin 9))
    rw [G9_indepNeighborsCard_one] at h1
    exact h1

private lemma G9_dom_mem_closed (D : Finset (Fin 9)) (hD : G9.IsDominating (D : Set (Fin 9)))
    (v : Fin 9) : ∃ w ∈ D, w = v ∨ G9.Adj v w := by
  rcases hD v with hv | ⟨w, hw, hadj⟩
  · exact ⟨v, hv, Or.inl rfl⟩
  · exact ⟨w, hw, Or.inr hadj⟩

/-- No set of at most `2` vertices dominates `G9`, and `{0, 1, 2}` dominates `G9`,
so `G9.dominationNumber = 3`. -/
theorem G9_dominationNumber : G9.dominationNumber = 3 := by
  apply le_antisymm
  · let D0 : Finset (Fin 9) := {0, 1, 2}
    have hcard : D0.card = 3 := by decide
    have hdom : G9.IsDominating (D0 : Set (Fin 9)) := by
      intro v
      fin_cases v
      · left; simp [D0]
      · left; simp [D0]
      · left; simp [D0]
      · right; exact ⟨0, by simp [D0], by decide⟩
      · right; exact ⟨0, by simp [D0], by decide⟩
      · right; exact ⟨1, by simp [D0], by decide⟩
      · right; exact ⟨0, by simp [D0], by decide⟩
      · right; exact ⟨0, by simp [D0], by decide⟩
      · right; exact ⟨1, by simp [D0], by decide⟩
    exact Nat.sInf_le ⟨D0, ⟨hdom, hcard⟩⟩
  · apply le_csInf
    · exact ⟨9, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), by simp⟩⟩
    · rintro n ⟨D, hD⟩
      rw [← hD.card_eq]
      by_contra hlt
      have hle2 : D.card ≤ 2 := by omega
      obtain ⟨a, haD, ha5⟩ := G9_dom_mem_closed D hD.isDominating 5
      have ha125 : a = 1 ∨ a = 2 ∨ a = 5 := by
        revert ha5; fin_cases a <;> decide
      have hcard_erase : (D.erase a).card ≤ 1 := by
        have := Finset.card_erase_add_one haD
        omega
      have hex_b : ∃ b : Fin 9, ∀ x ∈ D, x = a ∨ x = b := by
        rcases (D.erase a).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
        · refine ⟨a, fun x hx => Or.inl ?_⟩
          by_contra hxa
          have : x ∈ D.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
        · refine ⟨b, fun x hx => ?_⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr
              (Finset.card_le_one.mp hcard_erase x (Finset.mem_erase.mpr ⟨hxa, hx⟩) b hb)
      obtain ⟨b, hbD⟩ := hex_b
      have hcov : ∀ v : Fin 9, (a = v ∨ G9.Adj v a) ∨ (b = v ∨ G9.Adj v b) := by
        intro v
        obtain ⟨w, hwD, hwv⟩ := G9_dom_mem_closed D hD.isDominating v
        rcases hbD w hwD with rfl | rfl
        · exact Or.inl hwv
        · exact Or.inr hwv
      rcases ha125 with rfl | rfl | rfl
      · have h0 := hcov 0; have h2 := hcov 2; have h3 := hcov 3; have h4 := hcov 4
        revert h0 h2 h3 h4
        fin_cases b <;> decide
      · have h0 := hcov 0; have h1 := hcov 1; have h3 := hcov 3; have h4 := hcov 4
        revert h0 h1 h3 h4
        fin_cases b <;> decide
      · have h0 := hcov 0; have h3 := hcov 3; have h4 := hcov 4
        have h6 := hcov 6; have h7 := hcov 7; have h8 := hcov 8
        revert h0 h3 h4 h6 h7 h8
        fin_cases b <;> decide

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

private lemma G9_no_c5 {S : Finset (Fin 9)} (hA : (G9.induce (S : Set (Fin 9))).IsAcyclic)
    {a b c d e : Fin 9} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : G9.Adj a b) (hbc : G9.Adj b c) (hcd : G9.Adj c d) (hde : G9.Adj d e) (hea : G9.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False :=
  not_five_cycle_of_isAcyclic hA
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) (e := ⟨e, he⟩)
    hab hbc hcd hde hea
    (fun h => hac (congrArg Subtype.val h))
    (fun h => had (congrArg Subtype.val h))
    (fun h => hbd (congrArg Subtype.val h))
    (fun h => hbe (congrArg Subtype.val h))
    (fun h => hce (congrArg Subtype.val h))

/-- Every induced forest in `G9` has at most `5` vertices, and `{1, 5, 6, 7, 8}` has `5`
vertices, so `G9.largestInducedForestSize = 5`. -/
theorem G9_largestInducedForestSize : G9.largestInducedForestSize = 5 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ∅, fun {v} => False.elim (Finset.notMem_empty v.1 v.2), rfl⟩
    · rintro n ⟨S, hA, rfl⟩
      by_contra hgt
      have h6 : 6 ≤ S.card := by omega
      let A : Finset (Fin 9) := {1, 2}
      let B : Finset (Fin 9) := {5, 6, 7, 8}
      let C : Finset (Fin 9) := {0, 3, 4}
      have hpart : S.card = (S ∩ A).card + (S ∩ B).card + (S ∩ C).card := by
        have hdisjAB : Disjoint (S ∩ A) (S ∩ B) :=
          Disjoint.mono inf_le_right inf_le_right (by decide : Disjoint A B)
        have hdisjABC : Disjoint ((S ∩ A) ∪ (S ∩ B)) (S ∩ C) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono inf_le_right inf_le_right (by decide : Disjoint A C),
                 Disjoint.mono inf_le_right inf_le_right (by decide : Disjoint B C)⟩
        have hunion : S = ((S ∩ A) ∪ (S ∩ B)) ∪ (S ∩ C) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hx
            have hxABC : x ∈ A ∨ x ∈ B ∨ x ∈ C := by fin_cases x <;> decide
            rcases hxABC with hA' | hB' | hC'
            · exact Or.inl (Or.inl ⟨hx, hA'⟩)
            · exact Or.inl (Or.inr ⟨hx, hB'⟩)
            · exact Or.inr ⟨hx, hC'⟩
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        conv_lhs => rw [hunion]
        rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB]
      have hA_le : (S ∩ A).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide : A.card ≤ 2)
      have hB_le : (S ∩ B).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide : B.card ≤ 4)
      have hC_le : (S ∩ C).card ≤ 2 := by
        by_contra hC3
        have hCeq : S ∩ C = C :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
            have : C.card = 3 := by decide
            omega)
        have h0 : (0 : Fin 9) ∈ S := (Finset.mem_inter.mp (hCeq ▸ (by decide : (0 : Fin 9) ∈ C))).1
        have h3 : (3 : Fin 9) ∈ S := (Finset.mem_inter.mp (hCeq ▸ (by decide : (3 : Fin 9) ∈ C))).1
        have h4 : (4 : Fin 9) ∈ S := (Finset.mem_inter.mp (hCeq ▸ (by decide : (4 : Fin 9) ∈ C))).1
        exact G9_no_tri hA h0 h3 h4 (by decide) (by decide) (by decide)
      have hC_pair : (S ∩ C).card = 2 →
          ((0 : Fin 9) ∈ S ∧ (3 : Fin 9) ∈ S) ∨
          ((0 : Fin 9) ∈ S ∧ (4 : Fin 9) ∈ S) ∨
          ((3 : Fin 9) ∈ S ∧ (4 : Fin 9) ∈ S) := by
        intro hC2
        by_cases h0 : (0 : Fin 9) ∈ S
        · by_cases h3 : (3 : Fin 9) ∈ S
          · exact Or.inl ⟨h0, h3⟩
          · by_cases h4 : (4 : Fin 9) ∈ S
            · exact Or.inr (Or.inl ⟨h0, h4⟩)
            · have hsub : S ∩ C ⊆ {0} := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxS, hxC⟩
                have : x = 0 ∨ x = 3 ∨ x = 4 := by revert hxC; fin_cases x <;> decide
                rcases this with rfl | rfl | rfl
                · simp
                · exact (h3 hxS).elim
                · exact (h4 hxS).elim
              have := Finset.card_le_card hsub
              simp at this; omega
        · have hsub : S ∩ C ⊆ {3, 4} := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxS, hxC⟩
            have : x = 0 ∨ x = 3 ∨ x = 4 := by revert hxC; fin_cases x <;> decide
            rcases this with rfl | rfl | rfl
            · exact (h0 hxS).elim
            · simp
            · simp
          have hceq : S ∩ C = {3, 4} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hC2]; decide)
          have h3 : (3 : Fin 9) ∈ S := (Finset.mem_inter.mp (hceq ▸ (by decide : (3 : Fin 9) ∈ ({3, 4} : Finset (Fin 9))))).1
          have h4 : (4 : Fin 9) ∈ S := (Finset.mem_inter.mp (hceq ▸ (by decide : (4 : Fin 9) ∈ ({3, 4} : Finset (Fin 9))))).1
          exact Or.inr (Or.inr ⟨h3, h4⟩)
      have hA_cases : (S ∩ A).card = 0 ∨ (S ∩ A).card = 1 ∨ (S ∩ A).card = 2 := by omega
      rcases hA_cases with hA0 | hA1 | hA2
      · have hB4 : (S ∩ B).card = 4 := by omega
        have hC2 : (S ∩ C).card = 2 := by omega
        have hBeq : S ∩ B = B :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hB4]; decide)
        have h6S : (6 : Fin 9) ∈ S := (Finset.mem_inter.mp (hBeq ▸ (by decide : (6 : Fin 9) ∈ B))).1
        have h7S : (7 : Fin 9) ∈ S := (Finset.mem_inter.mp (hBeq ▸ (by decide : (7 : Fin 9) ∈ B))).1
        have h8S : (8 : Fin 9) ∈ S := (Finset.mem_inter.mp (hBeq ▸ (by decide : (8 : Fin 9) ∈ B))).1
        rcases hC_pair hC2 with ⟨h0S, h3S⟩ | ⟨h0S, h4S⟩ | ⟨h3S, h4S⟩
        · exact G9_no_tri hA h0S h3S h6S (by decide) (by decide) (by decide)
        · exact G9_no_tri hA h0S h4S h7S (by decide) (by decide) (by decide)
        · exact G9_no_tri hA h3S h4S h8S (by decide) (by decide) (by decide)
      · obtain ⟨a, haSA⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ A).card)
        have haS : a ∈ S := (Finset.mem_inter.mp haSA).1
        have ha12 : a = 1 ∨ a = 2 := by
          have haA := (Finset.mem_inter.mp haSA).2
          revert haA; fin_cases a <;> decide
        have ha_adj6 : G9.Adj a 6 := by rcases ha12 with rfl | rfl <;> decide
        have ha_adj7 : G9.Adj a 7 := by rcases ha12 with rfl | rfl <;> decide
        have ha_adj8 : G9.Adj a 8 := by rcases ha12 with rfl | rfl <;> decide
        have ha_ne0 : a ≠ 0 := by rcases ha12 with rfl | rfl <;> decide
        have ha_ne3 : a ≠ 3 := by rcases ha12 with rfl | rfl <;> decide
        have ha_ne4 : a ≠ 4 := by rcases ha12 with rfl | rfl <;> decide
        have hsubcases : ((S ∩ C).card = 2 ∧ 3 ≤ (S ∩ B).card) ∨
            ((S ∩ C).card = 1 ∧ (S ∩ B).card = 4) := by omega
        rcases hsubcases with ⟨hC2, hB3⟩ | ⟨hC1, hB4⟩
        · rcases hC_pair hC2 with ⟨h0S, h3S⟩ | ⟨h0S, h4S⟩ | ⟨h3S, h4S⟩
          · by_cases h6S : (6 : Fin 9) ∈ S
            · exact G9_no_tri hA h0S h3S h6S (by decide) (by decide) (by decide)
            · have hsubB : S ∩ B ⊆ {5, 7, 8} := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
                have : x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert hxB; fin_cases x <;> decide
                rcases this with rfl | rfl | rfl | rfl
                · simp
                · exact (h6S hxS).elim
                · simp
                · simp
              have hBeq : S ∩ B = {5, 7, 8} :=
                Finset.eq_of_subset_of_card_le hsubB (by
                  have : ({5, 7, 8} : Finset (Fin 9)).card = 3 := by decide
                  omega)
              have h7S : (7 : Fin 9) ∈ S :=
                (Finset.mem_inter.mp (hBeq ▸ (by decide : (7 : Fin 9) ∈ ({5, 7, 8} : Finset (Fin 9))))).1
              have h8S : (8 : Fin 9) ∈ S :=
                (Finset.mem_inter.mp (hBeq ▸ (by decide : (8 : Fin 9) ∈ ({5, 7, 8} : Finset (Fin 9))))).1
              exact G9_no_c5 hA haS h7S h0S h3S h8S
                ha_adj7 (by decide) (by decide) (by decide) ha_adj8.symm
                ha_ne0 ha_ne3 (by decide) (by decide) (by decide)
          · by_cases h7S : (7 : Fin 9) ∈ S
            · exact G9_no_tri hA h0S h4S h7S (by decide) (by decide) (by decide)
            · have hsubB : S ∩ B ⊆ {5, 6, 8} := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
                have : x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert hxB; fin_cases x <;> decide
                rcases this with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact (h7S hxS).elim
                · simp
              have hBeq : S ∩ B = {5, 6, 8} :=
                Finset.eq_of_subset_of_card_le hsubB (by
                  have : ({5, 6, 8} : Finset (Fin 9)).card = 3 := by decide
                  omega)
              have h6S : (6 : Fin 9) ∈ S :=
                (Finset.mem_inter.mp (hBeq ▸ (by decide : (6 : Fin 9) ∈ ({5, 6, 8} : Finset (Fin 9))))).1
              have h8S : (8 : Fin 9) ∈ S :=
                (Finset.mem_inter.mp (hBeq ▸ (by decide : (8 : Fin 9) ∈ ({5, 6, 8} : Finset (Fin 9))))).1
              exact G9_no_c5 hA haS h6S h0S h4S h8S
                ha_adj6 (by decide) (by decide) (by decide) ha_adj8.symm
                ha_ne0 ha_ne4 (by decide) (by decide) (by decide)
          · by_cases h8S : (8 : Fin 9) ∈ S
            · exact G9_no_tri hA h3S h4S h8S (by decide) (by decide) (by decide)
            · have hsubB : S ∩ B ⊆ {5, 6, 7} := by
                intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
                have : x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert hxB; fin_cases x <;> decide
                rcases this with rfl | rfl | rfl | rfl
                · simp
                · simp
                · simp
                · exact (h8S hxS).elim
              have hBeq : S ∩ B = {5, 6, 7} :=
                Finset.eq_of_subset_of_card_le hsubB (by
                  have : ({5, 6, 7} : Finset (Fin 9)).card = 3 := by decide
                  omega)
              have h6S : (6 : Fin 9) ∈ S :=
                (Finset.mem_inter.mp (hBeq ▸ (by decide : (6 : Fin 9) ∈ ({5, 6, 7} : Finset (Fin 9))))).1
              have h7S : (7 : Fin 9) ∈ S :=
                (Finset.mem_inter.mp (hBeq ▸ (by decide : (7 : Fin 9) ∈ ({5, 6, 7} : Finset (Fin 9))))).1
              exact G9_no_c5 hA haS h6S h3S h4S h7S
                ha_adj6 (by decide) (by decide) (by decide) ha_adj7.symm
                ha_ne3 ha_ne4 (by decide) (by decide) (by decide)
        · have hBeq : S ∩ B = B :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hB4]; decide)
          have h6S : (6 : Fin 9) ∈ S := (Finset.mem_inter.mp (hBeq ▸ (by decide : (6 : Fin 9) ∈ B))).1
          have h7S : (7 : Fin 9) ∈ S := (Finset.mem_inter.mp (hBeq ▸ (by decide : (7 : Fin 9) ∈ B))).1
          have h8S : (8 : Fin 9) ∈ S := (Finset.mem_inter.mp (hBeq ▸ (by decide : (8 : Fin 9) ∈ B))).1
          obtain ⟨c, hcSC⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ C).card)
          have hcS : c ∈ S := (Finset.mem_inter.mp hcSC).1
          have hc034 : c = 0 ∨ c = 3 ∨ c = 4 := by
            have hcC := (Finset.mem_inter.mp hcSC).2
            revert hcC; fin_cases c <;> decide
          rcases hc034 with rfl | rfl | rfl
          · exact G9_no_c4 hA haS h6S hcS h7S ha_adj6 (by decide) (by decide) ha_adj7.symm ha_ne0 (by decide)
          · exact G9_no_c4 hA haS h6S hcS h8S ha_adj6 (by decide) (by decide) ha_adj8.symm ha_ne3 (by decide)
          · exact G9_no_c4 hA haS h7S hcS h8S ha_adj7 (by decide) (by decide) ha_adj8.symm ha_ne4 (by decide)
      · have hAeq : S ∩ A = A :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hA2]; decide)
        have h1S : (1 : Fin 9) ∈ S := (Finset.mem_inter.mp (hAeq ▸ (by decide : (1 : Fin 9) ∈ A))).1
        have h2S : (2 : Fin 9) ∈ S := (Finset.mem_inter.mp (hAeq ▸ (by decide : (2 : Fin 9) ∈ A))).1
        have hB1 : (S ∩ B).card ≤ 1 := by
          by_contra hB2
          obtain ⟨b1, hb1, b2, hb2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ B).card)
          have hb1S : b1 ∈ S := (Finset.mem_inter.mp hb1).1
          have hb2S : b2 ∈ S := (Finset.mem_inter.mp hb2).1
          have hb1B : b1 ∈ B := (Finset.mem_inter.mp hb1).2
          have hb2B : b2 ∈ B := (Finset.mem_inter.mp hb2).2
          have h1b1 : G9.Adj 1 b1 := by revert hb1B; fin_cases b1 <;> decide
          have h2b1 : G9.Adj b1 2 := by revert hb1B; fin_cases b1 <;> decide
          have h2b2 : G9.Adj 2 b2 := by revert hb2B; fin_cases b2 <;> decide
          have h1b2 : G9.Adj b2 1 := by revert hb2B; fin_cases b2 <;> decide
          exact G9_no_c4 hA h1S hb1S h2S hb2S h1b1 h2b1 h2b2 h1b2 (by decide) hne
        omega
  · have hstar := one_add_indepNeighborsCard_le_largestInducedForestSize G9 1
    rw [G9_indepNeighborsCard_one] at hstar
    exact hstar

open scoped Classical in
/--
**Part (a) — Upstream Target Theorem (`WrittenOnTheWallII.GraphConjecture62.conjecture62`):**
Refutes `f(G) >= gamma(G) + lambda_max(G) - 1` for simple connected graphs via the exact
upstream 9-vertex witness `G9` (`gamma(G9) = 3`, `lambda_max(G9) = 4`, `f(G9) = 5`, `6 > 5`).
-/
theorem conjecture62 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 ≤
        G.largestInducedForestSize := by
  intro h
  have h9 := h (Fin 9) G9 G9_connected
  rw [G9_dominationNumber, G9_sup_indepNeighborsCard, G9_largestInducedForestSize] at h9
  omega

end UpstreamNineVertexWitness

/-! ### Part (d Bonus): Infinite Connected Bipartite Walsh-Hadamard Family `H k` with Unbounded Violation -/

section InfiniteUnboundedFamily

/-- Boolean vector space `(Fin k → Bool)` of cardinality `2 ^ k`. -/
abbrev VVec (k : ℕ) := Fin k → Bool

/-- The all-false zero vector in `VVec k`. -/
def zeroVec (k : ℕ) : VVec k := fun _ => false

/-- Coordinatewise XOR on `VVec k`. -/
def xorVec {k : ℕ} (x y : VVec k) : VVec k := fun i => bne (x i) (y i)

/-- Standard basis vector `e_i` in `VVec k`. -/
def basisVec {k : ℕ} (i₀ : Fin k) : VVec k := fun j => decide (j = i₀)

/-- Walsh-Hadamard character `(-1)^{<r, x>}` defined directly as a product over `Fin k`. -/
def walsh {k : ℕ} (r x : VVec k) : ℤ :=
  ∏ i : Fin k, if (r i && x i) = true then (-1 : ℤ) else 1

lemma walsh_symm {k : ℕ} (r x : VVec k) : walsh r x = walsh x r := by
  unfold walsh
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

@[simp] lemma walsh_zero_right {k : ℕ} (r : VVec k) : walsh r (zeroVec k) = 1 := by
  simp [walsh, zeroVec]

@[simp] lemma walsh_zero_left {k : ℕ} (x : VVec k) : walsh (zeroVec k) x = 1 := by
  simp [walsh, zeroVec]

lemma walsh_sq {k : ℕ} (r x : VVec k) : walsh r x * walsh r x = 1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  by_cases h : (r i && x i) = true <;> simp [h]

lemma walsh_eq_one_or_neg_one {k : ℕ} (r x : VVec k) : walsh r x = 1 ∨ walsh r x = -1 := by
  have hsq : (walsh r x - 1) * (walsh r x + 1) = 0 := by
    have := walsh_sq r x
    linarith
  rcases mul_eq_zero.mp hsq with h1 | h2
  · left; omega
  · right; omega

private lemma walsh_factor_mul (a b c : Bool) :
    (if (a && b) = true then (-1 : ℤ) else 1) * (if (a && c) = true then (-1 : ℤ) else 1) =
    (if (a && bne b c) = true then (-1 : ℤ) else 1) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma walsh_mul {k : ℕ} (r x y : VVec k) : walsh r x * walsh r y = walsh r (xorVec x y) := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => walsh_factor_mul (r i) (x i) (y i)

lemma xorVec_self {k : ℕ} (x : VVec k) : xorVec x x = zeroVec k := by
  ext i
  dsimp [xorVec, zeroVec]
  cases x i <;> rfl

lemma xorVec_eq_zero_iff {k : ℕ} (x y : VVec k) : xorVec x y = zeroVec k ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    dsimp [xorVec, zeroVec] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl
    exact xorVec_self x

lemma exists_true_of_ne_zeroVec {k : ℕ} {z : VVec k} (hz : z ≠ zeroVec k) :
    ∃ i₀ : Fin k, z i₀ = true := by
  by_contra h
  push Not at h
  apply hz
  ext i
  have hi := h i
  dsimp [zeroVec]
  cases hzi : z i
  · rfl
  · exact absurd hzi hi

lemma walsh_basisVec_of_true {k : ℕ} {r : VVec k} {i₀ : Fin k} (hr : r i₀ = true) :
    walsh r (basisVec i₀) = -1 := by
  unfold walsh basisVec
  have hcongr : ∀ j : Fin k,
      (if (r j && decide (j = i₀)) = true then (-1 : ℤ) else 1) =
      (if j = i₀ then (-1 : ℤ) else 1) := by
    intro j
    by_cases hj : j = i₀
    · subst hj; simp [hr]
    · simp [hj]
  simp_rw [hcongr]
  simp

/-- Character orthogonality: `∑_{r} walsh r z = 2^k` if `z = 0`, else `0`. -/
lemma sum_walsh {k : ℕ} (z : VVec k) :
    ∑ r : VVec k, walsh r z = if z = zeroVec k then (2 : ℤ) ^ k else 0 := by
  unfold walsh
  have hprod := (Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    if (b && z i) = true then (-1 : ℤ) else 1)).symm
  rw [hprod]
  by_cases hz : z = zeroVec k
  · subst hz
    simp [zeroVec]
  · simp only [hz, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := exists_true_of_ne_zeroVec hz
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hi₀]
    decide

lemma prod_walsh_finset {k : ℕ} (S : Finset (VVec k)) :
    ∃ z : VVec k, ∀ r : VVec k, (∏ b ∈ S, walsh r b) = walsh r z := by
  classical
  refine Finset.induction_on S ⟨zeroVec k, fun r => by simp⟩ ?_
  intro a s has ⟨z, hz⟩
  refine ⟨xorVec a z, fun r => ?_⟩
  rw [Finset.prod_insert has, hz r, walsh_mul]

/-- Character-product kernel lower bound: for any `T : Finset (VVec k)`,
`2 ^ T.card * |{r | ∀ b ∈ T, walsh r b = 1}| >= 2 ^ k`. -/
lemma card_walsh_kernel_mul_two_pow_ge {k : ℕ} (T : Finset (VVec k)) :
    (2 : ℕ) ^ k ≤ 2 ^ T.card * (Finset.univ.filter (fun r : VVec k => ∀ b ∈ T, walsh r b = 1)).card := by
  let K := Finset.univ.filter (fun r : VVec k => ∀ b ∈ T, walsh r b = 1)
  have hterm : ∀ r : VVec k,
      (∏ b ∈ T, (1 + walsh r b)) = if r ∈ K then (2 : ℤ) ^ T.card else 0 := by
    intro r
    by_cases hr : r ∈ K
    · simp only [hr, ↓reduceIte]
      have hall : ∀ b ∈ T, (1 + walsh r b) = (2 : ℤ) := by
        intro b hb
        rw [(Finset.mem_filter.mp hr).2 b hb]
        norm_num
      rw [Finset.prod_congr rfl hall, Finset.prod_const]
    · simp only [hr, ↓reduceIte]
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hr
      obtain ⟨b, hbT, hneq⟩ := hr
      have hneg1 : walsh r b = -1 := (walsh_eq_one_or_neg_one r b).resolve_left hneq
      refine Finset.prod_eq_zero hbT ?_
      rw [hneg1]; norm_num
  have hsum_lhs : (∑ r : VVec k, ∏ b ∈ T, (1 + walsh r b)) = (2 : ℤ) ^ T.card * (K.card : ℤ) := by
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_rhs : (2 : ℤ) ^ k ≤ ∑ r : VVec k, ∏ b ∈ T, (1 + walsh r b) := by
    simp_rw [Finset.prod_one_add]
    rw [Finset.sum_comm]
    have hnonneg : ∀ S ∈ T.powerset, (0 : ℤ) ≤ ∑ r : VVec k, ∏ b ∈ S, walsh r b := by
      intro S _
      obtain ⟨z, hz⟩ := prod_walsh_finset S
      simp_rw [hz, sum_walsh]
      split_ifs
      · positivity
      · exact le_rfl
    have hempty : ∅ ∈ T.powerset := Finset.empty_mem_powerset T
    have hval : (∑ r : VVec k, ∏ b ∈ (∅ : Finset (VVec k)), walsh r b) = (2 : ℤ) ^ k := by
      simp [Fintype.card_pi]
    rw [← hval]
    exact Finset.single_le_sum hnonneg hempty
  have hint : ((2 : ℕ) ^ k : ℤ) ≤ ((2 ^ T.card * K.card : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hint

/-- Parseval identity for Walsh sums over `SB : Finset (VVec k)`:
`∑_{r : VVec k} (∑_{x ∈ SB} walsh r x)^2 = 2^k * SB.card`. -/
lemma sum_sq_walsh_eq {k : ℕ} (SB : Finset (VVec k)) :
    (∑ r : VVec k, (∑ x ∈ SB, walsh r x) ^ 2) = (2 : ℤ) ^ k * (SB.card : ℤ) := by
  have hexp : ∀ r : VVec k,
      (∑ x ∈ SB, walsh r x) ^ 2 = ∑ x ∈ SB, ∑ y ∈ SB, walsh r (xorVec x y) := by
    intro r
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => walsh_mul r x y
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ SB,
      (∑ r : VVec k, ∑ y ∈ SB, walsh r (xorVec x y)) = (2 : ℤ) ^ k := by
    intro x hx
    rw [Finset.sum_comm]
    have hterm : ∀ y ∈ SB,
        (∑ r : VVec k, walsh r (xorVec x y)) = if y = x then (2 : ℤ) ^ k else 0 := by
      intro y _
      rw [sum_walsh]
      by_cases hyx : y = x
      · subst hyx; simp [xorVec_self]
      · have hne : xorVec x y ≠ zeroVec k :=
          fun h0 => hyx ((xorVec_eq_zero_iff x y).mp h0).symm
        simp [hne, hyx]
    rw [Finset.sum_congr rfl hterm]
    simp [hx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Elementary `Finset` Cauchy-Schwarz inequality over `ℤ`:
`(∑_{r ∈ A} g r)^2 <= A.card * ∑_{r ∈ A} (g r)^2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (A : Finset ι) (g : ι → ℤ) :
    (∑ r ∈ A, g r) ^ 2 ≤ (A.card : ℤ) * ∑ r ∈ A, (g r) ^ 2 := by
  have hid : 2 * ((A.card : ℤ) * (∑ r ∈ A, (g r) ^ 2) - (∑ r ∈ A, g r) ^ 2) =
      ∑ r ∈ A, ∑ s ∈ A, (g r - g s) ^ 2 := by
    have h1 : ∀ r ∈ A,
        (∑ s ∈ A, (g r - g s) ^ 2) =
        (A.card : ℤ) * (g r) ^ 2 - 2 * g r * (∑ s ∈ A, g s) + ∑ s ∈ A, (g s) ^ 2 := by
      intro r _
      have hexp : ∀ s ∈ A, (g r - g s) ^ 2 = (g r) ^ 2 - 2 * g r * g s + (g s) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul : (∑ x ∈ A, 2 * g x * ∑ s ∈ A, g s) = 2 * (∑ r ∈ A, g r) ^ 2 := by
      have hfactor : ∀ x ∈ A, 2 * g x * (∑ s ∈ A, g s) = g x * (2 * ∑ s ∈ A, g s) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
      ring
    rw [hmul]
    ring
  have hnonneg : (0 : ℤ) ≤ ∑ r ∈ A, ∑ s ∈ A, (g r - g s) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Vertex type `Bool × (Fin k → Bool)` of the bipartite Walsh-Hadamard graph `H k`
(`2 ^ (k + 1)` vertices: left side `false`, right side `true`). -/
abbrev HVert (k : ℕ) := Bool × VVec k

/-- Adjacency predicate of `H k`:
- Left side (`false`) and right side (`true`) form a bipartite graph.
- Apex `(false, zeroVec k)` is adjacent to ALL `(true, b)` (`b : VVec k`).
- Every other left vertex `(false, r)` (`r ≠ zeroVec k`) is adjacent to `(true, b)` iff `walsh r b = -1`. -/
def HAdj (k : ℕ) (u v : HVert k) : Prop :=
  match u.1, v.1 with
  | false, true => u.2 = zeroVec k ∨ walsh u.2 v.2 = -1
  | true, false => v.2 = zeroVec k ∨ walsh v.2 u.2 = -1
  | _, _ => False

instance instDecidableHAdj (k : ℕ) : DecidableRel (HAdj k) := by
  intro ⟨b1, _⟩ ⟨b2, _⟩
  cases b1 <;> cases b2 <;> dsimp [HAdj] <;> infer_instance

/-- The `2 ^ (k + 1)`-vertex connected bipartite Walsh-Hadamard graph `H k`. -/
def H (k : ℕ) : SimpleGraph (HVert k) where
  Adj := HAdj k
  symm := ⟨fun ⟨b1, _⟩ ⟨b2, _⟩ h => by
    cases b1 <;> cases b2 <;> exact h⟩
  loopless := ⟨fun ⟨b, _⟩ h => by
    cases b <;> exact h⟩

instance instDecidableRelH (k : ℕ) : DecidableRel (H k).Adj := instDecidableHAdj k

/-- The apex vertex `(false, zeroVec k)` of `H k`. -/
def hApex (k : ℕ) : HVert k := (false, zeroVec k)

/-- For every `k : ℕ`, `H k` is connected. -/
theorem H_connected (k : ℕ) : (H k).Connected := by
  have : Nonempty (HVert k) := ⟨hApex k⟩
  refine ⟨fun u w => ?_⟩
  have hreach : ∀ x : HVert k, (H k).Reachable x (hApex k) := by
    rintro ⟨side, v⟩
    cases side
    · by_cases hv : v = zeroVec k
      · subst hv; exact Reachable.refl _
      · obtain ⟨i₀, hi₀⟩ := exists_true_of_ne_zeroVec hv
        have h1 : (H k).Adj (false, v) (true, basisVec i₀) :=
          Or.inr (walsh_basisVec_of_true hi₀)
        have h2 : (H k).Adj (true, basisVec i₀) (hApex k) := Or.inl rfl
        exact h1.reachable.trans h2.reachable
    · have h1 : (H k).Adj (true, v) (hApex k) := Or.inl rfl
      exact h1.reachable
  exact (hreach u).trans (hreach w).symm

/-- At `hApex k`, `N(hApex k) = {true} × VVec k` is an independent set of size `2 ^ k`,
so `2 ^ k <= Finset.univ.sup (fun v => indepNeighborsCard (H k) v)`. -/
theorem H_sup_indepNeighborsCard_ge (k : ℕ) :
    2 ^ k ≤ Finset.univ.sup (fun v => indepNeighborsCard (H k) v) := by
  have h1 : 2 ^ k ≤ indepNeighborsCard (H k) (hApex k) := by
    unfold indepNeighborsCard
    let f : VVec k ↪ (H k).neighborSet (hApex k) :=
      ⟨fun b => ⟨(true, b), show (H k).Adj (hApex k) (true, b) from Or.inl rfl⟩,
       fun _ _ hab => congrArg (fun z => z.1.2) hab⟩
    let S : Finset ((H k).neighborSet (hApex k)) := Finset.univ.map f
    have hScard : S.card = 2 ^ k := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_pi]
      simp
    have hSindep : ((H k).induce ((H k).neighborSet (hApex k))).IsIndepSet
        (S : Set ((H k).neighborSet (hApex k))) := by
      intro a ha b hb _ hadj
      rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨_, _, rfl⟩
      exact hadj
    rw [← hScard]
    exact hSindep.card_le_indepNum
  exact h1.trans (Finset.le_sup (f := fun v => indepNeighborsCard (H k) v)
    (Finset.mem_univ (hApex k)))

/-- For every `k : ℕ`, `k + 1 <= (H k).dominationNumber`. -/
theorem H_dominationNumber_ge (k : ℕ) :
    k + 1 ≤ (H k).dominationNumber := by
  apply le_csInf
  · exact ⟨Fintype.card (HVert k), Finset.univ,
      ⟨fun v => Or.inl (Finset.mem_univ v), Finset.card_univ⟩⟩
  · rintro n ⟨D, hD⟩
    rw [← hD.card_eq]
    by_contra hlt
    have hDle : D.card ≤ k := by omega
    let T : Finset (VVec k) :=
      Finset.univ.filter (fun b => (true, b) ∈ D ∧ b ≠ zeroVec k)
    let DL : Finset (VVec k) :=
      Finset.univ.filter (fun r => (false, r) ∈ D ∧ r ≠ zeroVec k)
    let embT : VVec k ↪ HVert k := ⟨fun b => (true, b), fun _ _ h => (Prod.mk.inj h).2⟩
    let embL : VVec k ↪ HVert k := ⟨fun r => (false, r), fun _ _ h => (Prod.mk.inj h).2⟩
    have hz0 : (true, zeroVec k) ∈ D ∨ (false, zeroVec k) ∈ D := by
      rcases hD.isDominating (true, zeroVec k) with hmem | ⟨⟨side, w⟩, hwD, hadj⟩
      · exact Or.inl hmem
      · cases side
        · change w = zeroVec k ∨ walsh w (zeroVec k) = -1 at hadj
          rcases hadj with rfl | hwalsh
          · exact Or.inr hwD
          · rw [walsh_zero_right] at hwalsh; norm_num at hwalsh
        · exact False.elim hadj
    obtain ⟨z0, hz0D, hz0_snd⟩ : ∃ z0 ∈ D, z0.2 = zeroVec k := by
      rcases hz0 with h1 | h2
      · exact ⟨(true, zeroVec k), h1, rfl⟩
      · exact ⟨(false, zeroVec k), h2, rfl⟩
    have hdisj_TL : Disjoint (T.map embT) (DL.map embL) := by
      rw [Finset.disjoint_left]
      intro u huT huL
      rcases Finset.mem_map.mp huT with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp huL with ⟨_, _, heq⟩
      exact Bool.noConfusion (Prod.mk.inj heq).1
    have hz0_not : z0 ∉ (T.map embT) ∪ (DL.map embL) := by
      rw [Finset.mem_union, not_or]
      constructor
      · intro hmem
        rcases Finset.mem_map.mp hmem with ⟨b, hbT, rfl⟩
        exact (Finset.mem_filter.mp hbT).2.2 hz0_snd
      · intro hmem
        rcases Finset.mem_map.mp hmem with ⟨r, hrL, rfl⟩
        exact (Finset.mem_filter.mp hrL).2.2 hz0_snd
    have hsubD : insert z0 ((T.map embT) ∪ (DL.map embL)) ⊆ D := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hz0D
      · rcases Finset.mem_union.mp hu' with huT | huL
        · rcases Finset.mem_map.mp huT with ⟨b, hbT, rfl⟩
          exact (Finset.mem_filter.mp hbT).2.1
        · rcases Finset.mem_map.mp huL with ⟨r, hrL, rfl⟩
          exact (Finset.mem_filter.mp hrL).2.1
    have hcard_budget : T.card + DL.card + 1 ≤ D.card := by
      have hc := Finset.card_le_card hsubD
      rw [Finset.card_insert_of_notMem hz0_not, Finset.card_union_of_disjoint hdisj_TL,
        Finset.card_map, Finset.card_map] at hc
      omega
    let K := Finset.univ.filter (fun r : VVec k => ∀ b ∈ T, walsh r b = 1)
    have hK_sub : K.erase (zeroVec k) ⊆ DL := by
      intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hr0, hrK⟩
      have hr_all := (Finset.mem_filter.mp hrK).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ r, ?_, hr0⟩
      rcases hD.isDominating (false, r) with hmem | ⟨⟨side, w⟩, hwD, hadj⟩
      · exact hmem
      · cases side
        · exact False.elim hadj
        · exfalso
          change r = zeroVec k ∨ walsh r w = -1 at hadj
          rcases hadj with hw0 | hwalsh
          · exact hr0 hw0
          · by_cases hwz : w = zeroVec k
            · subst hwz; rw [walsh_zero_right] at hwalsh; norm_num at hwalsh
            · have hwT : w ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwD, hwz⟩
              have h1 := hr_all w hwT
              omega
    have hK_card_mul : 2 ^ k ≤ 2 ^ T.card * K.card := card_walsh_kernel_mul_two_pow_ge T
    have hT_lt : T.card < k := by omega
    have hK_ge : 2 ^ (k - T.card) ≤ K.card := by
      have hpow : 2 ^ k = 2 ^ T.card * 2 ^ (k - T.card) := by
        rw [← pow_add, Nat.add_sub_of_le hT_lt.le]
      rw [hpow] at hK_card_mul
      exact Nat.le_of_mul_le_mul_left hK_card_mul (by positivity)
    have hK_erase : 2 ^ (k - T.card) - 1 ≤ (K.erase (zeroVec k)).card := by
      by_cases hzK : zeroVec k ∈ K
      · have he := Finset.card_erase_add_one hzK
        omega
      · rw [Finset.erase_eq_of_notMem hzK]
        exact (Nat.sub_le _ 1).trans hK_ge
    have hDL_ge : 2 ^ (k - T.card) - 1 ≤ DL.card :=
      hK_erase.trans (Finset.card_le_card hK_sub)
    set d := k - T.card
    have hDL_le : DL.card ≤ d - 1 := by omega
    have h2pow : d < 2 ^ d := Nat.lt_two_pow_self
    omega

/-- Lindsey Walsh-Hadamard upper bound on induced forests of `H k`:
for every `k : ℕ`, `(H k).largestInducedForestSize <= 2 ^ k + 6`. -/
theorem H_largestInducedForestSize_le (k : ℕ) :
    (H k).largestInducedForestSize ≤ 2 ^ k + 6 := by
  apply csSup_le
  · exact ⟨0, ∅, fun {v} => False.elim (Finset.notMem_empty v.1 v.2), rfl⟩
  · rintro n ⟨S, hAcyc, rfl⟩
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · simp
    by_contra hgt
    have hbig : 2 ^ k + 7 ≤ S.card := by omega
    let SL : Finset (VVec k) := Finset.univ.filter (fun r => (false, r) ∈ S)
    let SB : Finset (VVec k) := Finset.univ.filter (fun b => (true, b) ∈ S)
    let embL : VVec k ↪ HVert k := ⟨fun r => (false, r), fun _ _ h => (Prod.mk.inj h).2⟩
    let embB : VVec k ↪ HVert k := ⟨fun b => (true, b), fun _ _ h => (Prod.mk.inj h).2⟩
    have hS_eq : S = (SL.map embL) ∪ (SB.map embB) := by
      ext ⟨side, v⟩
      rw [Finset.mem_union]
      cases side
      · constructor
        · intro hv
          left
          exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
        · rintro (hL | hB)
          · rcases Finset.mem_map.mp hL with ⟨r, hr, heq⟩
            have hvr : r = v := (Prod.mk.inj heq).2
            subst hvr
            exact (Finset.mem_filter.mp hr).2
          · rcases Finset.mem_map.mp hB with ⟨_, _, heq⟩
            exact Bool.noConfusion (Prod.mk.inj heq).1
      · constructor
        · intro hv
          right
          exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
        · rintro (hL | hB)
          · rcases Finset.mem_map.mp hL with ⟨_, _, heq⟩
            exact Bool.noConfusion (Prod.mk.inj heq).1
          · rcases Finset.mem_map.mp hB with ⟨b, hb, heq⟩
            have hvb : b = v := (Prod.mk.inj heq).2
            subst hvb
            exact (Finset.mem_filter.mp hb).2
    have hdisj_LB : Disjoint (SL.map embL) (SB.map embB) := by
      rw [Finset.disjoint_left]
      intro u huL huB
      rcases Finset.mem_map.mp huL with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp huB with ⟨_, _, heq⟩
      exact Bool.noConfusion (Prod.mk.inj heq).1
    have hS_card : S.card = SL.card + SB.card := by
      conv_lhs => rw [hS_eq]
      rw [Finset.card_union_of_disjoint hdisj_LB, Finset.card_map, Finset.card_map]
    have hSL_le : SL.card ≤ 2 ^ k := by
      have := SL.card_le_univ
      simpa [Fintype.card_pi] using this
    have hSB_le : SB.card ≤ 2 ^ k := by
      have := SB.card_le_univ
      simpa [Fintype.card_pi] using this
    let Eset : Finset (VVec k × VVec k) :=
      (SL ×ˢ SB).filter (fun p => walsh p.1 p.2 = -1)
    have : Nonempty (S : Set (HVert k)) := hS_ne.coe_sort
    have h_edge_acyc : ((H k).induce (S : Set (HVert k))).edgeSet.ncard + 1 ≤
        Nat.card (S : Set (HVert k)) :=
      hAcyc.ncard_edgeSet_add_one_le_card
    have h_natcard_S : Nat.card (S : Set (HVert k)) = S.card := by
      simp [Nat.card_eq_fintype_card]
    let toSym2Fun : Eset → Sym2 (S : Set (HVert k)) := fun p =>
      s(⟨(false, p.1.1),
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).2⟩,
        ⟨(true, p.1.2),
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2).2⟩)
    have htoSym2_inj : Function.Injective toSym2Fun := by
      rintro ⟨⟨r1, b1⟩, _⟩ ⟨⟨r2, b2⟩, _⟩ heq
      dsimp only [toSym2Fun] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hr : r1 = r2 := (Prod.mk.inj (Subtype.mk.inj h1)).2
        have hb : b1 = b2 := (Prod.mk.inj (Subtype.mk.inj h2)).2
        subst hr; subst hb; rfl
      · exact Bool.noConfusion (Prod.mk.inj (Subtype.mk.inj h1)).1
    let Eedges : Finset (Sym2 (S : Set (HVert k))) := Finset.univ.image toSym2Fun
    have hEedges_sub : (Eedges : Set (Sym2 (S : Set (HVert k)))) ⊆
        ((H k).induce (S : Set (HVert k))).edgeSet := by
      intro e he
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨⟨⟨r, b⟩, hp⟩, _, rfl⟩
      dsimp only [toSym2Fun]
      rw [SimpleGraph.mem_edgeSet]
      change r = zeroVec k ∨ walsh r b = -1
      exact Or.inr (Finset.mem_filter.mp hp).2
    have hE_le_edges : Eset.card ≤ ((H k).induce (S : Set (HVert k))).edgeSet.ncard := by
      have hcard_eq : Eedges.card = Eset.card := by
        rw [Finset.card_image_of_injective _ htoSym2_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard_eq, ← Set.ncard_coe_finset Eedges]
      exact Set.ncard_le_ncard hEedges_sub
    have hE_le_S : Eset.card ≤ SL.card + SB.card := by omega
    have hwalsh_diff :
        (SL.card : ℤ) * (SB.card : ℤ) - 2 * (Eset.card : ℤ) =
        ∑ r ∈ SL, ∑ b ∈ SB, walsh r b := by
      have h1 : (Eset.card : ℤ) =
          ∑ r ∈ SL, ∑ b ∈ SB, (if walsh r b = -1 then (1 : ℤ) else 0) := by
        have hc : Eset.card = ∑ p ∈ SL ×ˢ SB, (if walsh p.1 p.2 = -1 then 1 else 0) := by
          rw [Finset.card_filter]
        have hcz : (Eset.card : ℤ) =
            ∑ p ∈ SL ×ˢ SB, (if walsh p.1 p.2 = -1 then (1 : ℤ) else 0) := by
          exact_mod_cast hc
        rw [hcz, Finset.sum_product]
      have hpt : ∀ r : VVec k, ∀ b : VVec k,
          1 - 2 * (if walsh r b = -1 then (1 : ℤ) else 0) = walsh r b := by
        intro r b
        rcases walsh_eq_one_or_neg_one r b with h | h <;> simp [h]
      have h2 : (SL.card : ℤ) * (SB.card : ℤ) = ∑ _r ∈ SL, ∑ _b ∈ SB, (1 : ℤ) := by
        simp [mul_comm]
      rw [h2, h1, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => hpt r b
    have hCS : (∑ r ∈ SL, ∑ b ∈ SB, walsh r b) ^ 2 ≤
        (SL.card : ℤ) * ((2 : ℤ) ^ k * (SB.card : ℤ)) := by
      have hstep1 := finset_sq_sum_le_card_mul_sum_sq SL (fun r => ∑ b ∈ SB, walsh r b)
      have hstep2 : (∑ r ∈ SL, (∑ b ∈ SB, walsh r b) ^ 2) ≤
          ∑ r : VVec k, (∑ b ∈ SB, walsh r b) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      have hstep3 : (SL.card : ℤ) * (∑ r ∈ SL, (∑ b ∈ SB, walsh r b) ^ 2) ≤
          (SL.card : ℤ) * ∑ r : VVec k, (∑ b ∈ SB, walsh r b) ^ 2 :=
        mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg _)
      rw [sum_sq_walsh_eq SB] at hstep3
      exact hstep1.trans hstep3
    set N : ℤ := (2 : ℤ) ^ k
    set a : ℤ := (SL.card : ℤ)
    set b : ℤ := (SB.card : ℤ)
    set u : ℤ := N - a
    set v : ℤ := N - b
    set d : ℤ := a + b - (N + 7)
    have hu : 0 ≤ u := by
      have : (SL.card : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast hSL_le
      dsimp [u, N, a]; linarith
    have hv : 0 ≤ v := by
      have : (SB.card : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast hSB_le
      dsimp [v, N, b]; linarith
    have hd : 0 ≤ d := by
      have : (2 : ℤ) ^ k + 7 ≤ (SL.card : ℤ) + (SB.card : ℤ) := by
        have hbig' : 2 ^ k + 7 ≤ SL.card + SB.card := by omega
        exact_mod_cast hbig'
      dsimp [d, N, a, b]; linarith
    have ha_eq : a = v + 7 + d := by dsimp [u, v, d]; ring
    have hb_eq : b = u + 7 + d := by dsimp [u, v, d]; ring
    have hN_eq : N = u + v + 7 + d := by dsimp [u, v, d]; ring
    have hE_int : (Eset.card : ℤ) ≤ a + b := by
      dsimp [a, b]; exact_mod_cast hE_le_S
    have hlin_pos : 0 < a * b - 2 * (a + b) := by
      rw [ha_eq, hb_eq]
      have : (v + 7 + d) * (u + 7 + d) - 2 * ((v + 7 + d) + (u + 7 + d)) =
          d ^ 2 + d * u + d * v + 10 * d + u * v + 5 * u + 5 * v + 21 := by ring
      rw [this]
      positivity
    have hlin_le : a * b - 2 * (a + b) ≤ a * b - 2 * (Eset.card : ℤ) := by linarith
    have hsq_le : (a * b - 2 * (a + b)) ^ 2 ≤ a * b * N := by
      have h1 : (a * b - 2 * (a + b)) ^ 2 ≤ (a * b - 2 * (Eset.card : ℤ)) ^ 2 := by
        nlinarith
      have h2 : (a * b - 2 * (Eset.card : ℤ)) ^ 2 ≤ a * b * N := by
        rw [hwalsh_diff]
        dsimp [a, b, N]
        linarith
      exact h1.trans h2
    have hpoly_gt : 0 < (a * b - 2 * (a + b)) ^ 2 - a * b * N := by
      rw [ha_eq, hb_eq, hN_eq]
      have : ((v + 7 + d) * (u + 7 + d) - 2 * ((v + 7 + d) + (u + 7 + d))) ^ 2 -
          (v + 7 + d) * (u + 7 + d) * (u + v + 7 + d) =
          d ^ 4 + 2 * d ^ 3 * u + 2 * d ^ 3 * v + 19 * d ^ 3 + d ^ 2 * u ^ 2 +
          4 * d ^ 2 * u * v + 28 * d ^ 2 * u + d ^ 2 * v ^ 2 + 28 * d ^ 2 * v +
          121 * d ^ 2 + 2 * d * u ^ 2 * v + 9 * d * u ^ 2 + 2 * d * u * v ^ 2 +
          37 * d * u * v + 114 * d * u + 9 * d * v ^ 2 + 114 * d * v + 273 * d +
          u ^ 2 * v ^ 2 + 9 * u ^ 2 * v + 18 * u ^ 2 + 9 * u * v ^ 2 +
          71 * u * v + 112 * u + 18 * v ^ 2 + 112 * v + 98 := by ring
      rw [this]
      positivity
    linarith

/-- **Part (d Bonus) — Unbounded Additive Violation Theorem for WOWII Conjecture 62:**
For every `k >= 7`, `H k` is a finite connected simple graph strictly violating Conjecture 62,
with additive violation `((H k).dominationNumber + λ_max(H k) - 1) - f(H k) >= k - 6` growing
without bound as `k -> infinity`. -/
theorem H_unbounded_violation (k : ℕ) (hk : 7 ≤ k) :
    (H k).Connected ∧
    ((H k).largestInducedForestSize : ℤ) <
      ((H k).dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard (H k) v) : ℤ) - 1 ∧
    ((H k).largestInducedForestSize : ℤ) + ((k : ℤ) - 6) ≤
      ((H k).dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard (H k) v) : ℤ) - 1 := by
  have hdom : k + 1 ≤ (H k).dominationNumber := H_dominationNumber_ge k
  have hlmax : 2 ^ k ≤ Finset.univ.sup (fun v => indepNeighborsCard (H k) v) :=
    H_sup_indepNeighborsCard_ge k
  have hf : (H k).largestInducedForestSize ≤ 2 ^ k + 6 := H_largestInducedForestSize_le k
  refine ⟨H_connected k, by omega, by omega⟩

end InfiniteUnboundedFamily

end WrittenOnTheWallII.GraphConjecture62
