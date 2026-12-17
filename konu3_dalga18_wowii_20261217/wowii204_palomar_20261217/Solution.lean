module

/-
Proof Scope Declaration (KANIT KURALI (b)):

What this file proves:
1. Universal Bipartite and Chvatal Cut-Set Hamiltonian Path Obstruction Theorems
   (for ALL finite simple graphs `G`, proved analytically with zero `decide` on universal claims):
   - `isHamiltonian_indep_card_le_cover_add_one`: if `I` is an independent set and `S` covers
     `V \ I`, any Hamiltonian walk `p.IsHamiltonian` forces `I.card ≤ S.card + 1`.
   - `bipartite_isHamiltonian_card_balance`: for any bipartition `(A, B)` of `G`, existence of a
     Hamiltonian walk forces `A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1` (and
     `coloring_two_isHamiltonian_card_balance` for `G.Coloring (Fin 2)`).
   - `cutset_disjoint_components_le_card_add_one` (Chvatal 1-toughness cut-set lemma): if `S` is a
     cut set and `comps` is a family of pairwise-disjoint nonempty vertex subsets covering `V \ S`
     with no edges between distinct members of `comps`, any Hamiltonian walk forces
     `comps.card ≤ S.card + 1`.
2. Universal Tree / Acyclic Graph Satisfaction Theorems (`IsAcyclic` and `IsTree`):
   - `induced_cycles_empty_of_isAcyclic` and `sSup_induced_cycles_eq_zero_of_isAcyclic`:
     for every acyclic graph `G`, `{k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} = ∅` and its
     supremum is `0`.
   - `acyclic_satisfies_conjecture204` and `tree_satisfies_conjecture204`: combined with
     `complement_median_nonneg` (`0 ≤ median(Gᶜ)`), `2 + median(Gᶜ) ≤ 0` is impossible, so
     WOWII Conjecture 204 holds vacuously on all acyclic graphs and all trees.
3. Universal Large-Induced-Cycle Hamiltonian Walk Theorems and Small-Order (`n ≤ 4`) Satisfaction:
   - `has_hamiltonian_walk_of_indContained_cycle_card` (`circ_ind(G) = n ≥ 3`) and
     `has_hamiltonian_walk_of_indContained_cycle_card_sub_one` (`G.Connected`, `circ_ind(G) = n - 1 ≥ 3`).
   - `no_counterexample_card_le_four`: every connected simple graph with `|V(G)| ≤ 4` satisfies
     WOWII Conjecture 204.
4. Exact Refutation of `WrittenOnTheWallII.GraphConjecture204.conjecture204`
   (`FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean`, upstream SHA
   `259dfad2929b5cf4ca0596620501def4e8913198`):
   - Explicit 8-vertex bipartite witness `G8` on `Fin 8` with parts `A8 = {0, 1, 2}` and
     `B8 = {3, 4, 5, 6, 7}`: connected (`G8_connected`), `degreeSequence G8ᶜ = [3, 3, 3, 4, 4, 5, 5, 5]`
     (`G8_compl_degreeSequence`), `median(G8ᶜ) = 4`, exact maximum induced cycle length
     `sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G8} = 6` (`G8_sSup_induced_cycles_eq_six`),
     and no Hamiltonian walk (`G8_not_exists_isHamiltonian`, proved both via
     `bipartite_isHamiltonian_card_balance` (`5 ≤ 3 + 1` false) and via
     `cutset_disjoint_components_le_card_add_one` (`5 ≤ 3 + 1` false)).

What this file does NOT prove in Lean:
- While exhaustive external computational search confirms zero counterexamples for `5 ≤ |V(G)| ≤ 7`
  (making `n = 8` the exact minimum counterexample order), this Lean file formally proves
  impossibility of counterexamples for `|V(G)| ≤ 4` (`no_counterexample_card_le_four`) and on all
  acyclic graphs/trees, and does not formalize the finite `5 ≤ n ≤ 7` census in Lean.
- Kernel & Axiom Hygiene: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms;
  only standard Lean axioms `[propext, Classical.choice, Quot.sound]` are used. Kernel `decide`
  (never `native_decide`) is used strictly for finite decidable checks on `Fin 6`, `Fin 8`, and
  8-element `List ℕ` when verifying the concrete 8-vertex witness `G8`.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture204

open SimpleGraph

/-! ## Section 1: General Bipartite and Chvatal Cut-Set Hamiltonian Path Obstructions -/

section HamiltonianObstructions

/-- Along any walk `p : G.Walk a b` and any independent set `I : Finset α`, the number of
vertices of `p.support` lying in `I` is bounded by the number of vertices of `p.support`
outside `I` plus `1` (if the walk begins inside `I`). -/
lemma walk_support_filter_indep_le {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    (I : Finset α) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) {a b : α} (p : G.Walk a b) :
    (p.support.filter (fun x => decide (x ∈ I))).length ≤
      (p.support.filter (fun x => !decide (x ∈ I))).length + if a ∈ I then 1 else 0 := by
  induction p with
  | @nil u =>
    by_cases hu : u ∈ I <;> simp [Walk.support_nil, hu]
  | @cons u v w hadj q ih =>
    rw [Walk.support_cons]
    by_cases hu : u ∈ I
    · have hv : v ∉ I := fun h => hI u hu v h hadj
      have h1 : ((u :: q.support).filter (fun x => decide (x ∈ I))).length =
          (q.support.filter (fun x => decide (x ∈ I))).length + 1 := by
        simp [hu]
      have h2 : ((u :: q.support).filter (fun x => !decide (x ∈ I))).length =
          (q.support.filter (fun x => !decide (x ∈ I))).length := by
        simp [hu]
      simp only [hu, ↓reduceIte]
      simp only [hv, ↓reduceIte] at ih
      omega
    · have h1 : ((u :: q.support).filter (fun x => decide (x ∈ I))).length =
          (q.support.filter (fun x => decide (x ∈ I))).length := by
        simp [hu]
      have h2 : ((u :: q.support).filter (fun x => !decide (x ∈ I))).length =
          (q.support.filter (fun x => !decide (x ∈ I))).length + 1 := by
        simp [hu]
      simp only [hu, ↓reduceIte]
      have hite : (if v ∈ I then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      omega

/-- A Hamiltonian walk visits every `S : Finset α` exactly `S.card` times. -/
lemma isHamiltonian_filter_support_length {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {a b : α} {p : G.Walk a b} (hp : p.IsHamiltonian) (S : Finset α) :
    (p.support.filter (fun x => decide (x ∈ S))).length = S.card := by
  have hnodup : (p.support.filter (fun x => decide (x ∈ S))).Nodup :=
    hp.isPath.support_nodup.filter _
  have hfin : (p.support.filter (fun x => decide (x ∈ S))).toFinset = S := by
    ext x
    simp [hp.mem_support x]
  rw [← List.toFinset_card_of_nodup hnodup, hfin]

/-- Independent-Set / Cover Hamiltonian Path Obstruction:
If `I` is an independent set in `G`, `S` covers `V \ I` (`∀ v, v ∈ I ∨ v ∈ S`), and `G` admits
a Hamiltonian walk `p`, then `I.card ≤ S.card + 1`. -/
theorem isHamiltonian_indep_card_le_cover_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I S : Finset α)
    (hcov : ∀ v : α, v ∈ I ∨ v ∈ S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {a b : α} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    I.card ≤ S.card + 1 := by
  have hwalk := walk_support_filter_indep_le G I hI p
  rw [isHamiltonian_filter_support_length hp I] at hwalk
  have hfun : (fun x : α => !decide (x ∈ I)) =
      (fun x : α => decide (x ∈ Finset.univ \ I)) := by
    funext x
    by_cases hx : x ∈ I <;> simp [hx]
  rw [hfun, isHamiltonian_filter_support_length hp (Finset.univ \ I)] at hwalk
  have hsub : Finset.univ \ I ⊆ S := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    exact (hcov v).resolve_left hv.2
  have hle : (Finset.univ \ I).card ≤ S.card := Finset.card_le_card hsub
  have hite : (if a ∈ I then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  omega

/-- General Bipartite Hamiltonian Path Balance Theorem:
If `G` has a bipartition `(A, B)` (`∀ v, v ∈ A ∨ v ∈ B`, `A` independent, `B` independent)
and admits a Hamiltonian walk `p`, then `A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1`. -/
theorem bipartite_isHamiltonian_card_balance {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (A B : Finset α)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    {a b : α} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 :=
  ⟨isHamiltonian_indep_card_le_cover_add_one G A B hcov hA hp,
   isHamiltonian_indep_card_le_cover_add_one G B A (fun v => (hcov v).symm) hB hp⟩

/-- Bipartite 2-Coloring Formulation of the Hamiltonian Path Balance Theorem. -/
theorem coloring_two_isHamiltonian_card_balance {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (c : G.Coloring (Fin 2))
    {a b : α} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    let A := Finset.univ.filter (fun v => c v = 0)
    let B := Finset.univ.filter (fun v => c v = 1)
    A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by
  let A := Finset.univ.filter (fun v => c v = 0)
  let B := Finset.univ.filter (fun v => c v = 1)
  have hcov : ∀ v : α, v ∈ A ∨ v ∈ B := by
    intro v
    match hcv : c v with
    | ⟨0, _⟩ => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
    | ⟨1, _⟩ => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
  have hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact c.valid hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    exact c.valid hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  exact bipartite_isHamiltonian_card_balance G A B hcov hA hB hp

/-- Members of `comps` intersected by the vertex list `l`. -/
def touchedComponents {α : Type*} [DecidableEq α]
    (comps : Finset (Finset α)) (l : List α) : Finset (Finset α) :=
  comps.filter (fun U => ∃ x ∈ l, x ∈ U)

/-- Walk-level Chvatal toughness bound on the number of separated vertex subsets visited. -/
lemma walk_touchedComponents_card_le {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    (comps : Finset (Finset α))
    (hpair : ∀ U ∈ comps, ∀ W ∈ comps, U ≠ W → Disjoint U W)
    (hnoedge : ∀ U ∈ comps, ∀ W ∈ comps, U ≠ W → ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w)
    {a b : α} (p : G.Walk a b) :
    (touchedComponents comps p.support).card ≤
      (p.support.filter (fun x => !decide (∃ U ∈ comps, x ∈ U))).length +
        if ∃ U ∈ comps, a ∈ U then 1 else 0 := by
  induction p with
  | @nil u =>
    rw [Walk.support_nil]
    by_cases hu : ∃ U ∈ comps, u ∈ U
    · rcases hu with ⟨U₀, hU₀, hu₀⟩
      have hsub : touchedComponents comps [u] ⊆ {U₀} := by
        intro W hW
        simp only [touchedComponents, Finset.mem_filter, List.mem_singleton, exists_eq_left] at hW
        rw [Finset.mem_singleton]
        by_contra hne
        exact Finset.disjoint_left.mp (hpair W hW.1 U₀ hU₀ hne) hW.2 hu₀
      have hc : (touchedComponents comps [u]).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hex : ∃ U ∈ comps, u ∈ U := ⟨U₀, hU₀, hu₀⟩
      simp only [hex, ↓reduceIte]
      omega
    · have hemp : touchedComponents comps [u] = ∅ := by
        ext W
        simp only [touchedComponents, Finset.mem_filter, List.mem_singleton, exists_eq_left,
          Finset.notMem_empty, iff_false, not_and]
        intro hW huW
        exact hu ⟨W, hW, huW⟩
      have hlen : ([u].filter (fun x => !decide (∃ U ∈ comps, x ∈ U))).length = 1 := by
        simp [hu]
      rw [hemp, Finset.card_empty, hlen]
      simp only [hu, ↓reduceIte]
      omega
  | @cons u v w hadj q ih =>
    rw [Walk.support_cons]
    by_cases hu : ∃ U ∈ comps, u ∈ U
    · rcases hu with ⟨U₀, hU₀, hu₀⟩
      have hexu : ∃ U ∈ comps, u ∈ U := ⟨U₀, hU₀, hu₀⟩
      simp only [hexu, ↓reduceIte]
      have hlen : ((u :: q.support).filter (fun x => !decide (∃ U ∈ comps, x ∈ U))).length =
          (q.support.filter (fun x => !decide (∃ U ∈ comps, x ∈ U))).length := by
        simp [hexu]
      rw [hlen]
      have hsub : touchedComponents comps (u :: q.support) ⊆
          insert U₀ (touchedComponents comps q.support) := by
        intro W hW
        simp only [touchedComponents, Finset.mem_filter, List.mem_cons] at hW
        rw [Finset.mem_insert]
        rcases hW with ⟨hWc, x, rfl | hxq, hxW⟩
        · left
          by_contra hne
          exact Finset.disjoint_left.mp (hpair W hWc U₀ hU₀ hne) hxW hu₀
        · right
          exact Finset.mem_filter.mpr ⟨hWc, x, hxq, hxW⟩
      by_cases hv : ∃ W ∈ comps, v ∈ W
      · rcases hv with ⟨W₀, hW₀, hv₀⟩
        have hexv : ∃ W ∈ comps, v ∈ W := ⟨W₀, hW₀, hv₀⟩
        simp only [hexv, ↓reduceIte] at ih
        have hEq : U₀ = W₀ := by
          by_contra hne
          exact hnoedge U₀ hU₀ W₀ hW₀ hne u hu₀ v hv₀ hadj
        have hvU₀ : v ∈ U₀ := hEq ▸ hv₀
        have hv_sup : v ∈ q.support := by cases q <;> simp
        have hU₀_mem : U₀ ∈ touchedComponents comps q.support :=
          Finset.mem_filter.mpr ⟨hU₀, v, hv_sup, hvU₀⟩
        rw [Finset.insert_eq_of_mem hU₀_mem] at hsub
        have hc := Finset.card_le_card hsub
        omega
      · simp only [hv, ↓reduceIte] at ih
        have hc : (touchedComponents comps (u :: q.support)).card ≤
            (touchedComponents comps q.support).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
    · simp only [hu, ↓reduceIte]
      have hlen : ((u :: q.support).filter (fun x => !decide (∃ U ∈ comps, x ∈ U))).length =
          (q.support.filter (fun x => !decide (∃ U ∈ comps, x ∈ U))).length + 1 := by
        simp [hu]
      rw [hlen]
      have heq : touchedComponents comps (u :: q.support) = touchedComponents comps q.support := by
        ext W
        simp only [touchedComponents, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hWc, x, rfl | hxq, hxW⟩
          · exact absurd ⟨W, hWc, hxW⟩ hu
          · exact ⟨hWc, x, hxq, hxW⟩
        · rintro ⟨hWc, x, hxq, hxW⟩
          exact ⟨hWc, x, Or.inr hxq, hxW⟩
      rw [heq]
      have hite : (if ∃ W ∈ comps, v ∈ W then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      omega

/-- General Chvatal 1-Toughness / Cut-Set Hamiltonian Path Obstruction:
If `S` is a cut set and `comps` is a family of pairwise-disjoint nonempty vertex subsets
with no `G`-edges between distinct members of `comps` such that every vertex outside `S` lies in
some member of `comps`, then existence of a Hamiltonian walk in `G` forces
`comps.card ≤ S.card + 1`. -/
theorem cutset_disjoint_components_le_card_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (comps : Finset (Finset α))
    (hne : ∀ U ∈ comps, U.Nonempty)
    (hpair : ∀ U ∈ comps, ∀ W ∈ comps, U ≠ W → Disjoint U W)
    (hnoedge : ∀ U ∈ comps, ∀ W ∈ comps, U ≠ W → ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w)
    (hcov : ∀ v : α, v ∈ S ∨ ∃ U ∈ comps, v ∈ U)
    {a b : α} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    comps.card ≤ S.card + 1 := by
  have hwalk := walk_touchedComponents_card_le G comps hpair hnoedge p
  have hall : touchedComponents comps p.support = comps := by
    ext U
    simp only [touchedComponents, Finset.mem_filter, and_iff_left_iff_imp]
    intro hU
    rcases hne U hU with ⟨x, hxU⟩
    exact ⟨x, hp.mem_support x, hxU⟩
  rw [hall] at hwalk
  let rem := Finset.univ.filter (fun x : α => ¬ ∃ U ∈ comps, x ∈ U)
  have hfun : (fun x : α => !decide (∃ U ∈ comps, x ∈ U)) =
      (fun x : α => decide (x ∈ rem)) := by
    funext x
    by_cases hx : ∃ U ∈ comps, x ∈ U
    · have hxr : x ∉ rem := fun h => (Finset.mem_filter.mp h).2 hx
      rw [decide_eq_true hx, decide_eq_false hxr]
      rfl
    · have hxr : x ∈ rem := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [decide_eq_false hx, decide_eq_true hxr]
      rfl
  rw [hfun, isHamiltonian_filter_support_length hp rem] at hwalk
  have hsub : rem ⊆ S := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    exact (hcov v).resolve_right hv'
  have hrem_le : rem.card ≤ S.card := Finset.card_le_card hsub
  have hite : (if ∃ U ∈ comps, a ∈ U then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  omega

end HamiltonianObstructions

/-! ## Section 2: Acyclic / Tree Satisfaction and Small-Order Structural Theorems -/

section AcyclicAndSmallOrder

/-- The median of the complement degree sequence in WOWII Conjecture 204 is always nonnegative. -/
lemma complement_median_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    let d := degreeSequence Gᶜ
    let n := Fintype.card α
    (0 : ℝ) ≤
      if Odd n then (d.getD (n / 2) 0 : ℝ)
      else ((d.getD (n / 2 - 1) 0 : ℝ) + (d.getD (n / 2) 0 : ℝ)) / 2 := by
  dsimp only
  split_ifs
  · exact Nat.cast_nonneg _
  · have h1 : (0 : ℝ) ≤ ((degreeSequence Gᶜ).getD (Fintype.card α / 2 - 1) 0 : ℝ) :=
      Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((degreeSequence Gᶜ).getD (Fintype.card α / 2) 0 : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- Any acyclic graph contains no induced cycle of length `k ≥ 3`. -/
theorem induced_cycles_empty_of_isAcyclic {α : Type*} (G : SimpleGraph α)
    (hacyc : G.IsAcyclic) :
    {k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} = ∅ := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hk ⟨f⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  have hca : (cycleGraph (m + 3)).IsAcyclic := SimpleGraph.IsAcyclic.embedding f hacyc
  exact hca (cycleGraph.cycle m) cycleGraph.isCycle_cycle

/-- On any acyclic graph, the induced-cycle supremum `circ_ind(G)` is `0`. -/
theorem sSup_induced_cycles_eq_zero_of_isAcyclic {α : Type*} (G : SimpleGraph α)
    (hacyc : G.IsAcyclic) :
    sSup {k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} = 0 := by
  rw [induced_cycles_empty_of_isAcyclic G hacyc, csSup_empty]
  rfl

/-- Acyclic Graph Satisfaction Theorem:
Every finite acyclic simple graph `G` (`G.IsAcyclic`) satisfies WOWII Conjecture 204 vacuously,
because `circ_ind(G) = 0` whereas `2 + median(Gᶜ) ≥ 2`. -/
theorem acyclic_satisfies_conjecture204 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    let d := degreeSequence Gᶜ
    let n := Fintype.card α
    let median : ℝ :=
      if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
    2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
      ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro d n median hineq
  exfalso
  have hmed : (0 : ℝ) ≤ median := complement_median_nonneg G
  rw [sSup_induced_cycles_eq_zero_of_isAcyclic G hacyc, Nat.cast_zero] at hineq
  linarith

/-- Tree Satisfaction Theorem:
Every finite tree (`G.IsTree`) satisfies WOWII Conjecture 204. -/
theorem tree_satisfies_conjecture204 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (htree : G.IsTree) :
    let d := degreeSequence Gᶜ
    let n := Fintype.card α
    let median : ℝ :=
      if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
    2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
      ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  acyclic_satisfies_conjecture204 G htree.isAcyclic

/-- Every induced cycle in a finite graph `G` has order at most `Fintype.card α`. -/
lemma indContained_cycleGraph_le_card {α : Type*} [Fintype α]
    (G : SimpleGraph α) {k : ℕ} (h : (cycleGraph k).IsIndContained G) :
    k ≤ Fintype.card α := by
  rcases h with ⟨f⟩
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- The set of induced cycle lengths of a finite graph is bounded above by `Fintype.card α`. -/
lemma indContained_cycleGraph_bddAbove {α : Type*} [Fintype α] (G : SimpleGraph α) :
    BddAbove {k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} :=
  ⟨Fintype.card α, fun _ hk => indContained_cycleGraph_le_card G hk.2⟩

/-- If `G` on `n ≥ 3` vertices contains an induced `n`-cycle, `G` admits a Hamiltonian walk. -/
theorem has_hamiltonian_walk_of_indContained_cycle_card {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hcard : 3 ≤ Fintype.card α)
    (hind : (cycleGraph (Fintype.card α)).IsIndContained G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hham : G.IsHamiltonian :=
    (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (G := G) hcard).mpr hind.isContained
  obtain ⟨a, p, hp⟩ := hham (by omega)
  exact ⟨_, _, p.tail, hp.isHamiltonian_tail⟩

/-- If `G` is connected on `k + 1` vertices (`k ≥ 3`) and contains an induced `k`-cycle,
then `G` admits a Hamiltonian walk (by stepping from the unique external vertex into the cycle
and traversing the `k`-cycle). -/
theorem has_hamiltonian_walk_of_indContained_cycle_card_sub_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected) {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card α = k + 1) (hind : (cycleGraph k).IsIndContained G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rcases hind with ⟨f⟩
  let S : Finset α := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ S)
  have hrem_card : (Finset.univ \ S).card = 1 := by
    have hsum : (Finset.univ \ S).card + S.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv₀_notS : v₀ ∉ S := by
    have hv₀_in : v₀ ∈ Finset.univ \ S := by rw [hv₀_eq]; simp
    exact (Finset.mem_sdiff.mp hv₀_in).2
  have hmemS_of_ne : ∀ u : α, u ≠ v₀ → u ∈ S := by
    intro u hu
    by_contra hnot
    have hu_in : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩
    rw [hv₀_eq, Finset.mem_singleton] at hu_in
    exact hu hu_in
  let i₀ : Fin k := ⟨0, by omega⟩
  have hne₀ : v₀ ≠ f i₀ := by
    intro hEq
    apply hv₀_notS
    rw [hEq]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i₀)
  have hex_adj : ∃ i : Fin k, G.Adj v₀ (f i) := by
    obtain ⟨w⟩ := hconn.preconnected v₀ (f i₀)
    cases w with
    | nil => exact absurd rfl hne₀
    | @cons _ u _ hadj _ =>
      have huv : u ≠ v₀ := (G.ne_of_adj hadj).symm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hmemS_of_ne u huv)
      exact ⟨i, hadj⟩
  obtain ⟨i, hadj⟩ := hex_adj
  have : Nontrivial (Fin k) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by
      have hv := congrArg Fin.val h; simp at hv⟩⟩
  have hcyc_ham : (cycleGraph k).IsHamiltonian := SimpleGraph.isHamiltonian_cycleGraph hk
  obtain ⟨c, hc⟩ := hcyc_ham.exists_isHamiltonianCycle i
  let q₀ := c.tail.reverse
  have hq₀ : q₀.IsHamiltonian := hc.isHamiltonian_tail.reverse
  let P := Walk.cons hadj (q₀.map f.toHom)
  have hP_sup : P.support = v₀ :: q₀.support.map f := by
    simp [P, Walk.support_cons, Walk.support_map]
  have hP_nodup : P.support.Nodup := by
    rw [hP_sup, List.nodup_cons]
    refine ⟨?_, hq₀.isPath.support_nodup.map f.injective⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨j, _, hfj⟩
    exact hv₀_notS (hfj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
  have hP_mem : ∀ u : α, u ∈ P.support := by
    intro u
    rw [hP_sup, List.mem_cons]
    by_cases hu : u = v₀
    · exact Or.inl hu
    · right
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hmemS_of_ne u hu)
      exact List.mem_map.mpr ⟨j, hq₀.mem_support j, rfl⟩
  exact ⟨_, _, P, (Walk.IsPath.mk' hP_nodup).isHamiltonian_of_mem hP_mem⟩

/-- Small-Order Satisfaction Theorem (`|V(G)| ≤ 4`):
Every connected simple graph `G` with `|V(G)| ≤ 4` satisfies WOWII Conjecture 204. -/
theorem no_counterexample_card_le_four {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected)
    (hle4 : Fintype.card α ≤ 4) :
    let d := degreeSequence Gᶜ
    let n := Fintype.card α
    let median : ℝ :=
      if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
    2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
      ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro d n median hineq
  let S := {k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G}
  have hmed : (0 : ℝ) ≤ median := complement_median_nonneg G
  have hposR : (0 : ℝ) < ((sSup S : ℕ) : ℝ) := by linarith
  have hpos : 0 < sSup S := by exact_mod_cast hposR
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : sSup S = 0 := by
      rw [hemp, csSup_empty]
      rfl
    omega
  have hmem : sSup S ∈ S := Nat.sSup_mem hne (indContained_cycleGraph_bddAbove G)
  have hk3 : 3 ≤ sSup S := hmem.1
  have hkle : sSup S ≤ Fintype.card α := indContained_cycleGraph_le_card G hmem.2
  rcases show sSup S = Fintype.card α ∨ Fintype.card α = sSup S + 1 by omega with heq | hsub1
  · have hind' : (cycleGraph (Fintype.card α)).IsIndContained G := heq ▸ hmem.2
    exact has_hamiltonian_walk_of_indContained_cycle_card G (by omega) hind'
  · exact has_hamiltonian_walk_of_indContained_cycle_card_sub_one G hconn hk3 hsub1 hmem.2

end AcyclicAndSmallOrder

/-! ## Section 3: The 8-Vertex Bipartite Witness `G8` and Full Proof of `conjecture204` -/

section CounterexampleFin8

/-- Boolean adjacency matrix of the 8-vertex bipartite counterexample `G8`:
parts `A8 = {0, 1, 2}` and `B8 = {3, 4, 5, 6, 7}`, where `3, 4` are adjacent to `{0, 1, 2}`
and `5, 6, 7` are adjacent to `{0, 1}`, `{0, 2}`, `{1, 2}` respectively. -/
def G8AdjBool (u v : Fin 8) : Bool :=
  match u.val, v.val with
  | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
  | 1, 3 | 1, 4 | 1, 5 | 1, 7 => true
  | 2, 3 | 2, 4 | 2, 6 | 2, 7 => true
  | 3, 0 | 3, 1 | 3, 2 => true
  | 4, 0 | 4, 1 | 4, 2 => true
  | 5, 0 | 5, 1 => true
  | 6, 0 | 6, 2 => true
  | 7, 1 | 7, 2 => true
  | _, _ => false

lemma G8AdjBool_symm : ∀ u v : Fin 8, G8AdjBool u v = true → G8AdjBool v u = true := by
  decide

lemma G8AdjBool_irrefl : ∀ u : Fin 8, G8AdjBool u u ≠ true := by
  decide

/-- The 8-vertex bipartite counterexample `G8` on `Fin 8`. -/
def G8 : SimpleGraph (Fin 8) where
  Adj u v := G8AdjBool u v = true
  symm := ⟨G8AdjBool_symm⟩
  loopless := ⟨G8AdjBool_irrefl⟩

instance : DecidableRel G8.Adj := fun u v => inferInstanceAs (Decidable (G8AdjBool u v = true))

/-- Left part `A8 = {0, 1, 2}` of `G8`. -/
def A8 : Finset (Fin 8) := {0, 1, 2}

/-- Right part `B8 = {3, 4, 5, 6, 7}` of `G8`. -/
def B8 : Finset (Fin 8) := {3, 4, 5, 6, 7}

/-- `G8` is connected. -/
theorem G8_connected : G8.Connected := by
  have : Nonempty (Fin 8) := ⟨0⟩
  refine ⟨fun u w => ?_⟩
  have hreach : ∀ x : Fin 8, G8.Reachable x 0 := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact (show G8.Adj 1 3 by decide).reachable.trans (show G8.Adj 3 0 by decide).reachable
    · exact (show G8.Adj 2 3 by decide).reachable.trans (show G8.Adj 3 0 by decide).reachable
    · exact (show G8.Adj 3 0 by decide).reachable
    · exact (show G8.Adj 4 0 by decide).reachable
    · exact (show G8.Adj 5 0 by decide).reachable
    · exact (show G8.Adj 6 0 by decide).reachable
    · exact (show G8.Adj 7 1 by decide).reachable.trans
        ((show G8.Adj 1 3 by decide).reachable.trans (show G8.Adj 3 0 by decide).reachable)
  exact (hreach u).trans (hreach w).symm

/-- The complement `G8ᶜ` has sorted degree sequence `[3, 3, 3, 4, 4, 5, 5, 5]`. -/
theorem G8_compl_degreeSequence :
    degreeSequence G8ᶜ = [3, 3, 3, 4, 4, 5, 5, 5] := by
  have huniv : (Finset.univ : Finset (Fin 8)).val = ↑(List.finRange 8) :=
    congrArg Finset.val (show (Finset.univ : Finset (Fin 8)) =
      ⟨↑(List.finRange 8), Multiset.coe_nodup.mpr (List.nodup_finRange 8)⟩ by ext x; simp)
  have hdeg : ∀ v : Fin 8, G8ᶜ.degree v = (Finset.univ.filter (fun w => G8ᶜ.Adj v w)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have hmap : (List.finRange 8).map (fun v : Fin 8 => G8ᶜ.degree v) =
      [3, 3, 3, 4, 4, 5, 5, 5] := by
    rw [List.map_congr_left (fun v _ => hdeg v)]
    decide
  have hcoe : (↑(degreeSequence G8ᶜ) : Multiset ℕ) = ↑([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ) := by
    unfold SimpleGraph.degreeSequence
    rw [Multiset.sort_eq, huniv, Multiset.map_coe, hmap]
  have hperm : (degreeSequence G8ᶜ).Perm [3, 3, 3, 4, 4, 5, 5, 5] :=
    Multiset.coe_eq_coe.mp hcoe
  have hpair1 : (degreeSequence G8ᶜ).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  have hpair2 : ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).Pairwise (· ≤ ·) := by
    decide
  exact hperm.eq_of_pairwise' hpair1 hpair2

/-- Explicit vertex embedding `Fin 6 → Fin 8` realizing the induced 6-cycle
`0 - 5 - 1 - 7 - 2 - 6` (`a - x_3 - b - x_5 - c - x_4`) in `G8`. -/
def G8Cycle6Map : Fin 6 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 6

lemma G8Cycle6Map_injective : Function.Injective G8Cycle6Map := by
  decide

lemma G8Cycle6Map_adj_iff :
    ∀ i j : Fin 6, G8.Adj (G8Cycle6Map i) (G8Cycle6Map j) ↔ (cycleGraph 6).Adj i j := by
  decide

/-- Graph embedding `cycleGraph 6 ↪g G8`. -/
def G8Cycle6Embedding : cycleGraph 6 ↪g G8 where
  toFun := G8Cycle6Map
  inj' := G8Cycle6Map_injective
  map_rel_iff' := by
    intro i j
    exact G8Cycle6Map_adj_iff i j

/-- `cycleGraph 6` is inducingly contained in `G8`. -/
theorem G8_cycleGraph6_isIndContained : (cycleGraph 6).IsIndContained G8 :=
  ⟨G8Cycle6Embedding⟩

/-- `6 ≤ circ_ind(G8)`. -/
theorem G8_six_le_sSup_induced_cycles :
    6 ≤ sSup {k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G8} :=
  le_csSup (indContained_cycleGraph_bddAbove G8) ⟨by omega, G8_cycleGraph6_isIndContained⟩

/-- `G8` has no Hamiltonian walk, proved via `bipartite_isHamiltonian_card_balance`
(`|A8| = 3`, `|B8| = 5`, contradicting `5 ≤ 3 + 1`). -/
theorem G8_not_exists_isHamiltonian :
    ¬ ∃ a b : Fin 8, ∃ p : G8.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hcov : ∀ v : Fin 8, v ∈ A8 ∨ v ∈ B8 := by decide
  have hA : ∀ x ∈ A8, ∀ y ∈ A8, ¬ G8.Adj x y := by decide
  have hB : ∀ x ∈ B8, ∀ y ∈ B8, ¬ G8.Adj x y := by decide
  have hbal := bipartite_isHamiltonian_card_balance G8 A8 B8 hcov hA hB hp
  have hAc : A8.card = 3 := by decide
  have hBc : B8.card = 5 := by decide
  omega

/-- Alternate proof that `G8` has no Hamiltonian walk via Chvatal's cut-set lemma
(`S = {0, 1, 2}` of size `3` separates `5` isolated singletons `{3}, {4}, {5}, {6}, {7}`). -/
theorem G8_not_exists_isHamiltonian_via_cutset :
    ¬ ∃ a b : Fin 8, ∃ p : G8.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  let comps : Finset (Finset (Fin 8)) := B8.image (fun x => ({x} : Finset (Fin 8)))
  have hB_indep : ∀ x ∈ B8, ∀ y ∈ B8, ¬ G8.Adj x y := by decide
  have hAB_cov : ∀ v : Fin 8, v ∈ A8 ∨ v ∈ B8 := by decide
  have hne : ∀ U ∈ comps, U.Nonempty := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    exact ⟨x, Finset.mem_singleton_self x⟩
  have hpair : ∀ U ∈ comps, ∀ W ∈ comps, U ≠ W → Disjoint U W := by
    intro U hU W hW hUW
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hW with ⟨y, _, rfl⟩
    rw [Finset.disjoint_singleton]
    intro hxy
    exact hUW (congrArg _ hxy)
  have hnoedge : ∀ U ∈ comps, ∀ W ∈ comps, U ≠ W → ∀ u ∈ U, ∀ w ∈ W, ¬ G8.Adj u w := by
    intro U hU W hW _ u hu w hw
    rcases Finset.mem_image.mp hU with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hW with ⟨y, hy, rfl⟩
    rw [Finset.mem_singleton] at hu hw
    subst hu hw
    exact hB_indep u hx w hy
  have hcov : ∀ v : Fin 8, v ∈ A8 ∨ ∃ U ∈ comps, v ∈ U := by
    intro v
    rcases hAB_cov v with hvA | hvB
    · exact Or.inl hvA
    · exact Or.inr ⟨{v}, Finset.mem_image_of_mem _ hvB, Finset.mem_singleton_self v⟩
  have hcut := cutset_disjoint_components_le_card_add_one G8 A8 comps hne hpair hnoedge hcov hp
  have hcc : comps.card = 5 := by
    have hinj : Function.Injective (fun x : Fin 8 => ({x} : Finset (Fin 8))) :=
      fun _ _ h => Finset.singleton_injective h
    rw [Finset.card_image_of_injective B8 hinj]
    decide
  have hAc : A8.card = 3 := by decide
  omega

/-- Exact value of the maximum induced cycle order of `G8`: `circ_ind(G8) = 6`. -/
theorem G8_sSup_induced_cycles_eq_six :
    sSup {k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G8} = 6 := by
  apply le_antisymm
  · have hne6 : ({k : ℕ | 3 ≤ k ∧ (cycleGraph k).IsIndContained G8}).Nonempty :=
      ⟨6, ⟨by omega, G8_cycleGraph6_isIndContained⟩⟩
    apply csSup_le hne6
    rintro k ⟨hk3, hind⟩
    have hle8 : k ≤ 8 := by
      simpa [Fintype.card_fin] using indContained_cycleGraph_le_card G8 hind
    by_contra hgt6
    rcases show k = 7 ∨ k = 8 by omega with rfl | rfl
    · exact G8_not_exists_isHamiltonian
        (has_hamiltonian_walk_of_indContained_cycle_card_sub_one G8 G8_connected
          (by omega) (Fintype.card_fin 8) hind)
    · have hc8 : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
      have hind8 : (cycleGraph (Fintype.card (Fin 8))).IsIndContained G8 := by
        rw [hc8]
        exact hind
      exact G8_not_exists_isHamiltonian
        (has_hamiltonian_walk_of_indContained_cycle_card G8 (by rw [hc8]; omega) hind8)
  · exact G8_six_le_sSup_induced_cycles

/--
WOWII Conjecture 204 (FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean,
upstream SHA 259dfad2929b5cf4ca0596620501def4e8913198):
Refuted by the 8-vertex connected bipartite graph `G8` (`median(G8ᶜ) = 4`,
`circ_ind(G8) = 6 = 2 + 4`, and no Hamiltonian walk since `|B8| = 5 > 3 + 1 = |A8| + 1`).
-/
theorem conjecture204 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      2 + median ≤ (sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} : ℕ) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro h
  have hcard : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
  have h1lt : 1 < Fintype.card (Fin 8) := by rw [hcard]; omega
  have hineq :
      (2 : ℝ) +
        (if Odd (Fintype.card (Fin 8)) then
          ((degreeSequence G8ᶜ).getD (Fintype.card (Fin 8) / 2) 0 : ℝ)
        else
          (((degreeSequence G8ᶜ).getD (Fintype.card (Fin 8) / 2 - 1) 0 : ℝ) +
            ((degreeSequence G8ᶜ).getD (Fintype.card (Fin 8) / 2) 0 : ℝ)) / 2) ≤
        ((sSup {k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G8} : ℕ) : ℝ) := by
    have hnotodd : ¬ Odd 8 := by decide
    rw [hcard, G8_compl_degreeSequence, G8_sSup_induced_cycles_eq_six]
    simp only [hnotodd, ↓reduceIte]
    have hd3 : ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (8 / 2 - 1) 0 = 4 := rfl
    have hd4 : ([3, 3, 3, 4, 4, 5, 5, 5] : List ℕ).getD (8 / 2) 0 = 4 := rfl
    rw [hd3, hd4]
    norm_num
  exact G8_not_exists_isHamiltonian (h (Fin 8) G8 G8_connected h1lt hineq)

end CounterexampleFin8

end WrittenOnTheWallII.GraphConjecture204
