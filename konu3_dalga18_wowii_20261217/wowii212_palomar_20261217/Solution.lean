module

/-
What this file proves:
1. `walk_adj_support_getElem`: Consecutive vertices in `p.support` of any walk `p` in a simple
   graph `G` are adjacent in `G`.
2. `components_le_cutset_add_one` (Chvatal 1-Toughness Hamiltonian Path Obstruction Theorem):
   For any simple graph `G`, vertex cutset `S : Finset α`, and `k` pairwise-disjoint nonempty
   subsets `C 0, ..., C (k - 1)` of `V \ S` closed under `G`-adjacency outside `S`
   (`∀ u ∈ C i, ∀ w, G.Adj u w → w ∈ C i ∪ S`), existence of a Hamiltonian walk `p.IsHamiltonian`
   implies `k ≤ S.card + 1`.
3. `not_exists_hamiltonian_walk_of_toughness_obstruction`: Whenever `S.card + 1 < k` under those
   hypotheses, `G` admits no Hamiltonian walk.
4. `WrittenOnTheWallII.GraphConjecture212.conjecture212`: Exact refutation of WOWII Conjecture 212
   (`FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean`, upstream SHA
   `647d51bbda742eb400a5e5475a57ee212e98b509`) via the 11-vertex 24-edge connected witness `G11`
   with cutset `S = {9, 10}` (`|S| = 2`), four `S`-separated nonempty subsets `{2}`, `{3}`, `{4}`,
   `{0, 1, 5, 6, 7, 8}` (`4 ≤ 3` contradiction), complement degree sequence
   `[3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8]` (median `4`), minimum-degree vertex set
   `A = {1, 2, 3, 4, 5}`, and `|N(A) \ A| = 6 ≥ 2 * (4 - 1)`.

Verification invariants:
- Zero `sorry`, zero `native_decide`, zero meta commands, zero ASCII-36 characters.
- Permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

section ChvatalToughnessObstruction

/-- Consecutive entries in the support list of any walk `p` are adjacent in `G`. -/
theorem walk_adj_support_getElem {α : Type*} {G : SimpleGraph α}
    {a b : α} (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj (p.support[i]'(Nat.lt_of_succ_lt hi)) (p.support[i + 1]'hi) := by
  induction p generalizing i with
  | nil =>
    simp at hi
  | @cons u v w hadj q ih =>
    cases i with
    | zero =>
      cases q with
      | nil => simpa using hadj
      | cons _ _ => simpa using hadj
    | succ j =>
      have hj : j + 1 < q.support.length := by simpa using hi
      simpa using ih j hj

/--
Chvatal 1-Toughness Hamiltonian Path Obstruction Theorem:
If `S : Finset α` is a vertex cutset and `C : Fin k → Finset α` is a family of `k`
pairwise-disjoint nonempty subsets of `V \ S` such that every neighbour of every `u ∈ C i`
lies in `C i ∪ S`, then the existence of a Hamiltonian walk `p.IsHamiltonian` implies
`k ≤ S.card + 1`.

Proof: For each `i : Fin k`, let `m i` be the maximum index in `p.support` visiting `C i`.
If `(m i).val + 1 < p.support.length`, the vertex at `(m i).val + 1` is adjacent to
`p.support[(m i).val] ∈ C i`, cannot lie in `C i` by maximality of `m i`, and hence lies in `S`.
Mapping `i` to `some (p.support[(m i).val + 1])` (or `none` when `m i` is the final index of
`p.support`) defines an injection `Fin k → Option α` into `insert none (S.image some)` by
`p.support.Nodup` and pairwise disjointness of `C`.
-/
theorem components_le_cutset_add_one {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) {k : ℕ} (C : Fin k → Finset α)
    (hdisjS : ∀ i, Disjoint (C i) S)
    (hpair : Pairwise fun i j => Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hclosed : ∀ i, ∀ u ∈ C i, ∀ w, G.Adj u w → w ∈ C i ∪ S)
    {a b : α} (p : G.Walk a b) (hp : p.IsHamiltonian) :
    k ≤ S.card + 1 := by
  let L := p.support
  have hnodup : L.Nodup := hp.isPath.support_nodup
  have hmemL : ∀ v : α, v ∈ L := hp.mem_support
  let idxSet : Fin k → Finset (Fin L.length) :=
    fun i => Finset.univ.filter fun t : Fin L.length => L[t.val] ∈ C i
  have hidx_ne : ∀ i : Fin k, (idxSet i).Nonempty := by
    intro i
    obtain ⟨u, hu⟩ := hne i
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp (hmemL u)
    refine ⟨⟨t, ht⟩, ?_⟩
    simp [idxSet, hget, hu]
  let m : Fin k → Fin L.length := fun i => (idxSet i).max' (hidx_ne i)
  have hm_mem : ∀ i : Fin k, L[(m i).val] ∈ C i := by
    intro i
    have h := Finset.max'_mem (idxSet i) (hidx_ne i)
    simpa [idxSet, m] using h
  have hu_not_S : ∀ i : Fin k, L[(m i).val] ∉ S :=
    fun i => Finset.disjoint_left.mp (hdisjS i) (hm_mem i)
  have hm_max : ∀ (i : Fin k) (t : Fin L.length), L[t.val] ∈ C i → t ≤ m i := by
    intro i t ht
    exact Finset.le_max' (idxSet i) t (by simp [idxSet, ht])
  have hm_inj : Function.Injective m := by
    intro i j hij
    by_contra hne_ij
    have hci : L[(m i).val] ∈ C i := hm_mem i
    have hcj : L[(m i).val] ∈ C j := by simpa [hij] using hm_mem j
    exact Finset.disjoint_left.mp (hpair hne_ij) hci hcj
  have hnext_mem_S : ∀ (i : Fin k) (h : (m i).val + 1 < L.length),
      L[(m i).val + 1]'h ∈ S := by
    intro i h
    have hadj : G.Adj (L[(m i).val]) (L[(m i).val + 1]'h) :=
      walk_adj_support_getElem p (m i).val h
    have hunion : L[(m i).val + 1]'h ∈ C i ∪ S :=
      hclosed i (L[(m i).val]) (hm_mem i) (L[(m i).val + 1]'h) hadj
    rcases Finset.mem_union.mp hunion with hci | hs
    · exfalso
      have hle : (⟨(m i).val + 1, h⟩ : Fin L.length) ≤ m i :=
        hm_max i ⟨(m i).val + 1, h⟩ hci
      have hle_val : (m i).val + 1 ≤ (m i).val := hle
      have _ := hu_not_S i
      omega
    · exact hs
  let φ : Fin k → Option α :=
    fun i => if h : (m i).val + 1 < L.length then some (L[(m i).val + 1]'h) else none
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    dsimp [φ] at hij
    split_ifs at hij with hi hj
    · injection hij with hval
      have hidx_eq : (m i).val + 1 = (m j).val + 1 :=
        (hnodup.getElem_inj_iff (i := (m i).val + 1) (j := (m j).val + 1)
          (hi := hi) (hj := hj)).mp hval
      apply hm_inj
      ext
      omega
    · apply hm_inj
      have hmi := (m i).isLt
      have hmj := (m j).isLt
      ext
      omega
  let T : Finset (Option α) := insert none (S.image some)
  have hφ_sub : Finset.univ.image φ ⊆ T := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    dsimp [φ, T]
    split_ifs with hi
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hnext_mem_S i hi))
    · exact Finset.mem_insert_self none _
  have hcard1 : k = (Finset.univ.image φ).card := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
  have hcard2 : (Finset.univ.image φ).card ≤ T.card := Finset.card_le_card hφ_sub
  have hcard3 : T.card ≤ S.card + 1 := by
    dsimp [T]
    have hins : (insert none (S.image some)).card ≤ (S.image some).card + 1 :=
      Finset.card_insert_le _ _
    have himg : (S.image some).card ≤ S.card := Finset.card_image_le
    omega
  omega

/-- Direct non-traceability corollary when a cutset `S` separates strictly more than
`S.card + 1` nonempty subsets. -/
theorem not_exists_hamiltonian_walk_of_toughness_obstruction {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) {k : ℕ} (C : Fin k → Finset α)
    (hdisjS : ∀ i, Disjoint (C i) S)
    (hpair : Pairwise fun i j => Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hclosed : ∀ i, ∀ u ∈ C i, ∀ w, G.Adj u w → w ∈ C i ∪ S)
    (hgt : S.card + 1 < k) :
    ¬ ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hle := components_le_cutset_add_one G S C hdisjS hpair hne hclosed p hp
  omega

end ChvatalToughnessObstruction

section WitnessG11

/-- The 24 undirected edges of the 11-vertex counterexample `G11`. -/
def edgePairs11 : List (Fin 11 × Fin 11) :=
  [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10),
   (1, 6), (1, 7),
   (2, 9), (2, 10),
   (3, 9), (3, 10),
   (4, 9), (4, 10),
   (5, 8),
   (6, 7), (6, 8), (6, 9), (6, 10),
   (7, 8), (7, 9), (7, 10),
   (8, 9), (8, 10)]

/-- Symmetric adjacency predicate for `G11`. -/
def adj11 (u v : Fin 11) : Bool :=
  decide ((u, v) ∈ edgePairs11) || decide ((v, u) ∈ edgePairs11)

/-- The 11-vertex 24-edge counterexample graph `G11`. -/
def G11 : SimpleGraph (Fin 11) where
  Adj u v := adj11 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G11.Adj := fun u v => by
  change Decidable (adj11 u v = true)
  infer_instance

/-- Every vertex of `G11` is reachable from `0` in at most two edges. -/
lemma g11_reachable_from_zero (v : Fin 11) : G11.Reachable 0 v := by
  fin_cases v
  · exact Reachable.refl 0
  · exact ⟨Walk.cons (by decide : G11.Adj 0 6) (Walk.cons (by decide : G11.Adj 6 1) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : G11.Adj 0 9) (Walk.cons (by decide : G11.Adj 9 2) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : G11.Adj 0 9) (Walk.cons (by decide : G11.Adj 9 3) Walk.nil)⟩
  · exact ⟨Walk.cons (by decide : G11.Adj 0 9) (Walk.cons (by decide : G11.Adj 9 4) Walk.nil)⟩
  · exact Adj.reachable (by decide : G11.Adj 0 5)
  · exact Adj.reachable (by decide : G11.Adj 0 6)
  · exact Adj.reachable (by decide : G11.Adj 0 7)
  · exact Adj.reachable (by decide : G11.Adj 0 8)
  · exact Adj.reachable (by decide : G11.Adj 0 9)
  · exact Adj.reachable (by decide : G11.Adj 0 10)

/-- `G11` is connected. -/
theorem g11_connected : G11.Connected :=
  Connected.mk fun u v => (g11_reachable_from_zero u).symm.trans (g11_reachable_from_zero v)

/-- The 2-vertex cutset `S = {9, 10}` in `G11`. -/
def cutset11 : Finset (Fin 11) := {9, 10}

/-- The four nonempty components `{2}`, `{3}`, `{4}`, `{0, 1, 5, 6, 7, 8}` of `G11 - {9, 10}`. -/
def comp11 : Fin 4 → Finset (Fin 11)
  | 0 => {2}
  | 1 => {3}
  | 2 => {4}
  | 3 => {0, 1, 5, 6, 7, 8}

/-- `G11` has no Hamiltonian path, by `components_le_cutset_add_one` (`4 ≤ 2 + 1` contradiction). -/
theorem g11_no_hamiltonian_path :
    ¬ ∃ a b : Fin 11, ∃ p : G11.Walk a b, p.IsHamiltonian := by
  refine not_exists_hamiltonian_walk_of_toughness_obstruction G11 cutset11 comp11 ?_ ?_ ?_ ?_ ?_
  · decide
  · intro i j hij
    revert hij
    revert i j
    decide
  · decide
  · decide
  · decide

/-- The sorted degree sequence of `G11ᶜ` is `[3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8]`. -/
theorem g11_compl_degreeSequence :
    degreeSequence G11ᶜ = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
  have hperm : (degreeSequence G11ᶜ).Perm [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
    rw [← Multiset.coe_eq_coe, degreeSequence, Multiset.sort_eq]
    decide
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)

/-- For `G11`, `A = {1, 2, 3, 4, 5}` (minimum degree `2`) and `|N(A) \ A| = 6`. -/
theorem g11_NA_sdiff_A_card :
    ((Finset.univ.filter fun v : Fin 11 =>
        ∃ u ∈ Finset.univ.filter (fun v : Fin 11 => G11.degree v = G11.minDegree),
          G11.Adj u v) \
      (Finset.univ.filter fun v : Fin 11 => G11.degree v = G11.minDegree)).card = 6 := by
  decide

end WitnessG11

/--
WOWII Conjecture 212 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean`,
upstream SHA `647d51bbda742eb400a5e5475a57ee212e98b509`):
Refutes the claim that every simple connected graph `G` on `n > 1` vertices satisfying
`2 * (median(Gᶜ) - 1) ≤ |N(A) \ A|` admits a Hamiltonian path.
-/
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  apply g11_no_hamiltonian_path
  apply hall (Fin 11) G11 g11_connected (by decide)
  have hodd : Odd (11 : ℕ) := ⟨5, by decide⟩
  simp only [Fintype.card_fin, hodd, ↓reduceIte, g11_compl_degreeSequence]
  norm_num [List.getD]
  decide

end WrittenOnTheWallII.GraphConjecture212
