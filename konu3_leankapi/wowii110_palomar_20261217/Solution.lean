module

/-
What this file proves:
1. `WrittenOnTheWallII.GraphConjecture110.conjecture110` (Section 3):
   Exact refutation of WOWII Conjecture 110 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture110.lean`,
   upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`,
   blob SHA `423a82b16b861b1107022711909823aa6a8e2c74`), proved via the unique 10-vertex, 24-edge
   connected minimum-order witness `G10` on `Fin 10`, establishing `G10.Connected`,
   `G10.indepNum = 4`, sorted descending degree sequence `[6, 6, 6, 6, 6, 6, 3, 3, 3, 3]`,
   `residue G10 = 2`, exact neighborhood independence sum `16` (`lamAvg = 8 / 5`), and
   `floor(((2 : R) + 1) * (8 / 5) - 1) = 3 < 4`.
2. Universal Structural Theory & Corona-Clique Satisfaction (`U202`, Sections 1-2):
   - `residueAux_replicate_block`: General Havel-Hakimi constant-block reduction identity
     `residueAux (List.replicate ((d + 2) * q) (d + 1) ++ rest) = residueAux (List.replicate ((d + 1) * q) d ++ rest)`
     whenever `rest` is sorted descending and bounded above by `d`.
   - `one_le_indepNeighborsCard_of_connected`, `one_le_lamAvg_of_connected`, and
     `residue_le_conjecture110_rhs_of_connected`: Every nontrivial connected finite simple graph
     satisfies `1 <= indepNeighborsCard G v` for all `v`, `1 <= lamAvg(G)`, and
     `(residue G : Z) <= floor(((residue G : R) + 1) * lamAvg(G) - 1)`.
   - `conjecture110_holds_of_indepNum_le_residue` (Favaron-Maheo-Sacle Threshold Theorem):
     Every nontrivial connected finite simple graph with `G.indepNum <= residue G` unconditionally
     satisfies Conjecture 110; hence every counterexample must satisfy `residue G < G.indepNum`.
   - `CoronaClique m` (`2m`-vertex corona of `K_m`, `m >= 1`): Proves `(CoronaClique m).Connected`,
     `(CoronaClique m).indepNum = m`, `residue (CoronaClique m) = m`, and
     `coronaClique_satisfies_conjecture110`.
3. Infinite Connected Ring-Octahedron Family `RingG10 t` & Unbounded Violation (`U202`, Section 4):
   - `RingG10 t` on `Fin t x Fin 10` (`10 * t` vertices, cyclic `(c, 4) -- (c + 1, 5)` linkage of
     `t` copies of `G10`): Proves `(RingG10 t).Connected` (`t >= 1`), `(RingG10 t).indepNum = 4 * t`,
     exact descending degree list `7^(2t), 6^(4t), 3^(4t)`, and exact neighborhood independence sum
     `18 * t` (`lamAvg = 9 / 5` for `t >= 2`).
   - `RingG10_28m_residue`: On `t = 28 * m` (`280 * m` vertices, `m >= 1`), 7-stage application of
     `residueAux_replicate_block` proves the closed form `residue (RingG10 (28 * m)) = 51 * m`.
   - `RingG10_28m_violation`, `unbounded_additive_violation_conjecture110`, and
     `no_small_multiplicative_repair_conjecture110`: Linear additive divergence
     `alpha - floor((residue + 1) * lamAvg - 1) >= 20 * m -> +infinity` and asymptotic
     multiplicative ratio `560 / 459 > 1`.

Verification invariants:
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero ASCII-36 characters.
- Permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/--
Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence.
Assumes the input list `s` is sorted descending.
Removes the first element `d`, decrements the next `d` elements by 1, and re-sorts the list descending.

Note: when `s` is the list of vertices arising from a simple graph, if the first index is `s` then
the degree list always has length at least `s+1` so this makes sense.
-/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    -- Split the rest into the part to decrement (first d elements) and the remaining part.
    let (to_decrement, remaining) := rest.splitAt d
    -- Decrement the elements
    let decremented := to_decrement.map (· - 1)
    -- Combine and re-sort descending.
    (decremented ++ remaining).mergeSort (· ≥ ·)

/--
`havelHakimiStep` drops the list length by exactly one on a nonempty list:
`(havelHakimiStep (d :: rest)).length = rest.length`. `splitAt` partitions `rest`,
and `map`, `++`, and `mergeSort` all preserve the total length while the head `d`
is dropped. This is the termination measure for the well-founded `residueAux` below.
-/
theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  rw [havelHakimiStep, List.splitAt_eq, List.length_mergeSort, List.length_append, List.length_map, ← List.length_append, List.take_append_drop]

/--
Auxiliary function to calculate the residue recursively.
Applies Havel-Hakimi steps until the sequence consists only of zeros or is empty.
Defined by well-founded recursion on the list length (via `havelHakimiStep_length_cons`),
so that it admits equational and inductive reasoning.
-/
def residueAux : List ℕ → ℕ
  | [] => 0        -- Empty sequence, residue is 0.
  | 0 :: s => 1 + s.length -- If the largest degree is 0 (and the list is sorted), all are 0.
  | d :: rest => residueAux (havelHakimiStep (d :: rest)) -- Apply one reduction step and recurse.
termination_by l => l.length
decreasing_by
  change (havelHakimiStep (d :: rest)).length < rest.length + 1
  rw [havelHakimiStep_length_cons]
  exact Nat.lt_succ_self rest.length

/--
Computes the residue of a graph `G`, i.e. the number of zeros remaining after iteratively
applying the Havel-Hakimi algorithm to the degree sequence until all remaining degrees are zero.
Starts with the descending degree sequence and applies the Havel-Hakimi process.
-/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Get the degree sequence sorted in descending order and apply `residueAux`.
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture110

open SimpleGraph Finset

/-! ### Section 1: Sorting, Havel-Hakimi Block-Reduction & Clique-Cover Helpers -/

section Helpers

lemma perm_eq_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], _, hp, _, _ => hp.nil_eq
  | _ :: _, [], hp, _, _ => hp.eq_nil
  | a :: as, b :: bs, hp, hpa, hpb => by
      have hab : a = b := by
        have ha_mem : a ∈ b :: bs := hp.subset (List.mem_cons_self ..)
        have hb_mem : b ∈ a :: as := hp.symm.subset (List.mem_cons_self ..)
        have h1 : a ≤ b := by
          rcases List.mem_cons.mp ha_mem with rfl | hmem
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpb).1 a hmem
        have h2 : b ≤ a := by
          rcases List.mem_cons.mp hb_mem with rfl | hmem
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpa).1 b hmem
        exact Nat.le_antisymm h1 h2
      subst hab
      congr 1
      exact perm_eq_of_pairwise_ge hp.cons_inv
        (List.pairwise_cons.mp hpa).2 (List.pairwise_cons.mp hpb).2

lemma mergeSort_ge_eq_of_perm {l target : List ℕ}
    (hperm : l.Perm target) (hpair : target.Pairwise (· ≥ ·)) :
    l.mergeSort (· ≥ ·) = target := by
  have hp1 : (l.mergeSort (· ≥ ·)).Perm target := (List.mergeSort_perm l _).trans hperm
  have hp2 : (l.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
    have hraw := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
    exact hraw.imp (by intro a b h; simpa only [decide_eq_true_eq] using h)
  exact perm_eq_of_pairwise_ge hp1 hp2 hpair

lemma multiset_sort_ge_eq {M : Multiset ℕ} {target : List ℕ}
    (hM : M = (target : Multiset ℕ)) (hpair : target.Pairwise (· ≥ ·)) :
    M.sort (· ≥ ·) = target := by
  have hcoe : ((M.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = (target : Multiset ℕ) := by
    rw [Multiset.sort_eq, hM]
  have hperm : (M.sort (· ≥ ·)).Perm target := Multiset.coe_eq_coe.mp hcoe
  exact perm_eq_of_pairwise_ge hperm (Multiset.pairwise_sort M (· ≥ ·)) hpair

lemma hh_step_eq (d : ℕ) (rest target : List ℕ)
    (hp : ((rest.take d).map (· - 1) ++ rest.drop d).Perm target)
    (hpair : target.Pairwise (· ≥ ·)) :
    havelHakimiStep (d :: rest) = target := by
  change (let (to_decrement, remaining) := rest.splitAt d;
    (to_decrement.map (· - 1) ++ remaining).mergeSort (· ≥ ·)) = target
  rw [List.splitAt_eq]
  exact mergeSort_ge_eq_of_perm hp hpair

lemma residueAux_nil : residueAux [] = 0 := by
  simp [residueAux]

lemma residueAux_zero_cons (s : List ℕ) : residueAux (0 :: s) = 1 + s.length := by
  simp [residueAux]

lemma residueAux_succ_cons (d : ℕ) (rest : List ℕ) :
    residueAux ((d + 1) :: rest) = residueAux (havelHakimiStep ((d + 1) :: rest)) := by
  simp [residueAux]

lemma residueAux_replicate_zero (k : ℕ) : residueAux (List.replicate k 0) = k := by
  cases k with
  | zero => exact residueAux_nil
  | succ k' =>
      rw [List.replicate_succ, residueAux_zero_cons, List.length_replicate]
      omega

lemma pairwise_replicate_ge (k a : ℕ) : (List.replicate k a).Pairwise (· ≥ ·) := by
  induction k with
  | zero => simp
  | succ k' ih =>
      rw [List.replicate_succ, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih⟩
      have h := List.eq_of_mem_replicate hx
      omega

lemma pairwise_replicate_append_ge {k a : ℕ} {rest : List ℕ}
    (hrest : rest.Pairwise (· ≥ ·)) (hle : ∀ x ∈ rest, x ≤ a) :
    (List.replicate k a ++ rest).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨pairwise_replicate_ge k a, hrest, ?_⟩
  intro x hx y hy
  rw [List.eq_of_mem_replicate hx]
  exact hle y hy

/-- Single Havel-Hakimi reduction step on a constant head block of size at least `d + 2`. -/
lemma havelHakimiStep_replicate_step (d k : ℕ) (rest : List ℕ)
    (hrest : rest.Pairwise (· ≥ ·)) (hle : ∀ x ∈ rest, x ≤ d) :
    havelHakimiStep (List.replicate (d + 2 + k) (d + 1) ++ rest) =
      List.replicate k (d + 1) ++ (List.replicate (d + 1) d ++ rest) := by
  have hdecomp :
      List.replicate (d + 2 + k) (d + 1) ++ rest =
        (d + 1) :: (List.replicate (d + 1) (d + 1) ++ (List.replicate k (d + 1) ++ rest)) := by
    have hadd : d + 2 + k = (d + 1 + k) + 1 := by omega
    rw [hadd, List.replicate_succ, List.replicate_add (d + 1) k, List.cons_append,
      List.append_assoc]
  rw [hdecomp]
  apply hh_step_eq
  · have hlen : d + 1 ≤ (List.replicate (d + 1) (d + 1)).length := by simp
    have hlen_le : (List.replicate (d + 1) (d + 1)).length ≤ d + 1 := by simp
    rw [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen,
      List.take_of_length_le hlen_le, List.drop_of_length_le hlen_le,
      List.nil_append, List.map_replicate, Nat.add_sub_cancel]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right rest
  · refine pairwise_replicate_append_ge (pairwise_replicate_append_ge hrest hle) ?_
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · have h := List.eq_of_mem_replicate hx1; omega
    · exact (hle x hx2).trans (Nat.le_succ d)

/-- **General Havel-Hakimi Constant-Block Reduction Theorem:**
Reducing `(d + 2) * q` leading copies of `d + 1` in `q` Havel-Hakimi steps produces
`(d + 1) * q` copies of `d` ahead of any descending tail `rest` bounded above by `d`. -/
theorem residueAux_replicate_block (d q : ℕ) (rest : List ℕ)
    (hrest : rest.Pairwise (· ≥ ·)) (hle : ∀ x ∈ rest, x ≤ d) :
    residueAux (List.replicate ((d + 2) * q) (d + 1) ++ rest) =
      residueAux (List.replicate ((d + 1) * q) d ++ rest) := by
  induction q generalizing rest with
  | zero => simp
  | succ q' ih =>
      have hmul : (d + 2) * (q' + 1) = d + 2 + (d + 2) * q' := by ring
      rw [hmul]
      have hcons :
          List.replicate (d + 2 + (d + 2) * q') (d + 1) ++ rest =
            (d + 1) :: (List.replicate (d + 1 + (d + 2) * q') (d + 1) ++ rest) := by
        have h1 : d + 2 + (d + 2) * q' = (d + 1 + (d + 2) * q') + 1 := by omega
        rw [h1, List.replicate_succ]
        rfl
      have hstep : havelHakimiStep (List.replicate (d + 2 + (d + 2) * q') (d + 1) ++ rest) =
          List.replicate ((d + 2) * q') (d + 1) ++ (List.replicate (d + 1) d ++ rest) :=
        havelHakimiStep_replicate_step d ((d + 2) * q') rest hrest hle
      have hres1 :
          residueAux (List.replicate (d + 2 + (d + 2) * q') (d + 1) ++ rest) =
            residueAux (havelHakimiStep (List.replicate (d + 2 + (d + 2) * q') (d + 1) ++ rest)) := by
        conv_lhs => rw [hcons]
        rw [residueAux_succ_cons, ← hcons]
      rw [hres1, hstep]
      have hrest' : (List.replicate (d + 1) d ++ rest).Pairwise (· ≥ ·) :=
        pairwise_replicate_append_ge hrest hle
      have hle' : ∀ x ∈ List.replicate (d + 1) d ++ rest, x ≤ d := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · have h := List.eq_of_mem_replicate hx1; omega
        · exact hle x hx2
      rw [ih (List.replicate (d + 1) d ++ rest) hrest' hle']
      rw [← List.append_assoc, ← List.replicate_add]
      have hmul2 : (d + 1) * q' + (d + 1) = (d + 1) * (q' + 1) := by ring
      rw [hmul2]

/-- **Clique-Partition Upper Bound on `indepNum`:**
If `f : V -> W` has the property that every fiber `f ⁻¹' {w}` is a clique in `H`,
then `H.indepNum <= Fintype.card W`. -/
lemma indepNum_le_of_clique_map {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (f : V → W)
    (hclique : ∀ u v : V, u ≠ v → f u = f v → H.Adj u v) :
    H.indepNum ≤ Fintype.card W := by
  unfold SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, rfl⟩⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    have hinj : Function.Injective (fun x : (s : Set V) => f x.1) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      by_contra hne
      have hval : x ≠ y := fun h => hne (Subtype.ext h)
      exact hs.isIndepSet hx hy hval (hclique x y hval hxy)
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe] using hcard

end Helpers

/-! ### Section 2: Universal Structural Theory & Corona-Clique Satisfaction (`U202`) -/

section UniversalTheory

/-- Every vertex in a nontrivial connected graph has at least one neighbour. -/
lemma exists_adj_of_connected_nontrivial {α : Type*} [Nontrivial α]
    {G : SimpleGraph α} (hconn : G.Connected) (v : α) : ∃ w : α, G.Adj v w := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

/-- In every nontrivial connected finite simple graph, `1 <= indepNeighborsCard G v` for all `v`. -/
theorem one_le_indepNeighborsCard_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {G : SimpleGraph α} (hconn : G.Connected) (v : α) :
    1 ≤ indepNeighborsCard G v := by
  obtain ⟨w, hadj⟩ := exists_adj_of_connected_nontrivial hconn v
  unfold indepNeighborsCard
  let S : Finset (G.neighborSet v) := {⟨w, hadj⟩}
  have hcard : S.card = 1 := Finset.card_singleton _
  have hindep : (G.induce (G.neighborSet v)).IsIndepSet (S : Set (G.neighborSet v)) := by
    intro a ha b hb hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact False.elim (hne (ha.trans hb.symm))
  rw [← hcard]
  exact hindep.card_le_indepNum

/-- In every nontrivial connected finite simple graph, `1 <= lamAvg(G)`. -/
theorem one_le_lamAvg_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {G : SimpleGraph α} (hconn : G.Connected) :
    (1 : ℝ) ≤ (∑ v : α, (indepNeighborsCard G v : ℝ)) / Fintype.card α := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hpos, one_mul]
  have hsum : (Fintype.card α : ℝ) = ∑ _v : α, (1 : ℝ) := by simp
  rw [hsum]
  refine Finset.sum_le_sum fun v _ => ?_
  exact_mod_cast one_le_indepNeighborsCard_of_connected hconn v

/-- Universal lower bound on the Conjecture 110 right-hand side:
for every nontrivial connected finite simple graph `G`,
`(residue G : Z) <= floor(((residue G : R) + 1) * lamAvg(G) - 1)`. -/
theorem residue_le_conjecture110_rhs_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {G : SimpleGraph α} [DecidableRel G.Adj] (hconn : G.Connected) :
    (residue G : ℤ) ≤
      ⌊((residue G : ℝ) + 1) * ((∑ v : α, (indepNeighborsCard G v : ℝ)) / Fintype.card α) - 1⌋ := by
  rw [Int.le_floor]
  have hlam : (1 : ℝ) ≤ (∑ v : α, (indepNeighborsCard G v : ℝ)) / Fintype.card α :=
    one_le_lamAvg_of_connected hconn
  have hr_nonneg : (0 : ℝ) ≤ (residue G : ℝ) + 1 := by positivity
  have hmul :
      ((residue G : ℝ) + 1) * 1 ≤
        ((residue G : ℝ) + 1) * ((∑ v : α, (indepNeighborsCard G v : ℝ)) / Fintype.card α) :=
    mul_le_mul_of_nonneg_left hlam hr_nonneg
  push_cast
  linarith

/-- **Favaron-Maheo-Sacle Threshold Theorem (`conjecture110_holds_of_indepNum_le_residue`):**
Every nontrivial connected finite simple graph satisfying `G.indepNum <= residue G`
unconditionally satisfies WOWII Conjecture 110. Consequently, any counterexample must satisfy
the strict gap `residue G < G.indepNum`. -/
theorem conjecture110_holds_of_indepNum_le_residue {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (hconn : G.Connected) (hle : G.indepNum ≤ residue G) :
    let lamAvg := (∑ v : α, (indepNeighborsCard G v : ℝ)) / Fintype.card α
    (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  intro lamAvg
  have h1 : (G.indepNum : ℤ) ≤ (residue G : ℤ) := by exact_mod_cast hle
  exact h1.trans (residue_le_conjecture110_rhs_of_connected hconn)

/-- Adjacency of the `2m`-vertex corona graph `CoronaClique m` (`Corona(K_m)` on `Fin m ⊕ Fin m`):
`Sum.inl` forms a clique `K_m`, and each `Sum.inr i` is a degree-1 leaf attached to `Sum.inl i`. -/
def coronaAdj (m : ℕ) : Fin m ⊕ Fin m → Fin m ⊕ Fin m → Prop
  | Sum.inl i, Sum.inl j => i ≠ j
  | Sum.inl i, Sum.inr j => i = j
  | Sum.inr i, Sum.inl j => i = j
  | Sum.inr _, Sum.inr _ => False

instance instDecidableCoronaAdj (m : ℕ) : DecidableRel (coronaAdj m) := by
  intro u v
  cases u <;> cases v <;> dsimp [coronaAdj] <;> infer_instance

/-- The `2m`-vertex split corona graph `CoronaClique m = Corona(K_m)`. -/
def CoronaClique (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj := coronaAdj m
  symm := ⟨fun u v h => by
    cases u with
    | inl i =>
        cases v with
        | inl j => exact Ne.symm h
        | inr j => exact Eq.symm h
    | inr i =>
        cases v with
        | inl j => exact Eq.symm h
        | inr j => exact h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl i => exact h rfl
    | inr i => exact h⟩

instance instDecidableRelCoronaClique (m : ℕ) : DecidableRel (CoronaClique m).Adj :=
  instDecidableCoronaAdj m

@[simp] lemma CoronaClique_adj (m : ℕ) (u v : Fin m ⊕ Fin m) :
    (CoronaClique m).Adj u v ↔ coronaAdj m u v := Iff.rfl

/-- `CoronaClique m` is connected whenever `1 <= m`. -/
theorem coronaClique_connected {m : ℕ} (hm : 1 ≤ m) : (CoronaClique m).Connected := by
  let c0 : Fin m := ⟨0, by omega⟩
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl c0⟩
  refine ⟨fun u v => ?_⟩
  have hreach : ∀ x : Fin m ⊕ Fin m, (CoronaClique m).Reachable x (Sum.inl c0) := by
    rintro (i | i)
    · by_cases hi : i = c0
      · subst hi; exact Reachable.refl _
      · exact (show (CoronaClique m).Adj (Sum.inl i) (Sum.inl c0) from hi).reachable
    · have h1 : (CoronaClique m).Adj (Sum.inr i) (Sum.inl i) := rfl
      by_cases hi : i = c0
      · subst hi; exact h1.reachable
      · exact h1.reachable.trans
          (show (CoronaClique m).Adj (Sum.inl i) (Sum.inl c0) from hi).reachable
  exact (hreach u).trans (hreach v).symm

/-- `(CoronaClique m).indepNum = m` for every `m : N`. -/
theorem coronaClique_indepNum (m : ℕ) : (CoronaClique m).indepNum = m := by
  apply le_antisymm
  · have hle := indepNum_le_of_clique_map (CoronaClique m)
      (fun x : Fin m ⊕ Fin m => Sum.elim id id x)
      (fun u v hne hfib => by
        cases u with
        | inl i =>
            cases v with
            | inl j => exact False.elim (hne (congrArg Sum.inl hfib))
            | inr j => exact hfib
        | inr i =>
            cases v with
            | inl j => exact hfib
            | inr j => exact False.elim (hne (congrArg Sum.inr hfib)))
    simpa using hle
  · let emb : Fin m ↪ Fin m ⊕ Fin m := ⟨Sum.inr, Sum.inr_injective⟩
    let S : Finset (Fin m ⊕ Fin m) := Finset.univ.map emb
    have hcard : S.card = m := by simp [S]
    have hindep : (CoronaClique m).IsIndepSet (S : Set (Fin m ⊕ Fin m)) := by
      intro a ha b hb _ hadj
      rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨_, _, rfl⟩
      exact hadj
    refine le_trans ?_ hindep.card_le_indepNum
    rw [hcard]

/-- Inductive Havel-Hakimi reduction of `[k^k, 1^k, 0^z]` to `k + z`. -/
lemma residueAux_corona_chain : ∀ k z : ℕ,
    residueAux (List.replicate k k ++ (List.replicate k 1 ++ List.replicate z 0)) = k + z
  | 0, z => by
      simp [residueAux_replicate_zero]
  | 1, z => by
      have h1 :
          List.replicate 1 1 ++ (List.replicate 1 1 ++ List.replicate z 0) =
            1 :: (1 :: List.replicate z 0) := rfl
      rw [h1, residueAux_succ_cons]
      have hstep : havelHakimiStep (1 :: (1 :: List.replicate z 0)) =
          List.replicate (z + 1) 0 := by
        apply hh_step_eq
        · simp [List.replicate_succ]
        · exact pairwise_replicate_ge (z + 1) 0
      rw [hstep, residueAux_replicate_zero]
      omega
  | k' + 2, z => by
      set d := k' + 1
      have hhead :
          List.replicate (d + 1) (d + 1) ++ (List.replicate (d + 1) 1 ++ List.replicate z 0) =
            (d + 1) :: ((List.replicate d (d + 1) ++ [1]) ++
              (List.replicate d 1 ++ List.replicate z 0)) := by
        simp [List.replicate_succ, List.append_assoc]
      rw [hhead, residueAux_succ_cons]
      have hstep :
          havelHakimiStep ((d + 1) :: ((List.replicate d (d + 1) ++ [1]) ++
            (List.replicate d 1 ++ List.replicate z 0))) =
            List.replicate d d ++ (List.replicate d 1 ++ List.replicate (z + 1) 0) := by
        apply hh_step_eq
        · have hlen : d + 1 ≤ (List.replicate d (d + 1) ++ [1]).length := by simp
          have hlen_le : (List.replicate d (d + 1) ++ [1]).length ≤ d + 1 := by simp
          rw [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen,
            List.take_of_length_le hlen_le, List.drop_of_length_le hlen_le,
            List.nil_append]
          simp only [List.map_append, List.map_replicate, Nat.add_sub_cancel, List.map_cons,
            List.map_nil]
          have hp1 :
              (([0] ++ List.replicate d 1) ++ List.replicate z 0).Perm
                ((List.replicate d 1 ++ [0]) ++ List.replicate z 0) :=
            (List.perm_append_comm (l₁ := [0]) (l₂ := List.replicate d 1)).append_right
              (List.replicate z 0)
          simp only [List.append_assoc, List.singleton_append] at hp1
          have hrep0 : 0 :: List.replicate z 0 = List.replicate (z + 1) 0 := by
            rw [List.replicate_succ]
          rw [hrep0] at hp1
          rw [List.append_assoc]
          exact hp1.append_left (List.replicate d d)
        · refine pairwise_replicate_append_ge
            (pairwise_replicate_append_ge (pairwise_replicate_ge (z + 1) 0) (fun x hx => by
              have h := List.eq_of_mem_replicate hx; omega))
            (fun x hx => ?_)
          rcases List.mem_append.mp hx with hx1 | hx2
          · have h := List.eq_of_mem_replicate hx1; omega
          · have h := List.eq_of_mem_replicate hx2; omega
      rw [hstep, residueAux_corona_chain d (z + 1)]
      omega

/-- Every vertex `Sum.inl i` of `CoronaClique m` has degree `m`, and every leaf `Sum.inr i`
has degree `1`. -/
lemma coronaClique_degree (m : ℕ) : ∀ x : Fin m ⊕ Fin m,
    (CoronaClique m).degree x = Sum.elim (fun _ => m) (fun _ => 1) x
  | Sum.inl i => by
      dsimp only [Sum.elim_inl]
      have hset : (CoronaClique m).neighborFinset (Sum.inl i) =
          insert (Sum.inr i)
            ((Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩) := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, CoronaClique_adj]
        cases y with
        | inl j =>
            simp [coronaAdj, eq_comm]
        | inr j =>
            simp [coronaAdj, eq_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem,
        Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      · have := i.isLt; omega
      · simp
  | Sum.inr i => by
      dsimp only [Sum.elim_inr]
      have hset : (CoronaClique m).neighborFinset (Sum.inr i) = {Sum.inl i} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, CoronaClique_adj]
        cases y with
        | inl j => simp [coronaAdj, eq_comm]
        | inr j => simp [coronaAdj]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- `residue (CoronaClique m) = m` for every `m >= 1`. -/
theorem coronaClique_residue {m : ℕ} (hm : 1 ≤ m) : residue (CoronaClique m) = m := by
  unfold residue
  have hsort :
      ((Finset.univ : Finset (Fin m ⊕ Fin m)).val.map fun v => (CoronaClique m).degree v).sort
        (· ≥ ·) = List.replicate m m ++ List.replicate m 1 := by
    apply multiset_sort_ge_eq
    · have hdisj : Disjoint
          ((Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
        dsimp at h
        cases h
      have hfin : (Finset.univ : Finset (Fin m ⊕ Fin m)) =
          ((Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
            ((Finset.univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
        ext (i | i) <;> simp
      have huniv : (Finset.univ : Finset (Fin m ⊕ Fin m)).val =
          (Finset.univ : Finset (Fin m)).val.map Sum.inl +
            (Finset.univ : Finset (Fin m)).val.map Sum.inr := by
        rw [hfin, Finset.disjUnion_val, Finset.map_val, Finset.map_val]
        rfl
      rw [huniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      have h1 : ((Finset.univ : Finset (Fin m)).val.map
          ((fun v => (CoronaClique m).degree v) ∘ Sum.inl)) = Multiset.replicate m m := by
        have hfun : ((fun v => (CoronaClique m).degree v) ∘ Sum.inl) = fun _ : Fin m => m := by
          funext i; exact coronaClique_degree m (Sum.inl i)
        rw [hfun]
        simp [Multiset.map_const']
      have h2 : ((Finset.univ : Finset (Fin m)).val.map
          ((fun v => (CoronaClique m).degree v) ∘ Sum.inr)) = Multiset.replicate m 1 := by
        have hfun : ((fun v => (CoronaClique m).degree v) ∘ Sum.inr) = fun _ : Fin m => 1 := by
          funext i; exact coronaClique_degree m (Sum.inr i)
        rw [hfun]
        simp [Multiset.map_const']
      rw [h1, h2, ← Multiset.coe_replicate, ← Multiset.coe_replicate, ← Multiset.coe_add]
    · exact pairwise_replicate_append_ge (pairwise_replicate_ge m 1)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hm)
  rw [hsort]
  simpa using residueAux_corona_chain m 0

/-- **Corona-Clique Satisfaction Theorem (`coronaClique_satisfies_conjecture110`):**
For every `m >= 1`, `CoronaClique m` (`2m` vertices) satisfies `indepNum = m = residue` and
therefore satisfies WOWII Conjecture 110 unconditionally. -/
theorem coronaClique_satisfies_conjecture110 {m : ℕ} (hm : 1 ≤ m) :
    letI : Nontrivial (Fin m ⊕ Fin m) :=
      ⟨Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩, fun h => by cases h⟩
    let lamAvg :=
      (∑ v : Fin m ⊕ Fin m, (indepNeighborsCard (CoronaClique m) v : ℝ)) /
        Fintype.card (Fin m ⊕ Fin m)
    ((CoronaClique m).indepNum : ℤ) ≤
      ⌊((residue (CoronaClique m) : ℝ) + 1) * lamAvg - 1⌋ := by
  have : Nontrivial (Fin m ⊕ Fin m) :=
    ⟨Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩, fun h => by cases h⟩
  refine conjecture110_holds_of_indepNum_le_residue (coronaClique_connected hm) ?_
  rw [coronaClique_indepNum, coronaClique_residue hm]

end UniversalTheory

/-! ### Section 3: Upstream 10-Vertex Witness `G10` & Proof of `conjecture110` -/

section WitnessG10

/-- Directed upper-triangular edges of the unique 10-vertex, 24-edge counterexample `G10`:
`0-4, 0-6, 0-9, 1-4, 1-7, 1-8, 2-5, 2-6, 2-8, 3-5, 3-7, 3-9,
 4-6, 4-7, 4-8, 4-9, 5-6, 5-7, 5-8, 5-9, 6-8, 6-9, 7-8, 7-9`. -/
def g10DirEdge (u v : Fin 10) : Bool :=
  (u == 0 && (v == 4 || v == 6 || v == 9)) ||
  (u == 1 && (v == 4 || v == 7 || v == 8)) ||
  (u == 2 && (v == 5 || v == 6 || v == 8)) ||
  (u == 3 && (v == 5 || v == 7 || v == 9)) ||
  (u == 4 && (v == 6 || v == 7 || v == 8 || v == 9)) ||
  (u == 5 && (v == 6 || v == 7 || v == 8 || v == 9)) ||
  (u == 6 && (v == 8 || v == 9)) ||
  (u == 7 && (v == 8 || v == 9))

/-- Symmetric adjacency predicate of `G10`. -/
def g10Adj (u v : Fin 10) : Prop :=
  (g10DirEdge u v || g10DirEdge v u) = true

instance instDecidableG10Adj : DecidableRel g10Adj := by
  intro u v
  unfold g10Adj
  infer_instance

/-- The unique minimum-order 10-vertex counterexample `G10` (`I?otYxnfo`) to Conjecture 110. -/
def G10 : SimpleGraph (Fin 10) where
  Adj := g10Adj
  symm := ⟨fun u v h => by
    unfold g10Adj at h ⊢
    rwa [Bool.or_comm]⟩
  loopless := ⟨fun u => by
    fin_cases u <;> decide⟩

instance instDecidableRelG10 : DecidableRel G10.Adj := instDecidableG10Adj

/-- `G10` is connected. -/
theorem G10_connected : G10.Connected := by
  refine ⟨fun u w => ?_⟩
  have hreach : ∀ x : Fin 10, G10.Reachable x 4 := by
    intro x
    fin_cases x
    · exact (show G10.Adj 0 4 by decide).reachable
    · exact (show G10.Adj 1 4 by decide).reachable
    · exact ((show G10.Adj 2 6 by decide).reachable).trans ((show G10.Adj 6 4 by decide).reachable)
    · exact ((show G10.Adj 3 7 by decide).reachable).trans ((show G10.Adj 7 4 by decide).reachable)
    · exact Reachable.refl 4
    · exact ((show G10.Adj 5 6 by decide).reachable).trans ((show G10.Adj 6 4 by decide).reachable)
    · exact (show G10.Adj 6 4 by decide).reachable
    · exact (show G10.Adj 7 4 by decide).reachable
    · exact (show G10.Adj 8 4 by decide).reachable
    · exact (show G10.Adj 9 4 by decide).reachable
  exact (hreach u).trans (hreach w).symm

/-- 4-clique partition `{0, 6, 9} ⊔ {1, 4, 7} ⊔ {2, 5, 8} ⊔ {3}` of `Fin 10` in `G10`. -/
def g10CliqueIdx : Fin 10 → Fin 4
  | 0 => 0 | 6 => 0 | 9 => 0
  | 1 => 1 | 4 => 1 | 7 => 1
  | 2 => 2 | 5 => 2 | 8 => 2
  | 3 => 3

lemma g10CliqueIdx_adj (u v : Fin 10) (hne : u ≠ v) (hfib : g10CliqueIdx u = g10CliqueIdx v) :
    G10.Adj u v := by
  revert hne hfib
  fin_cases u <;> fin_cases v <;> decide

/-- `G10.indepNum = 4`, witnessed by `{0, 1, 2, 3}` and bounded by `g10CliqueIdx`. -/
theorem G10_indepNum : G10.indepNum = 4 := by
  apply le_antisymm
  · simpa using indepNum_le_of_clique_map G10 g10CliqueIdx g10CliqueIdx_adj
  · let S : Finset (Fin 10) := {0, 1, 2, 3}
    have hcard : S.card = 4 := by decide
    have hindep : G10.IsIndepSet (S : Set (Fin 10)) := by
      intro a ha b hb _ hadj
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        exact absurd hadj (by decide)
    rw [← hcard]
    exact hindep.card_le_indepNum

lemma G10_degree_val (v : Fin 10) :
    G10.degree v = if v.val < 4 then 3 else 6 := by
  fin_cases v <;> decide

/-- The descending sorted degree sequence of `G10` is `[6, 6, 6, 6, 6, 6, 3, 3, 3, 3]`. -/
theorem G10_degree_sort :
    ((Finset.univ : Finset (Fin 10)).val.map fun v => G10.degree v).sort (· ≥ ·) =
      [6, 6, 6, 6, 6, 6, 3, 3, 3, 3] := by
  apply multiset_sort_ge_eq
  · decide
  · decide

/-- `residue G10 = 2`. -/
theorem G10_residue : residue G10 = 2 := by
  unfold residue
  rw [G10_degree_sort]
  have s1 : havelHakimiStep [6, 6, 6, 6, 6, 6, 3, 3, 3, 3] = [5, 5, 5, 5, 5, 3, 3, 3, 2] :=
    hh_step_eq 6 [6, 6, 6, 6, 6, 3, 3, 3, 3] [5, 5, 5, 5, 5, 3, 3, 3, 2] (by decide) (by decide)
  have s2 : havelHakimiStep [5, 5, 5, 5, 5, 3, 3, 3, 2] = [4, 4, 4, 4, 3, 3, 2, 2] :=
    hh_step_eq 5 [5, 5, 5, 5, 3, 3, 3, 2] [4, 4, 4, 4, 3, 3, 2, 2] (by decide) (by decide)
  have s3 : havelHakimiStep [4, 4, 4, 4, 3, 3, 2, 2] = [3, 3, 3, 3, 2, 2, 2] :=
    hh_step_eq 4 [4, 4, 4, 3, 3, 2, 2] [3, 3, 3, 3, 2, 2, 2] (by decide) (by decide)
  have s4 : havelHakimiStep [3, 3, 3, 3, 2, 2, 2] = [2, 2, 2, 2, 2, 2] :=
    hh_step_eq 3 [3, 3, 3, 2, 2, 2] [2, 2, 2, 2, 2, 2] (by decide) (by decide)
  have s5 : havelHakimiStep [2, 2, 2, 2, 2, 2] = [2, 2, 2, 1, 1] :=
    hh_step_eq 2 [2, 2, 2, 2, 2] [2, 2, 2, 1, 1] (by decide) (by decide)
  have s6 : havelHakimiStep [2, 2, 2, 1, 1] = [1, 1, 1, 1] :=
    hh_step_eq 2 [2, 2, 1, 1] [1, 1, 1, 1] (by decide) (by decide)
  have s7 : havelHakimiStep [1, 1, 1, 1] = [1, 1, 0] :=
    hh_step_eq 1 [1, 1, 1] [1, 1, 0] (by decide) (by decide)
  have s8 : havelHakimiStep [1, 1, 0] = [0, 0] :=
    hh_step_eq 1 [1, 0] [0, 0] (by decide) (by decide)
  rw [residueAux_succ_cons, s1, residueAux_succ_cons, s2, residueAux_succ_cons, s3,
    residueAux_succ_cons, s4, residueAux_succ_cons, s5, residueAux_succ_cons, s6,
    residueAux_succ_cons, s7, residueAux_succ_cons, s8, residueAux_zero_cons]
  rfl

/-- For each octahedron vertex `v ∈ {4..9}`, `g10OctClique v w` splits `N_{G10}(v)` into two
disjoint triangles (`0` and `1` in `Fin 2`). -/
def g10OctClique (v w : Fin 10) : Fin 2 :=
  match v with
  | 4 => if w == 0 || w == 6 || w == 9 then 0 else 1
  | 5 => if w == 2 || w == 6 || w == 8 then 0 else 1
  | 6 => if w == 0 || w == 4 || w == 9 then 0 else 1
  | 7 => if w == 1 || w == 4 || w == 8 then 0 else 1
  | 8 => if w == 1 || w == 4 || w == 7 then 0 else 1
  | 9 => if w == 0 || w == 4 || w == 6 then 0 else 1
  | _ => 0

lemma g10_leaf_nbr_clique (v a b : Fin 10) (hv : v.val < 4)
    (ha : G10.Adj v a) (hb : G10.Adj v b) (hne : a ≠ b) : G10.Adj a b := by
  revert hv ha hb hne
  fin_cases v <;> fin_cases a <;> fin_cases b <;> decide

lemma g10_oct_nbr_clique (v a b : Fin 10) (hv : ¬ v.val < 4)
    (ha : G10.Adj v a) (hb : G10.Adj v b) (hne : a ≠ b)
    (hfib : g10OctClique v a = g10OctClique v b) : G10.Adj a b := by
  revert hv ha hb hne hfib
  fin_cases v <;> fin_cases a <;> fin_cases b <;> decide

/-- Two non-adjacent neighbours `(w1, w2)` of each octahedron vertex `v ∈ {4..9}` in `G10`. -/
def g10OctPair : Fin 10 → Fin 10 × Fin 10
  | 4 => (0, 1)
  | 5 => (2, 3)
  | 6 => (0, 2)
  | 7 => (1, 3)
  | 8 => (1, 2)
  | 9 => (0, 3)
  | _ => (0, 1)

lemma g10OctPair_spec (v : Fin 10) (hv : ¬ v.val < 4) :
    G10.Adj v (g10OctPair v).1 ∧ G10.Adj v (g10OctPair v).2 ∧
      (g10OctPair v).1 ≠ (g10OctPair v).2 ∧
      ¬ G10.Adj (g10OctPair v).1 (g10OctPair v).2 := by
  revert hv
  fin_cases v <;> decide

/-- Helper producing `2 <= indepNeighborsCard G v` from two non-adjacent neighbours of `v`. -/
lemma two_le_indepNeighborsCard_of_pair {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {v w₁ w₂ : α}
    (hw₁ : G.Adj v w₁) (hw₂ : G.Adj v w₂) (hne : w₁ ≠ w₂) (hnadj : ¬ G.Adj w₁ w₂) :
    2 ≤ indepNeighborsCard G v := by
  unfold indepNeighborsCard
  let x₁ : G.neighborSet v := ⟨w₁, hw₁⟩
  let x₂ : G.neighborSet v := ⟨w₂, hw₂⟩
  let S : Finset (G.neighborSet v) := {x₁, x₂}
  have hxne : x₁ ≠ x₂ := fun h => hne (congrArg Subtype.val h)
  have hcard : S.card = 2 := Finset.card_pair hxne
  have hindep : (G.induce (G.neighborSet v)).IsIndepSet (S : Set (G.neighborSet v)) := by
    intro a ha b hb hab hadj
    change G.Adj a.1 b.1 at hadj
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hnadj hadj
    · exact hnadj hadj.symm
    · exact hab rfl
  rw [← hcard]
  exact hindep.card_le_indepNum

/-- Helper producing `3 <= indepNeighborsCard G v` from three pairwise non-adjacent neighbours. -/
lemma three_le_indepNeighborsCard_of_triple {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) {v w₁ w₂ w₃ : α}
    (hw₁ : G.Adj v w₁) (hw₂ : G.Adj v w₂) (hw₃ : G.Adj v w₃)
    (hne12 : w₁ ≠ w₂) (hne13 : w₁ ≠ w₃) (hne23 : w₂ ≠ w₃)
    (hn12 : ¬ G.Adj w₁ w₂) (hn13 : ¬ G.Adj w₁ w₃) (hn23 : ¬ G.Adj w₂ w₃) :
    3 ≤ indepNeighborsCard G v := by
  unfold indepNeighborsCard
  let x₁ : G.neighborSet v := ⟨w₁, hw₁⟩
  let x₂ : G.neighborSet v := ⟨w₂, hw₂⟩
  let x₃ : G.neighborSet v := ⟨w₃, hw₃⟩
  let S : Finset (G.neighborSet v) := {x₁, x₂, x₃}
  have h1 : x₁ ∉ ({x₂, x₃} : Finset (G.neighborSet v)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hne12 (congrArg Subtype.val h), fun h => hne13 (congrArg Subtype.val h)⟩
  have h2 : x₂ ∉ ({x₃} : Finset (G.neighborSet v)) := by
    simp only [Finset.mem_singleton]
    exact fun h => hne23 (congrArg Subtype.val h)
  have hcard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hindep : (G.induce (G.neighborSet v)).IsIndepSet (S : Set (G.neighborSet v)) := by
    intro a ha b hb hab hadj
    change G.Adj a.1 b.1 at hadj
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · exact hn12 hadj
    · exact hn13 hadj
    · exact hn12 hadj.symm
    · exact hab rfl
    · exact hn23 hadj
    · exact hn13 hadj.symm
    · exact hn23 hadj.symm
    · exact hab rfl
  rw [← hcard]
  exact hindep.card_le_indepNum

/-- Exact values of `indepNeighborsCard G10 v` (`1` for `v < 4`, `2` for `v >= 4`). -/
theorem G10_indepNeighborsCard (v : Fin 10) :
    indepNeighborsCard G10 v = if v.val < 4 then 1 else 2 := by
  by_cases hv : v.val < 4
  · simp only [hv, ↓reduceIte]
    apply le_antisymm
    · unfold indepNeighborsCard
      simpa using indepNum_le_of_clique_map (G10.induce (G10.neighborSet v))
        (fun _ => (0 : Fin 1))
        (fun a b hne _ => g10_leaf_nbr_clique v a.1 b.1 hv a.2 b.2
          (fun h => hne (Subtype.ext h)))
    · exact one_le_indepNeighborsCard_of_connected G10_connected v
  · simp only [hv, ↓reduceIte]
    apply le_antisymm
    · unfold indepNeighborsCard
      simpa using indepNum_le_of_clique_map (G10.induce (G10.neighborSet v))
        (fun a => g10OctClique v a.1)
        (fun a b hne hfib => g10_oct_nbr_clique v a.1 b.1 hv a.2 b.2
          (fun h => hne (Subtype.ext h)) hfib)
    · obtain ⟨h1, h2, hne, hnadj⟩ := g10OctPair_spec v hv
      exact two_le_indepNeighborsCard_of_pair G10 h1 h2 hne hnadj

theorem G10_sum_indepNeighborsCard :
    (∑ v : Fin 10, (indepNeighborsCard G10 v : ℝ)) = 16 := by
  simp_rw [G10_indepNeighborsCard]
  iterate 10 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero]
  norm_num

open scoped Classical in
/--
WOWII Conjecture 110 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture110.lean`,
upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`,
blob SHA `423a82b16b861b1107022711909823aa6a8e2c74`):
Refutes `alpha(G) <= floor((residue(G) + 1) * lamAvg(G) - 1)` for simple connected graphs on at
least two vertices using `G10` (`alpha = 4`, `residue = 2`, `lamAvg = 8 / 5`, `floor(19 / 5) = 3`).
-/
theorem conjecture110 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  intro hall
  have h10 := hall (Fin 10) G10 G10_connected
  dsimp only at h10
  rw [G10_indepNum, G10_residue, G10_sum_indepNeighborsCard, Fintype.card_fin] at h10
  have hlt : (((2 : ℕ) : ℝ) + 1) * ((16 : ℝ) / (10 : ℕ)) - 1 < ((4 : ℕ) : ℤ) := by
    norm_num
  have hnot : ¬ (((4 : ℕ) : ℤ) ≤ ⌊(((2 : ℕ) : ℝ) + 1) * ((16 : ℝ) / (10 : ℕ)) - 1⌋) :=
    not_le.mpr (Int.floor_lt.mpr hlt)
  exact hnot h10

end WitnessG10

/-! ### Section 4: Infinite Connected Ring-Octahedron Family `RingG10 t` & Unbounded Violation (`U202`) -/

section InfiniteRingFamily

/-- Cyclic successor on `Fin t` (`(c + 1) mod t`). -/
def nextCopy {t : ℕ} (c : Fin t) : Fin t :=
  ⟨(c.val + 1) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by cases h0; exact Fin.elim0 c)⟩

/-- Cyclic predecessor on `Fin t` (`(c + t - 1) mod t`). -/
def prevCopy {t : ℕ} (c : Fin t) : Fin t :=
  ⟨(c.val + t - 1) % t, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by cases h0; exact Fin.elim0 c)⟩

lemma nextCopy_prevCopy {t : ℕ} (c : Fin t) : nextCopy (prevCopy c) = c := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h0 => by cases h0; exact Fin.elim0 c
  ext
  dsimp [nextCopy, prevCopy]
  by_cases hc0 : c.val = 0
  · rw [hc0, zero_add]
    have hlt : t - 1 < t := Nat.sub_lt ht Nat.one_pos
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel ht, Nat.mod_self]
  · have h1 : c.val + t - 1 = (c.val - 1) + t := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.val - 1 < t)]
    have h2 : c.val - 1 + 1 = c.val := by omega
    rw [h2, Nat.mod_eq_of_lt c.isLt]

lemma prevCopy_nextCopy {t : ℕ} (c : Fin t) : prevCopy (nextCopy c) = c := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h0 => by cases h0; exact Fin.elim0 c
  ext
  dsimp [nextCopy, prevCopy]
  by_cases hlast : c.val + 1 = t
  · rw [hlast, Nat.mod_self, zero_add]
    have hlt : t - 1 < t := Nat.sub_lt ht Nat.one_pos
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : c.val + 1 < t := by have := c.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : c.val + 1 + t - 1 = c.val + t := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]

lemma nextCopy_eq_iff {t : ℕ} (a b : Fin t) : b = nextCopy a ↔ a = prevCopy b := by
  constructor
  · rintro rfl; exact (prevCopy_nextCopy a).symm
  · rintro rfl; exact (nextCopy_prevCopy b).symm

lemma nextCopy_ne_self {t : ℕ} (ht : 2 ≤ t) (c : Fin t) : nextCopy c ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextCopy] at hv
  by_cases hlast : c.val + 1 = t
  · rw [hlast, Nat.mod_self] at hv; omega
  · have hlt : c.val + 1 < t := by have := c.isLt; omega
    rw [Nat.mod_eq_of_lt hlt] at hv; omega

lemma prevCopy_ne_self {t : ℕ} (ht : 2 ≤ t) (c : Fin t) : prevCopy c ≠ c := by
  intro h
  have h' : nextCopy (prevCopy c) = nextCopy c := congrArg nextCopy h
  rw [nextCopy_prevCopy] at h'
  exact nextCopy_ne_self ht c h'.symm

/-- Adjacency of the `10 * t`-vertex connected ring-octahedron graph `RingG10 t` on `Fin t × Fin 10`:
each slice `{c} × Fin 10` induces `G10`, and vertex `(c, 4)` is linked to `(nextCopy c, 5)`. -/
def ringG10Adj (t : ℕ) : Fin t × Fin 10 → Fin t × Fin 10 → Prop
  | (c₁, u₁), (c₂, u₂) =>
      (c₁ = c₂ ∧ G10.Adj u₁ u₂) ∨
      (u₁ = 4 ∧ u₂ = 5 ∧ c₂ = nextCopy c₁) ∨
      (u₁ = 5 ∧ u₂ = 4 ∧ c₁ = nextCopy c₂)

instance instDecidableRingG10Adj (t : ℕ) : DecidableRel (ringG10Adj t) := by
  rintro ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
  unfold ringG10Adj
  infer_instance

/-- The `10 * t`-vertex ring-octahedron graph `RingG10 t`. -/
def RingG10 (t : ℕ) : SimpleGraph (Fin t × Fin 10) where
  Adj := ringG10Adj t
  symm := ⟨fun ⟨c₁, u₁⟩ ⟨c₂, u₂⟩ h => by
    rcases h with ⟨hc, hadj⟩ | ⟨hp, hq, hnext⟩ | ⟨hp, hq, hnext⟩
    · exact Or.inl ⟨hc.symm, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hq, hp, hnext⟩)
    · exact Or.inr (Or.inl ⟨hq, hp, hnext⟩)⟩
  loopless := ⟨fun ⟨c, u⟩ h => by
    rcases h with ⟨_, hadj⟩ | ⟨hp4, hp5, _⟩ | ⟨hp5, hp4, _⟩
    · exact G10.loopless.irrefl u hadj
    · rw [hp4] at hp5; exact absurd hp5 (by decide)
    · rw [hp5] at hp4; exact absurd hp4 (by decide)⟩

instance instDecidableRelRingG10 (t : ℕ) : DecidableRel (RingG10 t).Adj :=
  instDecidableRingG10Adj t

@[simp] lemma RingG10_adj (t : ℕ) (p q : Fin t × Fin 10) :
    (RingG10 t).Adj p q ↔ ringG10Adj t p q := Iff.rfl

/-- Within a fixed copy `c : Fin t`, every vertex `(c, u)` reaches `(c, w)` in `RingG10 t`. -/
lemma ringG10_reachable_same {t : ℕ} (c : Fin t) (u w : Fin 10) :
    (RingG10 t).Reachable (c, u) (c, w) := by
  obtain ⟨p⟩ := G10_connected u w
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj _ ih =>
      have h1 : (RingG10 t).Adj (c, a) (c, b) := Or.inl ⟨rfl, hadj⟩
      exact h1.reachable.trans ih

/-- `RingG10 t` is connected for every `t >= 1`. -/
theorem RingG10_connected {t : ℕ} (ht : 1 ≤ t) : (RingG10 t).Connected := by
  let c0 : Fin t := ⟨0, ht⟩
  have : Nonempty (Fin t × Fin 10) := ⟨(c0, 4)⟩
  have hstep : ∀ k : ℕ, ∀ hk : k < t,
      (RingG10 t).Reachable (c0, 4) (⟨k, hk⟩, 4) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Reachable.refl (c0, 4)
    | succ k' ih =>
        intro hk'
        have hprev := ih (Nat.lt_of_succ_lt hk')
        have hnext_eq : nextCopy (⟨k', Nat.lt_of_succ_lt hk'⟩ : Fin t) = ⟨k' + 1, hk'⟩ := by
          ext
          dsimp [nextCopy]
          exact Nat.mod_eq_of_lt hk'
        have hcross : (RingG10 t).Adj (⟨k', Nat.lt_of_succ_lt hk'⟩, 4) (⟨k' + 1, hk'⟩, 5) :=
          Or.inr (Or.inl ⟨rfl, rfl, hnext_eq.symm⟩)
        exact hprev.trans (hcross.reachable.trans (ringG10_reachable_same ⟨k' + 1, hk'⟩ 5 4))
  refine ⟨fun ⟨c₁, u₁⟩ ⟨c₂, u₂⟩ => ?_⟩
  have hr1 : (RingG10 t).Reachable (c₁, u₁) (c0, 4) :=
    (ringG10_reachable_same c₁ u₁ 4).trans (hstep c₁.val c₁.isLt).symm
  have hr2 : (RingG10 t).Reachable (c0, 4) (c₂, u₂) :=
    (hstep c₂.val c₂.isLt).trans (ringG10_reachable_same c₂ 4 u₂)
  exact hr1.trans hr2

/-- `(RingG10 t).indepNum = 4 * t` for every `t : N`. -/
theorem RingG10_indepNum (t : ℕ) : (RingG10 t).indepNum = 4 * t := by
  apply le_antisymm
  · have hle := indepNum_le_of_clique_map (RingG10 t)
      (fun p : Fin t × Fin 10 => (p.1, g10CliqueIdx p.2))
      (fun ⟨c₁, u₁⟩ ⟨c₂, u₂⟩ hne hfib => by
        have hc : c₁ = c₂ := (Prod.mk.inj hfib).1
        have hidx : g10CliqueIdx u₁ = g10CliqueIdx u₂ := (Prod.mk.inj hfib).2
        have hu : u₁ ≠ u₂ := fun h => hne (Prod.ext hc h)
        exact Or.inl ⟨hc, g10CliqueIdx_adj u₁ u₂ hu hidx⟩)
    simpa [Fintype.card_prod, Nat.mul_comm] using hle
  · let leaves : Finset (Fin 10) := {0, 1, 2, 3}
    let S : Finset (Fin t × Fin 10) := (Finset.univ : Finset (Fin t)) ×ˢ leaves
    have hcard : S.card = 4 * t := by
      rw [Finset.card_product, Finset.card_fin]
      have hleaves : leaves.card = 4 := by decide
      rw [hleaves, Nat.mul_comm]
    have hindep : (RingG10 t).IsIndepSet (S : Set (Fin t × Fin 10)) := by
      rintro ⟨c₁, u⟩ hp ⟨c₂, v⟩ hq _ hadj
      have hpL : u ∈ leaves := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
      have hqL : v ∈ leaves := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
      rcases hadj with ⟨_, hadj10⟩ | ⟨hp4, _, _⟩ | ⟨hp5, _, _⟩
      · revert hpL hqL hadj10
        fin_cases u <;> fin_cases v <;> decide
      · rw [hp4] at hpL; exact absurd hpL (by decide)
      · rw [hp5] at hpL; exact absurd hpL (by decide)
    refine le_trans ?_ hindep.card_le_indepNum
    rw [hcard]

/-- Exact degree of every vertex `(c, u)` in `RingG10 t`: `7` on `{4, 5}`, `6` on `{6, 7, 8, 9}`,
and `3` on `{0, 1, 2, 3}`. -/
lemma RingG10_degree {t : ℕ} (c : Fin t) (u : Fin 10) :
    (RingG10 t).degree (c, u) =
      if u.val < 4 then 3 else if u = 4 ∨ u = 5 then 7 else 6 := by
  let emb : Fin 10 ↪ Fin t × Fin 10 := ⟨fun w => (c, w), fun _ _ h => (Prod.mk.inj h).2⟩
  by_cases hu45 : u = 4 ∨ u = 5
  · rcases hu45 with rfl | rfl
    · have hset : (RingG10 t).neighborFinset (c, 4) =
          insert (nextCopy c, 5) ((G10.neighborFinset 4).map emb) := by
        ext ⟨c', w⟩
        rw [SimpleGraph.mem_neighborFinset, RingG10_adj, Finset.mem_insert, Finset.mem_map]
        dsimp [emb, ringG10Adj]
        constructor
        · rintro (⟨rfl, hw⟩ | ⟨_, rfl, rfl⟩ | ⟨h45, _, _⟩)
          · exact Or.inr ⟨w, (G10.mem_neighborFinset 4 w).mpr hw, rfl⟩
          · exact Or.inl rfl
          · exact absurd h45 (by decide)
        · rintro (heq | ⟨w', hw', heq⟩)
          · injection heq with hc' hw'
            subst hc'; subst hw'
            exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · injection heq with hc' hww'
            subst hc'; subst hww'
            exact Or.inl ⟨rfl, (G10.mem_neighborFinset 4 w').mp hw'⟩
      have hnot : (nextCopy c, (5 : Fin 10)) ∉ (G10.neighborFinset 4).map emb := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨w, hw, heq⟩
        have hw5 : w = 5 := (Prod.mk.inj heq).2
        subst hw5
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact absurd hw (by decide)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
        Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, G10_degree_val 4]
      decide
    · have hset : (RingG10 t).neighborFinset (c, 5) =
          insert (prevCopy c, 4) ((G10.neighborFinset 5).map emb) := by
        ext ⟨c', w⟩
        rw [SimpleGraph.mem_neighborFinset, RingG10_adj, Finset.mem_insert, Finset.mem_map]
        dsimp [emb, ringG10Adj]
        constructor
        · rintro (⟨rfl, hw⟩ | ⟨h54, _, _⟩ | ⟨_, rfl, hnext⟩)
          · exact Or.inr ⟨w, (G10.mem_neighborFinset 5 w).mpr hw, rfl⟩
          · exact absurd h54 (by decide)
          · have hc' : c' = prevCopy c := (nextCopy_eq_iff c' c).mp hnext
            subst hc'
            exact Or.inl rfl
        · rintro (heq | ⟨w', hw', heq⟩)
          · injection heq with hc' hw'
            subst hc'; subst hw'
            exact Or.inr (Or.inr ⟨rfl, rfl, (nextCopy_prevCopy c).symm⟩)
          · injection heq with hc' hww'
            subst hc'; subst hww'
            exact Or.inl ⟨rfl, (G10.mem_neighborFinset 5 w').mp hw'⟩
      have hnot : (prevCopy c, (4 : Fin 10)) ∉ (G10.neighborFinset 5).map emb := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨w, hw, heq⟩
        have hw4 : w = 4 := (Prod.mk.inj heq).2
        subst hw4
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact absurd hw (by decide)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
        Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, G10_degree_val 5]
      decide
  · have hset : (RingG10 t).neighborFinset (c, u) = (G10.neighborFinset u).map emb := by
      ext ⟨c', w⟩
      rw [SimpleGraph.mem_neighborFinset, RingG10_adj, Finset.mem_map]
      dsimp [emb, ringG10Adj]
      constructor
      · rintro (⟨rfl, hw⟩ | ⟨hu4, _, _⟩ | ⟨hu5, _, _⟩)
        · exact ⟨w, (G10.mem_neighborFinset u w).mpr hw, rfl⟩
        · exact False.elim (hu45 (Or.inl hu4))
        · exact False.elim (hu45 (Or.inr hu5))
      · rintro ⟨w', hw', heq⟩
        injection heq with hc' hww'
        subst hc'; subst hww'
        exact Or.inl ⟨rfl, (G10.mem_neighborFinset u w').mp hw'⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, G10_degree_val u]
    simp only [hu45, ↓reduceIte]

/-- Single-slice degree multiset on `Fin 10`: two `7`s, four `6`s, and four `3`s. -/
lemma slice_degree_multiset :
    ((Finset.univ : Finset (Fin 10)).val.map
      (fun u : Fin 10 => if u.val < 4 then 3 else if u = 4 ∨ u = 5 then 7 else 6)) =
      Multiset.replicate 2 7 + Multiset.replicate 4 6 + Multiset.replicate 4 3 := by
  decide

lemma multiset_bind_const {α β : Type*} (M : Multiset α) (N : Multiset β) :
    M.bind (fun _ => N) = M.card • N := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons _ s ih =>
      rw [Multiset.cons_bind, ih, Multiset.card_cons, add_nsmul, one_nsmul, add_comm]

/-- The sorted descending degree sequence of `RingG10 t` is `[7^(2t), 6^(4t), 3^(4t)]`. -/
theorem RingG10_degree_sort (t : ℕ) :
    ((Finset.univ : Finset (Fin t × Fin 10)).val.map fun p => (RingG10 t).degree p).sort (· ≥ ·) =
      List.replicate (2 * t) 7 ++ (List.replicate (4 * t) 6 ++ List.replicate (4 * t) 3) := by
  apply multiset_sort_ge_eq
  · have huniv : (Finset.univ : Finset (Fin t × Fin 10)).val =
        (Finset.univ : Finset (Fin t)).val.product (Finset.univ : Finset (Fin 10)).val := rfl
    rw [huniv, Multiset.product]
    rw [Multiset.map_bind]
    have hslice : ∀ c : Fin t,
        Multiset.map (fun p => (RingG10 t).degree p)
          (Multiset.map (Prod.mk c) (Finset.univ : Finset (Fin 10)).val) =
        Multiset.replicate 2 7 + Multiset.replicate 4 6 + Multiset.replicate 4 3 := by
      intro c
      rw [Multiset.map_map]
      have hfun : ((fun p => (RingG10 t).degree p) ∘ Prod.mk c) =
          (fun u : Fin 10 => if u.val < 4 then 3 else if u = 4 ∨ u = 5 then 7 else 6) := by
        funext u; exact RingG10_degree c u
      rw [hfun, slice_degree_multiset]
    simp_rw [hslice]
    rw [multiset_bind_const, Finset.card_val, Finset.card_fin]
    rw [nsmul_add, nsmul_add, Multiset.nsmul_replicate, Multiset.nsmul_replicate,
      Multiset.nsmul_replicate]
    have hm1 : t * 2 = 2 * t := Nat.mul_comm t 2
    have hm2 : t * 4 = 4 * t := Nat.mul_comm t 4
    rw [hm1, hm2, add_assoc, ← Multiset.coe_replicate, ← Multiset.coe_replicate,
      ← Multiset.coe_replicate, ← Multiset.coe_add, ← Multiset.coe_add]
  · refine pairwise_replicate_append_ge
      (pairwise_replicate_append_ge (pairwise_replicate_ge (4 * t) 3)
        (fun x hx => by have h := List.eq_of_mem_replicate hx; omega))
      (fun x hx => ?_)
    rcases List.mem_append.mp hx with hx1 | hx2
    · have h := List.eq_of_mem_replicate hx1; omega
    · have h := List.eq_of_mem_replicate hx2; omega

/-- Exact `indepNeighborsCard` of every vertex `(c, u)` in `RingG10 t` when `2 <= t`:
`1` for `u ∈ {0, 1, 2, 3}`, `3` for `u ∈ {4, 5}`, and `2` for `u ∈ {6, 7, 8, 9}`. -/
theorem RingG10_indepNeighborsCard {t : ℕ} (ht : 2 ≤ t) (c : Fin t) (u : Fin 10) :
    indepNeighborsCard (RingG10 t) (c, u) =
      if u.val < 4 then 1 else if u = 4 ∨ u = 5 then 3 else 2 := by
  by_cases hu4 : u.val < 4
  · simp only [hu4, ↓reduceIte]
    apply le_antisymm
    · unfold indepNeighborsCard
      have hu_not45 : ¬ (u = 4 ∨ u = 5) := by
        rintro (rfl | rfl) <;> omega
      simpa using indepNum_le_of_clique_map
        ((RingG10 t).induce ((RingG10 t).neighborSet (c, u)))
        (fun _ => (0 : Fin 1))
        (fun ⟨⟨ca, ua⟩, ha_mem⟩ ⟨⟨cb, ub⟩, hb_mem⟩ hne _ => by
          have ha : ca = c ∧ G10.Adj u ua := by
            rcases ha_mem with ⟨hc, hadj⟩ | ⟨hu4', _, _⟩ | ⟨hu5', _, _⟩
            · exact ⟨hc.symm, hadj⟩
            · exact False.elim (hu_not45 (Or.inl hu4'))
            · exact False.elim (hu_not45 (Or.inr hu5'))
          have hb : cb = c ∧ G10.Adj u ub := by
            rcases hb_mem with ⟨hc, hadj⟩ | ⟨hu4', _, _⟩ | ⟨hu5', _, _⟩
            · exact ⟨hc.symm, hadj⟩
            · exact False.elim (hu_not45 (Or.inl hu4'))
            · exact False.elim (hu_not45 (Or.inr hu5'))
          have hne2 : ua ≠ ub := fun h2 =>
            hne (Subtype.ext (Prod.ext (ha.1.trans hb.1.symm) h2))
          exact Or.inl ⟨ha.1.trans hb.1.symm, g10_leaf_nbr_clique u ua ub hu4 ha.2 hb.2 hne2⟩)
    · have : Nontrivial (Fin t × Fin 10) :=
        ⟨(c, 0), (c, 1), fun h => absurd (Prod.mk.inj h).2 (by decide)⟩
      exact one_le_indepNeighborsCard_of_connected (RingG10_connected (by omega)) (c, u)
  · simp only [hu4, ↓reduceIte]
    by_cases hu45 : u = 4 ∨ u = 5
    · simp only [hu45, ↓reduceIte]
      rcases hu45 with rfl | rfl
      · apply le_antisymm
        · unfold indepNeighborsCard
          let f : (RingG10 t).neighborSet (c, 4) → Fin 3 := fun a =>
            if a.1.1 = c then
              if (g10OctClique 4 a.1.2).val = 0 then 0 else 1
            else 2
          simpa using indepNum_le_of_clique_map
            ((RingG10 t).induce ((RingG10 t).neighborSet (c, 4))) f
            (fun ⟨⟨ca, ua⟩, ha_mem⟩ ⟨⟨cb, ub⟩, hb_mem⟩ hne hfib => by
              dsimp [f] at hfib
              by_cases hac : ca = c <;> by_cases hbc : cb = c
              · simp only [hac, hbc, ↓reduceIte] at hfib
                have ha10 : G10.Adj 4 ua := by
                  rcases ha_mem with ⟨_, h⟩ | ⟨_, _, hnext⟩ | ⟨h45, _, _⟩
                  · exact h
                  · exact False.elim (nextCopy_ne_self ht c (hnext.symm.trans hac))
                  · exact absurd h45 (by decide)
                have hb10 : G10.Adj 4 ub := by
                  rcases hb_mem with ⟨_, h⟩ | ⟨_, _, hnext⟩ | ⟨h45, _, _⟩
                  · exact h
                  · exact False.elim (nextCopy_ne_self ht c (hnext.symm.trans hbc))
                  · exact absurd h45 (by decide)
                have hne2 : ua ≠ ub := fun h2 =>
                  hne (Subtype.ext (Prod.ext (hac.trans hbc.symm) h2))
                have hoct : g10OctClique 4 ua = g10OctClique 4 ub := by
                  have ha2 := (g10OctClique 4 ua).isLt
                  have hb2 := (g10OctClique 4 ub).isLt
                  split_ifs at hfib with h0a h0b
                  · ext; omega
                  · exact absurd hfib (by decide)
                  · exact absurd hfib (by decide)
                  · ext; omega
                exact Or.inl ⟨hac.trans hbc.symm,
                  g10_oct_nbr_clique 4 ua ub (by decide) ha10 hb10 hne2 hoct⟩
              · simp only [hac, hbc, ↓reduceIte] at hfib
                split_ifs at hfib <;> exact absurd hfib (by decide)
              · simp only [hac, hbc, ↓reduceIte] at hfib
                split_ifs at hfib <;> exact absurd hfib (by decide)
              · have ha_ext : (ca, ua) = (nextCopy c, 5) := by
                  rcases ha_mem with ⟨hc, _⟩ | ⟨_, h2, h1⟩ | ⟨h45, _, _⟩
                  · exact False.elim (hac hc.symm)
                  · exact Prod.ext h1 h2
                  · exact absurd h45 (by decide)
                have hb_ext : (cb, ub) = (nextCopy c, 5) := by
                  rcases hb_mem with ⟨hc, _⟩ | ⟨_, h2, h1⟩ | ⟨h45, _, _⟩
                  · exact False.elim (hbc hc.symm)
                  · exact Prod.ext h1 h2
                  · exact absurd h45 (by decide)
                exact False.elim (hne (Subtype.ext (ha_ext.trans hb_ext.symm))))
        · have hnc : nextCopy c ≠ c := nextCopy_ne_self ht c
          refine three_le_indepNeighborsCard_of_triple (RingG10 t)
            (w₁ := (c, 0)) (w₂ := (c, 1)) (w₃ := (nextCopy c, 5))
            (Or.inl ⟨rfl, by decide⟩)
            (Or.inl ⟨rfl, by decide⟩)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            (fun h => absurd (Prod.mk.inj h).2 (by decide))
            (fun h => hnc (Prod.mk.inj h).1.symm)
            (fun h => hnc (Prod.mk.inj h).1.symm)
            (fun h => by
              rcases h with ⟨_, hadj⟩ | ⟨h04, _, _⟩ | ⟨h05, _, _⟩
              · exact absurd hadj (by decide)
              · exact absurd h04 (by decide)
              · exact absurd h05 (by decide))
            (fun h => by
              rcases h with ⟨hc, _⟩ | ⟨h04, _, _⟩ | ⟨h05, _, _⟩
              · exact hnc hc.symm
              · exact absurd h04 (by decide)
              · exact absurd h05 (by decide))
            (fun h => by
              rcases h with ⟨hc, _⟩ | ⟨h14, _, _⟩ | ⟨h15, _, _⟩
              · exact hnc hc.symm
              · exact absurd h14 (by decide)
              · exact absurd h15 (by decide))
      · apply le_antisymm
        · unfold indepNeighborsCard
          let f : (RingG10 t).neighborSet (c, 5) → Fin 3 := fun a =>
            if a.1.1 = c then
              if (g10OctClique 5 a.1.2).val = 0 then 0 else 1
            else 2
          simpa using indepNum_le_of_clique_map
            ((RingG10 t).induce ((RingG10 t).neighborSet (c, 5))) f
            (fun ⟨⟨ca, ua⟩, ha_mem⟩ ⟨⟨cb, ub⟩, hb_mem⟩ hne hfib => by
              dsimp [f] at hfib
              by_cases hac : ca = c <;> by_cases hbc : cb = c
              · simp only [hac, hbc, ↓reduceIte] at hfib
                have ha10 : G10.Adj 5 ua := by
                  rcases ha_mem with ⟨_, h⟩ | ⟨h54, _, _⟩ | ⟨_, _, hnext⟩
                  · exact h
                  · exact absurd h54 (by decide)
                  · have hp := ((nextCopy_eq_iff ca c).mp hnext)
                    exact False.elim (prevCopy_ne_self ht c (hp.symm.trans hac))
                have hb10 : G10.Adj 5 ub := by
                  rcases hb_mem with ⟨_, h⟩ | ⟨h54, _, _⟩ | ⟨_, _, hnext⟩
                  · exact h
                  · exact absurd h54 (by decide)
                  · have hp := ((nextCopy_eq_iff cb c).mp hnext)
                    exact False.elim (prevCopy_ne_self ht c (hp.symm.trans hbc))
                have hne2 : ua ≠ ub := fun h2 =>
                  hne (Subtype.ext (Prod.ext (hac.trans hbc.symm) h2))
                have hoct : g10OctClique 5 ua = g10OctClique 5 ub := by
                  have ha2 := (g10OctClique 5 ua).isLt
                  have hb2 := (g10OctClique 5 ub).isLt
                  split_ifs at hfib with h0a h0b
                  · ext; omega
                  · exact absurd hfib (by decide)
                  · exact absurd hfib (by decide)
                  · ext; omega
                exact Or.inl ⟨hac.trans hbc.symm,
                  g10_oct_nbr_clique 5 ua ub (by decide) ha10 hb10 hne2 hoct⟩
              · simp only [hac, hbc, ↓reduceIte] at hfib
                split_ifs at hfib <;> exact absurd hfib (by decide)
              · simp only [hac, hbc, ↓reduceIte] at hfib
                split_ifs at hfib <;> exact absurd hfib (by decide)
              · have ha_ext : (ca, ua) = (prevCopy c, 4) := by
                  rcases ha_mem with ⟨hc, _⟩ | ⟨h54, _, _⟩ | ⟨_, h2, hnext⟩
                  · exact False.elim (hac hc.symm)
                  · exact absurd h54 (by decide)
                  · exact Prod.ext ((nextCopy_eq_iff ca c).mp hnext) h2
                have hb_ext : (cb, ub) = (prevCopy c, 4) := by
                  rcases hb_mem with ⟨hc, _⟩ | ⟨h54, _, _⟩ | ⟨_, h2, hnext⟩
                  · exact False.elim (hbc hc.symm)
                  · exact absurd h54 (by decide)
                  · exact Prod.ext ((nextCopy_eq_iff cb c).mp hnext) h2
                exact False.elim (hne (Subtype.ext (ha_ext.trans hb_ext.symm))))
        · have hpc : prevCopy c ≠ c := prevCopy_ne_self ht c
          refine three_le_indepNeighborsCard_of_triple (RingG10 t)
            (w₁ := (c, 2)) (w₂ := (c, 3)) (w₃ := (prevCopy c, 4))
            (Or.inl ⟨rfl, by decide⟩)
            (Or.inl ⟨rfl, by decide⟩)
            (Or.inr (Or.inr ⟨rfl, rfl, (nextCopy_prevCopy c).symm⟩))
            (fun h => absurd (Prod.mk.inj h).2 (by decide))
            (fun h => hpc (Prod.mk.inj h).1.symm)
            (fun h => hpc (Prod.mk.inj h).1.symm)
            (fun h => by
              rcases h with ⟨_, hadj⟩ | ⟨h24, _, _⟩ | ⟨h25, _, _⟩
              · exact absurd hadj (by decide)
              · exact absurd h24 (by decide)
              · exact absurd h25 (by decide))
            (fun h => by
              rcases h with ⟨hc, _⟩ | ⟨h24, _, _⟩ | ⟨h25, _, _⟩
              · exact hpc hc.symm
              · exact absurd h24 (by decide)
              · exact absurd h25 (by decide))
            (fun h => by
              rcases h with ⟨hc, _⟩ | ⟨h34, _, _⟩ | ⟨h35, _, _⟩
              · exact hpc hc.symm
              · exact absurd h34 (by decide)
              · exact absurd h35 (by decide))
    · simp only [hu45, ↓reduceIte]
      apply le_antisymm
      · unfold indepNeighborsCard
        simpa using indepNum_le_of_clique_map
          ((RingG10 t).induce ((RingG10 t).neighborSet (c, u)))
          (fun a => g10OctClique u a.1.2)
          (fun ⟨⟨ca, ua⟩, ha_mem⟩ ⟨⟨cb, ub⟩, hb_mem⟩ hne hfib => by
            have ha : ca = c ∧ G10.Adj u ua := by
              rcases ha_mem with ⟨hc, hadj⟩ | ⟨hu4', _, _⟩ | ⟨hu5', _, _⟩
              · exact ⟨hc.symm, hadj⟩
              · exact False.elim (hu45 (Or.inl hu4'))
              · exact False.elim (hu45 (Or.inr hu5'))
            have hb : cb = c ∧ G10.Adj u ub := by
              rcases hb_mem with ⟨hc, hadj⟩ | ⟨hu4', _, _⟩ | ⟨hu5', _, _⟩
              · exact ⟨hc.symm, hadj⟩
              · exact False.elim (hu45 (Or.inl hu4'))
              · exact False.elim (hu45 (Or.inr hu5'))
            have hne2 : ua ≠ ub := fun h2 =>
              hne (Subtype.ext (Prod.ext (ha.1.trans hb.1.symm) h2))
            exact Or.inl ⟨ha.1.trans hb.1.symm,
              g10_oct_nbr_clique u ua ub hu4 ha.2 hb.2 hne2 hfib⟩)
      · obtain ⟨h1, h2, hne, hnadj⟩ := g10OctPair_spec u hu4
        let w₁ := (g10OctPair u).1
        let w₂ := (g10OctPair u).2
        have hw1_lt4 : w₁.val < 4 := by
          dsimp [w₁]; revert hu4; fin_cases u <;> decide
        refine two_le_indepNeighborsCard_of_pair (RingG10 t)
          (w₁ := (c, w₁)) (w₂ := (c, w₂))
          (Or.inl ⟨rfl, h1⟩) (Or.inl ⟨rfl, h2⟩)
          (fun h => hne (Prod.mk.inj h).2)
          (fun h => by
            rcases h with ⟨_, hadj⟩ | ⟨hw4, _, _⟩ | ⟨hw5, _, _⟩
            · exact hnadj hadj
            · have hv4 : w₁.val = 4 := congrArg Fin.val hw4; omega
            · have hv5 : w₁.val = 5 := congrArg Fin.val hw5; omega)

/-- Total neighborhood independence sum of `RingG10 t` is `18 * t` (`lamAvg = 9 / 5`) for `t >= 2`. -/
theorem RingG10_sum_indepNeighborsCard {t : ℕ} (ht : 2 ≤ t) :
    (∑ p : Fin t × Fin 10, (indepNeighborsCard (RingG10 t) p : ℝ)) = 18 * (t : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hslice : ∀ c : Fin t,
      (∑ u : Fin 10, (indepNeighborsCard (RingG10 t) (c, u) : ℝ)) = 18 := by
    intro c
    simp_rw [RingG10_indepNeighborsCard ht c]
    iterate 10 rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_zero]
    norm_num
  simp_rw [hslice]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- **Closed-Form Havel-Hakimi Residue on `RingG10 (28 * m)`:**
Applying `residueAux_replicate_block` across all 7 degree phases (`7 -> 6 -> 5 -> 4 -> 3 -> 2 -> 1 -> 0`)
proves `residue (RingG10 (28 * m)) = 51 * m` for every `m : N`. -/
theorem RingG10_28m_residue (m : ℕ) : residue (RingG10 (28 * m)) = 51 * m := by
  unfold residue
  rw [RingG10_degree_sort (28 * m)]
  have h7 : 2 * (28 * m) = 8 * (7 * m) := by ring
  have h60 : 4 * (28 * m) = 112 * m := by ring
  rw [h7, h60]
  have hp_63 : (List.replicate (112 * m) 6 ++ List.replicate (112 * m) 3).Pairwise (· ≥ ·) :=
    pairwise_replicate_append_ge (pairwise_replicate_ge (112 * m) 3)
      (fun x hx => by have h := List.eq_of_mem_replicate hx; omega)
  rw [residueAux_replicate_block 6 (7 * m) _ hp_63 (fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · have h := List.eq_of_mem_replicate h1; omega
    · have h := List.eq_of_mem_replicate h2; omega)]
  rw [← List.append_assoc, ← List.replicate_add]
  have h6 : 7 * (7 * m) + 112 * m = 7 * (23 * m) := by ring
  rw [h6]
  rw [residueAux_replicate_block 5 (23 * m) _ (pairwise_replicate_ge (112 * m) 3)
    (fun x hx => by have h := List.eq_of_mem_replicate hx; omega)]
  rw [residueAux_replicate_block 4 (23 * m) _ (pairwise_replicate_ge (112 * m) 3)
    (fun x hx => by have h := List.eq_of_mem_replicate hx; omega)]
  rw [residueAux_replicate_block 3 (23 * m) _ (pairwise_replicate_ge (112 * m) 3)
    (fun x hx => by have h := List.eq_of_mem_replicate hx; omega)]
  rw [← List.replicate_add]
  have h3 : 4 * (23 * m) + 112 * m = 4 * (51 * m) := by ring
  rw [h3]
  rw [← List.append_nil (List.replicate (4 * (51 * m)) 3)]
  rw [residueAux_replicate_block 2 (51 * m) [] List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))]
  rw [residueAux_replicate_block 1 (51 * m) [] List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))]
  rw [residueAux_replicate_block 0 (51 * m) [] List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))]
  rw [List.append_nil]
  have h0 : 1 * (51 * m) = 51 * m := by ring
  rw [h0]
  exact residueAux_replicate_zero (51 * m)

/-- **Linear Violation Theorem on `RingG10 (28 * m)` (`U202`):**
For every `m >= 1`, `RingG10 (28 * m)` (`280 * m` vertices) is connected and satisfies
`indepNum = 112 * m`, `residue = 51 * m`, `lamAvg = 9 / 5`,
`floor((residue + 1) * lamAvg - 1) <= 92 * m`, and linear additive violation `>= 20 * m`. -/
theorem RingG10_28m_violation {m : ℕ} (hm : 1 ≤ m) :
    let G := RingG10 (28 * m)
    let lamAvg :=
      (∑ p : Fin (28 * m) × Fin 10, (indepNeighborsCard G p : ℝ)) /
        Fintype.card (Fin (28 * m) × Fin 10)
    G.Connected ∧
      ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ ≤ (92 * (m : ℤ)) ∧
      (20 * (m : ℤ)) ≤ (G.indepNum : ℤ) - ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  intro G lamAvg
  have ht1 : 1 ≤ 28 * m := by omega
  have ht2 : 2 ≤ 28 * m := by omega
  have hconn : G.Connected := RingG10_connected ht1
  have hlam : lamAvg = (9 : ℝ) / 5 := by
    dsimp [lamAvg, G]
    rw [RingG10_sum_indepNeighborsCard ht2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
    ring
  have hres : residue G = 51 * m := RingG10_28m_residue m
  have hind : G.indepNum = 112 * m := by
    dsimp [G]
    rw [RingG10_indepNum]
    ring
  have hrhs_le : ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ ≤ (92 * (m : ℤ)) := by
    rw [hres, hlam, Int.floor_le_iff]
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    linarith
  refine ⟨hconn, hrhs_le, ?_⟩
  rw [hind]
  push_cast
  linarith

/-- **Unbounded Additive Violation Theorem for WOWII Conjecture 110:**
For every integer `K : Z`, there exists a finite nontrivial connected simple graph `G`
whose additive violation `alpha(G) - floor((residue(G) + 1) * lamAvg(G) - 1)` is at least `K`. -/
theorem unbounded_additive_violation_conjecture110 (K : ℤ) :
    ∃ (m : ℕ) (_ : Nontrivial (Fin (28 * m) × Fin 10)),
      let G := RingG10 (28 * m)
      let lamAvg :=
        (∑ p : Fin (28 * m) × Fin 10, (indepNeighborsCard G p : ℝ)) /
          Fintype.card (Fin (28 * m) × Fin 10)
      G.Connected ∧
        K ≤ (G.indepNum : ℤ) - ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  let m : ℕ := Int.toNat (max 1 K)
  have hm1 : 1 ≤ m := by
    have hmax : (1 : ℤ) ≤ max 1 K := le_max_left 1 K
    omega
  have hmK : K ≤ (m : ℤ) := by
    have hmax1 : (0 : ℤ) ≤ max 1 K := le_trans (by norm_num) (le_max_left 1 K)
    have hmaxK : K ≤ max 1 K := le_max_right 1 K
    omega
  let instNT : Nontrivial (Fin (28 * m) × Fin 10) :=
    ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), fun h => absurd (Prod.mk.inj h).2 (by decide)⟩
  refine ⟨m, instNT, ?_⟩
  obtain ⟨hconn, _, hgap⟩ := RingG10_28m_violation hm1
  refine ⟨hconn, ?_⟩
  linarith

/-- **Multiplicative Ratio Violation Theorem (`560 / 459` Asymptotic Obstruction):**
No multiplicative factor `c < 560 / 459` on the unfloored Conjecture 110 expression
`((residue G : R) + 1) * lamAvg - 1` can bound `G.indepNum` across all nontrivial connected graphs. -/
theorem no_small_multiplicative_repair_conjecture110 (c : ℝ) (hc : c < (560 : ℝ) / 459) :
    ∃ (m : ℕ) (_ : 1 ≤ m),
      let G := RingG10 (28 * m)
      let lamAvg :=
        (∑ p : Fin (28 * m) × Fin 10, (indepNeighborsCard G p : ℝ)) /
          Fintype.card (Fin (28 * m) × Fin 10)
      G.Connected ∧
        c * (((residue G : ℝ) + 1) * lamAvg - 1) < (G.indepNum : ℝ) := by
  have hpos_eps : 0 < (560 : ℝ) - 459 * c := by linarith
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((max 0 (4 * c)) / (560 - 459 * c))
  let m' : ℕ := max 1 m
  have hm1 : 1 ≤ m' := le_max_left 1 m
  have hm_ge : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (le_max_right 1 m)
  refine ⟨m', hm1, ?_⟩
  dsimp only
  have ht1 : 1 ≤ 28 * m' := by omega
  have ht2 : 2 ≤ 28 * m' := by omega
  refine ⟨RingG10_connected ht1, ?_⟩
  rw [RingG10_28m_residue m', RingG10_indepNum (28 * m'),
    RingG10_sum_indepNeighborsCard ht2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hm_ne : (m' : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
  have hlam_eq :
      (18 : ℝ) * (28 * (m' : ℝ)) / (28 * (m' : ℝ) * 10) = (9 : ℝ) / 5 := by
    field_simp
    ring
  rw [hlam_eq]
  have hdiv_lt : max 0 (4 * c) < (m' : ℝ) * (560 - 459 * c) := by
    have h1 : max 0 (4 * c) < (m : ℝ) * (560 - 459 * c) :=
      (div_lt_iff₀ hpos_eps).mp hm_gt
    have h2 : (m : ℝ) * (560 - 459 * c) ≤ (m' : ℝ) * (560 - 459 * c) :=
      mul_le_mul_of_nonneg_right hm_ge hpos_eps.le
    linarith
  have h4c : 4 * c < (m' : ℝ) * (560 - 459 * c) :=
    lt_of_le_of_lt (le_max_right 0 (4 * c)) hdiv_lt
  linarith

end InfiniteRingFamily

end WrittenOnTheWallII.GraphConjecture110
