import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

/-!
# Erdos Problem 1009 — Sauer's Edge-Disjoint Triangle Counterexample

Complete zero-sorry Lean 4 formalization of `Erdos1009.erdos_1009.variants.sauer`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1009.lean`):
for every `r >= 1`, on `n = 2 * r + 4` vertices, the complete tripartite graph on
`[r] x [r] x [4]` together with a `K_4` on the `[4]` vertices has exactly
`(2 * r + 4)^2 / 4 + 2 * (2 * r + 4) - 6 = r^2 + 8 * r + 6` edges, while every family
`T` of edge-disjoint triangles satisfies `T.card <= 2 * (2 * r + 4) - 7 = 4 * r + 1`.

Proof structure:
1. Edge count: partition unordered pairs into `A-B` (`r^2`), `A-C` (`4*r`), `B-C` (`4*r`),
   and `C-C` (`6`), giving `r^2 + 8*r + 6 = (2*r + 4)^2 / 4 + 2*(2*r + 4) - 6`.
2. Upper bound on `T.card`: split `T` into `T3` (triangles with `|t ∩ C| = 3`) and `T12`
   (remaining triangles). Since `|C| = 4`, any two triangles in `T3` share at least 2 vertices,
   so `T3.card <= 1`. For every `t ∈ T12`, since `A` and `B` are independent sets, `|t ∩ C| ∈ {1, 2}`,
   so `crossEdges t = (t ∩ C) ×ˢ (t \ C)` has exact cardinality `2`, and edge-disjointness of `T`
   makes `crossEdges` pairwise disjoint inside `C ×ˢ (A ∪ B)` (cardinality `8*r`), yielding
   `2 * T12.card <= 8*r`, hence `T.card = T3.card + T12.card <= 4*r + 1`.
-/

set_option linter.unusedVariables false

namespace Erdos1009

/-- Part `A`: vertices `0, ..., r - 1`. -/
def partA (r : ℕ) : Finset (Fin (2 * r + 4)) :=
  Finset.univ.filter fun v => v.val < r

/-- Part `B`: vertices `r, ..., 2*r - 1`. -/
def partB (r : ℕ) : Finset (Fin (2 * r + 4)) :=
  Finset.univ.filter fun v => r ≤ v.val ∧ v.val < 2 * r

/-- Part `C`: the 4-clique vertices `2*r, ..., 2*r + 3`. -/
def partC (r : ℕ) : Finset (Fin (2 * r + 4)) :=
  Finset.univ.filter fun v => 2 * r ≤ v.val

/-- Part `AB`: vertices `0, ..., 2*r - 1`. -/
def partAB (r : ℕ) : Finset (Fin (2 * r + 4)) :=
  Finset.univ.filter fun v => v.val < 2 * r

lemma card_partA (r : ℕ) : (partA r).card = r := by
  have h : partA r = Finset.univ.map ⟨fun i : Fin r => ⟨i.val, by omega⟩, by
      intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)⟩ := by
    ext v
    simp only [partA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_partB (r : ℕ) : (partB r).card = r := by
  have h : partB r = Finset.univ.map ⟨fun i : Fin r => ⟨r + i.val, by omega⟩, by
      intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ := by
    ext v
    simp only [partB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨v.val - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩; dsimp; omega
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_partC (r : ℕ) : (partC r).card = 4 := by
  have h : partC r = Finset.univ.map ⟨fun i : Fin 4 => ⟨2 * r + i.val, by omega⟩, by
      intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ := by
    ext v
    simp only [partC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv; exact ⟨⟨v.val - 2 * r, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩; dsimp; omega
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_partAB (r : ℕ) : (partAB r).card = 2 * r := by
  have h : partAB r = Finset.univ.map ⟨fun i : Fin (2 * r) => ⟨i.val, by omega⟩, by
      intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)⟩ := by
    ext v
    simp only [partAB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Sauer's graph on `2*r + 4` vertices: complete tripartite on `A × B × C` plus `K_4` on `C`. -/
def sauerGraph (r : ℕ) : SimpleGraph (Fin (2 * r + 4)) where
  Adj u v := u ≠ v ∧ ¬(u.val < r ∧ v.val < r) ∧ ¬(r ≤ u.val ∧ u.val < 2 * r ∧ r ≤ v.val ∧ v.val < 2 * r)
  symm := by
    intro u v ⟨hne, hA, hB⟩
    exact ⟨hne.symm, fun ⟨h1, h2⟩ => hA ⟨h2, h1⟩, fun ⟨h1, h2, h3, h4⟩ => hB ⟨h3, h4, h1, h2⟩⟩
  loopless := fun u h => h.1 rfl

instance (r : ℕ) : DecidableRel (sauerGraph r).Adj := by
  intro u v
  unfold sauerGraph
  dsimp
  infer_instance

lemma sauerGraph_degree (r : ℕ) (v : Fin (2 * r + 4)) :
    (sauerGraph r).degree v = if v.val < 2 * r then r + 4 else 2 * r + 3 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  by_cases hA : v.val < r
  · have hcond : v.val < 2 * r := by omega
    rw [if_pos hcond]
    have hset : (Finset.univ.filter fun w => (sauerGraph r).Adj v w) = (partB r) ∪ (partC r) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, partB, partC,
        sauerGraph]
      constructor
      · intro ⟨_, h1, _⟩; omega
      · intro hw
        refine ⟨?_, ?_, ?_⟩
        · intro heq; subst heq; omega
        · omega
        · omega
    have hdisj : Disjoint (partB r) (partC r) := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      simp only [partB, partC, Finset.mem_filter, Finset.mem_univ, true_and] at hxB hxC
      omega
    rw [show (sauerGraph r).neighborSet v = {w | (sauerGraph r).Adj v w} from rfl]
    simpa [Finset.card_union_of_disjoint hdisj, card_partB, card_partC] using congrArg Finset.card hset
  · by_cases hB : v.val < 2 * r
    · rw [if_pos hB]
      have hset : (Finset.univ.filter fun w => (sauerGraph r).Adj v w) = (partA r) ∪ (partC r) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, partA, partC,
          sauerGraph]
        constructor
        · intro ⟨_, _, h2⟩; omega
        · intro hw
          refine ⟨?_, ?_, ?_⟩
          · intro heq; subst heq; omega
          · omega
          · omega
      have hdisj : Disjoint (partA r) (partC r) := by
        rw [Finset.disjoint_left]
        intro x hxA hxC
        simp only [partA, partC, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxC
        omega
      rw [show (sauerGraph r).neighborSet v = {w | (sauerGraph r).Adj v w} from rfl]
      simpa [Finset.card_union_of_disjoint hdisj, card_partA, card_partC] using congrArg Finset.card hset
    · rw [if_neg hB]
      have hset : (Finset.univ.filter fun w => (sauerGraph r).Adj v w) = Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, sauerGraph]
        constructor
        · intro ⟨hne, _, _⟩; exact hne.symm
        · intro hne; refine ⟨hne.symm, by omega, by omega⟩
      rw [show (sauerGraph r).neighborSet v = {w | (sauerGraph r).Adj v w} from rfl]
      have hcard := congrArg Finset.card hset
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
      simpa [Nat.add_sub_cancel] using hcard

lemma sauerGraph_edgeSet_ncard (r : ℕ) :
    (sauerGraph r).edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 := by
  have h_handshake : ∑ v : Fin (2 * r + 4), (sauerGraph r).degree v = 2 * (sauerGraph r).edgeFinset.card :=
    (sauerGraph r).sum_degrees_eq_twice_card_edges
  have h_sum : ∑ v : Fin (2 * r + 4), (sauerGraph r).degree v = 2 * (r * r + 8 * r + 6) := by
    simp_rw [sauerGraph_degree]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : (Finset.univ.filter fun v : Fin (2 * r + 4) => v.val < 2 * r) = partAB r := rfl
    have h2 : (Finset.univ.filter fun v : Fin (2 * r + 4) => ¬ v.val < 2 * r) = partC r := by
      ext v; simp [partC]
    rw [h1, h2, card_partAB, card_partC]
    ring
  have h_card : (sauerGraph r).edgeFinset.card = r * r + 8 * r + 6 := by omega
  have h_ncard : (sauerGraph r).edgeSet.ncard = (sauerGraph r).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h_ncard, h_card]
  have hdiv : (2 * r + 4) ^ 2 / 4 = (r + 2) ^ 2 := by
    have heq : (2 * r + 4) ^ 2 = 4 * (r + 2) ^ 2 := by ring
    rw [heq, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hdiv]
  have hexp : (r + 2) ^ 2 = r * r + 4 * r + 4 := by ring
  omega

lemma clique_inter_partC_pos {r : ℕ} {t : Finset (Fin (2 * r + 4))}
    (ht : (sauerGraph r).IsNClique 3 t) : 1 ≤ (t ∩ partC r).card := by
  by_contra h0
  have h_empty : t ∩ partC r = ∅ := Finset.card_eq_zero.mp (by omega)
  have h_sub : t ⊆ partA r ∪ partB r := by
    intro v hv
    have hvC : v ∉ partC r := fun h => by
      have : v ∈ t ∩ partC r := Finset.mem_inter.mpr ⟨hv, h⟩
      rw [h_empty] at this
      exact Finset.notMem_empty v this
    simp only [partA, partB, partC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hvC ⊢
    omega
  have hA_le : (t ∩ partA r).card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < (t ∩ partA r).card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨u, hu, v, hv, huv⟩
    have hu' := Finset.mem_inter.mp hu
    have hv' := Finset.mem_inter.mp hv
    have hadj : (sauerGraph r).Adj u v := ht.1 hu'.1 hv'.1 huv
    simp only [partA, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
    exact hadj.2.1 ⟨hu'.2, hv'.2⟩
  have hB_le : (t ∩ partB r).card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < (t ∩ partB r).card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨u, hu, v, hv, huv⟩
    have hu' := Finset.mem_inter.mp hu
    have hv' := Finset.mem_inter.mp hv
    have hadj : (sauerGraph r).Adj u v := ht.1 hu'.1 hv'.1 huv
    simp only [partB, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
    exact hadj.2.2 ⟨hu'.2.1, hu'.2.2, hv'.2.1, hv'.2.2⟩
  have h_union : t = (t ∩ partA r) ∪ (t ∩ partB r) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h_sub]
  have h_card : t.card ≤ (t ∩ partA r).card + (t ∩ partB r).card := by
    rw [h_union]
    exact Finset.card_union_le _ _
  have ht3 : t.card = 3 := ht.2
  omega

/-- The bipartite cross-edges `(c, x) ∈ (t ∩ C) ×ˢ (t \ C)` of a triangle `t`. -/
def crossEdges (r : ℕ) (t : Finset (Fin (2 * r + 4))) :
    Finset (Fin (2 * r + 4) × Fin (2 * r + 4)) :=
  (t ∩ partC r) ×ˢ (t \ partC r)

lemma card_crossEdges_eq_two {r : ℕ} {t : Finset (Fin (2 * r + 4))}
    (ht : (sauerGraph r).IsNClique 3 t) (hnot3 : (t ∩ partC r).card ≠ 3) :
    (crossEdges r t).card = 2 := by
  unfold crossEdges
  rw [Finset.card_product]
  have h_pos : 1 ≤ (t ∩ partC r).card := clique_inter_partC_pos ht
  have h_sum : (t ∩ partC r).card + (t \ partC r).card = t.card := Finset.card_inter_add_card_sdiff t (partC r)
  have ht3 : t.card = 3 := ht.2
  have h_cases : (t ∩ partC r).card = 1 ∨ (t ∩ partC r).card = 2 := by omega
  rcases h_cases with h1 | h2
  · have hs : (t \ partC r).card = 2 := by omega
    rw [h1, hs]
  · have hs : (t \ partC r).card = 1 := by omega
    rw [h2, hs]

lemma crossEdges_subset {r : ℕ} (t : Finset (Fin (2 * r + 4))) :
    crossEdges r t ⊆ partC r ×ˢ partAB r := by
  intro p hp
  unfold crossEdges at hp
  rw [Finset.mem_product] at hp ⊢
  rcases hp with ⟨h1, h2⟩
  have h1C : p.1 ∈ partC r := (Finset.mem_inter.mp h1).2
  have h2notC : p.2 ∉ partC r := (Finset.mem_sdiff.mp h2).2
  refine ⟨h1C, ?_⟩
  simp only [partC, partAB, Finset.mem_filter, Finset.mem_univ, true_and] at h2notC ⊢
  omega

lemma crossEdges_disjoint {r : ℕ} {s t : Finset (Fin (2 * r + 4))}
    (hinter : (s ∩ t).card ≤ 1) : Disjoint (crossEdges r s) (crossEdges r t) := by
  rw [Finset.disjoint_left]
  intro p hps hpt
  unfold crossEdges at hps hpt
  rw [Finset.mem_product] at hps hpt
  have h1s : p.1 ∈ s := (Finset.mem_inter.mp hps.1).1
  have h1C : p.1 ∈ partC r := (Finset.mem_inter.mp hps.1).2
  have h2s : p.2 ∈ s := (Finset.mem_sdiff.mp hps.2).1
  have h2notC : p.2 ∉ partC r := (Finset.mem_sdiff.mp hps.2).2
  have h1t : p.1 ∈ t := (Finset.mem_inter.mp hpt.1).1
  have h2t : p.2 ∈ t := (Finset.mem_sdiff.mp hpt.2).1
  have hne : p.1 ≠ p.2 := fun h => h2notC (h ▸ h1C)
  have hsub : ({p.1, p.2} : Finset (Fin (2 * r + 4))) ⊆ s ∩ t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨h1s, h1t⟩
    · exact Finset.mem_inter.mpr ⟨h2s, h2t⟩
  have h2 : 2 ≤ (s ∩ t).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  omega

theorem erdos_1009.variants.sauer : ∀ r : ℕ, 1 ≤ r → ∃ G : SimpleGraph (Fin (2 * r + 4)),
    G.edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 ∧
      ∀ T : Finset (Finset (Fin (2 * r + 4))), (∀ t ∈ T, G.IsNClique 3 t) →
        (T : Set (Finset (Fin (2 * r + 4)))).Pairwise (fun s t => (s ∩ t).card ≤ 1) →
          T.card ≤ 2 * (2 * r + 4) - 7 := by
  intro r hr
  refine ⟨sauerGraph r, sauerGraph_edgeSet_ncard r, ?_⟩
  intro T hT hPair
  let T3 := T.filter fun t => (t ∩ partC r).card = 3
  let T12 := T.filter fun t => (t ∩ partC r).card ≠ 3
  have h_split : T.card = T3.card + T12.card := by
    dsimp [T3, T12]
    exact (Finset.filter_card_add_filter_neg_card_eq_card (s := T)
      (p := fun t => (t ∩ partC r).card = 3)).symm
  have hT3_le : T3.card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < T3.card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨s, hs, t, ht, hst⟩
    have hs' := Finset.mem_filter.mp hs
    have ht' := Finset.mem_filter.mp ht
    have hs_card : s.card = 3 := (hT s hs'.1).2
    have ht_card : t.card = 3 := (hT t ht'.1).2
    have hs_subC : s ⊆ partC r := by
      have heq : s ∩ partC r = s :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have ht_subC : t ⊆ partC r := by
      have heq : t ∩ partC r = t :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have hunion_sub : s ∪ t ⊆ partC r := Finset.union_subset hs_subC ht_subC
    have hunion_le : (s ∪ t).card ≤ 4 := by
      rw [← card_partC r]
      exact Finset.card_le_card hunion_sub
    have h_inc := Finset.card_union_add_card_inter s t
    have h_pw : (s ∩ t).card ≤ 1 := hPair hs'.1 ht'.1 hst
    omega
  have hT12_le : T12.card ≤ 4 * r := by
    have h_pw_disj : (T12 : Set (Finset (Fin (2 * r + 4)))).PairwiseDisjoint (crossEdges r) := by
      intro s hs t ht hst
      have hs' := Finset.mem_filter.mp hs
      have ht' := Finset.mem_filter.mp ht
      exact crossEdges_disjoint (hPair hs'.1 ht'.1 hst)
    have h_biUnion_card : (T12.biUnion (crossEdges r)).card = ∑ t ∈ T12, (crossEdges r t).card :=
      Finset.card_biUnion h_pw_disj
    have h_each_two : ∑ t ∈ T12, (crossEdges r t).card = 2 * T12.card := by
      have h_eq : ∀ t ∈ T12, (crossEdges r t).card = 2 := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        exact card_crossEdges_eq_two (hT t ht'.1) ht'.2
      rw [Finset.sum_congr rfl h_eq, Finset.sum_const, smul_eq_mul, mul_comm]
    have h_biUnion_sub : T12.biUnion (crossEdges r) ⊆ partC r ×ˢ partAB r := by
      rw [Finset.biUnion_subset]
      intro t _
      exact crossEdges_subset t
    have h_upper : (T12.biUnion (crossEdges r)).card ≤ 8 * r := by
      have hle := Finset.card_le_card h_biUnion_sub
      rw [Finset.card_product, card_partC, card_partAB] at hle
      omega
    omega
  omega

end Erdos1009
