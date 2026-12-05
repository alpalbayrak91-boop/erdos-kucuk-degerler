/-
Copyright 2026 Alp Albayrak (Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477). Adapted from FormalConjectures/Wikipedia/AlonSaksSeymourConjecture.lean
(Apache-2.0, The Formal Conjectures Authors).

What this file proves:
- `AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak`:
  For every natural number `n`, the biclique partition number of the complete graph
  `completeGraph (Fin n)` equals `n - 1` (Graham-Pollak theorem, 1971).
  The upper bound uses an explicit partition into `n - 1` stars; the lower bound
  uses Tverberg's (1982) linear-algebraic proof over `ℚ`.

What this file does NOT prove:
- It does not prove the full disproof `alon_saks_seymour_conjecture` or the
  Huang-Sudakov polynomial separation `alon_saks_seymour_conjecture.variants.huang_sudakov`.
-/

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

open SimpleGraph Finset

namespace AlonSaksSeymourConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership of the (unordered) pair `u, v` in the biclique with sides `A` and `B`. -/
def InBiclique (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- A family of `k` bicliques with sides `A i`, `B i` is a **biclique partition** of `G` if the
sides are disjoint and every edge of `G` lies in exactly one of the bicliques (and every
biclique pair is an edge of `G`). -/
structure IsBicliquePartition (G : SimpleGraph V) (k : ℕ) (A B : Fin k → Finset V) : Prop where
  disjoint : ∀ i, Disjoint (A i) (B i)
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, InBiclique (A i) (B i) u v
  unique : ∀ u v i j, InBiclique (A i) (B i) u v → InBiclique (A j) (B j) u v → i = j

/-- The **biclique partition number** `bp(G)`: the least number of edge-disjoint complete
bipartite subgraphs whose edge sets partition `E(G)`. -/
noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset V, IsBicliquePartition G k A B}

private lemma star_bicliquePartition (n : ℕ) :
    IsBicliquePartition (completeGraph (Fin n)) (n - 1)
      (fun i : Fin (n - 1) => ({⟨i.val, by omega⟩} : Finset (Fin n)))
      (fun i : Fin (n - 1) => Finset.univ.filter (fun v : Fin n => i.val < v.val)) where
  disjoint i := by
    rw [Finset.disjoint_singleton_left]
    simp
  adj_iff u v := by
    simp only [completeGraph_eq_top, top_adj, InBiclique, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huv
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨u.val, by omega⟩, Or.inl ⟨Fin.ext rfl, hlt⟩⟩
      · refine ⟨⟨v.val, by omega⟩, Or.inr ⟨hgt, Fin.ext rfl⟩⟩
    · rintro ⟨i, ⟨rfl, hlt⟩ | ⟨hgt, rfl⟩⟩
      · exact fun h => absurd (congrArg Fin.val h) (ne_of_lt hlt)
      · exact fun h => absurd (congrArg Fin.val h) (ne_of_gt hgt)
  unique u v i j hi hj := by
    simp only [InBiclique, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hj
    apply Fin.ext
    rcases hi with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hj with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · have h1 : u.val = i.val := congrArg Fin.val hu1
      have h2 : u.val = j.val := congrArg Fin.val hu2
      omega
    · have h1 : u.val = i.val := congrArg Fin.val hu1
      have h2 : v.val = j.val := congrArg Fin.val hv2
      omega
    · have h1 : v.val = i.val := congrArg Fin.val hv1
      have h2 : u.val = j.val := congrArg Fin.val hu2
      omega
    · have h1 : v.val = i.val := congrArg Fin.val hv1
      have h2 : v.val = j.val := congrArg Fin.val hv2
      omega

private lemma graham_pollak_lower (n k : ℕ) (A B : Fin k → Finset (Fin n))
    (hP : IsBicliquePartition (completeGraph (Fin n)) k A B) : n - 1 ≤ k := by
  by_contra hlt
  have hk1 : k + 1 < n := by omega
  -- Define the linear map T : (Fin n → ℚ) →ₗ[ℚ] (Fin (k + 1) → ℚ)
  -- sending x to (∑ u ∈ A i, x u) for i < k, and (∑ u, x u) at index k.
  let T : (Fin n → ℚ) →ₗ[ℚ] (Fin (k + 1) → ℚ) :=
    { toFun := fun x j =>
        if h : j.val < k then ∑ u ∈ A ⟨j.val, h⟩, x u else ∑ u : Fin n, x u
      map_add' := fun x y => by
        ext j
        dsimp only [Pi.add_apply]
        split_ifs <;> rw [Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> rw [Finset.mul_sum] }
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have h1 : Module.finrank ℚ (LinearMap.range T) = Module.finrank ℚ (Fin n → ℚ) :=
      LinearMap.finrank_range_of_inj hinj
    have h2 : Module.finrank ℚ (LinearMap.range T) ≤ Module.finrank ℚ (Fin (k + 1) → ℚ) :=
      Submodule.finrank_le (LinearMap.range T)
    have hle : Module.finrank ℚ (Fin n → ℚ) ≤ Module.finrank ℚ (Fin (k + 1) → ℚ) := h1 ▸ h2
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hx_mem
  have hsum_all : ∑ u : Fin n, x u = 0 := by
    have h := congrFun hx_mem ⟨k, Nat.lt_succ_self k⟩
    simpa [T] using h
  have hsum_A : ∀ i : Fin k, ∑ u ∈ A i, x u = 0 := by
    intro i
    have h := congrFun hx_mem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [T, i.isLt] using h
  -- Compute ∑_{u ≠ v} x u * x v via the biclique partition.
  let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have h_part : offDiag = Finset.univ.biUnion (fun i : Fin k => (A i ×ˢ B i) ∪ (B i ×ˢ A i)) := by
    ext ⟨u, v⟩
    simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_product]
    have hadj := hP.adj_iff u v
    simp only [completeGraph_eq_top, top_adj, InBiclique] at hadj
    exact hadj
  have h_pw_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (fun i => (A i ×ˢ B i) ∪ (B i ×ˢ A i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hi hj
    simp only [Finset.mem_union, Finset.mem_product] at hi hj
    exact hij (hP.unique u v i j hi hj)
  have h_inner_disj : ∀ i : Fin k, Disjoint (A i ×ˢ B i) (B i ×ˢ A i) := by
    intro i
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp (hP.disjoint i) h1.1 h2.1
  have h_off_zero : ∑ p ∈ offDiag, x p.1 * x p.2 = 0 := by
    rw [h_part, Finset.sum_biUnion h_pw_disj]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_union (h_inner_disj i)]
    have h1 : ∑ p ∈ A i ×ˢ B i, x p.1 * x p.2 = (∑ u ∈ A i, x u) * (∑ v ∈ B i, x v) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    have h2 : ∑ p ∈ B i ×ˢ A i, x p.1 * x p.2 = (∑ u ∈ B i, x u) * (∑ v ∈ A i, x v) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    rw [h1, h2, hsum_A i, zero_mul, mul_zero, add_zero]
  -- On the other hand, (∑ u, x u)^2 = ∑ u, (x u)^2 + ∑_{u ≠ v} x u * x v.
  have h_sq_split : (∑ u : Fin n, x u) ^ 2 = (∑ u : Fin n, x u ^ 2) + ∑ p ∈ offDiag, x p.1 * x p.2 := by
    have h_univ : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) ∪ offDiag := by
      ext ⟨u, v⟩
      simp only [offDiag, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      tauto
    have h_disj_diag : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) offDiag := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have h_prod : (∑ u : Fin n, x u) ^ 2 = ∑ p : Fin n × Fin n, x p.1 * x p.2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      rfl
    have h_diag : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), x p.1 * x p.2 =
        ∑ u : Fin n, x u ^ 2 := by
      refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext heq (hp1.symm.trans (heq.trans hp2))
      · intro u _
        exact ⟨(u, u), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp, sq]
    rw [h_prod, h_univ, Finset.sum_union h_disj_diag, h_diag]
  have h_sq_zero : ∑ u : Fin n, x u ^ 2 = 0 := by
    rw [hsum_all, zero_pow (by decide : 2 ≠ 0), h_off_zero, add_zero] at h_sq_split
    exact h_sq_split.symm
  have h_all_zero : ∀ u : Fin n, x u = 0 := by
    intro u
    have hsq : x u ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg (x v))).mp h_sq_zero u (Finset.mem_univ u)
    exact sq_eq_zero_iff.mp hsq
  exact hx_ne (funext h_all_zero)

/--
**The Graham–Pollak theorem (1971).**

The edge set of $K_n$ cannot be partitioned into fewer than $n - 1$ complete bipartite
subgraphs, and $n - 1$ suffice: $\operatorname{bp}(K_n) = n - 1$.

*Reference:* [GP71].
-/
theorem alon_saks_seymour_conjecture.variants.graham_pollak (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, _, star_bicliquePartition n⟩
  · refine le_csInf ⟨n - 1, _, _, star_bicliquePartition n⟩ ?_
    rintro k ⟨A, B, hP⟩
    exact graham_pollak_lower n k A B hP

end AlonSaksSeymourConjecture
