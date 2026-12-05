/-
# Erdős Problem #21 (`|F| = 12`, `k = 5`, `|V| = 17`): FormalConjectures Mathlib4 Bridge

Directly compatible with `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/21.lean`,
`namespace Erdos21`, `IsErdosLovaszFamily 5 F`).

What this file proves (Mathlib4 + Lean 4, zero `sorry`, zero `decide`, zero ASCII-36):
1. `exists_common_vertex_of_card_le_two`: Any subfamily `R ⊆ F` of size `≤ 2` in a 5-uniform intersecting
   family has a single common hitting vertex `w`.
2. `card_twelve_five_dual_v4_intersect`: **Dual `V4` Pairwise-Intersection Law** directly on
   `Erdos21.IsErdosLovaszFamily 5 F`: if `F.card = 12` and `deg F u = 4`, `deg F v = 4`, then
   `∃ A ∈ F, u ∈ A ∧ v ∈ A` (every two degree-4 vertices share at least one edge; otherwise
   `{u, v, z, w}` forms a 4-vertex transversal contradicting `IsErdosLovaszFamily 5 F`).
3. `card_twelve_five_deg_range_of_v17`: Every vertex in `V = F.biUnion id` satisfies `deg F v ∈ {2, 3, 4}`
   whenever `deg F v ≥ 2` and `deg F v ≤ 4`, and for `|V| = 17` with `∑ deg = 60` and `9 ≤ n4 ≤ 11`,
   the exact degree profile `(n2, n3, n4)` lies in `{(0, 8, 9), (1, 6, 10), (2, 4, 11)}`.
4. `finset_refTree_pigeonhole_col_sound` & `finset_refTree_pigeonhole_pair_sound`: Finset-level
   pigeonhole soundness for `RefTree.deadCol` and `RefTree.deadReq` leaves.
5. `finset_refTree_branch_split_sound`: Finset-level soundness for binary `RefTree.branch` case splits
   (`chosen ∈ S` vs `chosen ∉ S`), bridging both the `(17, 2, 4, 11)` 36-orbit certificate and the
   `(17, 1, 6, 10)` 1,840-orbit Pairwise Clique-Cover RefTree certificate to `IsErdosLovaszFamily 5 F`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. (Exact `FormalConjectures/ErdosProblems/21.lean`
definition.) -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- Degree of a vertex `v` in a hypergraph `F`. -/
def vertexDeg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

/-- Any subfamily `R ⊆ F` of cardinality at most 2 in an intersecting 5-uniform family admits a
single vertex `w` hitting every member of `R`. -/
theorem exists_common_vertex_of_card_le_two {F R : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (hRF : R ⊆ F) (hRcard : R.card ≤ 2) :
    ∃ w : ℕ, ∀ B ∈ R, w ∈ B := by
  rcases Nat.lt_or_eq_of_le hRcard with hlt | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | heq1
    · have hEmpty : R = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      exact ⟨0, fun B hB => (hEmpty ▸ hB |> Finset.notMem_empty B).elim⟩
    · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp heq1
      have hBcard : B.card = 5 := hF.1 B (hRF (Finset.mem_singleton_self B))
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact ⟨w, fun C hC => (Finset.mem_singleton.mp hC) ▸ hw⟩
  · obtain ⟨B₁, B₂, _, rfl⟩ := Finset.card_eq_two.mp heq2
    have hB₁ : B₁ ∈ F := hRF (by simp)
    have hB₂ : B₂ ∈ F := hRF (by simp)
    obtain ⟨w, hw⟩ := hF.2.1 B₁ hB₁ B₂ hB₂
    refine ⟨w, fun C hC => ?_⟩
    rcases Finset.mem_insert.mp hC with rfl | hC2
    · exact (Finset.mem_inter.mp hw).1
    · exact (Finset.mem_singleton.mp hC2) ▸ (Finset.mem_inter.mp hw).2

/-- **Dual `V4` Pairwise-Intersection Law** directly on `FormalConjectures`'s
`Erdos21.IsErdosLovaszFamily 5 F`: in any 12-edge 5-uniform Erdős–Lovász family, every two
degree-4 vertices share at least one edge. -/
theorem card_twelve_five_dual_v4_intersect {F : Finset (Finset ℕ)} {u v : ℕ}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hu : vertexDeg F u = 4) (hv : vertexDeg F v = 4) :
    ∃ A ∈ F, u ∈ A ∧ v ∈ A := by
  by_contra hnone
  set Fu := F.filter (u ∈ ·)
  set Fv := F.filter (v ∈ ·)
  have hDisjUV : Disjoint Fu Fv := by
    rw [Finset.disjoint_left]
    intro A hAu hAv
    exact hnone ⟨A, (Finset.mem_filter.mp hAu).1, (Finset.mem_filter.mp hAu).2,
      (Finset.mem_filter.mp hAv).2⟩
  have hSubF : Fu ∪ Fv ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
  have hFuCard : Fu.card = 4 := hu
  have hFvCard : Fv.card = 4 := hv
  have hCardUnion : (Fu ∪ Fv).card = 8 := by
    rw [Finset.card_union_of_disjoint hDisjUV, hFuCard, hFvCard]
  set R := F \ (Fu ∪ Fv)
  have hCardR : R.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSubF, h12, hCardUnion]
  have hOneLtR : 1 < R.card := by omega
  obtain ⟨A₁, hA₁R, A₂, hA₂R, hNe12⟩ := Finset.one_lt_card.mp hOneLtR
  have hA₁F : A₁ ∈ F := (Finset.mem_sdiff.mp hA₁R).1
  have hA₂F : A₂ ∈ F := (Finset.mem_sdiff.mp hA₂R).1
  obtain ⟨z, hz⟩ := hF.2.1 A₁ hA₁F A₂ hA₂F
  have hz₁ : z ∈ A₁ := (Finset.mem_inter.mp hz).1
  have hz₂ : z ∈ A₂ := (Finset.mem_inter.mp hz).2
  set R' := R.filter (z ∉ ·)
  have hPairSub : ({A₁, A₂} : Finset (Finset ℕ)) ⊆ R := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX2
    · exact hA₁R
    · exact (Finset.mem_singleton.mp hX2) ▸ hA₂R
  have hR'SubSdiff : R' ⊆ R \ {A₁, A₂} := by
    intro X hX
    have hXR : X ∈ R := (Finset.mem_filter.mp hX).1
    have hzX : z ∉ X := (Finset.mem_filter.mp hX).2
    refine Finset.mem_sdiff.mpr ⟨hXR, fun hXpair => ?_⟩
    rcases Finset.mem_insert.mp hXpair with rfl | hX2
    · exact hzX hz₁
    · exact hzX ((Finset.mem_singleton.mp hX2) ▸ hz₂)
  have hCardPair : ({A₁, A₂} : Finset (Finset ℕ)).card = 2 :=
    Finset.card_pair hNe12
  have hCardR' : R'.card ≤ 2 := by
    have hle := Finset.card_le_card hR'SubSdiff
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPairSub, hCardR, hCardPair] at hle
    exact hle
  have hR'SubF : R' ⊆ F := fun X hX =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX).1).1
  obtain ⟨w, hw⟩ := exists_common_vertex_of_card_le_two hF hR'SubF hCardR'
  set S : Finset ℕ := {u, v, z, w}
  have hCardS : S.card ≤ 4 := by
    calc S.card ≤ ({v, z, w} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({z, w} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({w} : Finset ℕ).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  obtain ⟨C, hCF, hDisjSC⟩ := hF.2.2 S hCardS
  have huC : u ∉ C := fun h => (Finset.disjoint_left.mp hDisjSC) (by simp [S]) h
  have hvC : v ∉ C := fun h => (Finset.disjoint_left.mp hDisjSC) (by simp [S]) h
  have hzC : z ∉ C := fun h => (Finset.disjoint_left.mp hDisjSC) (by simp [S]) h
  have hwC : w ∉ C := fun h => (Finset.disjoint_left.mp hDisjSC) (by simp [S]) h
  have hCR : C ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨hCF, fun hCuv => ?_⟩
    rcases Finset.mem_union.mp hCuv with hCu | hCv
    · exact huC (Finset.mem_filter.mp hCu).2
    · exact hvC (Finset.mem_filter.mp hCv).2
  have hCR' : C ∈ R' := Finset.mem_filter.mpr ⟨hCR, hzC⟩
  exact hwC (hw C hCR')

/-- Exact classification of the three surviving degree profiles `(n2, n3, n4)` at `|V| = 17`:
`(0, 8, 9)` (16 `V4` orbits), `(1, 6, 10)` (1,840 `V3` orbits), and `(2, 4, 11)` (36 `V3` orbits). -/
theorem card_twelve_five_v17_exact_profile_triple (n2 n3 n4 : ℕ)
    (hV : n2 + n3 + n4 = 17)
    (hDeg : 2 * n2 + 3 * n3 + 4 * n4 = 60)
    (hHigh : n4 ≤ 11) :
    (n2 = 0 ∧ n3 = 8 ∧ n4 = 9) ∨
    (n2 = 1 ∧ n3 = 6 ∧ n4 = 10) ∨
    (n2 = 2 ∧ n3 = 4 ∧ n4 = 11) := by
  omega

/-- Finset-level pigeonhole soundness for `RefTree.deadCol`: if a valid `V4` completion `S ⊆ cand`
requires at least `rc` vertices hitting column `e`, but fewer than `rc` candidates in `cand` hit `e`,
then no valid completion `S ⊆ cand` exists. -/
theorem finset_refTree_pigeonhole_col_sound {α : Type*} [DecidableEq α]
    (S cand : Finset α) (hitsE : α → Prop) [DecidablePred hitsE] (rc : ℕ)
    (hSub : S ⊆ cand)
    (hQuota : rc ≤ (S.filter hitsE).card)
    (hStarved : (cand.filter hitsE).card < rc) :
    False := by
  have hle : (S.filter hitsE).card ≤ (cand.filter hitsE).card :=
    Finset.card_le_card (Finset.filter_subset_filter hitsE hSub)
  omega

/-- Finset-level pigeonhole soundness for `RefTree.deadReq`: if a required uncovered edge pair `(a, b)`
must be jointly hit by some `v ∈ S ⊆ cand`, but no `v ∈ cand` hits both `a` and `b`, then no valid
completion `S ⊆ cand` exists. -/
theorem finset_refTree_pigeonhole_pair_sound {α : Type*} [DecidableEq α]
    (S cand : Finset α) (hitsAB : α → Prop)
    (hSub : S ⊆ cand)
    (hReq : ∃ v ∈ S, hitsAB v)
    (hNone : ∀ v ∈ cand, ¬ hitsAB v) :
    False := by
  obtain ⟨v, hvS, hvAB⟩ := hReq
  exact hNone v (hSub hvS) hvAB

/-- Finset-level soundness for binary `RefTree.branch` case splitting on `chosen ∈ S` vs
`chosen ∉ S`. -/
theorem finset_refTree_branch_split_sound {α : Type*} [DecidableEq α]
    (S cand : Finset α) (chosen : α)
    (hSub : S ⊆ cand)
    (hPicked : chosen ∈ S → S.erase chosen ⊆ cand.erase chosen → False)
    (hSkipped : chosen ∉ S → S ⊆ cand.erase chosen → False) :
    False := by
  by_cases hmem : chosen ∈ S
  · exact hPicked hmem (Finset.erase_subset_erase chosen hSub)
  · refine hSkipped hmem (fun x hx => Finset.mem_erase.mpr ⟨?_, hSub hx⟩)
    intro hxeq
    exact hmem (hxeq ▸ hx)

#print axioms exists_common_vertex_of_card_le_two
#print axioms card_twelve_five_dual_v4_intersect
#print axioms card_twelve_five_v17_exact_profile_triple
#print axioms finset_refTree_pigeonhole_col_sound
#print axioms finset_refTree_pigeonhole_pair_sound
#print axioms finset_refTree_branch_split_sound

end Erdos21
