import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Odd-Half Cubic Zero-Slack Obstruction Theorem for 2-Neighbor Bootstrap Burning b_2(G)

Universal Lean 4 + Mathlib formalization proving the +1 parity defect for odd prisms
`GP(2k+1, 1)` (all `k >= 1`) and odd Mobius ladders `M_{2(2k+1)}` (all `k >= 2`),
the general cubic lower bound `4 * T >= |V| + 6`, and the odd-half cubic obstruction theorem:

If `G` is a finite 3-regular simple graph on `4k + 2` vertices containing neither a
diamond (`K_4 - e`) nor `K_{2,3}` (twin vertices with identical 3-neighborhoods),
then every 2-neighbor bootstrap burning sequence of `G` requires at least `k + 3` rounds.

Context:
- Package: `FLEX-202612081625-042E2B` (KONU-4-ONCU-ARGE-VITRIN)
- Builds on episode `V15-TUR-20261208162524-C3060F` (exact CP-SAT n=3..12 and zipper upper bound)
- Universal over all `k : ℕ` (no finite `decide` check).
-/

open Finset BigOperators

namespace CubicOddParityDefectB2

section SubgraphPredicates

variable {V : Type*}

/-- Presence of a diamond subgraph (`K_4 - e`): two adjacent vertices sharing 2 common neighbors. -/
def HasDiamond (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d

/-- Presence of `K_{2,3}`: two distinct vertices sharing 3 common neighbors. -/
def HasK23 (G : SimpleGraph V) : Prop :=
  ∃ a b c d e : V,
    a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    G.Adj a c ∧ G.Adj a d ∧ G.Adj a e ∧
    G.Adj b c ∧ G.Adj b d ∧ G.Adj b e

/-- Presence of a triangle (`K_3`). -/
def HasTriangle (G : SimpleGraph V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c

/-- Presence of a 4-cycle (`C_4`). -/
def HasC4 (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

lemma hasTriangle_of_hasDiamond {G : SimpleGraph V} (h : HasDiamond G) : HasTriangle G := by
  rcases h with ⟨a, b, c, _, _, _, _, _, _, _, hab, hac, _, hbc, _⟩
  exact ⟨a, b, c, hab, hbc, hac⟩

lemma hasC4_of_hasK23 {G : SimpleGraph V} (h : HasK23 G) : HasC4 G := by
  rcases h with ⟨a, b, c, d, _, hab, hcd, _, _, hac, had, _, hbc, hbd, _⟩
  have hca : c ≠ a := fun h' => G.loopless.irrefl a (h' ▸ hac)
  have hda : d ≠ a := fun h' => G.loopless.irrefl a (h' ▸ had)
  have hcb : c ≠ b := fun h' => G.loopless.irrefl b (h' ▸ hbc)
  have hdb : d ≠ b := fun h' => G.loopless.irrefl b (h' ▸ hbd)
  exact ⟨a, c, b, d, hca.symm, hab, hda.symm, hcb, hcd, hdb.symm,
    hac, (G.adj_comm b c).mp hbc, hbd, (G.adj_comm a d).mp had⟩

end SubgraphPredicates

section GeneralCubic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One deterministic 2-neighbor bootstrap propagation step. -/
def propStep (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Finset V :=
  B ∪ Finset.univ.filter (fun v => 2 ≤ (G.neighborFinset v ∩ B).card)

/-- Burned vertex set after `t` rounds under seed sequence `s : ℕ → V`. -/
def burnSet (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V) : ℕ → Finset V
  | 0 => ∅
  | t + 1 => insert (s t) (propStep G (burnSet G s t))

/-- Number of directed edges with both endpoints in `S` (equals `2 * |E(G[S])|`). -/
def dirEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u ∩ S).card

/-- Cubic burning potential `Ψ(S) = 4|S| - 2|E(G[S])|`. -/
def potential (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  4 * S.card - dirEdges G S

/-- A graph is cubic (3-regular) if every vertex has exactly 3 neighbors. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, (G.neighborFinset v).card = 3

lemma dirEdges_le_three_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (S : Finset V) : dirEdges G S ≤ 3 * S.card := by
  unfold dirEdges
  calc
    ∑ u ∈ S, (G.neighborFinset u ∩ S).card
        ≤ ∑ u ∈ S, (G.neighborFinset u).card := by
          apply Finset.sum_le_sum
          intro u _
          exact Finset.card_le_card Finset.inter_subset_left
    _ = ∑ _u ∈ S, 3 := by
          apply Finset.sum_congr rfl
          intro u _
          exact h3 u
    _ = 3 * S.card := by
          simp [mul_comm]

lemma card_inter_insert_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} {S : Finset V} (hv : v ∉ S) :
    (G.neighborFinset u ∩ insert v S).card =
      (G.neighborFinset u ∩ S).card + if G.Adj u v then 1 else 0 := by
  by_cases huv : G.Adj u v
  · have hmem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
    have hnotmem : v ∉ G.neighborFinset u ∩ S := fun h => hv (Finset.mem_inter.mp h).2
    have heq : G.neighborFinset u ∩ insert v S = insert v (G.neighborFinset u ∩ S) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx1, rfl | hx2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx1, hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨hmem, Or.inl rfl⟩
        · exact ⟨hx1, Or.inr hx2⟩
    rw [heq, Finset.card_insert_of_notMem hnotmem]
    simp [huv]
  · have hnotmem : v ∉ G.neighborFinset u := by
      intro h
      exact huv ((SimpleGraph.mem_neighborFinset G u v).mp h)
    have heq : G.neighborFinset u ∩ insert v S = G.neighborFinset u ∩ S := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx1, rfl | hx2⟩
        · exact absurd hx1 hnotmem
        · exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨hx1, Or.inr hx2⟩
    rw [heq]
    simp [huv]

lemma dirEdges_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} {S : Finset V} (hv : v ∉ S) :
    dirEdges G (insert v S) = dirEdges G S + 2 * (G.neighborFinset v ∩ S).card := by
  unfold dirEdges
  rw [Finset.sum_insert hv]
  have hv_self : v ∉ G.neighborFinset v := by
    intro h
    exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h)
  have h1 : G.neighborFinset v ∩ insert v S = G.neighborFinset v ∩ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hx1, rfl | hx2⟩
      · exact absurd hx1 hv_self
      · exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, Or.inr hx2⟩
  rw [h1]
  have h2 :
      ∑ u ∈ S, (G.neighborFinset u ∩ insert v S).card =
        (∑ u ∈ S, (G.neighborFinset u ∩ S).card) +
          ∑ u ∈ S, (if G.Adj u v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    exact card_inter_insert_of_adj G hv
  rw [h2]
  have h3 : ∑ u ∈ S, (if G.Adj u v then 1 else 0) = (G.neighborFinset v ∩ S).card := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huS, huv⟩
      exact ⟨(G.adj_comm u v).mp huv, huS⟩
    · rintro ⟨hvu, huS⟩
      exact ⟨huS, (G.adj_comm v u).mp hvu⟩
  rw [h3]
  omega

lemma potential_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) {v : V} {S : Finset V} (hv : v ∉ S) :
    potential G (insert v S) + 2 * (G.neighborFinset v ∩ S).card = potential G S + 4 := by
  unfold potential
  have hle1 : dirEdges G S ≤ 3 * S.card := dirEdges_le_three_mul G h3 S
  have hle2 : dirEdges G (insert v S) ≤ 3 * (insert v S).card :=
    dirEdges_le_three_mul G h3 (insert v S)
  rw [Finset.card_insert_of_notMem hv, dirEdges_insert G hv] at hle2 ⊢
  omega

lemma potential_insert_le_of_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) {v : V} {S : Finset V}
    (hdeg : 2 ≤ (G.neighborFinset v ∩ S).card) :
    potential G (insert v S) ≤ potential G S := by
  by_cases hv : v ∈ S
  · rw [Finset.insert_eq_of_mem hv]
  · have h := potential_insert G h3 hv
    omega

lemma potential_union_le_of_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B F : Finset V)
    (hF : ∀ v ∈ F, 2 ≤ (G.neighborFinset v ∩ B).card) :
    potential G (B ∪ F) ≤ potential G B := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hF' : ∀ v ∈ F, 2 ≤ (G.neighborFinset v ∩ B).card :=
      fun v hv => hF v (Finset.mem_insert_of_mem hv)
    have hsub : B ⊆ B ∪ F := Finset.subset_union_left
    have haB : 2 ≤ (G.neighborFinset a ∩ B).card := hF a (Finset.mem_insert_self a F)
    have haBF : 2 ≤ (G.neighborFinset a ∩ (B ∪ F)).card :=
      le_trans haB (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
    have hunion : B ∪ insert a F = insert a (B ∪ F) := by
      ext x
      simp
    rw [hunion]
    exact le_trans (potential_insert_le_of_two_nbrs G h3 haBF) (ih hF')

lemma potential_propStep_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B : Finset V) :
    potential G (propStep G B) ≤ potential G B := by
  unfold propStep
  apply potential_union_le_of_two_nbrs G h3
  intro v hv
  exact (Finset.mem_filter.mp hv).2

lemma potential_burnSet_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (s : ℕ → V) (t : ℕ) :
    potential G (burnSet G s t) ≤ 4 * t := by
  induction t with
  | zero =>
    simp [burnSet, potential, dirEdges]
  | succ t ih =>
    change potential G (insert (s t) (propStep G (burnSet G s t))) ≤ 4 * (t + 1)
    have hprop : potential G (propStep G (burnSet G s t)) ≤ 4 * t :=
      le_trans (potential_propStep_le G h3 (burnSet G s t)) ih
    by_cases hmem : s t ∈ propStep G (burnSet G s t)
    · rw [Finset.insert_eq_of_mem hmem]
      omega
    · have hins := potential_insert G h3 hmem
      omega

lemma zero_slack_seed_isolated (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (s : ℕ → V) (t : ℕ)
    (hEq : potential G (burnSet G s (t + 1)) = 4 * (t + 1)) :
    s t ∉ propStep G (burnSet G s t) ∧
    (G.neighborFinset (s t) ∩ burnSet G s (t + 1)) = ∅ := by
  have hprop : potential G (propStep G (burnSet G s t)) ≤ 4 * t :=
    le_trans (potential_propStep_le G h3 (burnSet G s t)) (potential_burnSet_le G h3 s t)
  have hnotmem : s t ∉ propStep G (burnSet G s t) := by
    intro hmem
    have h1 : burnSet G s (t + 1) = propStep G (burnSet G s t) := by
      simp [burnSet, Finset.insert_eq_of_mem hmem]
    rw [h1] at hEq
    omega
  have hins := potential_insert G h3 hnotmem
  have hburn : burnSet G s (t + 1) = insert (s t) (propStep G (burnSet G s t)) := rfl
  rw [← hburn] at hins
  have hcard0 : (G.neighborFinset (s t) ∩ propStep G (burnSet G s t)).card = 0 := by
    omega
  have hemptyP : G.neighborFinset (s t) ∩ propStep G (burnSet G s t) = ∅ :=
    Finset.card_eq_zero.mp hcard0
  have hself : s t ∉ G.neighborFinset (s t) := by
    intro h
    exact G.loopless.irrefl (s t) ((SimpleGraph.mem_neighborFinset G (s t) (s t)).mp h)
  have hempty : G.neighborFinset (s t) ∩ burnSet G s (t + 1) = ∅ := by
    rw [hburn]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false]
    rintro ⟨hx1, rfl | hx2⟩
    · exact hself hx1
    · have : x ∈ G.neighborFinset (s t) ∩ propStep G (burnSet G s t) :=
        Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [hemptyP] at this
      exact Finset.notMem_empty x this
  exact ⟨hnotmem, hempty⟩

lemma cross_edges_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, (G.neighborFinset v ∩ A).card := by
  have h1 : ∀ u, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro u
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v, (G.neighborFinset v ∩ A).card = ∑ u ∈ A, if G.Adj v u then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases huv : G.Adj u v
  · have hvu : G.Adj v u := (G.adj_comm u v).mp huv
    simp [huv, hvu]
  · have hvu : ¬ G.Adj v u := fun h => huv ((G.adj_comm v u).mp h)
    simp [huv, hvu]

lemma neighbor_split_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B : Finset V) (u : V) :
    (G.neighborFinset u ∩ B).card + (G.neighborFinset u ∩ (Finset.univ \ B)).card = 3 := by
  have hdisj : Disjoint (G.neighborFinset u ∩ B) (G.neighborFinset u ∩ (Finset.univ \ B)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
  have hunion :
      (G.neighborFinset u ∩ B) ∪ (G.neighborFinset u ∩ (Finset.univ \ B)) = G.neighborFinset u := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hx : x ∈ B <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, h3 u]

lemma complement_potential_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B : Finset V) :
    Fintype.card V + 2 * (Finset.univ \ B).card =
      potential G B + dirEdges G (Finset.univ \ B) := by
  set U := Finset.univ \ B
  have hBsum : dirEdges G B + ∑ u ∈ B, (G.neighborFinset u ∩ U).card = 3 * B.card := by
    unfold dirEdges
    rw [← Finset.sum_add_distrib]
    calc
      ∑ u ∈ B, ((G.neighborFinset u ∩ B).card + (G.neighborFinset u ∩ U).card)
          = ∑ _u ∈ B, 3 := by
            apply Finset.sum_congr rfl
            intro u _
            exact neighbor_split_card G h3 B u
      _ = 3 * B.card := by simp [mul_comm]
  have hUsum : (∑ v ∈ U, (G.neighborFinset v ∩ B).card) + dirEdges G U = 3 * U.card := by
    unfold dirEdges
    rw [← Finset.sum_add_distrib]
    calc
      ∑ v ∈ U, ((G.neighborFinset v ∩ B).card + (G.neighborFinset v ∩ U).card)
          = ∑ _v ∈ U, 3 := by
            apply Finset.sum_congr rfl
            intro v _
            exact neighbor_split_card G h3 B v
      _ = 3 * U.card := by simp [mul_comm]
  have hcross : ∑ u ∈ B, (G.neighborFinset u ∩ U).card = ∑ v ∈ U, (G.neighborFinset v ∩ B).card :=
    cross_edges_symm G B U
  have hcard : B.card + U.card = Fintype.card V := by
    have hdisj : Disjoint B U := Finset.disjoint_sdiff
    have hunion : B ∪ U = Finset.univ := by
      ext x
      simp [U]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hleB : dirEdges G B ≤ 3 * B.card := dirEdges_le_three_mul G h3 B
  unfold potential
  omega

lemma unburned_nonseed_deg_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) {s : ℕ → V} {t : ℕ}
    (hBurn : burnSet G s (t + 1) = Finset.univ)
    {w : V} (hwU : w ∈ Finset.univ \ burnSet G s t) (hwne : w ≠ s t) :
    (G.neighborFinset w ∩ (Finset.univ \ burnSet G s t)).card ≤ 1 := by
  have hw_all : w ∈ burnSet G s (t + 1) := hBurn ▸ Finset.mem_univ w
  have hw_prop : w ∈ propStep G (burnSet G s t) := by
    rcases Finset.mem_insert.mp hw_all with rfl | h
    · exact absurd rfl hwne
    · exact h
  have hw_notB : w ∉ burnSet G s t := (Finset.mem_sdiff.mp hwU).2
  have hdegB : 2 ≤ (G.neighborFinset w ∩ burnSet G s t).card := by
    rcases Finset.mem_union.mp hw_prop with h | h
    · exact absurd h hw_notB
    · exact (Finset.mem_filter.mp h).2
  have hsplit := neighbor_split_card G h3 (burnSet G s t) w
  omega

lemma neighbor_inter_subset_erase (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (U : Finset V) :
    G.neighborFinset v ∩ U ⊆ U.erase v := by
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxN, hxU⟩
  refine Finset.mem_erase.mpr ⟨?_, hxU⟩
  intro hxv
  subst hxv
  exact G.loopless.irrefl x ((SimpleGraph.mem_neighborFinset G x x).mp hxN)

lemma dirEdges_final_le_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) {s : ℕ → V} {t : ℕ}
    (hBurn : burnSet G s (t + 1) = Finset.univ)
    (hs : s t ∉ Finset.univ \ burnSet G s t) :
    dirEdges G (Finset.univ \ burnSet G s t) ≤ (Finset.univ \ burnSet G s t).card := by
  set U := Finset.univ \ burnSet G s t
  unfold dirEdges
  calc
    ∑ w ∈ U, (G.neighborFinset w ∩ U).card
        ≤ ∑ _w ∈ U, 1 := by
          apply Finset.sum_le_sum
          intro w hw
          have hwne : w ≠ s t := fun h => hs (h ▸ hw)
          exact unburned_nonseed_deg_le_one G h3 hBurn hw hwne
    _ = U.card := by simp

lemma dirEdges_final_le_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) {s : ℕ → V} {t : ℕ}
    (hBurn : burnSet G s (t + 1) = Finset.univ)
    (hs : s t ∈ Finset.univ \ burnSet G s t) :
    dirEdges G (Finset.univ \ burnSet G s t) ≤
      (G.neighborFinset (s t) ∩ (Finset.univ \ burnSet G s t)).card +
        ((Finset.univ \ burnSet G s t).card - 1) := by
  set U := Finset.univ \ burnSet G s t
  unfold dirEdges
  rw [← Finset.add_sum_erase _ _ hs]
  have hrest :
      ∑ w ∈ U.erase (s t), (G.neighborFinset w ∩ U).card ≤ (U.erase (s t)).card := by
    calc
      ∑ w ∈ U.erase (s t), (G.neighborFinset w ∩ U).card
          ≤ ∑ _w ∈ U.erase (s t), 1 := by
            apply Finset.sum_le_sum
            intro w hw
            rcases Finset.mem_erase.mp hw with ⟨hwne, hwU⟩
            exact unburned_nonseed_deg_le_one G h3 hBurn hwU hwne
      _ = (U.erase (s t)).card := by simp
  rw [Finset.card_erase_of_mem hs] at hrest
  omega

lemma final_round_dirEdges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) {s : ℕ → V} {t : ℕ}
    (hBurn : burnSet G s (t + 1) = Finset.univ)
    (hU : (Finset.univ \ burnSet G s t).Nonempty) :
    dirEdges G (Finset.univ \ burnSet G s t) + 2 ≤ 2 * (Finset.univ \ burnSet G s t).card := by
  have hpos : 1 ≤ (Finset.univ \ burnSet G s t).card := Finset.Nonempty.card_pos hU
  by_cases hcard1 : (Finset.univ \ burnSet G s t).card = 1
  · rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
    have h0 : dirEdges G (Finset.univ \ burnSet G s t) = 0 := by
      unfold dirEdges
      rw [hx, Finset.sum_singleton]
      have hsub := neighbor_inter_subset_erase G x {x}
      have hempty : ({x} : Finset V).erase x = ∅ := by simp
      rw [hempty] at hsub
      exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
    omega
  · by_cases hs : s t ∈ Finset.univ \ burnSet G s t
    · have hle := dirEdges_final_le_of_mem G h3 hBurn hs
      have hdeg3 : (G.neighborFinset (s t) ∩ (Finset.univ \ burnSet G s t)).card ≤ 3 := by
        calc
          (G.neighborFinset (s t) ∩ (Finset.univ \ burnSet G s t)).card
              ≤ (G.neighborFinset (s t)).card := Finset.card_le_card Finset.inter_subset_left
          _ = 3 := h3 (s t)
      have hdegU :
          (G.neighborFinset (s t) ∩ (Finset.univ \ burnSet G s t)).card ≤
            (Finset.univ \ burnSet G s t).card - 1 := by
        calc
          (G.neighborFinset (s t) ∩ (Finset.univ \ burnSet G s t)).card
              ≤ ((Finset.univ \ burnSet G s t).erase (s t)).card :=
                Finset.card_le_card (neighbor_inter_subset_erase G (s t) (Finset.univ \ burnSet G s t))
          _ = (Finset.univ \ burnSet G s t).card - 1 := Finset.card_erase_of_mem hs
      omega
    · have hle := dirEdges_final_le_of_not_mem G h3 hBurn hs
      omega

/-- General cubic lower bound: every finite 3-regular graph requires `4 * T ≥ |V| + 6`. -/
theorem cubic_b2_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (hV : 0 < Fintype.card V)
    (s : ℕ → V) (T : ℕ) (hBurn : burnSet G s T = Finset.univ) :
    Fintype.card V + 6 ≤ 4 * T := by
  have hTne : T ≠ 0 := by
    intro h0
    subst h0
    have hcard : Fintype.card V = 0 := by
      rw [← Finset.card_univ, ← hBurn]
      simp [burnSet]
    omega
  have hex : ∃ t < T, burnSet G s (t + 1) = Finset.univ ∧ (Finset.univ \ burnSet G s t).Nonempty := by
    induction T with
    | zero => exact absurd rfl hTne
    | succ t ih =>
      by_cases hprev : burnSet G s t = Finset.univ
      · have htne : t ≠ 0 := by
          intro h0
          subst h0
          have hcard : Fintype.card V = 0 := by
            rw [← Finset.card_univ, ← hprev]
            simp [burnSet]
          omega
        rcases ih hprev htne with ⟨t0, ht0, hb0, hu0⟩
        exact ⟨t0, by omega, hb0, hu0⟩
      · refine ⟨t, by omega, hBurn, ?_⟩
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : Finset.univ ⊆ burnSet G s t := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact hprev (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
  rcases hex with ⟨t, htlt, hbt, hUt⟩
  have hcomp := complement_potential_eq G h3 (burnSet G s t)
  have hpot := potential_burnSet_le G h3 s t
  have hdir := final_round_dirEdges_le G h3 hbt hUt
  omega

/-- Main Theorem (Odd-Half Cubic Zero-Slack Obstruction Theorem):
    If `G` is a finite cubic graph on `4 * k + 2` vertices containing neither a diamond
    (`K_4 - e`) nor `K_{2,3}`, then no 2-neighbor bootstrap burning sequence finishes in
    fewer than `k + 3` rounds. -/
theorem cubic_odd_half_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (k : ℕ) (hcard : Fintype.card V = 4 * k + 2)
    (hNoDiam : ¬ HasDiamond G) (hNoK23 : ¬ HasK23 G)
    (s : ℕ → V) (T : ℕ) (hBurn : burnSet G s T = Finset.univ) :
    k + 3 ≤ T := by
  have hbase : 4 * k + 8 ≤ 4 * T := by
    have h := cubic_b2_lower_bound G h3 (by omega) s T hBurn
    omega
  by_contra hlt
  have hTeq : T = k + 2 := by omega
  subst hTeq
  have hPrevNotAll : burnSet G s (k + 1) ≠ Finset.univ := by
    intro hAll
    have h := cubic_b2_lower_bound G h3 (by omega) s (k + 1) hAll
    omega
  have hUne : (Finset.univ \ burnSet G s (k + 1)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    exact hPrevNotAll (Finset.eq_univ_iff_forall.mpr fun x =>
      (Finset.sdiff_eq_empty_iff_subset.mp hemp) (Finset.mem_univ x))
  have hcomp := complement_potential_eq G h3 (burnSet G s (k + 1))
  have hpotLe : potential G (burnSet G s (k + 1)) ≤ 4 * (k + 1) :=
    potential_burnSet_le G h3 s (k + 1)
  have hdirLe : dirEdges G (Finset.univ \ burnSet G s (k + 1)) + 2 ≤
      2 * (Finset.univ \ burnSet G s (k + 1)).card :=
    final_round_dirEdges_le G h3 hBurn hUne
  have hpotEq : potential G (burnSet G s (k + 1)) = 4 * (k + 1) := by omega
  have hdirEq : dirEdges G (Finset.univ \ burnSet G s (k + 1)) + 2 =
      2 * (Finset.univ \ burnSet G s (k + 1)).card := by omega
  have hiso := zero_slack_seed_isolated G h3 s k hpotEq
  have hsk_in_B : s k ∈ burnSet G s (k + 1) := Finset.mem_insert_self (s k) _
  have hsk_nbrs_U : G.neighborFinset (s k) ⊆ Finset.univ \ burnSet G s (k + 1) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxB
    have : x ∈ G.neighborFinset (s k) ∩ burnSet G s (k + 1) := Finset.mem_inter.mpr ⟨hx, hxB⟩
    rw [hiso.2] at this
    exact Finset.notMem_empty x this
  have hU_ge_3 : 3 ≤ (Finset.univ \ burnSet G s (k + 1)).card := by
    calc
      3 = (G.neighborFinset (s k)).card := (h3 (s k)).symm
      _ ≤ (Finset.univ \ burnSet G s (k + 1)).card := Finset.card_le_card hsk_nbrs_U
  have hs_in_U : s (k + 1) ∈ Finset.univ \ burnSet G s (k + 1) := by
    by_contra hnot
    have hle := dirEdges_final_le_of_not_mem G h3 hBurn hnot
    omega
  have hmemLe := dirEdges_final_le_of_mem G h3 hBurn hs_in_U
  have hdeg3 : (G.neighborFinset (s (k + 1)) ∩ (Finset.univ \ burnSet G s (k + 1))).card ≤ 3 := by
    calc
      (G.neighborFinset (s (k + 1)) ∩ (Finset.univ \ burnSet G s (k + 1))).card
          ≤ (G.neighborFinset (s (k + 1))).card := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := h3 (s (k + 1))
  have hdegU :
      (G.neighborFinset (s (k + 1)) ∩ (Finset.univ \ burnSet G s (k + 1))).card ≤
        (Finset.univ \ burnSet G s (k + 1)).card - 1 := by
    calc
      (G.neighborFinset (s (k + 1)) ∩ (Finset.univ \ burnSet G s (k + 1))).card
          ≤ ((Finset.univ \ burnSet G s (k + 1)).erase (s (k + 1))).card :=
            Finset.card_le_card (neighbor_inter_subset_erase G (s (k + 1)) _)
      _ = (Finset.univ \ burnSet G s (k + 1)).card - 1 := Finset.card_erase_of_mem hs_in_U
  have hU_le_4 : (Finset.univ \ burnSet G s (k + 1)).card ≤ 4 := by omega
  have hdeg_eq :
      (G.neighborFinset (s (k + 1)) ∩ (Finset.univ \ burnSet G s (k + 1))).card =
        (Finset.univ \ burnSet G s (k + 1)).card - 1 := by omega
  set U := Finset.univ \ burnSet G s (k + 1)
  have hNbr_eq_erase : G.neighborFinset (s (k + 1)) ∩ U = U.erase (s (k + 1)) := by
    apply Finset.eq_of_subset_of_card_le (neighbor_inter_subset_erase G (s (k + 1)) U)
    rw [Finset.card_erase_of_mem hs_in_U, hdeg_eq]
  have hsk_ne_sk1 : s k ≠ s (k + 1) := by
    intro hEq
    exact (Finset.mem_sdiff.mp hs_in_U).2 (hEq ▸ hsk_in_B)
  by_cases hU3 : U.card = 3
  · have hsk_eq_U : G.neighborFinset (s k) = U :=
      Finset.eq_of_subset_of_card_le hsk_nbrs_U (by rw [h3 (s k), hU3])
    have herase2 : (U.erase (s (k + 1))).card = 2 := by
      rw [Finset.card_erase_of_mem hs_in_U, hU3]
    rcases Finset.card_eq_two.mp herase2 with ⟨c, d, hcd, hcd_eq⟩
    have hc_er : c ∈ U.erase (s (k + 1)) := by rw [hcd_eq]; simp
    have hd_er : d ∈ U.erase (s (k + 1)) := by rw [hcd_eq]; simp
    have hc_ne_b : c ≠ s (k + 1) := (Finset.mem_erase.mp hc_er).1
    have hd_ne_b : d ≠ s (k + 1) := (Finset.mem_erase.mp hd_er).1
    have hc_in_U : c ∈ U := (Finset.mem_erase.mp hc_er).2
    have hd_in_U : d ∈ U := (Finset.mem_erase.mp hd_er).2
    have hc_ne_a : s k ≠ c := fun h => (Finset.mem_sdiff.mp hc_in_U).2 (h ▸ hsk_in_B)
    have hd_ne_a : s k ≠ d := fun h => (Finset.mem_sdiff.mp hd_in_U).2 (h ▸ hsk_in_B)
    have hab : G.Adj (s k) (s (k + 1)) :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk_eq_U.symm ▸ hs_in_U)
    have hac : G.Adj (s k) c :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk_eq_U.symm ▸ hc_in_U)
    have had : G.Adj (s k) d :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk_eq_U.symm ▸ hd_in_U)
    have hbc : G.Adj (s (k + 1)) c :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (hNbr_eq_erase.symm ▸ hc_er)).1
    have hbd : G.Adj (s (k + 1)) d :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (hNbr_eq_erase.symm ▸ hd_er)).1
    exact hNoDiam ⟨s k, s (k + 1), c, d, hsk_ne_sk1, hc_ne_a, hd_ne_a,
      hc_ne_b.symm, hd_ne_b.symm, hcd, hab, hac, had, hbc, hbd⟩
  · have hU4 : U.card = 4 := by omega
    have herase3 : (U.erase (s (k + 1))).card = 3 := by
      rw [Finset.card_erase_of_mem hs_in_U, hU4]
    have hsk1_nbrs_eq : G.neighborFinset (s (k + 1)) = U.erase (s (k + 1)) := by
      have hsub : U.erase (s (k + 1)) ⊆ G.neighborFinset (s (k + 1)) := by
        rw [← hNbr_eq_erase]
        exact Finset.inter_subset_left
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [h3 (s (k + 1)), herase3])).symm
    have hnot_adj : ¬ G.Adj (s k) (s (k + 1)) := by
      intro hadj
      have hmem : s k ∈ G.neighborFinset (s (k + 1)) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr ((G.adj_comm _ _).mp hadj)
      rw [hsk1_nbrs_eq] at hmem
      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmem).2).2 hsk_in_B
    have hsk_sub_erase : G.neighborFinset (s k) ⊆ U.erase (s (k + 1)) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hsk_nbrs_U hx⟩
      intro hxeq
      subst hxeq
      exact hnot_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hx)
    have hsk_nbrs_eq : G.neighborFinset (s k) = U.erase (s (k + 1)) :=
      Finset.eq_of_subset_of_card_le hsk_sub_erase (by rw [h3 (s k), herase3])
    rcases Finset.card_eq_three.mp herase3 with ⟨c, d, e, hcd, hce, hde, hcde_eq⟩
    have hc_er : c ∈ U.erase (s (k + 1)) := by rw [hcde_eq]; simp
    have hd_er : d ∈ U.erase (s (k + 1)) := by rw [hcde_eq]; simp
    have he_er : e ∈ U.erase (s (k + 1)) := by rw [hcde_eq]; simp
    exact hNoK23 ⟨s k, s (k + 1), c, d, e, hsk_ne_sk1, hcd, hce, hde,
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk_nbrs_eq.symm ▸ hc_er),
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk_nbrs_eq.symm ▸ hd_er),
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk_nbrs_eq.symm ▸ he_er),
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk1_nbrs_eq.symm ▸ hc_er),
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk1_nbrs_eq.symm ▸ hd_er),
      (SimpleGraph.mem_neighborFinset G _ _).mp (hsk1_nbrs_eq.symm ▸ he_er)⟩

/-- Corollary for girth >= 5 cubic graphs on `4k + 2` vertices (e.g., Petersen, Heawood, etc.). -/
theorem cubic_girth5_odd_half_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (k : ℕ) (hcard : Fintype.card V = 4 * k + 2)
    (hNoTri : ¬ HasTriangle G) (hNoC4 : ¬ HasC4 G)
    (s : ℕ → V) (T : ℕ) (hBurn : burnSet G s T = Finset.univ) :
    k + 3 ≤ T :=
  cubic_odd_half_lower_bound G h3 k hcard
    (fun h => hNoTri (hasTriangle_of_hasDiamond h))
    (fun h => hNoC4 (hasC4_of_hasK23 h))
    s T hBurn

end GeneralCubic

lemma zmod_natCast_ne_zero {m a : ℕ} (ha0 : 0 < a) (ham : a < m) : (a : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd ha0 h) (by omega)

section Prisms

/-- The `n`-prism graph `GP(n, 1) = C_n □ K_2` on vertex set `ZMod n × Bool` (`n >= 3`). -/
def prismGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (ZMod n × Bool) where
  Adj u v := (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨ (u.2 ≠ v.2 ∧ u.1 = v.1)
  symm := ⟨by
    rintro ⟨i, b⟩ ⟨j, c⟩ (⟨hbc, hji | hji⟩ | ⟨hbc, hij⟩)
    · exact Or.inl ⟨hbc.symm, Or.inr (by rw [hji]; ring)⟩
    · exact Or.inl ⟨hbc.symm, Or.inl (by rw [hji]; ring)⟩
    · exact Or.inr ⟨hbc.symm, hij.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, b⟩ (⟨_, h1 | h1⟩ | ⟨hbc, _⟩)
    · have h0 : ((1 : ℕ) : ZMod n) = 0 := by
        simpa using (show (1 : ZMod n) = 0 by linear_combination h1.symm)
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
    · have h0 : ((1 : ℕ) : ZMod n) = 0 := by
        simpa using (show (1 : ZMod n) = 0 by linear_combination h1)
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
    · exact hbc rfl⟩

instance prismGraph_decidableRel (n : ℕ) (hn : 3 ≤ n) : DecidableRel (prismGraph n hn).Adj := by
  intro u v
  unfold prismGraph
  dsimp
  infer_instance

lemma prismGraph_isCubic (n : ℕ) (hn : 3 ≤ n) [NeZero n] : IsCubic (prismGraph n hn) := by
  intro ⟨i, b⟩
  have hset : (prismGraph n hn).neighborFinset (i, b) = {(i + 1, b), (i - 1, b), (i, !b)} := by
    ext ⟨j, c⟩
    rw [SimpleGraph.mem_neighborFinset]
    unfold prismGraph
    dsimp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨hbc, hj | hj⟩ | ⟨hbc, hij⟩)
      · exact Or.inl ⟨hj, hbc.symm⟩
      · exact Or.inr (Or.inl ⟨hj, hbc.symm⟩)
      · refine Or.inr (Or.inr ⟨hij.symm, ?_⟩)
        cases b <;> cases c <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr ⟨by cases b <;> simp, rfl⟩
  rw [hset]
  have h12 : (i + 1, b) ≠ (i - 1, b) := by
    intro h
    have hi : i + 1 = i - 1 := congrArg Prod.fst h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      simpa using (show (2 : ZMod n) = 0 by linear_combination hi)
    exact zmod_natCast_ne_zero (by omega) (by omega) h2
  have h13 : (i + 1, b) ≠ (i, !b) := by
    intro h
    have hb : b = !b := congrArg Prod.snd h
    cases b <;> simp at hb
  have h23 : (i - 1, b) ≠ (i, !b) := by
    intro h
    have hb : b = !b := congrArg Prod.snd h
    cases b <;> simp at hb
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]),
      Finset.card_singleton]

lemma prismGraph_no_diamond (n : ℕ) (hn : 3 ≤ n) : ¬ HasDiamond (prismGraph n hn) := by
  rintro ⟨⟨ia, ba⟩, ⟨ib, bb⟩, ⟨ic, bc⟩, ⟨id, bd⟩,
    hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    hab, hac, had, hbc, hbd⟩
  unfold prismGraph at hab hac had hbc hbd
  dsimp at hab hac had hbc hbd
  have h1ne : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := n) (a := 1) (by omega) (by omega)
  rcases hab with ⟨hba_bb, hib | hib⟩ | ⟨hba_bb, hiab⟩
  · have hcommon : ∀ (ix : ZMod n) (bx : Bool),
        ((ba = bx ∧ (ix = ia + 1 ∨ ix = ia - 1)) ∨ (ba ≠ bx ∧ ia = ix)) →
        ((bb = bx ∧ (ix = ib + 1 ∨ ix = ib - 1)) ∨ (bb ≠ bx ∧ ib = ix)) →
        (ix, bx) = (ia - 1, ba) := by
      intro ix bx ha hb
      rcases ha with ⟨hb1, hi1 | hi1⟩ | ⟨hb1, hi1⟩
      · subst hb1; subst hi1; subst hba_bb
        rcases hb with ⟨_, hi2 | hi2⟩ | ⟨hb2, _⟩
        · exfalso; rw [hib] at hi2; exact h1ne (by linear_combination -hi2)
        · exfalso; rw [hib] at hi2; exact h1ne (by linear_combination hi2)
        · exact absurd rfl hb2
      · subst hb1; subst hi1; subst hba_bb
        rfl
      · rcases hb with ⟨hb2, _⟩ | ⟨_, hi2⟩
        · exact absurd (hba_bb.trans hb2) hb1
        · exfalso; rw [hib, ← hi1] at hi2; exact h1ne (by linear_combination hi2)
    have hc_eq := hcommon ic bc hac hbc
    have hd_eq := hcommon id bd had hbd
    exact hcd_ne (hc_eq.trans hd_eq.symm)
  · have hcommon : ∀ (ix : ZMod n) (bx : Bool),
        ((ba = bx ∧ (ix = ia + 1 ∨ ix = ia - 1)) ∨ (ba ≠ bx ∧ ia = ix)) →
        ((bb = bx ∧ (ix = ib + 1 ∨ ix = ib - 1)) ∨ (bb ≠ bx ∧ ib = ix)) →
        (ix, bx) = (ia + 1, ba) := by
      intro ix bx ha hb
      rcases ha with ⟨hb1, hi1 | hi1⟩ | ⟨hb1, hi1⟩
      · subst hb1; subst hi1; subst hba_bb
        rfl
      · subst hb1; subst hi1; subst hba_bb
        rcases hb with ⟨_, hi2 | hi2⟩ | ⟨hb2, _⟩
        · exfalso; rw [hib] at hi2; exact h1ne (by linear_combination -hi2)
        · exfalso; rw [hib] at hi2; exact h1ne (by linear_combination hi2)
        · exact absurd rfl hb2
      · rcases hb with ⟨hb2, _⟩ | ⟨_, hi2⟩
        · exact absurd (hba_bb.trans hb2) hb1
        · exfalso; rw [hib, ← hi1] at hi2; exact h1ne (by linear_combination -hi2)
    have hc_eq := hcommon ic bc hac hbc
    have hd_eq := hcommon id bd had hbd
    exact hcd_ne (hc_eq.trans hd_eq.symm)
  · rcases hac with ⟨hba_bc, hic | hic⟩ | ⟨hba_bc, hiac⟩
    · rcases hbc with ⟨hbb_bc, _⟩ | ⟨_, hibc⟩
      · exact hba_bb (hba_bc.trans hbb_bc.symm)
      · rw [← hiab, hic] at hibc; exact h1ne (by linear_combination -hibc)
    · rcases hbc with ⟨hbb_bc, _⟩ | ⟨_, hibc⟩
      · exact hba_bb (hba_bc.trans hbb_bc.symm)
      · rw [← hiab, hic] at hibc; exact h1ne (by linear_combination hibc)
    · rcases hbc with ⟨_, hibc | hibc⟩ | ⟨hbb_bc, _⟩
      · rw [← hiac, ← hiab] at hibc; exact h1ne (by linear_combination -hibc)
      · rw [← hiac, ← hiab] at hibc; exact h1ne (by linear_combination hibc)
      · cases ba <;> cases bb <;> cases bc <;> simp_all

lemma prismGraph_no_k23 (n : ℕ) (hn : 3 ≤ n) : ¬ HasK23 (prismGraph n hn) := by
  rintro ⟨⟨ia, ba⟩, ⟨ib, bb⟩, ⟨ic, bc⟩, ⟨id, bd⟩, ⟨ie, be⟩,
    hab_ne, hcd_ne, hce_ne, hde_ne,
    hac, had, hae, hbc, hbd, hbe⟩
  unfold prismGraph at hac had hae hbc hbd hbe
  dsimp at hac had hae hbc hbd hbe
  have huniq : ∀ (i : ZMod n) (b : Bool) (x y : ZMod n × Bool),
      x.2 ≠ b → y.2 ≠ b →
      ((b = x.2 ∧ (x.1 = i + 1 ∨ x.1 = i - 1)) ∨ (b ≠ x.2 ∧ i = x.1)) →
      ((b = y.2 ∧ (y.1 = i + 1 ∨ y.1 = i - 1)) ∨ (b ≠ y.2 ∧ i = y.1)) →
      x = y := by
    intro i b ⟨ix, bx⟩ ⟨iy, by_⟩ hxb hyb hx hy
    rcases hx with ⟨h1, _⟩ | ⟨_, hix⟩
    · exact absurd h1.symm hxb
    · rcases hy with ⟨h2, _⟩ | ⟨_, hiy⟩
      · exact absurd h2.symm hyb
      · refine Prod.ext (hix.symm.trans hiy) ?_
        cases b <;> cases bx <;> cases by_ <;> first | rfl | exact absurd rfl hxb | exact absurd rfl hyb
  have hba_eq_bb : ba = bb := by
    by_contra hne
    by_cases hbc_eq : bc = ba
    · have hbc_ne_bb : bc ≠ bb := hbc_eq ▸ hne
      have hbd_eq : bd = bb := by
        by_contra h
        exact hcd_ne (huniq ib bb (ic, bc) (id, bd) hbc_ne_bb h hbc hbd)
      have hbe_eq : be = bb := by
        by_contra h
        exact hce_ne (huniq ib bb (ic, bc) (ie, be) hbc_ne_bb h hbc hbe)
      have hbd_ne_ba : bd ≠ ba := hbd_eq ▸ Ne.symm hne
      have hbe_ne_ba : be ≠ ba := hbe_eq ▸ Ne.symm hne
      exact hde_ne (huniq ia ba (id, bd) (ie, be) hbd_ne_ba hbe_ne_ba had hae)
    · have hbd_eq : bd = ba := by
        by_contra h
        exact hcd_ne (huniq ia ba (ic, bc) (id, bd) hbc_eq h hac had)
      have hbe_eq : be = ba := by
        by_contra h
        exact hce_ne (huniq ia ba (ic, bc) (ie, be) hbc_eq h hac hae)
      have hbd_ne_bb : bd ≠ bb := hbd_eq ▸ hne
      have hbe_ne_bb : be ≠ bb := hbe_eq ▸ hne
      exact hde_ne (huniq ib bb (id, bd) (ie, be) hbd_ne_bb hbe_ne_bb hbd hbe)
  subst hba_eq_bb
  have hsame_layer_two : bc ≠ ba ∨ bd ≠ ba ∨ be ≠ ba := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨rfl, rfl, rfl⟩
    rcases hac with ⟨_, hic | hic⟩ | ⟨habs, _⟩
    · rcases had with ⟨_, hid | hid⟩ | ⟨habs, _⟩
      · exact hcd_ne (Prod.ext (hic.trans hid.symm) rfl)
      · rcases hae with ⟨_, hie | hie⟩ | ⟨habs, _⟩
        · exact hce_ne (Prod.ext (hic.trans hie.symm) rfl)
        · exact hde_ne (Prod.ext (hid.trans hie.symm) rfl)
        · exact habs rfl
      · exact habs rfl
    · rcases had with ⟨_, hid | hid⟩ | ⟨habs, _⟩
      · rcases hae with ⟨_, hie | hie⟩ | ⟨habs, _⟩
        · exact hde_ne (Prod.ext (hid.trans hie.symm) rfl)
        · exact hce_ne (Prod.ext (hic.trans hie.symm) rfl)
        · exact habs rfl
      · exact hcd_ne (Prod.ext (hic.trans hid.symm) rfl)
      · exact habs rfl
    · exact habs rfl
  have get_eq : ∀ (ix : ZMod n) (bx : Bool), bx ≠ ba →
      ((ba = bx ∧ (ix = ia + 1 ∨ ix = ia - 1)) ∨ (ba ≠ bx ∧ ia = ix)) →
      ((ba = bx ∧ (ix = ib + 1 ∨ ix = ib - 1)) ∨ (ba ≠ bx ∧ ib = ix)) →
      ia = ib := by
    intro ix bx hne ha hb
    rcases ha with ⟨h1, _⟩ | ⟨_, hi1⟩
    · exact absurd h1.symm hne
    · rcases hb with ⟨h2, _⟩ | ⟨_, hi2⟩
      · exact absurd h2.symm hne
      · exact hi1.trans hi2.symm
  rcases hsame_layer_two with hc | hd | he
  · exact hab_ne (Prod.ext (get_eq ic bc hc hac hbc) rfl)
  · exact hab_ne (Prod.ext (get_eq id bd hd had hbd) rfl)
  · exact hab_ne (Prod.ext (get_eq ie be he hae hbe) rfl)

/-- Universal Odd Prism Theorem: for ALL `k ≥ 1`, `b_2(GP(2k + 1, 1)) ≥ k + 3`. -/
theorem prism_odd_b2_lower_bound (k : ℕ) (hk : 1 ≤ k)
    (s : ℕ → ZMod (2 * k + 1) × Bool) (T : ℕ)
    (hBurn : burnSet (prismGraph (2 * k + 1) (by omega)) s T = Finset.univ) :
    k + 3 ≤ T := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hcard : Fintype.card (ZMod (2 * k + 1) × Bool) = 4 * k + 2 := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    omega
  exact cubic_odd_half_lower_bound (prismGraph (2 * k + 1) (by omega))
    (prismGraph_isCubic (2 * k + 1) (by omega)) k hcard
    (prismGraph_no_diamond (2 * k + 1) (by omega))
    (prismGraph_no_k23 (2 * k + 1) (by omega)) s T hBurn

/-- Universal Even Prism Theorem: for ALL `k ≥ 2`, `b_2(GP(2k, 1)) ≥ k + 2`. -/
theorem prism_even_b2_lower_bound (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (s : ℕ → ZMod (2 * k) × Bool) (T : ℕ)
    (hBurn : burnSet (prismGraph (2 * k) (by omega)) s T = Finset.univ) :
    k + 2 ≤ T := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hcard : Fintype.card (ZMod (2 * k) × Bool) = 4 * k := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    omega
  have h := cubic_b2_lower_bound (prismGraph (2 * k) (by omega))
    (prismGraph_isCubic (2 * k) (by omega)) (by omega) s T hBurn
  omega

end Prisms

section MobiusLadders

/-- The Mobius ladder `M_{2n}` on `ZMod (2 * n)` (`n >= 3`): cycle `C_{2n}` plus antipodal spokes. -/
def mobiusGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (ZMod (2 * n)) where
  Adj u v := v = u + 1 ∨ v = u - 1 ∨ v = u + (n : ZMod (2 * n))
  symm := ⟨by
    intro u v h
    have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
      have : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
      push_cast at this
      linear_combination this
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl (by linear_combination -h1))
    · exact Or.inl (by linear_combination -h2)
    · exact Or.inr (Or.inr (by linear_combination -h3 - h2n))⟩
  loopless := ⟨by
    intro u h
    rcases h with h1 | h2 | h3
    · have h0 : ((1 : ℕ) : ZMod (2 * n)) = 0 := by
        simpa using (show (1 : ZMod (2 * n)) = 0 by linear_combination h1.symm)
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
    · have h0 : ((1 : ℕ) : ZMod (2 * n)) = 0 := by
        simpa using (show (1 : ZMod (2 * n)) = 0 by linear_combination h2)
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
    · have h0 : ((n : ℕ) : ZMod (2 * n)) = 0 := by linear_combination h3.symm
      exact zmod_natCast_ne_zero (by omega) (by omega) h0⟩

instance mobiusGraph_decidableRel (n : ℕ) (hn : 3 ≤ n) : DecidableRel (mobiusGraph n hn).Adj := by
  intro u v
  unfold mobiusGraph
  dsimp
  infer_instance

lemma mobiusGraph_isCubic (n : ℕ) (hn : 3 ≤ n) [NeZero (2 * n)] : IsCubic (mobiusGraph n hn) := by
  intro u
  have hset : (mobiusGraph n hn).neighborFinset u = {u + 1, u - 1, u + (n : ZMod (2 * n))} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    unfold mobiusGraph
    dsimp
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hset]
  have h12 : u + 1 ≠ u - 1 := by
    intro h
    have h0 : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
      simpa using (show (2 : ZMod (2 * n)) = 0 by linear_combination h)
    exact zmod_natCast_ne_zero (by omega) (by omega) h0
  have h13 : u + 1 ≠ u + (n : ZMod (2 * n)) := by
    intro h
    have hcast : ((n - 1 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h0 : ((n - 1 : ℕ) : ZMod (2 * n)) = 0 := by
      rw [hcast]; linear_combination -h
    exact zmod_natCast_ne_zero (by omega) (by omega) h0
  have h23 : u - 1 ≠ u + (n : ZMod (2 * n)) := by
    intro h
    have hcast : ((n + 1 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) + 1 := by push_cast; ring
    have h0 : ((n + 1 : ℕ) : ZMod (2 * n)) = 0 := by
      rw [hcast]; linear_combination -h
    exact zmod_natCast_ne_zero (by omega) (by omega) h0
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]),
      Finset.card_singleton]

lemma mobius_step_sum_ne (n : ℕ) (hn : 3 ≤ n) (x y z : ZMod (2 * n))
    (hx : x = 1 ∨ x = -1 ∨ x = (n : ZMod (2 * n)))
    (hy : y = 1 ∨ y = -1 ∨ y = (n : ZMod (2 * n)))
    (hz : z = 1 ∨ z = -1 ∨ z = (n : ZMod (2 * n)))
    (hsum : x + y = z) : False := by
  have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    have : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
    push_cast at this
    linear_combination this
  have h1ne : (1 : ZMod (2 * n)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := 2 * n) (a := 1) (by omega) (by omega)
  have h3ne : (3 : ZMod (2 * n)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := 2 * n) (a := 3) (by omega) (by omega)
  have hnne : (n : ZMod (2 * n)) ≠ 0 :=
    zmod_natCast_ne_zero (m := 2 * n) (a := n) (by omega) (by omega)
  have hnp2 : (n : ZMod (2 * n)) + 2 ≠ 0 := by
    have hc : ((n + 2 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) + 2 := by push_cast; ring
    rw [← hc]
    exact zmod_natCast_ne_zero (by omega) (by omega)
  have hnm2 : (n : ZMod (2 * n)) - 2 ≠ 0 := by
    have hc : ((n - 2 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - 2 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← hc]
    exact zmod_natCast_ne_zero (by omega) (by omega)
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  · exact h1ne (by linear_combination hsum)
  · exact h3ne (by linear_combination hsum)
  · exact hnm2 (by linear_combination -hsum)
  · exact h1ne (by linear_combination -hsum)
  · exact h1ne (by linear_combination hsum)
  · exact hnne (by linear_combination -hsum)
  · exact hnne (by linear_combination hsum)
  · exact hnp2 (by linear_combination hsum)
  · exact h1ne (by linear_combination hsum)
  · exact h1ne (by linear_combination -hsum)
  · exact h1ne (by linear_combination hsum)
  · exact hnne (by linear_combination -hsum)
  · exact h3ne (by linear_combination -hsum)
  · exact h1ne (by linear_combination -hsum)
  · exact hnp2 (by linear_combination -hsum)
  · exact hnm2 (by linear_combination hsum)
  · exact hnne (by linear_combination hsum)
  · exact h1ne (by linear_combination -hsum)
  · exact hnne (by linear_combination hsum)
  · exact hnp2 (by linear_combination hsum)
  · exact h1ne (by linear_combination hsum)
  · exact hnm2 (by linear_combination hsum)
  · exact hnne (by linear_combination hsum)
  · exact h1ne (by linear_combination -hsum)
  · exact h1ne (by linear_combination -hsum + h2n)
  · exact h1ne (by linear_combination hsum - h2n)
  · exact hnne (by linear_combination hsum)

lemma mobiusGraph_no_triangle (n : ℕ) (hn : 3 ≤ n) : ¬ HasTriangle (mobiusGraph n hn) := by
  rintro ⟨a, b, c, hab, hbc, hac⟩
  unfold mobiusGraph at hab hbc hac
  dsimp at hab hbc hac
  have to_diff : ∀ u v : ZMod (2 * n),
      (v = u + 1 ∨ v = u - 1 ∨ v = u + (n : ZMod (2 * n))) →
      (v - u = 1 ∨ v - u = -1 ∨ v - u = (n : ZMod (2 * n))) := by
    intro u v h
    rcases h with rfl | rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (by ring))
  exact mobius_step_sum_ne n hn (b - a) (c - b) (c - a)
    (to_diff a b hab) (to_diff b c hbc) (to_diff a c hac) (by ring)

lemma mobiusGraph_no_k23 (n : ℕ) (hn : 4 ≤ n) [NeZero (2 * n)] :
    ¬ HasK23 (mobiusGraph n (by omega)) := by
  rintro ⟨a, b, c, d, e, hab_ne, hcd_ne, hce_ne, hde_ne,
    hac, had, hae, hbc, hbd, hbe⟩
  have hsubA : ({c, d, e} : Finset (ZMod (2 * n))) ⊆ (mobiusGraph n (by omega)).neighborFinset a := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsubB : ({c, d, e} : Finset (ZMod (2 * n))) ⊆ (mobiusGraph n (by omega)).neighborFinset b := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({c, d, e} : Finset (ZMod (2 * n))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hcd_ne, hce_ne]),
        Finset.card_insert_of_notMem (by simp [hde_ne]),
        Finset.card_singleton]
  have hNa : ({c, d, e} : Finset (ZMod (2 * n))) = (mobiusGraph n (by omega)).neighborFinset a :=
    Finset.eq_of_subset_of_card_le hsubA (by rw [mobiusGraph_isCubic n (by omega) a, hcard3])
  have hNb : ({c, d, e} : Finset (ZMod (2 * n))) = (mobiusGraph n (by omega)).neighborFinset b :=
    Finset.eq_of_subset_of_card_le hsubB (by rw [mobiusGraph_isCubic n (by omega) b, hcard3])
  have hNeq : (mobiusGraph n (by omega)).neighborFinset a =
      (mobiusGraph n (by omega)).neighborFinset b := hNa.symm.trans hNb
  have hb1_in : b + 1 ∈ (mobiusGraph n (by omega)).neighborFinset a := by
    rw [hNeq, SimpleGraph.mem_neighborFinset]
    exact Or.inl rfl
  have hbm1_in : b - 1 ∈ (mobiusGraph n (by omega)).neighborFinset a := by
    rw [hNeq, SimpleGraph.mem_neighborFinset]
    exact Or.inr (Or.inl rfl)
  rw [SimpleGraph.mem_neighborFinset] at hb1_in hbm1_in
  unfold mobiusGraph at hb1_in hbm1_in
  dsimp at hb1_in hbm1_in
  have h2ne : (2 : ZMod (2 * n)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := 2 * n) (a := 2) (by omega) (by omega)
  have h4ne : (4 : ZMod (2 * n)) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (m := 2 * n) (a := 4) (by omega) (by omega)
  have hnp3 : (n : ZMod (2 * n)) + 3 ≠ 0 := by
    have hc : ((n + 3 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) + 3 := by push_cast; ring
    rw [← hc]
    exact zmod_natCast_ne_zero (by omega) (by omega)
  have hnm3 : (n : ZMod (2 * n)) - 3 ≠ 0 := by
    have hc : ((n - 3 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - 3 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← hc]
    exact zmod_natCast_ne_zero (by omega) (by omega)
  have hnm1 : (n : ZMod (2 * n)) - 1 ≠ 0 := by
    have hc : ((n - 1 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← hc]
    exact zmod_natCast_ne_zero (by omega) (by omega)
  rcases hb1_in with h1 | h1 | h1
  · exact hab_ne (by linear_combination -h1)
  · rcases hbm1_in with h2 | h2 | h2
    · exact h4ne (by linear_combination h1 - h2)
    · exact h2ne (by linear_combination h1 - h2)
    · exact hnp3 (by linear_combination h1 - h2)
  · rcases hbm1_in with h2 | h2 | h2
    · exact hnm3 (by linear_combination -h1 + h2)
    · exact hnm1 (by linear_combination -h1 + h2)
    · exact h2ne (by linear_combination h1 - h2)

/-- Universal Odd Mobius Ladder Theorem: for ALL `k ≥ 2`, `b_2(M_{2(2k + 1)}) ≥ k + 3`. -/
theorem mobius_odd_b2_lower_bound (k : ℕ) (hk : 2 ≤ k)
    (s : ℕ → ZMod (2 * (2 * k + 1))) (T : ℕ)
    (hBurn : burnSet (mobiusGraph (2 * k + 1) (by omega)) s T = Finset.univ) :
    k + 3 ≤ T := by
  have : NeZero (2 * (2 * k + 1)) := ⟨by omega⟩
  have hcard : Fintype.card (ZMod (2 * (2 * k + 1))) = 4 * k + 2 := by
    rw [ZMod.card]; omega
  exact cubic_odd_half_lower_bound (mobiusGraph (2 * k + 1) (by omega))
    (mobiusGraph_isCubic (2 * k + 1) (by omega)) k hcard
    (fun h => mobiusGraph_no_triangle (2 * k + 1) (by omega) (hasTriangle_of_hasDiamond h))
    (mobiusGraph_no_k23 (2 * k + 1) (by omega)) s T hBurn

/-- Universal Even Mobius Ladder Theorem: for ALL `k ≥ 2`, `b_2(M_{4k}) ≥ k + 2`. -/
theorem mobius_even_b2_lower_bound (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (s : ℕ → ZMod (2 * (2 * k))) (T : ℕ)
    (hBurn : burnSet (mobiusGraph (2 * k) (by omega)) s T = Finset.univ) :
    k + 2 ≤ T := by
  have : NeZero (2 * (2 * k)) := ⟨by omega⟩
  have hcard : Fintype.card (ZMod (2 * (2 * k))) = 4 * k := by
    rw [ZMod.card]; omega
  have h := cubic_b2_lower_bound (mobiusGraph (2 * k) (by omega))
    (mobiusGraph_isCubic (2 * k) (by omega)) (by omega) s T hBurn
  omega

end MobiusLadders

end CubicOddParityDefectB2

#print axioms CubicOddParityDefectB2.cubic_b2_lower_bound
#print axioms CubicOddParityDefectB2.cubic_odd_half_lower_bound
#print axioms CubicOddParityDefectB2.cubic_girth5_odd_half_lower_bound
#print axioms CubicOddParityDefectB2.prism_odd_b2_lower_bound
#print axioms CubicOddParityDefectB2.prism_even_b2_lower_bound
#print axioms CubicOddParityDefectB2.mobius_odd_b2_lower_bound
#print axioms CubicOddParityDefectB2.mobius_even_b2_lower_bound
