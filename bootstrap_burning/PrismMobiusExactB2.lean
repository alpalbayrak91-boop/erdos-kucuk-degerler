import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp Odd-Half Cubic Zero-Slack Obstruction Theorem for 2-Neighbor Bootstrap Burning b_2(G)

Universal Lean 4 + Mathlib formalization proving:
1. The sharp cubic cardinality recursion `|B_t| <= 4*t - 6` for all `t >= 2` (`burnSet_card_le_cubic`).
2. The general cubic lower bound `4 * T >= |V| + 6` (`cubic_b2_lower_bound`).
3. The sharp odd-half cubic obstruction theorem (`cubic_odd_half_lower_bound`):
   If `G` is a finite 3-regular simple graph on `4k + 2` vertices containing no `K_{2,3}`
   (no two distinct vertices sharing all 3 neighbors), then every 2-neighbor bootstrap
   burning sequence of `G` requires at least `k + 3` rounds.
   (No triangle-free or diamond-free hypothesis is needed, because `|B_{k+1}| <= 4k - 2`
   unconditionally forces `|U| >= 4`, ruling out the `|U| = 3` diamond branch.)
4. Universal corollaries for `C_4`-free cubic graphs, odd and even prisms `GP(n, 1)`,
   and odd and even Mobius ladders `M_{2n}`.

Context:
- Package: `FLEX-202612081625-042E2B` (KONU-4-ONCU-ARGE-VITRIN)
- Builds on episode `V15-TUR-20261208162524-C3060F` (exact CP-SAT n=3..12 and zipper upper bound)
- Universal over all `k : ℕ` (no finite `decide` or `native_decide` check).
-/

open Finset BigOperators

namespace PrismMobiusExactB2

section SubgraphPredicates

variable {V : Type*}

/-- Presence of `K_{2,3}`: two distinct vertices sharing 3 common neighbors. -/
def HasK23 (G : SimpleGraph V) : Prop :=
  ∃ a b c d e : V,
    a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    G.Adj a c ∧ G.Adj a d ∧ G.Adj a e ∧
    G.Adj b c ∧ G.Adj b d ∧ G.Adj b e

/-- Presence of a 4-cycle (`C_4`). -/
def HasC4 (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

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

lemma cut_edges_cubic_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B : Finset V) :
    dirEdges G B + ∑ u ∈ B, (G.neighborFinset u ∩ (Finset.univ \ B)).card = 3 * B.card := by
  unfold dirEdges
  rw [← Finset.sum_add_distrib]
  calc
    ∑ u ∈ B, ((G.neighborFinset u ∩ B).card + (G.neighborFinset u ∩ (Finset.univ \ B)).card)
        = ∑ _u ∈ B, 3 := by
          apply Finset.sum_congr rfl
          intro u _
          exact neighbor_split_card G h3 B u
    _ = 3 * B.card := by simp [mul_comm]

lemma card_propStep_le_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B : Finset V) :
    2 * (propStep G B).card ≤ potential G B + B.card := by
  set U := Finset.univ \ B
  set F := (Finset.univ.filter (fun v => 2 ≤ (G.neighborFinset v ∩ B).card)) \ B
  have hdisj : Disjoint B F := Finset.disjoint_sdiff
  have hunion : propStep G B = B ∪ F := by
    unfold propStep
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, F]
    by_cases hx : x ∈ B <;> simp [hx]
  have hcardP : (propStep G B).card = B.card + F.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hFsubU : F ⊆ U := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
  have h2F : 2 * F.card ≤ ∑ v ∈ U, (G.neighborFinset v ∩ B).card := by
    calc
      2 * F.card = ∑ _v ∈ F, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ F, (G.neighborFinset v ∩ B).card := by
            apply Finset.sum_le_sum
            intro v hv
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      _ ≤ ∑ v ∈ U, (G.neighborFinset v ∩ B).card :=
            Finset.sum_le_sum_of_subset hFsubU
  have hcross : ∑ u ∈ B, (G.neighborFinset u ∩ U).card = ∑ v ∈ U, (G.neighborFinset v ∩ B).card :=
    cross_edges_symm G B U
  have hcut : dirEdges G B + ∑ u ∈ B, (G.neighborFinset u ∩ U).card = 3 * B.card :=
    cut_edges_cubic_eq G h3 B
  have hleB := dirEdges_le_three_mul G h3 B
  unfold potential
  omega

/-- Sharp Cubic Cardinality Recursion: for every finite 3-regular graph `G`, seed sequence `s`,
    and `t >= 2`, at most `4 * t - 6` vertices are burned after `t` rounds. -/
theorem burnSet_card_le_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (s : ℕ → V) (t : ℕ) (ht : 2 ≤ t) :
    (burnSet G s t).card ≤ 4 * t - 6 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht2 : t = 1
    · subst ht2
      have hprop0 : propStep G ∅ = ∅ := by
        unfold propStep
        ext v
        simp
      have hb1 : burnSet G s 1 = {s 0} := by
        simp [burnSet, hprop0]
      have hprop1 : propStep G {s 0} = {s 0} := by
        unfold propStep
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, or_iff_left_iff_imp]
        intro h2
        have hle1 : (G.neighborFinset v ∩ {s 0}).card ≤ 1 := by
          calc
            (G.neighborFinset v ∩ {s 0}).card ≤ ({s 0} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
            _ = 1 := Finset.card_singleton (s 0)
        omega
      have hb2 : burnSet G s 2 = insert (s 1) {s 0} := by
        change insert (s 1) (propStep G (burnSet G s 1)) = insert (s 1) {s 0}
        rw [hb1, hprop1]
      rw [hb2]
      have hle : (insert (s 1) ({s 0} : Finset V)).card ≤ ({s 0} : Finset V).card + 1 :=
        Finset.card_insert_le _ _
      simp only [Finset.card_singleton] at hle
      omega
    · have htge2 : 2 ≤ t := by omega
      have hih := ih htge2
      have hpot := potential_burnSet_le G h3 s t
      have hstep := card_propStep_le_cubic G h3 (burnSet G s t)
      have hins : (burnSet G s (t + 1)).card ≤ (propStep G (burnSet G s t)).card + 1 :=
        Finset.card_insert_le (s t) (propStep G (burnSet G s t))
      omega

lemma complement_potential_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (B : Finset V) :
    Fintype.card V + 2 * (Finset.univ \ B).card =
      potential G B + dirEdges G (Finset.univ \ B) := by
  set U := Finset.univ \ B
  have hBsum : dirEdges G B + ∑ u ∈ B, (G.neighborFinset u ∩ U).card = 3 * B.card :=
    cut_edges_cubic_eq G h3 B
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

/-- Main Theorem (Sharp Odd-Half Cubic Zero-Slack Obstruction Theorem):
    If `G` is a finite cubic graph on `4 * k + 2` vertices containing no `K_{2,3}`,
    then no 2-neighbor bootstrap burning sequence finishes in fewer than `k + 3` rounds.
    (No triangle-free or diamond-free assumption is required.) -/
theorem cubic_odd_half_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (k : ℕ) (hcard : Fintype.card V = 4 * k + 2)
    (hNoK23 : ¬ HasK23 G)
    (s : ℕ → V) (T : ℕ) (hBurn : burnSet G s T = Finset.univ) :
    k + 3 ≤ T := by
  have hk1 : 1 ≤ k := by
    have hpos : 0 < Fintype.card V := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨v0⟩
    have hv0_not : v0 ∉ G.neighborFinset v0 := by
      intro h
      exact G.loopless.irrefl v0 ((SimpleGraph.mem_neighborFinset G v0 v0).mp h)
    have hcard4 : 4 ≤ Fintype.card V := by
      calc
        4 = (G.neighborFinset v0).card + 1 := by rw [h3 v0]
        _ = (insert v0 (G.neighborFinset v0)).card :=
              (Finset.card_insert_of_notMem hv0_not).symm
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    omega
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
  have hBcard : (burnSet G s (k + 1)).card ≤ 4 * (k + 1) - 6 :=
    burnSet_card_le_cubic G h3 s (k + 1) (by omega)
  have hBU : (burnSet G s (k + 1)).card + (Finset.univ \ burnSet G s (k + 1)).card =
      Fintype.card V := by
    have hdisj : Disjoint (burnSet G s (k + 1)) (Finset.univ \ burnSet G s (k + 1)) :=
      Finset.disjoint_sdiff
    have hunion : burnSet G s (k + 1) ∪ (Finset.univ \ burnSet G s (k + 1)) = Finset.univ := by
      ext x
      simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hU_ge_4 : 4 ≤ (Finset.univ \ burnSet G s (k + 1)).card := by omega
  have hiso := zero_slack_seed_isolated G h3 s k hpotEq
  have hsk_in_B : s k ∈ burnSet G s (k + 1) := Finset.mem_insert_self (s k) _
  have hsk_nbrs_U : G.neighborFinset (s k) ⊆ Finset.univ \ burnSet G s (k + 1) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxB
    have : x ∈ G.neighborFinset (s k) ∩ burnSet G s (k + 1) := Finset.mem_inter.mpr ⟨hx, hxB⟩
    rw [hiso.2] at this
    exact Finset.notMem_empty x this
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
  have hU4 : (Finset.univ \ burnSet G s (k + 1)).card = 4 := by omega
  have hdeg_eq :
      (G.neighborFinset (s (k + 1)) ∩ (Finset.univ \ burnSet G s (k + 1))).card = 3 := by omega
  set U := Finset.univ \ burnSet G s (k + 1)
  have herase3 : (U.erase (s (k + 1))).card = 3 := by
    rw [Finset.card_erase_of_mem hs_in_U, hU4]
  have hNbr_eq_erase : G.neighborFinset (s (k + 1)) ∩ U = U.erase (s (k + 1)) := by
    apply Finset.eq_of_subset_of_card_le (neighbor_inter_subset_erase G (s (k + 1)) U)
    rw [herase3, hdeg_eq]
  have hsk_ne_sk1 : s k ≠ s (k + 1) := by
    intro hEq
    exact (Finset.mem_sdiff.mp hs_in_U).2 (hEq ▸ hsk_in_B)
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

/-- Corollary for `C_4`-free cubic graphs on `4k + 2` vertices (including girth >= 5 graphs
    such as Petersen `GP(5,2)`, Heawood `N=14`, etc.). -/
theorem cubic_c4free_odd_half_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (k : ℕ) (hcard : Fintype.card V = 4 * k + 2)
    (hNoC4 : ¬ HasC4 G)
    (s : ℕ → V) (T : ℕ) (hBurn : burnSet G s T = Finset.univ) :
    k + 3 ≤ T :=
  cubic_odd_half_lower_bound G h3 k hcard
    (fun h => hNoC4 (hasC4_of_hasK23 h))
    s T hBurn


/-- Exact `b_2(G) = T` predicate: `G` can be burned in `T` rounds and no sequence finishes in `< T` rounds. -/
def HasExactB2 (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℕ) : Prop :=
  (∃ s : ℕ → V, burnSet G s T = Finset.univ) ∧
  (∀ (s : ℕ → V) (T' : ℕ), burnSet G s T' = Finset.univ → T ≤ T')

lemma mem_propStep_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {v : V} (hv : v ∈ B) : v ∈ propStep G B :=
  Finset.mem_union_left _ hv

lemma mem_propStep_of_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) (hu1 : u₁ ∈ B) (hu2 : u₂ ∈ B) :
    v ∈ propStep G B := by
  unfold propStep
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
  have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v ∩ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxu1 | hxu2
    · rw [hxu1]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u₁).mpr h1, hu1⟩
    · rw [hxu2]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u₂).mpr h2, hu2⟩
  calc
    2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (G.neighborFinset v ∩ B).card := Finset.card_le_card hsub


/-- Backward Zero-Slack Rigidity Theorem:
    In ANY finite 3-regular graph `G` on `4k + 2` vertices burning in `k + 2` rounds,
    every intermediate round `t` (`2 <= t <= k + 1`) hits `|B_t| = 4t - 6`, `Ψ(B_t) = 4t`,
    and isolated seed `N(s_{t-1}) ∩ B_t = ∅`. -/
theorem odd_half_zero_slack_all_rounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : IsCubic G) (k : ℕ) (hcard : Fintype.card V = 4 * k + 2)
    (s : ℕ → V) (hBurn : burnSet G s (k + 2) = Finset.univ) :
    ∀ t, 2 ≤ t → t ≤ k + 1 →
      (burnSet G s t).card = 4 * t - 6 ∧
      potential G (burnSet G s t) = 4 * t ∧
      (G.neighborFinset (s (t - 1)) ∩ burnSet G s t) = ∅ := by
  have hk1 : 1 ≤ k := by
    have hpos : 0 < Fintype.card V := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨v0⟩
    have hv0_not : v0 ∉ G.neighborFinset v0 := by
      intro h
      exact G.loopless.irrefl v0 ((SimpleGraph.mem_neighborFinset G v0 v0).mp h)
    have hcard4 : 4 ≤ Fintype.card V := by
      calc
        4 = (G.neighborFinset v0).card + 1 := by rw [h3 v0]
        _ = (insert v0 (G.neighborFinset v0)).card :=
              (Finset.card_insert_of_notMem hv0_not).symm
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    omega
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
  have hpotTop : potential G (burnSet G s (k + 1)) = 4 * (k + 1) := by omega
  have hdirEq : dirEdges G (Finset.univ \ burnSet G s (k + 1)) + 2 =
      2 * (Finset.univ \ burnSet G s (k + 1)).card := by omega
  have hBcardTop : (burnSet G s (k + 1)).card ≤ 4 * (k + 1) - 6 :=
    burnSet_card_le_cubic G h3 s (k + 1) (by omega)
  have hBU : (burnSet G s (k + 1)).card + (Finset.univ \ burnSet G s (k + 1)).card =
      Fintype.card V := by
    have hdisj : Disjoint (burnSet G s (k + 1)) (Finset.univ \ burnSet G s (k + 1)) :=
      Finset.disjoint_sdiff
    have hunion : burnSet G s (k + 1) ∪ (Finset.univ \ burnSet G s (k + 1)) = Finset.univ := by
      ext x; simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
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
  have hcardTop : (burnSet G s (k + 1)).card = 4 * (k + 1) - 6 := by omega
  have hback : ∀ d, d ≤ k - 1 →
      (burnSet G s (k + 1 - d)).card = 4 * (k + 1 - d) - 6 ∧
      potential G (burnSet G s (k + 1 - d)) = 4 * (k + 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp [hcardTop, hpotTop]
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨hc_next, hp_next⟩
      set m := k + 1 - (d + 1)
      have hm2 : 2 ≤ m := by omega
      have hnext_eq : k + 1 - d = m + 1 := by omega
      rw [hnext_eq] at hc_next hp_next
      have hcard_m : (burnSet G s m).card ≤ 4 * m - 6 :=
        burnSet_card_le_cubic G h3 s m hm2
      have hpot_m : potential G (burnSet G s m) ≤ 4 * m :=
        potential_burnSet_le G h3 s m
      have hstep_m : 2 * (propStep G (burnSet G s m)).card ≤
          potential G (burnSet G s m) + (burnSet G s m).card :=
        card_propStep_le_cubic G h3 (burnSet G s m)
      have hins_m : (burnSet G s (m + 1)).card ≤ (propStep G (burnSet G s m)).card + 1 :=
        Finset.card_insert_le (s m) (propStep G (burnSet G s m))
      omega
  intro t ht2 htle
  rcases hback (k + 1 - t) (by omega) with ⟨hc, hp⟩
  have hteq : k + 1 - (k + 1 - t) = t := by omega
  rw [hteq] at hc hp
  have ht1 : (t - 1) + 1 = t := by omega
  have hp' : potential G (burnSet G s ((t - 1) + 1)) = 4 * ((t - 1) + 1) := by
    rw [ht1]; exact hp
  have hiso := (zero_slack_seed_isolated G h3 s (t - 1) hp').2
  rw [ht1] at hiso
  exact ⟨hc, hp, hiso⟩

end GeneralCubic

section ExtremalZeroSlackTube

abbrev TubeVert (k : ℕ) := (Fin k × Fin 3) ⊕ Fin (k + 2)

def seedRung (k : ℕ) (hk : 1 ≤ k) (a : Fin (k + 2)) : Fin k :=
  ⟨min (a.val - 1) (k - 1), by omega⟩

def zeroSlackTubeGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (TubeVert k) where
  Adj u v :=
    match u, v with
    | Sum.inl (r₁, j₁), Sum.inl (r₂, j₂) =>
        j₁ = j₂ ∧ (r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    | Sum.inl (r, _), Sum.inr a => r = seedRung k hk a
    | Sum.inr a, Sum.inl (r, _) => r = seedRung k hk a
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp_all [or_comm]⟩
  loopless := ⟨by
    intro u h
    cases u with
    | inl rj => simp at h
    | inr a => exact h⟩

instance zeroSlackTubeGraph_decidableRel (k : ℕ) (hk : 1 ≤ k) :
    DecidableRel (zeroSlackTubeGraph k hk).Adj := by
  intro u v
  cases u <;> cases v <;> unfold zeroSlackTubeGraph <;> dsimp <;> infer_instance

lemma zeroSlackTubeGraph_isCubic (k : ℕ) (hk : 1 ≤ k) :
    IsCubic (zeroSlackTubeGraph k hk) := by
  intro v
  cases v with
  | inr a =>
    set r0 := seedRung k hk a
    have hset : (zeroSlackTubeGraph k hk).neighborFinset (Sum.inr a) =
        {Sum.inl (r0, ⟨0, by omega⟩), Sum.inl (r0, ⟨1, by omega⟩), Sum.inl (r0, ⟨2, by omega⟩)} := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | inr b => simp [zeroSlackTubeGraph]
      | inl rj =>
        rcases rj with ⟨r, j⟩
        simp only [zeroSlackTubeGraph, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · intro hr
          have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
          rcases hj with h0 | h1 | h2
          · exact Or.inl ⟨hr, Fin.ext h0⟩
          · exact Or.inr (Or.inl ⟨hr, Fin.ext h1⟩)
          · exact Or.inr (Or.inr ⟨hr, Fin.ext h2⟩)
        · rintro (⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    rw [hset]
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_singleton]
  | inl rj =>
    rcases rj with ⟨r, j⟩
    by_cases hk1 : k = 1
    · have hr0 : r.val = 0 := by omega
      have hset : (zeroSlackTubeGraph k hk).neighborFinset (Sum.inl (r, j)) =
          {Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩, Sum.inr ⟨2, by omega⟩} := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        cases x with
        | inl rj2 =>
          rcases rj2 with ⟨r2, j2⟩
          simp only [zeroSlackTubeGraph, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
          rintro ⟨_, h1 | h2⟩ <;> omega
        | inr a =>
          simp only [zeroSlackTubeGraph, seedRung, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
          have ha3 : a.val < 3 := by omega
          omega
      rw [hset]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_singleton]
    · by_cases hr0 : r.val = 0
      · have hset : (zeroSlackTubeGraph k hk).neighborFinset (Sum.inl (r, j)) =
            {Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩, Sum.inl (⟨1, by omega⟩, j)} := by
          ext x
          rw [SimpleGraph.mem_neighborFinset]
          cases x with
          | inl rj2 =>
            rcases rj2 with ⟨r2, j2⟩
            simp only [zeroSlackTubeGraph, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, false_or]
            constructor
            · rintro ⟨hj, h1 | h2⟩
              · exact ⟨Fin.ext (by dsimp; omega), hj.symm⟩
              · omega
            · rintro ⟨hr2, hj⟩
              have hr2v : r2.val = 1 := by rw [hr2]
              exact ⟨hj.symm, Or.inl (by omega)⟩
          | inr a =>
            simp only [zeroSlackTubeGraph, seedRung, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false, Fin.ext_iff]
            omega
        rw [hset]
        rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
      · by_cases hrlast : r.val + 1 = k
        · have hset : (zeroSlackTubeGraph k hk).neighborFinset (Sum.inl (r, j)) =
              {Sum.inr ⟨k, by omega⟩, Sum.inr ⟨k + 1, by omega⟩, Sum.inl (⟨r.val - 1, by omega⟩, j)} := by
            ext x
            rw [SimpleGraph.mem_neighborFinset]
            cases x with
            | inl rj2 =>
              rcases rj2 with ⟨r2, j2⟩
              simp only [zeroSlackTubeGraph, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, false_or]
              constructor
              · rintro ⟨hj, h1 | h2⟩
                · omega
                · exact ⟨Fin.ext (by dsimp; omega), hj.symm⟩
              · rintro ⟨hr2, hj⟩
                have hr2v : r2.val = r.val - 1 := by rw [hr2]
                exact ⟨hj.symm, Or.inr (by omega)⟩
            | inr a =>
              simp only [zeroSlackTubeGraph, seedRung, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false, Fin.ext_iff]
              have hav : a.val < k + 2 := a.isLt
              omega
          rw [hset]
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_insert_of_notMem (by simp),
              Finset.card_singleton]
        · have hset : (zeroSlackTubeGraph k hk).neighborFinset (Sum.inl (r, j)) =
              {Sum.inr ⟨r.val + 1, by omega⟩, Sum.inl (⟨r.val - 1, by omega⟩, j), Sum.inl (⟨r.val + 1, by omega⟩, j)} := by
            ext x
            rw [SimpleGraph.mem_neighborFinset]
            cases x with
            | inl rj2 =>
              rcases rj2 with ⟨r2, j2⟩
              simp only [zeroSlackTubeGraph, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, false_or]
              constructor
              · rintro ⟨hj, h1 | h2⟩
                · exact Or.inr ⟨Fin.ext (by dsimp; omega), hj.symm⟩
                · exact Or.inl ⟨Fin.ext (by dsimp; omega), hj.symm⟩
              · rintro (⟨hr2, hj⟩ | ⟨hr2, hj⟩)
                · have hr2v : r2.val = r.val - 1 := by rw [hr2]
                  exact ⟨hj.symm, Or.inr (by omega)⟩
                · have hr2v : r2.val = r.val + 1 := by rw [hr2]
                  exact ⟨hj.symm, Or.inl (by omega)⟩
            | inr a =>
              simp only [zeroSlackTubeGraph, seedRung, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false, Fin.ext_iff]
              have hav : a.val < k + 2 := a.isLt
              have hrv : r.val < k := r.isLt
              omega
          rw [hset]
          have hne_r : (⟨r.val - 1, by omega⟩ : Fin k) ≠ ⟨r.val + 1, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp [hne_r]),
              Finset.card_singleton]

theorem zeroSlackTubeGraph_b2_exact (k : ℕ) (hk : 1 ≤ k) :
    HasExactB2 (zeroSlackTubeGraph k hk) (k + 2) := by
  constructor
  · let s : ℕ → TubeVert k := fun t => Sum.inr ⟨min t (k + 1), by omega⟩
    refine ⟨s, ?_⟩
    have hinv : ∀ m ≤ k,
        (∀ (a : Fin (k + 2)), a.val ≤ m + 1 → Sum.inr a ∈ burnSet (zeroSlackTubeGraph k hk) s (m + 2)) ∧
        (∀ (r : Fin k) (j : Fin 3), r.val < m → Sum.inl (r, j) ∈ burnSet (zeroSlackTubeGraph k hk) s (m + 2)) := by
      intro m
      induction m with
      | zero =>
        intro _
        constructor
        · intro a ha
          have ha01 : a.val = 0 ∨ a.val = 1 := by omega
          rcases ha01 with ha0 | ha1
          · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [haeq]
            have hs0 : Sum.inr (⟨0, by omega⟩ : Fin (k + 2)) = s 0 := by simp [s]
            have h1 : s 0 ∈ burnSet (zeroSlackTubeGraph k hk) s 1 := Finset.mem_insert_self _ _
            have h2 : s 0 ∈ burnSet (zeroSlackTubeGraph k hk) s 2 :=
              Finset.mem_insert_of_mem (mem_propStep_of_mem _ h1)
            exact hs0 ▸ h2
          · have haeq : a = ⟨1, by omega⟩ := Fin.ext ha1
            rw [haeq]
            have hs1 : Sum.inr (⟨1, by omega⟩ : Fin (k + 2)) = s 1 := by
              simp [s]
            exact hs1 ▸ Finset.mem_insert_self _ _
        · intro r _ hr; omega
      | succ m ih =>
        intro hmk
        rcases ih (by omega) with ⟨ih_s, ih_r⟩
        constructor
        · intro a ha
          by_cases hale : a.val ≤ m + 1
          · exact Finset.mem_insert_of_mem (mem_propStep_of_mem _ (ih_s a hale))
          · have hm2lt : m + 2 < k + 2 := by omega
            have haeq : a = ⟨m + 2, hm2lt⟩ := Fin.ext (by dsimp; omega)
            rw [haeq]
            have hsm : Sum.inr (⟨m + 2, hm2lt⟩ : Fin (k + 2)) = s (m + 2) := by
              simp [s, Nat.min_eq_left (by omega : m + 2 ≤ k + 1)]
            exact hsm ▸ Finset.mem_insert_self _ _
        · intro r j hrm
          by_cases hrlt : r.val < m
          · exact Finset.mem_insert_of_mem (mem_propStep_of_mem _ (ih_r r j hrlt))
          · have hreq : r.val = m := by omega
            refine Finset.mem_insert_of_mem ?_
            by_cases hm0 : m = 0
            · have hne01 : (Sum.inr ⟨0, by omega⟩ : TubeVert k) ≠ Sum.inr ⟨1, by omega⟩ := by
                simp
              refine mem_propStep_of_two_nbrs (zeroSlackTubeGraph k hk) hne01 ?_ ?_
                (ih_s ⟨0, by omega⟩ (by simp)) (ih_s ⟨1, by omega⟩ (by simp))
              · simp [zeroSlackTubeGraph, seedRung, Fin.ext_iff, hreq, hm0]
              · simp [zeroSlackTubeGraph, seedRung, Fin.ext_iff, hreq, hm0]
            · set r_prev : Fin k := ⟨m - 1, by omega⟩
              set a_seed : Fin (k + 2) := ⟨m + 1, by omega⟩
              have hne : (Sum.inl (r_prev, j) : TubeVert k) ≠ Sum.inr a_seed := by simp
              refine mem_propStep_of_two_nbrs (zeroSlackTubeGraph k hk) hne ?_ ?_
                (ih_r r_prev j (by simp [r_prev]; omega))
                (ih_s a_seed (by simp [a_seed]))
              · simp [zeroSlackTubeGraph, r_prev, hreq]; omega
              · simp [zeroSlackTubeGraph, seedRung, a_seed, Fin.ext_iff, hreq]; omega
    rcases hinv k (le_refl k) with ⟨hs_all, hr_all⟩
    refine Finset.eq_univ_iff_forall.mpr ?_
    intro v
    cases v with
    | inl rj => exact hr_all rj.1 rj.2 rj.1.isLt
    | inr a => exact hs_all a (by omega)
  · intro s T hBurn
    have hcard : Fintype.card (TubeVert k) = 4 * k + 2 := by
      simp [TubeVert, Fintype.card_sum, Fintype.card_prod]
      omega
    have h := cubic_b2_lower_bound (zeroSlackTubeGraph k hk)
      (zeroSlackTubeGraph_isCubic k hk) (by omega) s T hBurn
    omega

end ExtremalZeroSlackTube


lemma zmod_natCast_ne_zero {m a : ℕ} (ha0 : 0 < a) (ham : a < m) : (a : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd ha0 h) (by omega)


lemma zmod_eq_neg_sub (m : ℕ) [NeZero m] (x : ZMod m) (_h0 : 0 < x.val) :
    x = -(((m - x.val : ℕ) : ZMod m)) := by
  have hlt : x.val < m := ZMod.val_lt x
  have hcast : ((m - x.val : ℕ) : ZMod m) = (m : ZMod m) - ((x.val : ℕ) : ZMod m) := by
    rw [Nat.cast_sub (le_of_lt hlt)]
  rw [hcast, ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

lemma zmod_2n_eq_n_add (n : ℕ) [NeZero (2 * n)] (x : ZMod (2 * n)) (hnx : n ≤ x.val) :
    x = (n : ZMod (2 * n)) + (((x.val - n : ℕ) : ZMod (2 * n))) := by
  have hcast : ((x.val - n : ℕ) : ZMod (2 * n)) = ((x.val : ℕ) : ZMod (2 * n)) - (n : ZMod (2 * n)) := by
    rw [Nat.cast_sub hnx]
  rw [hcast, ZMod.natCast_zmod_val]
  ring

lemma zmod_2n_eq_n_sub (n : ℕ) [NeZero (2 * n)] (x : ZMod (2 * n)) (hxn : x.val ≤ n) :
    x = (n : ZMod (2 * n)) - (((n - x.val : ℕ) : ZMod (2 * n))) := by
  have hcast : ((n - x.val : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - ((x.val : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_sub hxn]
  rw [hcast, ZMod.natCast_zmod_val]
  ring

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


def posMemP (n : ℕ) (B : Finset (ZMod n × Bool)) (b : Bool) (L : ℕ) : Prop :=
  ∀ a ≤ L, (((a : ℕ) : ZMod n), b) ∈ B

def negMemP (n : ℕ) (B : Finset (ZMod n × Bool)) (b : Bool) (L : ℕ) : Prop :=
  ∀ a ≤ L, (-(((a : ℕ) : ZMod n)), b) ∈ B

lemma posMemP_mono {n : ℕ} {B B' : Finset (ZMod n × Bool)} (hsub : B ⊆ B') {b : Bool} {L : ℕ}
    (h : posMemP n B b L) : posMemP n B' b L :=
  fun a ha => hsub (h a ha)

lemma negMemP_mono {n : ℕ} {B B' : Finset (ZMod n × Bool)} (hsub : B ⊆ B') {b : Bool} {L : ℕ}
    (h : negMemP n B b L) : negMemP n B' b L :=
  fun a ha => hsub (h a ha)

lemma sub_burn_next {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ → V) (t : ℕ) :
    burnSet G s t ⊆ burnSet G s (t + 1) := by
  intro v hv
  exact Finset.mem_insert_of_mem (mem_propStep_of_mem G hv)

lemma prism_burn_rung_horz (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {B : Finset (ZMod n × Bool)} {x y : ZMod n} {b : Bool}
    (hxy : y = x + 1 ∨ y = x - 1)
    (h1 : (y, b) ∈ B) (h2 : (x, !b) ∈ B) :
    (x, b) ∈ propStep (prismGraph n hn) B := by
  have hne : (y, b) ≠ (x, !b) := by
    intro h; have hb : b = !b := congrArg Prod.snd h; cases b <;> simp at hb
  refine mem_propStep_of_two_nbrs (prismGraph n hn) hne ?_ ?_ h1 h2
  · exact Or.inl ⟨rfl, hxy⟩
  · exact Or.inr ⟨by cases b <;> simp, rfl⟩

lemma prism_burn_sandwich (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    {B : Finset (ZMod n × Bool)} {x : ZMod n} {b : Bool}
    (h1 : (x - 1, b) ∈ B) (h2 : (x + 1, b) ∈ B) :
    (x, b) ∈ propStep (prismGraph n hn) B := by
  have hne : (x - 1, b) ≠ (x + 1, b) := by
    intro h
    have hi : x - 1 = x + 1 := congrArg Prod.fst h
    have h2z : ((2 : ℕ) : ZMod n) = 0 := by
      simpa using (show (2 : ZMod n) = 0 by linear_combination -hi)
    exact zmod_natCast_ne_zero (by omega) (by omega) h2z
  refine mem_propStep_of_two_nbrs (prismGraph n hn) hne ?_ ?_ h1 h2
  · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

lemma posMemP_step1 (n : ℕ) [NeZero n] (hn : 3 ≤ n) {B : Finset (ZMod n × Bool)} {b : Bool} {L : ℕ}
    (hL : posMemP n B b L) (hrung : (((L + 1 : ℕ) : ZMod n), !b) ∈ B) :
    posMemP n (propStep (prismGraph n hn) B) b (L + 1) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · have haeq : a = L + 1 := by omega
    subst haeq
    refine prism_burn_rung_horz n hn (y := ((L : ℕ) : ZMod n)) ?_ (hL L (le_refl L)) hrung
    right; push_cast; ring

lemma negMemP_step1 (n : ℕ) [NeZero n] (hn : 3 ≤ n) {B : Finset (ZMod n × Bool)} {b : Bool} {L : ℕ}
    (hL : negMemP n B b L) (hrung : (-(((L + 1 : ℕ) : ZMod n)), !b) ∈ B) :
    negMemP n (propStep (prismGraph n hn) B) b (L + 1) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · have haeq : a = L + 1 := by omega
    subst haeq
    refine prism_burn_rung_horz n hn (y := -(((L : ℕ) : ZMod n))) ?_ (hL L (le_refl L)) hrung
    left; push_cast; ring

lemma posMemP_jump2 (n : ℕ) [NeZero n] (hn : 3 ≤ n) {B : Finset (ZMod n × Bool)} {b : Bool} {L : ℕ}
    (hL : posMemP n B b L) (htip : (((L + 2 : ℕ) : ZMod n), b) ∈ B) :
    posMemP n (propStep (prismGraph n hn) B) b (L + 2) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · by_cases ha2 : a = L + 2
    · subst ha2; exact mem_propStep_of_mem _ htip
    · have ha1 : a = L + 1 := by omega
      subst ha1
      refine prism_burn_sandwich n hn ?_ ?_
      · convert hL L (le_refl L) using 2; push_cast; ring
      · convert htip using 2; push_cast; ring

lemma negMemP_jump2 (n : ℕ) [NeZero n] (hn : 3 ≤ n) {B : Finset (ZMod n × Bool)} {b : Bool} {L : ℕ}
    (hL : negMemP n B b L) (htip : (-(((L + 2 : ℕ) : ZMod n)), b) ∈ B) :
    negMemP n (propStep (prismGraph n hn) B) b (L + 2) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · by_cases ha2 : a = L + 2
    · subst ha2; exact mem_propStep_of_mem _ htip
    · have ha1 : a = L + 1 := by omega
      subst ha1
      refine prism_burn_sandwich n hn ?_ ?_
      · convert htip using 2; push_cast; ring
      · convert hL L (le_refl L) using 2; push_cast; ring

def prismBaseSeed (n : ℕ) (t : ℕ) : ZMod n × Bool :=
  if t = 0 then (0, false)
  else if t % 2 = 1 then (((t : ℕ) : ZMod n), true)
  else (-(((t : ℕ) : ZMod n)), false)

def prismZipperSeeds (n : ℕ) (t : ℕ) : ZMod n × Bool :=
  let T := (n + 1) / 2 + 2
  if n % 2 = 1 ∧ 7 ≤ n ∧ t = T - 1 then
    let k := (n - 1) / 2
    if k % 2 = 1 then (((k + 1 : ℕ) : ZMod n), true)
    else (((k : ℕ) : ZMod n), false)
  else
    prismBaseSeed n t

lemma burnSet_congr_prefix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s₁ s₂ : ℕ → V} {t : ℕ}
    (h : ∀ i < t, s₁ i = s₂ i) :
    burnSet G s₁ t = burnSet G s₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [burnSet]
    rw [h t (by omega), ih (fun i hi => h i (by omega))]

lemma prismBase_t3 (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    let B := burnSet (prismGraph n hn) (prismBaseSeed n) 3
    posMemP n B false 1 ∧ posMemP n B true 1 ∧ (-(((2 : ℕ) : ZMod n)), false) ∈ B := by
  dsimp
  have h0f_1 : (((0 : ℕ) : ZMod n), false) ∈ burnSet (prismGraph n hn) (prismBaseSeed n) 1 := by
    have : prismBaseSeed n 0 = (((0 : ℕ) : ZMod n), false) := by simp [prismBaseSeed]
    exact this ▸ Finset.mem_insert_self _ _
  have h0f_2 : (((0 : ℕ) : ZMod n), false) ∈ burnSet (prismGraph n hn) (prismBaseSeed n) 2 :=
    sub_burn_next _ _ 1 h0f_1
  have h1t_2 : (((1 : ℕ) : ZMod n), true) ∈ burnSet (prismGraph n hn) (prismBaseSeed n) 2 := by
    have : prismBaseSeed n 1 = (((1 : ℕ) : ZMod n), true) := by simp [prismBaseSeed]
    exact this ▸ Finset.mem_insert_self _ _
  have h0t_p2 : (((0 : ℕ) : ZMod n), true) ∈ propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) 2) := by
    refine prism_burn_rung_horz n hn (y := ((1 : ℕ) : ZMod n)) ?_ h1t_2 h0f_2
    left; push_cast; ring
  have h1f_p2 : (((1 : ℕ) : ZMod n), false) ∈ propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) 2) := by
    refine prism_burn_rung_horz n hn (y := ((0 : ℕ) : ZMod n)) ?_ h0f_2 h1t_2
    right; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · exact sub_burn_next _ _ 2 h0f_2
    · exact Finset.mem_insert_of_mem h1f_p2
  · intro a ha
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · exact Finset.mem_insert_of_mem h0t_p2
    · exact sub_burn_next _ _ 2 h1t_2
  · have : prismBaseSeed n 2 = (-(((2 : ℕ) : ZMod n)), false) := by simp [prismBaseSeed]
    exact this ▸ Finset.mem_insert_self _ _

lemma prismBase_t4 (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    let B := burnSet (prismGraph n hn) (prismBaseSeed n) 4
    negMemP n B false 2 ∧ posMemP n B false 1 ∧ posMemP n B true 1 ∧
      (((3 : ℕ) : ZMod n), true) ∈ B := by
  dsimp
  rcases prismBase_t3 n hn with ⟨hpf, hpt, hm2⟩
  have hnf0 : negMemP n (burnSet (prismGraph n hn) (prismBaseSeed n) 3) false 0 := by
    intro a ha
    have ha0 : a = 0 := by omega
    rw [ha0]
    simpa using hpf 0 (by omega)
  have hnf2_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) 3)) false 2 :=
    negMemP_jump2 n hn hnf0 (by simpa using hm2)
  refine ⟨negMemP_mono (Finset.subset_insert _ _) hnf2_p,
          posMemP_mono (sub_burn_next _ _ 3) hpf,
          posMemP_mono (sub_burn_next _ _ 3) hpt, ?_⟩
  have : prismBaseSeed n 3 = (((3 : ℕ) : ZMod n), true) := by simp [prismBaseSeed]
  exact this ▸ Finset.mem_insert_self _ _

lemma prismBase_inv (n : ℕ) [NeZero n] (hn : 3 ≤ n) (m : ℕ) (hm : 2 ≤ m) :
    (let B_odd := burnSet (prismGraph n hn) (prismBaseSeed n) (2 * m + 1)
     negMemP n B_odd false (2 * m - 2) ∧ posMemP n B_odd false (2 * m - 3) ∧
     (-(((2 * m : ℕ) : ZMod n)), false) ∈ B_odd ∧
     negMemP n B_odd true (2 * m - 3) ∧ posMemP n B_odd true (2 * m - 1)) ∧
    (let B_even := burnSet (prismGraph n hn) (prismBaseSeed n) (2 * m + 2)
     negMemP n B_even false (2 * m) ∧ posMemP n B_even false (2 * m - 2) ∧
     negMemP n B_even true (2 * m - 2) ∧ posMemP n B_even true (2 * m - 1) ∧
     (((2 * m + 1 : ℕ) : ZMod n), true) ∈ B_even) := by
  have step_odd_to_even : ∀ k ≥ 2,
      (let B_odd := burnSet (prismGraph n hn) (prismBaseSeed n) (2 * k + 1)
       negMemP n B_odd false (2 * k - 2) ∧ posMemP n B_odd false (2 * k - 3) ∧
       (-(((2 * k : ℕ) : ZMod n)), false) ∈ B_odd ∧
       negMemP n B_odd true (2 * k - 3) ∧ posMemP n B_odd true (2 * k - 1)) →
      (let B_even := burnSet (prismGraph n hn) (prismBaseSeed n) (2 * k + 2)
       negMemP n B_even false (2 * k) ∧ posMemP n B_even false (2 * k - 2) ∧
       negMemP n B_even true (2 * k - 2) ∧ posMemP n B_even true (2 * k - 1) ∧
       (((2 * k + 1 : ℕ) : ZMod n), true) ∈ B_even) := by
    intro k hk ⟨hnf, hpf, htipf, hnt, hpt⟩
    dsimp
    have h1 : (2 * k - 2) + 2 = 2 * k := by omega
    have h2 : (2 * k - 3) + 1 = 2 * k - 2 := by omega
    have hnf_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (2 * k + 1))) false (2 * k) := by
      have htmp := negMemP_jump2 n hn hnf (by rw [h1]; exact htipf)
      rwa [h1] at htmp
    have hpf_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (2 * k + 1))) false (2 * k - 2) := by
      rw [← h2]; exact posMemP_step1 n hn hpf (by rw [h2]; exact hpt (2 * k - 2) (by omega))
    have hnt_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (2 * k + 1))) true (2 * k - 2) := by
      rw [← h2]; exact negMemP_step1 n hn hnt (by rw [h2]; exact hnf (2 * k - 2) (le_refl _))
    refine ⟨negMemP_mono (Finset.subset_insert _ _) hnf_p,
            posMemP_mono (Finset.subset_insert _ _) hpf_p,
            negMemP_mono (Finset.subset_insert _ _) hnt_p,
            posMemP_mono (sub_burn_next _ _ (2 * k + 1)) hpt, ?_⟩
    have hs : prismBaseSeed n (2 * k + 1) = (((2 * k + 1 : ℕ) : ZMod n), true) := by
      unfold prismBaseSeed
      have h1 : ¬ (2 * k + 1 = 0) := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]
    exact hs ▸ Finset.mem_insert_self _ _
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hodd :
          let B_odd := burnSet (prismGraph n hn) (prismBaseSeed n) 5
          negMemP n B_odd false 2 ∧ posMemP n B_odd false 1 ∧
          (-(((4 : ℕ) : ZMod n)), false) ∈ B_odd ∧
          negMemP n B_odd true 1 ∧ posMemP n B_odd true 3 := by
        dsimp
        rcases prismBase_t4 n hn with ⟨hnf2, hpf1, hpt1, h3t⟩
        have hnt0 : negMemP n (burnSet (prismGraph n hn) (prismBaseSeed n) 4) true 0 := by
          intro a ha
          have ha0 : a = 0 := by omega
          rw [ha0]
          simpa using hpt1 0 (by omega)
        have hnt1_p := negMemP_step1 n hn hnt0 (by simpa using hnf2 1 (by omega))
        have hpt3_p := posMemP_jump2 n hn hpt1 (by simpa using h3t)
        refine ⟨negMemP_mono (sub_burn_next _ _ 4) hnf2,
                posMemP_mono (sub_burn_next _ _ 4) hpf1,
                ?_,
                negMemP_mono (Finset.subset_insert _ _) hnt1_p,
                posMemP_mono (Finset.subset_insert _ _) hpt3_p⟩
        have hs4 : prismBaseSeed n 4 = (-(((4 : ℕ) : ZMod n)), false) := by simp [prismBaseSeed]
        exact hs4 ▸ Finset.mem_insert_self _ _
      exact ⟨hodd, step_odd_to_even 2 (by omega) hodd⟩
    · have hm2 : 2 ≤ m := by omega
      rcases ih hm2 with ⟨_, heven⟩
      dsimp at heven
      rcases heven with ⟨hnf, hpf, hnt, hpt, htipt⟩
      have hodd_next :
          let B_odd := burnSet (prismGraph n hn) (prismBaseSeed n) (2 * (m + 1) + 1)
          negMemP n B_odd false (2 * (m + 1) - 2) ∧ posMemP n B_odd false (2 * (m + 1) - 3) ∧
          (-(((2 * (m + 1) : ℕ) : ZMod n)), false) ∈ B_odd ∧
          negMemP n B_odd true (2 * (m + 1) - 3) ∧ posMemP n B_odd true (2 * (m + 1) - 1) := by
        have heq_t : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
        have heq1 : 2 * (m + 1) - 2 = 2 * m := by omega
        have heq2 : 2 * (m + 1) - 3 = (2 * m - 2) + 1 := by omega
        have heq3 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
        dsimp
        rw [heq_t, heq1, heq2, heq3]
        have hpf_p := posMemP_step1 n hn hpf (by
          have : (2 * m - 2) + 1 = 2 * m - 1 := by omega
          rw [this]; exact hpt (2 * m - 1) (le_refl _))
        have hnt_p := negMemP_step1 n hn hnt (by
          have : (2 * m - 2) + 1 = 2 * m - 1 := by omega
          rw [this]; exact hnf (2 * m - 1) (by omega))
        have hpt_p := posMemP_jump2 n hn hpt (by
          have : (2 * m - 1) + 2 = 2 * m + 1 := by omega
          rw [this]; exact htipt)
        refine ⟨negMemP_mono (sub_burn_next _ _ (2 * m + 2)) hnf,
                posMemP_mono (Finset.subset_insert _ _) hpf_p,
                ?_,
                negMemP_mono (Finset.subset_insert _ _) hnt_p,
                posMemP_mono (Finset.subset_insert _ _) hpt_p⟩
        have hs : prismBaseSeed n (2 * m + 2) = (-(((2 * (m + 1) : ℕ) : ZMod n)), false) := by
          unfold prismBaseSeed
          have h1 : ¬ (2 * m + 2 = 0) := by omega
          have h2 : ¬ ((2 * m + 2) % 2 = 1) := by omega
          have h3 : 2 * m + 2 = 2 * (m + 1) := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [h3]
        exact hs ▸ Finset.mem_insert_self _ _
      exact ⟨hodd_next, step_odd_to_even (m + 1) (by omega) hodd_next⟩

theorem prism_odd_b2_upper_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : ℕ → ZMod (2 * k + 1) × Bool,
      burnSet (prismGraph (2 * k + 1) (by omega)) s (k + 3) = Finset.univ := by
  set n := 2 * k + 1
  have hn : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  refine ⟨prismZipperSeeds n, ?_⟩
  have hprefix : burnSet (prismGraph n hn) (prismZipperSeeds n) (k + 2) =
      burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2) := by
    apply burnSet_congr_prefix
    intro i hi
    unfold prismZipperSeeds
    dsimp only
    have hcond : ¬ (n % 2 = 1 ∧ 7 ≤ n ∧ i = (n + 1) / 2 + 2 - 1) := by omega
    simp only [hcond, ↓reduceIte]
  change insert (prismZipperSeeds n (k + 2))
    (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismZipperSeeds n) (k + 2))) = Finset.univ
  rw [hprefix]
  refine Finset.eq_univ_iff_forall.mpr ?_
  rintro ⟨x, b⟩
  by_cases hk1 : k = 1
  · subst hk1
    rcases prismBase_t3 3 (by omega) with ⟨hpf, hpt, _⟩
    have hv := ZMod.val_lt x
    have hx := (ZMod.natCast_zmod_val x).symm
    refine Finset.mem_insert_of_mem ?_
    cases b with
    | false =>
      by_cases hv1 : x.val ≤ 1
      · rw [hx]; exact mem_propStep_of_mem _ (hpf x.val hv1)
      · have hv2 : x.val = 2 := by omega
        rw [hx, hv2]
        refine prism_burn_sandwich 3 (by omega) ?_ ?_
        · convert hpf 1 (by omega) using 2; push_cast; ring
        · convert hpf 0 (by omega) using 2
          have h30 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
          push_cast at h30 ⊢; linear_combination h30
    | true =>
      by_cases hv1 : x.val ≤ 1
      · rw [hx]; exact mem_propStep_of_mem _ (hpt x.val hv1)
      · have hv2 : x.val = 2 := by omega
        rw [hx, hv2]
        refine prism_burn_sandwich 3 (by omega) ?_ ?_
        · convert hpt 1 (by omega) using 2; push_cast; ring
        · convert hpt 0 (by omega) using 2
          have h30 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
          push_cast at h30 ⊢; linear_combination h30
  · by_cases hk2 : k = 2
    · subst hk2
      rcases prismBase_t4 5 (by omega) with ⟨hnf2, hpf1, hpt1, h3t⟩
      have hnt0 : negMemP 5 (burnSet (prismGraph 5 (by omega)) (prismBaseSeed 5) 4) true 0 := by
        intro a ha
        have ha0 : a = 0 := by omega
        rw [ha0]
        simpa using hpt1 0 (by omega)
      have hnt1_p := negMemP_step1 5 (by omega) hnt0 (by simpa using hnf2 1 (by omega))
      have hpt3_p := posMemP_jump2 5 (by omega) hpt1 (by simpa using h3t)
      have hv := ZMod.val_lt x
      have hx := (ZMod.natCast_zmod_val x).symm
      refine Finset.mem_insert_of_mem ?_
      cases b with
      | false =>
        by_cases hv1 : x.val ≤ 1
        · rw [hx]; exact mem_propStep_of_mem _ (hpf1 x.val hv1)
        · by_cases hv3 : 3 ≤ x.val
          · rw [zmod_eq_neg_sub 5 x (by omega)]
            exact mem_propStep_of_mem _ (hnf2 (5 - x.val) (by omega))
          · have hv2 : x.val = 2 := by omega
            rw [hx, hv2]
            refine prism_burn_sandwich 5 (by omega) ?_ ?_
            · convert hpf1 1 (by omega) using 2; push_cast; ring
            · convert hnf2 2 (by omega) using 2
              have h50 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
              push_cast at h50 ⊢; linear_combination h50
      | true =>
        by_cases hv3 : x.val ≤ 3
        · rw [hx]; exact hpt3_p x.val hv3
        · rw [zmod_eq_neg_sub 5 x (by omega)]
          exact hnt1_p (5 - x.val) (by omega)
    · have hk3 : 3 ≤ k := by omega
      by_cases hkodd : k % 2 = 1
      · let q := k / 2
        have hq_def : q = k / 2 := rfl
        have hkeq : k = 2 * q + 1 := by omega
        have hq1 : 1 ≤ q := by omega
        have ht_eq : k + 2 = 2 * (q + 1) + 1 := by omega
        rcases (prismBase_inv n hn (q + 1) (by omega)).1 with ⟨hnf, hpf, htipf, hnt, hpt⟩
        rw [← ht_eq] at hnf hpf htipf hnt hpt
        have hnf_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2))) false (2 * q + 2) := by
          have h1 : 2 * (q + 1) - 2 = 2 * q := by omega
          have h2 : 2 * (q + 1) = 2 * q + 2 := by omega
          rw [h1] at hnf; rw [h2] at htipf
          exact negMemP_jump2 n hn hnf htipf
        have hpf_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2))) false (2 * q) := by
          have h1 : 2 * (q + 1) - 3 = 2 * q - 1 := by omega
          have h2 : (2 * q - 1) + 1 = 2 * q := by omega
          rw [h1] at hpf; rw [← h2]
          exact posMemP_step1 n hn hpf (by rw [h2]; exact hpt (2 * q) (by omega))
        have hnt_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2))) true (2 * q) := by
          have h1 : 2 * (q + 1) - 3 = 2 * q - 1 := by omega
          have h2 : (2 * q - 1) + 1 = 2 * q := by omega
          rw [h1] at hnt; rw [← h2]
          exact negMemP_step1 n hn hnt (by rw [h2]; exact hnf (2 * q) (by omega))
        have hv : x.val < n := ZMod.val_lt x
        cases b with
        | false =>
          refine Finset.mem_insert_of_mem ?_
          by_cases hle : x.val ≤ 2 * q
          · rw [← ZMod.natCast_zmod_val x]; exact hpf_p x.val hle
          · rw [zmod_eq_neg_sub n x (by omega)]
            exact hnf_p (n - x.val) (by omega)
        | true =>
          by_cases hmid : x.val = 2 * q + 2
          · have hs_eq : prismZipperSeeds n (k + 2) = (x, true) := by
              unfold prismZipperSeeds
              have hn_mod : n % 2 = 1 := by omega
              have hn7 : 7 ≤ n := by omega
              have hT : (n + 1) / 2 + 2 - 1 = k + 2 := by omega
              have hk_div : (n - 1) / 2 = k := by omega
              simp [hn_mod, hn7, hT, hk_div, hkodd]
              rw [← ZMod.natCast_zmod_val x, hmid]
              have hk1 : 2 * q + 2 = k + 1 := by omega
              rw [hk1]; push_cast; ring
            rw [← hs_eq]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hle : x.val ≤ 2 * q + 1
            · rw [← ZMod.natCast_zmod_val x]
              exact mem_propStep_of_mem _ (hpt x.val (by omega))
            · rw [zmod_eq_neg_sub n x (by omega)]
              exact hnt_p (n - x.val) (by omega)
      · let q := k / 2
        have hq_def : q = k / 2 := rfl
        have hkeq : k = 2 * q := by omega
        have hq2 : 2 ≤ q := by omega
        have ht_eq : k + 2 = 2 * q + 2 := by omega
        rcases (prismBase_inv n hn q hq2).2 with ⟨hnf, hpf, hnt, hpt, htipt⟩
        rw [← ht_eq] at hnf hpf hnt hpt htipt
        have hpf_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2))) false (2 * q - 1) := by
          have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
          rw [← h1]; exact posMemP_step1 n hn hpf (by rw [h1]; exact hpt (2 * q - 1) (le_refl _))
        have hnt_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2))) true (2 * q - 1) := by
          have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
          rw [← h1]; exact negMemP_step1 n hn hnt (by rw [h1]; exact hnf (2 * q - 1) (by omega))
        have hpt_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 2))) true (2 * q + 1) := by
          have h1 : (2 * q - 1) + 2 = 2 * q + 1 := by omega
          rw [← h1]; exact posMemP_jump2 n hn hpt (by rw [h1]; exact htipt)
        have hv : x.val < n := ZMod.val_lt x
        cases b with
        | false =>
          by_cases hmid : x.val = 2 * q
          · have hs_eq : prismZipperSeeds n (k + 2) = (x, false) := by
              unfold prismZipperSeeds
              have hn_mod : n % 2 = 1 := by omega
              have hn7 : 7 ≤ n := by omega
              have hT : (n + 1) / 2 + 2 - 1 = k + 2 := by omega
              have hk_div : (n - 1) / 2 = k := by omega
              simp [hn_mod, hn7, hT, hk_div, hkodd]
              rw [← ZMod.natCast_zmod_val x, hmid, hkeq]
            rw [← hs_eq]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hle : x.val ≤ 2 * q - 1
            · rw [← ZMod.natCast_zmod_val x]; exact hpf_p x.val hle
            · rw [zmod_eq_neg_sub n x (by omega)]
              exact mem_propStep_of_mem _ (hnf (n - x.val) (by omega))
        | true =>
          refine Finset.mem_insert_of_mem ?_
          by_cases hle : x.val ≤ 2 * q + 1
          · rw [← ZMod.natCast_zmod_val x]; exact hpt_p x.val hle
          · rw [zmod_eq_neg_sub n x (by omega)]
            exact hnt_p (n - x.val) (by omega)


theorem prism_even_b2_upper_bound (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ∃ s : ℕ → ZMod (2 * k) × Bool,
      burnSet (prismGraph (2 * k) (by omega)) s (k + 2) = Finset.univ := by
  set n := 2 * k
  have hn : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  refine ⟨prismBaseSeed n, ?_⟩
  change insert (prismBaseSeed n (k + 1))
    (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) = Finset.univ
  refine Finset.eq_univ_iff_forall.mpr ?_
  rintro ⟨x, b⟩
  by_cases hk2 : k = 2
  · subst hk2
    rcases prismBase_t3 4 (by omega) with ⟨hpf, hpt, hm2⟩
    have h2f : (((2 : ℕ) : ZMod 4), false) ∈ burnSet (prismGraph 4 (by omega)) (prismBaseSeed 4) 3 := by
      convert hm2 using 2
      have h40 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
      push_cast at h40 ⊢; linear_combination h40
    have hv : x.val < 4 := ZMod.val_lt x
    have hx := (ZMod.natCast_zmod_val x).symm
    cases b with
    | false =>
      refine Finset.mem_insert_of_mem ?_
      by_cases hv1 : x.val ≤ 1
      · rw [hx]; exact mem_propStep_of_mem _ (hpf x.val hv1)
      · by_cases hv2 : x.val = 2
        · rw [hx, hv2]; exact mem_propStep_of_mem _ h2f
        · have hv3 : x.val = 3 := by omega
          rw [hx, hv3]
          refine prism_burn_sandwich 4 (by omega) ?_ ?_
          · convert h2f using 2; push_cast; ring
          · convert hpf 0 (by omega) using 2
            have h40 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
            push_cast at h40 ⊢; linear_combination h40
    | true =>
      by_cases hv3 : x.val = 3
      · have hs3 : prismBaseSeed 4 3 = (x, true) := by
          simp [prismBaseSeed]
          rw [hx, hv3]; rfl
        rw [← hs3]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hv1 : x.val ≤ 1
        · rw [hx]; exact mem_propStep_of_mem _ (hpt x.val hv1)
        · have hv2 : x.val = 2 := by omega
          rw [hx, hv2]
          refine prism_burn_rung_horz 4 (by omega) (y := ((1 : ℕ) : ZMod 4)) ?_
            (hpt 1 (by omega)) h2f
          right; push_cast; ring
  · by_cases hk3 : k = 3
    · subst hk3
      rcases prismBase_t4 6 (by omega) with ⟨hnf2, hpf1, hpt1, h3t⟩
      have hnt0 : negMemP 6 (burnSet (prismGraph 6 (by omega)) (prismBaseSeed 6) 4) true 0 := by
        intro a ha
        have ha0 : a = 0 := by omega
        rw [ha0]
        simpa using hpt1 0 (by omega)
      have hnt1_p := negMemP_step1 6 (by omega) hnt0 (by simpa using hnf2 1 (by omega))
      have hpt3_p := posMemP_jump2 6 (by omega) hpt1 (by simpa using h3t)
      have h4f : (((4 : ℕ) : ZMod 6), false) ∈ burnSet (prismGraph 6 (by omega)) (prismBaseSeed 6) 4 := by
        convert hnf2 2 (by omega) using 2
        have h60 : ((6 : ℕ) : ZMod 6) = 0 := ZMod.natCast_self 6
        push_cast at h60 ⊢; linear_combination h60
      have hv : x.val < 6 := ZMod.val_lt x
      have hx := (ZMod.natCast_zmod_val x).symm
      cases b with
      | false =>
        by_cases hv2 : x.val = 2
        · have hs4 : prismBaseSeed 6 4 = (x, false) := by
            simp [prismBaseSeed]
            rw [hx, hv2]
            have h60 : ((6 : ℕ) : ZMod 6) = 0 := ZMod.natCast_self 6
            push_cast at h60 ⊢; linear_combination -h60
          rw [← hs4]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hv1 : x.val ≤ 1
          · rw [hx]; exact mem_propStep_of_mem _ (hpf1 x.val hv1)
          · by_cases hv4 : 4 ≤ x.val
            · rw [zmod_eq_neg_sub 6 x (by omega)]
              exact mem_propStep_of_mem _ (hnf2 (6 - x.val) (by omega))
            · have hv3 : x.val = 3 := by omega
              rw [hx, hv3]
              refine prism_burn_rung_horz 6 (by omega) (y := ((4 : ℕ) : ZMod 6)) ?_ h4f h3t
              left; push_cast; ring
      | true =>
        refine Finset.mem_insert_of_mem ?_
        by_cases hv3 : x.val ≤ 3
        · rw [hx]; exact hpt3_p x.val hv3
        · by_cases hv5 : 5 ≤ x.val
          · rw [zmod_eq_neg_sub 6 x (by omega)]
            exact hnt1_p (6 - x.val) (by omega)
          · have hv4 : x.val = 4 := by omega
            rw [hx, hv4]
            refine prism_burn_rung_horz 6 (by omega) (y := ((3 : ℕ) : ZMod 6)) ?_ h3t h4f
            right; push_cast; ring
    · have hk4 : 4 ≤ k := by omega
      by_cases hkeven : k % 2 = 0
      · let q := k / 2
        have hq_def : q = k / 2 := rfl
        have hkeq : k = 2 * q := by omega
        have hq2 : 2 ≤ q := by omega
        have ht_eq : k + 1 = 2 * q + 1 := by omega
        rcases (prismBase_inv n hn q hq2).1 with ⟨hnf, hpf, htipf, hnt, hpt⟩
        rw [← ht_eq] at hnf hpf htipf hnt hpt
        have hnf_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) false (2 * q) := by
          have h1 : (2 * q - 2) + 2 = 2 * q := by omega
          have htmp := negMemP_jump2 n hn hnf (by rw [h1]; exact htipf)
          rwa [h1] at htmp
        have hpf_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) false (2 * q - 2) := by
          have h1 : (2 * q - 3) + 1 = 2 * q - 2 := by omega
          rw [← h1]; exact posMemP_step1 n hn hpf (by rw [h1]; exact hpt (2 * q - 2) (by omega))
        have hnt_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) true (2 * q - 2) := by
          have h1 : (2 * q - 3) + 1 = 2 * q - 2 := by omega
          rw [← h1]; exact negMemP_step1 n hn hnt (by rw [h1]; exact hnf (2 * q - 2) (le_refl _))
        have h2qf_mem : (((2 * q : ℕ) : ZMod n), false) ∈ burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1) := by
          convert htipf using 2
          have hn0 : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
          have hsum : ((2 * q : ℕ) : ZMod n) + ((2 * q : ℕ) : ZMod n) = 0 := by
            rw [← hn0, ← Nat.cast_add]; congr 1; omega
          linear_combination hsum
        have hv : x.val < n := ZMod.val_lt x
        cases b with
        | false =>
          refine Finset.mem_insert_of_mem ?_
          by_cases hle : x.val ≤ 2 * q - 2
          · rw [← ZMod.natCast_zmod_val x]; exact hpf_p x.val hle
          · by_cases hge : 2 * q ≤ x.val
            · rw [zmod_eq_neg_sub n x (by omega)]
              exact hnf_p (n - x.val) (by omega)
            · have hmid : x.val = 2 * q - 1 := by omega
              rw [← ZMod.natCast_zmod_val x, hmid]
              refine prism_burn_rung_horz n hn (y := ((2 * q : ℕ) : ZMod n)) ?_
                h2qf_mem (hpt (2 * q - 1) (le_refl _))
              left
              have hsub1 : (2 * q - 1) + 1 = 2 * q := by omega
              rw [← hsub1]; push_cast; ring
        | true =>
          by_cases hseed : x.val = 2 * q + 1
          · have hs : prismBaseSeed n (k + 1) = (x, true) := by
              unfold prismBaseSeed
              have h1 : ¬ (k + 1 = 0) := by omega
              have h2 : (k + 1) % 2 = 1 := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [← ZMod.natCast_zmod_val x, hseed, ht_eq]
            rw [← hs]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hle : x.val ≤ 2 * q - 1
            · rw [← ZMod.natCast_zmod_val x]
              exact mem_propStep_of_mem _ (hpt x.val hle)
            · by_cases hge : 2 * q + 2 ≤ x.val
              · rw [zmod_eq_neg_sub n x (by omega)]
                exact hnt_p (n - x.val) (by omega)
              · have hmid : x.val = 2 * q := by omega
                rw [← ZMod.natCast_zmod_val x, hmid]
                refine prism_burn_rung_horz n hn (y := ((2 * q - 1 : ℕ) : ZMod n)) ?_
                  (hpt (2 * q - 1) (le_refl _)) h2qf_mem
                right
                have hsub1 : (2 * q - 1) + 1 = 2 * q := by omega
                have hc : ((2 * q : ℕ) : ZMod n) = (((2 * q - 1 : ℕ) : ZMod n)) + 1 := by
                  rw [← hsub1]; push_cast; ring
                linear_combination -hc
      · let q := k / 2
        have hq_def : q = k / 2 := rfl
        have hkeq : k = 2 * q + 1 := by omega
        have hq2 : 2 ≤ q := by omega
        have ht_eq : k + 1 = 2 * q + 2 := by omega
        rcases (prismBase_inv n hn q hq2).2 with ⟨hnf, hpf, hnt, hpt, htipt⟩
        rw [← ht_eq] at hnf hpf hnt hpt htipt
        have hpf_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) false (2 * q - 1) := by
          have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
          rw [← h1]; exact posMemP_step1 n hn hpf (by rw [h1]; exact hpt (2 * q - 1) (le_refl _))
        have hnt_p : negMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) true (2 * q - 1) := by
          have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
          rw [← h1]; exact negMemP_step1 n hn hnt (by rw [h1]; exact hnf (2 * q - 1) (by omega))
        have hpt_p : posMemP n (propStep (prismGraph n hn) (burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1))) true (2 * q + 1) := by
          have h1 : (2 * q - 1) + 2 = 2 * q + 1 := by omega
          rw [← h1]; exact posMemP_jump2 n hn hpt (by rw [h1]; exact htipt)
        have h2q2f_mem : (((2 * q + 2 : ℕ) : ZMod n), false) ∈ burnSet (prismGraph n hn) (prismBaseSeed n) (k + 1) := by
          convert hnf (2 * q) (le_refl _) using 2
          have hn0 : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
          have hsum : ((2 * q + 2 : ℕ) : ZMod n) + ((2 * q : ℕ) : ZMod n) = 0 := by
            rw [← hn0, ← Nat.cast_add]; congr 1; omega
          linear_combination hsum
        have hv : x.val < n := ZMod.val_lt x
        cases b with
        | false =>
          by_cases hseed : x.val = 2 * q
          · have hs : prismBaseSeed n (k + 1) = (x, false) := by
              unfold prismBaseSeed
              have h1 : ¬ (k + 1 = 0) := by omega
              have h2 : ¬ ((k + 1) % 2 = 1) := by omega
              simp only [h1, h2, ↓reduceIte]
              rw [← ZMod.natCast_zmod_val x, hseed, ht_eq]
              congr 1
              have hn0 : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
              have hsum : ((2 * q : ℕ) : ZMod n) + ((2 * q + 2 : ℕ) : ZMod n) = 0 := by
                rw [← hn0, ← Nat.cast_add]; congr 1; omega
              linear_combination -hsum
            rw [← hs]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hle : x.val ≤ 2 * q - 1
            · rw [← ZMod.natCast_zmod_val x]; exact hpf_p x.val hle
            · by_cases hge : 2 * q + 2 ≤ x.val
              · rw [zmod_eq_neg_sub n x (by omega)]
                exact mem_propStep_of_mem _ (hnf (n - x.val) (by omega))
              · have hmid : x.val = 2 * q + 1 := by omega
                rw [← ZMod.natCast_zmod_val x, hmid]
                refine prism_burn_rung_horz n hn (y := ((2 * q + 2 : ℕ) : ZMod n)) ?_
                  h2q2f_mem htipt
                left; push_cast; ring
        | true =>
          refine Finset.mem_insert_of_mem ?_
          by_cases hle : x.val ≤ 2 * q + 1
          · rw [← ZMod.natCast_zmod_val x]; exact hpt_p x.val hle
          · by_cases hge : 2 * q + 3 ≤ x.val
            · rw [zmod_eq_neg_sub n x (by omega)]
              exact hnt_p (n - x.val) (by omega)
            · have hmid : x.val = 2 * q + 2 := by omega
              rw [← ZMod.natCast_zmod_val x, hmid]
              refine prism_burn_rung_horz n hn (y := ((2 * q + 1 : ℕ) : ZMod n)) ?_
                htipt h2q2f_mem
              right; push_cast; ring

theorem prism_odd_b2_exact (k : ℕ) (hk : 1 ≤ k) :
    HasExactB2 (prismGraph (2 * k + 1) (by omega)) (k + 3) :=
  ⟨prism_odd_b2_upper_bound k hk, prism_odd_b2_lower_bound k hk⟩

theorem prism_even_b2_exact (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    HasExactB2 (prismGraph (2 * k) (by omega)) (k + 2) :=
  ⟨prism_even_b2_upper_bound k hk, prism_even_b2_lower_bound k hk⟩

theorem prism_b2_exact_all (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    HasExactB2 (prismGraph n hn) ((n + 1) / 2 + 2) := by
  by_cases hodd : n % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hTeq : (2 * k + 1 + 1) / 2 + 2 = k + 3 := by omega
    rw [hTeq]
    exact prism_odd_b2_exact k hk1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have : NeZero k := ⟨by omega⟩
    have hTeq : (2 * k + 1) / 2 + 2 = k + 2 := by omega
    rw [hTeq]
    exact prism_even_b2_exact k hk2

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
    · exact hnm3 (by linear_combination h2 - h1)
    · exact hnm1 (by linear_combination h2 - h1)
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


def pos0M (n : ℕ) (B : Finset (ZMod (2 * n))) (L : ℕ) : Prop :=
  ∀ a ≤ L, (((a : ℕ) : ZMod (2 * n))) ∈ B

def neg0M (n : ℕ) (B : Finset (ZMod (2 * n))) (L : ℕ) : Prop :=
  ∀ a ≤ L, (-(((a : ℕ) : ZMod (2 * n)))) ∈ B

def posNM (n : ℕ) (B : Finset (ZMod (2 * n))) (L : ℕ) : Prop :=
  ∀ a ≤ L, ((n : ZMod (2 * n)) + (((a : ℕ) : ZMod (2 * n)))) ∈ B

def negNM (n : ℕ) (B : Finset (ZMod (2 * n))) (L : ℕ) : Prop :=
  ∀ a ≤ L, ((n : ZMod (2 * n)) - (((a : ℕ) : ZMod (2 * n)))) ∈ B

lemma pos0M_mono {n : ℕ} {B B' : Finset (ZMod (2 * n))} (hsub : B ⊆ B') {L : ℕ}
    (h : pos0M n B L) : pos0M n B' L := fun a ha => hsub (h a ha)

lemma neg0M_mono {n : ℕ} {B B' : Finset (ZMod (2 * n))} (hsub : B ⊆ B') {L : ℕ}
    (h : neg0M n B L) : neg0M n B' L := fun a ha => hsub (h a ha)

lemma posNM_mono {n : ℕ} {B B' : Finset (ZMod (2 * n))} (hsub : B ⊆ B') {L : ℕ}
    (h : posNM n B L) : posNM n B' L := fun a ha => hsub (h a ha)

lemma negNM_mono {n : ℕ} {B B' : Finset (ZMod (2 * n))} (hsub : B ⊆ B') {L : ℕ}
    (h : negNM n B L) : negNM n B' L := fun a ha => hsub (h a ha)

lemma mobius_2n_zero (n : ℕ) : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  have h : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
  push_cast at h
  linear_combination h

lemma mobius_burn_sandwich (n : ℕ) [NeZero (2 * n)] (hn : 3 ≤ n)
    {B : Finset (ZMod (2 * n))} {x : ZMod (2 * n)}
    (h1 : x - 1 ∈ B) (h2 : x + 1 ∈ B) :
    x ∈ propStep (mobiusGraph n hn) B := by
  have hne : x - 1 ≠ x + 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
      simpa using (show (2 : ZMod (2 * n)) = 0 by linear_combination -h)
    exact zmod_natCast_ne_zero (by omega) (by omega) h2z
  refine mem_propStep_of_two_nbrs (mobiusGraph n hn) hne ?_ ?_ h1 h2
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

lemma mobius_burn_spoke_horz (n : ℕ) [NeZero (2 * n)] (hn : 3 ≤ n)
    {B : Finset (ZMod (2 * n))} {x y : ZMod (2 * n)}
    (hxy : y = x + 1 ∨ y = x - 1)
    (h1 : y ∈ B) (h2 : x + (n : ZMod (2 * n)) ∈ B) :
    x ∈ propStep (mobiusGraph n hn) B := by
  have hne : y ≠ x + (n : ZMod (2 * n)) := by
    intro h
    rcases hxy with rfl | rfl
    · have hc : ((n - 1 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have h0 : ((n - 1 : ℕ) : ZMod (2 * n)) = 0 := by rw [hc]; linear_combination -h
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
    · have hc : ((n + 1 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) + 1 := by push_cast; ring
      have h0 : ((n + 1 : ℕ) : ZMod (2 * n)) = 0 := by rw [hc]; linear_combination -h
      exact zmod_natCast_ne_zero (by omega) (by omega) h0
  refine mem_propStep_of_two_nbrs (mobiusGraph n hn) hne ?_ ?_ h1 h2
  · rcases hxy with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (Or.inl hneg)
  · exact Or.inr (Or.inr rfl)

lemma pos0M_jump2 (n : ℕ) [NeZero (2 * n)] (hn : 3 ≤ n) {B : Finset (ZMod (2 * n))} {L : ℕ}
    (hL : pos0M n B L) (htip : (((L + 2 : ℕ) : ZMod (2 * n))) ∈ B) :
    pos0M n (propStep (mobiusGraph n hn) B) (L + 2) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · by_cases ha2 : a = L + 2
    · subst ha2; exact mem_propStep_of_mem _ htip
    · have ha1 : a = L + 1 := by omega
      subst ha1
      refine mobius_burn_sandwich n hn ?_ ?_
      · convert hL L (le_refl L) using 1; push_cast; ring
      · convert htip using 1; push_cast; ring

lemma neg0M_jump2 (n : ℕ) [NeZero (2 * n)] (hn : 3 ≤ n) {B : Finset (ZMod (2 * n))} {L : ℕ}
    (hL : neg0M n B L) (htip : (-(((L + 2 : ℕ) : ZMod (2 * n)))) ∈ B) :
    neg0M n (propStep (mobiusGraph n hn) B) (L + 2) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · by_cases ha2 : a = L + 2
    · subst ha2; exact mem_propStep_of_mem _ htip
    · have ha1 : a = L + 1 := by omega
      subst ha1
      refine mobius_burn_sandwich n hn ?_ ?_
      · convert htip using 1; push_cast; ring
      · convert hL L (le_refl L) using 1; push_cast; ring

lemma posNM_step1 (n : ℕ) [NeZero (2 * n)] (hn : 3 ≤ n) {B : Finset (ZMod (2 * n))} {L : ℕ}
    (hL : posNM n B L) (hspoke : (((L + 1 : ℕ) : ZMod (2 * n))) ∈ B) :
    posNM n (propStep (mobiusGraph n hn) B) (L + 1) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · have ha1 : a = L + 1 := by omega
    subst ha1
    have h2n := mobius_2n_zero n
    refine mobius_burn_spoke_horz n hn
      (y := (n : ZMod (2 * n)) + (((L : ℕ) : ZMod (2 * n)))) ?_ (hL L (le_refl L)) ?_
    · right; push_cast; ring
    · convert hspoke using 1; linear_combination h2n

lemma negNM_step1 (n : ℕ) [NeZero (2 * n)] (hn : 3 ≤ n) {B : Finset (ZMod (2 * n))} {L : ℕ}
    (hL : negNM n B L) (hspoke : (-(((L + 1 : ℕ) : ZMod (2 * n)))) ∈ B) :
    negNM n (propStep (mobiusGraph n hn) B) (L + 1) := by
  intro a ha
  by_cases hale : a ≤ L
  · exact mem_propStep_of_mem _ (hL a hale)
  · have ha1 : a = L + 1 := by omega
    subst ha1
    have h2n := mobius_2n_zero n
    refine mobius_burn_spoke_horz n hn
      (y := (n : ZMod (2 * n)) - (((L : ℕ) : ZMod (2 * n)))) ?_ (hL L (le_refl L)) ?_
    · left; push_cast; ring
    · convert hspoke using 1; linear_combination h2n

/-- Exact `b_2(M_6) = 3` (`M_6 ≅ K_{3,3}` contains `K_{2,3}` and achieves the zero-slack bound `k + 2 = 3`). -/
theorem mobius_m6_b2_exact :
    HasExactB2 (mobiusGraph 3 (by omega)) 3 := by
  constructor
  · let s6 : ℕ → ZMod (2 * 3) := fun t => if t = 0 then 0 else if t = 1 then 2 else 4
    refine ⟨s6, ?_⟩
    have h0_1 : (0 : ZMod (2 * 3)) ∈ burnSet (mobiusGraph 3 (by omega)) s6 1 := by
      have : s6 0 = 0 := rfl
      exact this ▸ Finset.mem_insert_self _ _
    have h0_2 : (0 : ZMod (2 * 3)) ∈ burnSet (mobiusGraph 3 (by omega)) s6 2 :=
      sub_burn_next _ _ 1 h0_1
    have h2_2 : (2 : ZMod (2 * 3)) ∈ burnSet (mobiusGraph 3 (by omega)) s6 2 := by
      have : s6 1 = 2 := rfl
      exact this ▸ Finset.mem_insert_self _ _
    have h1_p : (1 : ZMod (2 * 3)) ∈ propStep (mobiusGraph 3 (by omega)) (burnSet (mobiusGraph 3 (by omega)) s6 2) := by
      refine mobius_burn_sandwich 3 (by omega) ?_ ?_
      · convert h0_2 using 1; ring
      · convert h2_2 using 1; ring
    have h3_p : (3 : ZMod (2 * 3)) ∈ propStep (mobiusGraph 3 (by omega)) (burnSet (mobiusGraph 3 (by omega)) s6 2) := by
      refine mobius_burn_spoke_horz 3 (by omega) (y := (2 : ZMod (2 * 3))) (Or.inr rfl) h2_2 ?_
      exact h0_2
    have h5_p : (5 : ZMod (2 * 3)) ∈ propStep (mobiusGraph 3 (by omega)) (burnSet (mobiusGraph 3 (by omega)) s6 2) := by
      refine mobius_burn_spoke_horz 3 (by omega) (y := (0 : ZMod (2 * 3))) (Or.inl rfl) h0_2 ?_
      exact h2_2
    change insert (s6 2) (propStep (mobiusGraph 3 (by omega)) (burnSet (mobiusGraph 3 (by omega)) s6 2)) = Finset.univ
    refine Finset.eq_univ_iff_forall.mpr ?_
    intro x
    have hv : x.val < 6 := ZMod.val_lt x
    have hx := (ZMod.natCast_zmod_val x).symm
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 := by omega
    rcases hcases with h | h | h | h | h | h
    · rw [hx, h]; exact Finset.mem_insert_of_mem (mem_propStep_of_mem _ (by simpa using h0_2))
    · rw [hx, h]; exact Finset.mem_insert_of_mem (by simpa using h1_p)
    · rw [hx, h]; exact Finset.mem_insert_of_mem (mem_propStep_of_mem _ (by simpa using h2_2))
    · rw [hx, h]; exact Finset.mem_insert_of_mem (by simpa using h3_p)
    · have hs2 : s6 2 = x := by change (4 : ZMod (2 * 3)) = x; rw [hx, h]; norm_num
      rw [← hs2]; exact Finset.mem_insert_self _ _
    · rw [hx, h]; exact Finset.mem_insert_of_mem (by simpa using h5_p)
  · intro s T hBurn
    have : NeZero (2 * 3) := ⟨by omega⟩
    have hcard : Fintype.card (ZMod (2 * 3)) = 6 := by rw [ZMod.card]
    have h := cubic_b2_lower_bound (mobiusGraph 3 (by omega))
      (mobiusGraph_isCubic 3 (by omega)) (by omega) s T hBurn
    omega

def mobiusBaseSeed (n : ℕ) (t : ℕ) : ZMod (2 * n) :=
  if t = 0 then 0
  else if t = 1 then (n : ZMod (2 * n)) - 1
  else if t % 2 = 0 then (((t : ℕ) : ZMod (2 * n)))
  else -(((t : ℕ) : ZMod (2 * n)))

def mobiusZipperSeeds (n : ℕ) (t : ℕ) : ZMod (2 * n) :=
  let T := (n + 1) / 2 + 2
  if n % 2 = 1 ∧ 7 ≤ n ∧ t = T - 1 then
    let k := (n - 1) / 2
    if k % 2 = 1 then (((3 * k + 1 : ℕ) : ZMod (2 * n)))
    else (((k + 1 : ℕ) : ZMod (2 * n)))
  else
    mobiusBaseSeed n t

lemma mobiusBase_t3 (n : ℕ) [NeZero (2 * n)] (hn : 4 ≤ n) :
    let B := burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 3
    pos0M n B 0 ∧ neg0M n B 1 ∧ posNM n B 0 ∧ negNM n B 1 ∧
      (((2 : ℕ) : ZMod (2 * n))) ∈ B := by
  dsimp
  have h2n := mobius_2n_zero n
  have h0_1 : (0 : ZMod (2 * n)) ∈ burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 1 := by
    have : mobiusBaseSeed n 0 = 0 := by simp [mobiusBaseSeed]
    exact this ▸ Finset.mem_insert_self _ _
  have h0_2 : (0 : ZMod (2 * n)) ∈ burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 2 :=
    sub_burn_next _ _ 1 h0_1
  have hnm1_2 : (n : ZMod (2 * n)) - 1 ∈ burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 2 := by
    have : mobiusBaseSeed n 1 = (n : ZMod (2 * n)) - 1 := by simp [mobiusBaseSeed]
    exact this ▸ Finset.mem_insert_self _ _
  have hn_p2 : (n : ZMod (2 * n)) ∈ propStep (mobiusGraph n (by omega)) (burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 2) := by
    refine mobius_burn_spoke_horz n (by omega) (y := (n : ZMod (2 * n)) - 1) (Or.inr rfl) hnm1_2 ?_
    rw [h2n]; exact h0_2
  have hm1_p2 : (-(1 : ZMod (2 * n))) ∈ propStep (mobiusGraph n (by omega)) (burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 2) := by
    refine mobius_burn_spoke_horz n (by omega) (y := (0 : ZMod (2 * n))) (Or.inl (by ring)) h0_2 ?_
    have heq : -(1 : ZMod (2 * n)) + (n : ZMod (2 * n)) = (n : ZMod (2 * n)) - 1 := by ring
    rw [heq]; exact hnm1_2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have ha0 : a = 0 := by omega
    rw [ha0]
    exact sub_burn_next _ _ 2 (by simpa using h0_2)
  · intro a ha
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · exact sub_burn_next _ _ 2 (by simpa using h0_2)
    · exact Finset.mem_insert_of_mem (by simpa using hm1_p2)
  · intro a ha
    have ha0 : a = 0 := by omega
    rw [ha0]
    exact Finset.mem_insert_of_mem (by simpa using hn_p2)
  · intro a ha
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · exact Finset.mem_insert_of_mem (by simpa using hn_p2)
    · exact sub_burn_next _ _ 2 (by simpa using hnm1_2)
  · simp [burnSet, mobiusBaseSeed]

lemma mobiusBase_t4 (n : ℕ) [NeZero (2 * n)] (hn : 4 ≤ n) :
    let B := burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 4
    pos0M n B 2 ∧ neg0M n B 1 ∧ posNM n B 0 ∧ negNM n B 1 ∧
      (-(((3 : ℕ) : ZMod (2 * n)))) ∈ B := by
  dsimp
  rcases mobiusBase_t3 n hn with ⟨hp0, hn0, hpN, hnN, h2⟩
  have hp0_2 : pos0M n (propStep (mobiusGraph n (by omega)) (burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) 3)) 2 :=
    pos0M_jump2 n (by omega) hp0 (by simpa using h2)
  refine ⟨pos0M_mono (Finset.subset_insert _ _) hp0_2,
          neg0M_mono (sub_burn_next _ _ 3) hn0,
          posNM_mono (sub_burn_next _ _ 3) hpN,
          negNM_mono (sub_burn_next _ _ 3) hnN, ?_⟩
  simp [burnSet, mobiusBaseSeed]

lemma mobiusBase_inv_aux (n : ℕ) [NeZero (2 * n)] (hn : 4 ≤ n) (hn3 : 3 ≤ n) (m : ℕ) (hm : 2 ≤ m) :
    (let B_odd := burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * m + 1)
     pos0M n B_odd (2 * m - 2) ∧ neg0M n B_odd (2 * m - 1) ∧
     posNM n B_odd (2 * m - 3) ∧ negNM n B_odd (2 * m - 3) ∧
     (((2 * m : ℕ) : ZMod (2 * n))) ∈ B_odd) ∧
    (let B_even := burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * m + 2)
     pos0M n B_even (2 * m) ∧ neg0M n B_even (2 * m - 1) ∧
     posNM n B_even (2 * m - 2) ∧ negNM n B_even (2 * m - 2) ∧
     (-(((2 * m + 1 : ℕ) : ZMod (2 * n)))) ∈ B_even) := by
  have step_odd_to_even : ∀ k ≥ 2,
      (let B_odd := burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * k + 1)
       pos0M n B_odd (2 * k - 2) ∧ neg0M n B_odd (2 * k - 1) ∧
       posNM n B_odd (2 * k - 3) ∧ negNM n B_odd (2 * k - 3) ∧
       (((2 * k : ℕ) : ZMod (2 * n))) ∈ B_odd) →
      (let B_even := burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * k + 2)
       pos0M n B_even (2 * k) ∧ neg0M n B_even (2 * k - 1) ∧
       posNM n B_even (2 * k - 2) ∧ negNM n B_even (2 * k - 2) ∧
       (-(((2 * k + 1 : ℕ) : ZMod (2 * n)))) ∈ B_even) := by
    intro k hk ⟨hp0, hn0, hpN, hnN, htip⟩
    dsimp
    have h1 : (2 * k - 2) + 2 = 2 * k := by omega
    have h2 : (2 * k - 3) + 1 = 2 * k - 2 := by omega
    have hp0_p : pos0M n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * k + 1))) (2 * k) := by
      have htmp := pos0M_jump2 n hn3 hp0 (by rw [h1]; exact htip)
      rwa [h1] at htmp
    have hpN_p : posNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * k + 1))) (2 * k - 2) := by
      rw [← h2]; exact posNM_step1 n hn3 hpN (by rw [h2]; exact hp0 (2 * k - 2) (le_refl _))
    have hnN_p : negNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * k + 1))) (2 * k - 2) := by
      rw [← h2]; exact negNM_step1 n hn3 hnN (by rw [h2]; exact hn0 (2 * k - 2) (by omega))
    refine ⟨pos0M_mono (Finset.subset_insert _ _) hp0_p,
            neg0M_mono (sub_burn_next _ _ (2 * k + 1)) hn0,
            posNM_mono (Finset.subset_insert _ _) hpN_p,
            negNM_mono (Finset.subset_insert _ _) hnN_p, ?_⟩
    have hs : mobiusBaseSeed n (2 * k + 1) = -(((2 * k + 1 : ℕ) : ZMod (2 * n))) := by
      unfold mobiusBaseSeed
      have h1 : ¬ (2 * k + 1 = 0) := by omega
      have h2 : ¬ (2 * k + 1 = 1) := by omega
      have h3 : ¬ ((2 * k + 1) % 2 = 0) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    exact hs ▸ Finset.mem_insert_self _ _
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hodd :
          let B_odd := burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) 5
          pos0M n B_odd 2 ∧ neg0M n B_odd 3 ∧
          posNM n B_odd 1 ∧ negNM n B_odd 1 ∧
          (((4 : ℕ) : ZMod (2 * n))) ∈ B_odd := by
        dsimp
        rcases mobiusBase_t4 n hn with ⟨hp0, hn0, hpN, hnN, hm3⟩
        have hn0_3 := neg0M_jump2 n hn3 hn0 (by simpa using hm3)
        have hpN_1 := posNM_step1 n hn3 hpN (by simpa using hp0 1 (by omega))
        refine ⟨pos0M_mono (sub_burn_next _ _ 4) hp0,
                neg0M_mono (Finset.subset_insert _ _) hn0_3,
                posNM_mono (Finset.subset_insert _ _) hpN_1,
                negNM_mono (sub_burn_next _ _ 4) hnN, ?_⟩
        simp [burnSet, mobiusBaseSeed]
      exact ⟨hodd, step_odd_to_even 2 (by omega) hodd⟩
    · have hm2 : 2 ≤ m := by omega
      rcases ih hm2 with ⟨_, heven⟩
      dsimp at heven
      rcases heven with ⟨hp0, hn0, hpN, hnN, htip⟩
      have hodd_next :
          let B_odd := burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (2 * (m + 1) + 1)
          pos0M n B_odd (2 * (m + 1) - 2) ∧ neg0M n B_odd (2 * (m + 1) - 1) ∧
          posNM n B_odd (2 * (m + 1) - 3) ∧ negNM n B_odd (2 * (m + 1) - 3) ∧
          (((2 * (m + 1) : ℕ) : ZMod (2 * n))) ∈ B_odd := by
        have heq_t : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
        have heq1 : 2 * (m + 1) - 2 = 2 * m := by omega
        have heq2 : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
        have heq3 : 2 * (m + 1) - 3 = (2 * m - 2) + 1 := by omega
        dsimp
        rw [heq_t, heq1, heq2, heq3]
        have hn0_p := neg0M_jump2 n hn3 hn0 (by
          have : (2 * m - 1) + 2 = 2 * m + 1 := by omega
          rw [this]; exact htip)
        have hpN_p := posNM_step1 n hn3 hpN (by
          have : (2 * m - 2) + 1 = 2 * m - 1 := by omega
          rw [this]; exact hp0 (2 * m - 1) (by omega))
        have hnN_p := negNM_step1 n hn3 hnN (by
          have : (2 * m - 2) + 1 = 2 * m - 1 := by omega
          rw [this]; exact hn0 (2 * m - 1) (le_refl _))
        refine ⟨pos0M_mono (sub_burn_next _ _ (2 * m + 2)) hp0,
                neg0M_mono (Finset.subset_insert _ _) hn0_p,
                posNM_mono (Finset.subset_insert _ _) hpN_p,
                negNM_mono (Finset.subset_insert _ _) hnN_p, ?_⟩
        have hs : mobiusBaseSeed n (2 * m + 2) = (((2 * (m + 1) : ℕ) : ZMod (2 * n))) := by
          unfold mobiusBaseSeed
          have h1 : ¬ (2 * m + 2 = 0) := by omega
          have h2 : ¬ (2 * m + 2 = 1) := by omega
          have h3 : (2 * m + 2) % 2 = 0 := by omega
          have h4 : 2 * m + 2 = 2 * (m + 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          rw [h4]
        exact hs ▸ Finset.mem_insert_self _ _
      exact ⟨hodd_next, step_odd_to_even (m + 1) (by omega) hodd_next⟩

lemma mobiusBase_inv (n : ℕ) [NeZero (2 * n)] (hn : 4 ≤ n) (m : ℕ) (hm : 2 ≤ m) :
    (let B_odd := burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) (2 * m + 1)
     pos0M n B_odd (2 * m - 2) ∧ neg0M n B_odd (2 * m - 1) ∧
     posNM n B_odd (2 * m - 3) ∧ negNM n B_odd (2 * m - 3) ∧
     (((2 * m : ℕ) : ZMod (2 * n))) ∈ B_odd) ∧
    (let B_even := burnSet (mobiusGraph n (by omega)) (mobiusBaseSeed n) (2 * m + 2)
     pos0M n B_even (2 * m) ∧ neg0M n B_even (2 * m - 1) ∧
     posNM n B_even (2 * m - 2) ∧ negNM n B_even (2 * m - 2) ∧
     (-(((2 * m + 1 : ℕ) : ZMod (2 * n)))) ∈ B_even) :=
  mobiusBase_inv_aux n hn (by omega) m hm

theorem mobius_odd_b2_upper_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ s : ℕ → ZMod (2 * (2 * k + 1)),
      burnSet (mobiusGraph (2 * k + 1) (by omega)) s (k + 3) = Finset.univ := by
  set n := 2 * k + 1
  have hn4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨mobiusZipperSeeds n, ?_⟩
  have hpre : burnSet (mobiusGraph n hn3) (mobiusZipperSeeds n) (k + 2) =
      burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2) := by
    refine burnSet_congr_prefix _ (fun i hi => ?_)
    unfold mobiusZipperSeeds
    dsimp only
    have hcond : ¬ (n % 2 = 1 ∧ 7 ≤ n ∧ i = (n + 1) / 2 + 2 - 1) := by omega
    simp only [hcond, ↓reduceIte]
  change insert (mobiusZipperSeeds n (k + 2))
    (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusZipperSeeds n) (k + 2))) = Finset.univ
  rw [hpre]
  refine Finset.eq_univ_iff_forall.mpr ?_
  intro x
  have hv : x.val < 2 * n := ZMod.val_lt x
  by_cases hk2 : k = 2
  · subst hk2
    rcases mobiusBase_t4 5 (by omega) with ⟨hp0, hn0, hpN, hnN, hm3⟩
    have hn0_3 := neg0M_jump2 5 (by omega) hn0 (by simpa using hm3)
    have hpN_1 := posNM_step1 5 (by omega) hpN (by simpa using hp0 1 (by omega))
    refine Finset.mem_insert_of_mem ?_
    by_cases hv2 : x.val ≤ 2
    · rw [← ZMod.natCast_zmod_val x]; exact mem_propStep_of_mem _ (hp0 x.val hv2)
    · by_cases hv3 : x.val = 3
      · rw [← ZMod.natCast_zmod_val x, hv3]
        refine mobius_burn_sandwich 5 (by omega) ?_ ?_
        · convert hp0 2 (by omega) using 1; push_cast; ring
        · convert hnN 1 (by omega) using 1; push_cast; ring
      · by_cases hv5 : x.val ≤ 5
        · rw [zmod_2n_eq_n_sub 5 x hv5]
          exact mem_propStep_of_mem _ (hnN (5 - x.val) (by omega))
        · by_cases hv6 : x.val ≤ 6
          · rw [zmod_2n_eq_n_add 5 x (by omega)]
            exact hpN_1 (x.val - 5) (by omega)
          · rw [zmod_eq_neg_sub (2 * 5) x (by omega)]
            exact hn0_3 (10 - x.val) (by omega)
  · have hk3 : 3 ≤ k := by omega
    by_cases hkodd : k % 2 = 1
    · let q := (k - 1) / 2
      have hq_def : q = (k - 1) / 2 := rfl
      have hkeq : k = 2 * q + 1 := by omega
      have hmq2 : 2 ≤ q + 1 := by omega
      have ht_eq : k + 2 = 2 * (q + 1) + 1 := by omega
      rcases (mobiusBase_inv n hn4 (q + 1) hmq2).1 with ⟨hp0, hn0, hpN, hnN, htip⟩
      rw [← ht_eq] at hp0 hn0 hpN hnN htip
      have hp0_p : pos0M n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2))) (2 * q + 2) := by
        have h1 : (2 * (q + 1) - 2) + 2 = 2 * q + 2 := by omega
        have h2 : 2 * (q + 1) = 2 * q + 2 := by omega
        rw [← h1]; exact pos0M_jump2 n hn3 hp0 (by rw [h1, ← h2]; exact htip)
      have hpN_p : posNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2))) (2 * q) := by
        have h1 : (2 * (q + 1) - 3) + 1 = 2 * q := by omega
        have h2 : 2 * (q + 1) - 2 = 2 * q := by omega
        rw [← h1]; exact posNM_step1 n hn3 hpN (by rw [h1, ← h2]; exact hp0 _ (le_refl _))
      have hnN_p : negNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2))) (2 * q) := by
        have h1 : (2 * (q + 1) - 3) + 1 = 2 * q := by omega
        rw [← h1]; exact negNM_step1 n hn3 hnN (by rw [h1]; exact hn0 (2 * q) (by omega))
      by_cases hmid : x.val = 3 * k + 1
      · have hs_eq : mobiusZipperSeeds n (k + 2) = x := by
          unfold mobiusZipperSeeds
          have hn_mod : n % 2 = 1 := by omega
          have hn7 : 7 ≤ n := by omega
          have hT : (n + 1) / 2 + 2 - 1 = k + 2 := by omega
          have hk_div : (n - 1) / 2 = k := by omega
          simp [hn_mod, hn7, hT, hk_div, hkodd]
          rw [← ZMod.natCast_zmod_val x, hmid]
          push_cast; ring
        rw [← hs_eq]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hle1 : x.val ≤ 2 * q + 2
        · rw [← ZMod.natCast_zmod_val x]; exact hp0_p x.val hle1
        · by_cases hle2 : x.val ≤ n
          · rw [zmod_2n_eq_n_sub n x hle2]
            exact hnN_p (n - x.val) (by omega)
          · by_cases hle3 : x.val ≤ n + 2 * q
            · rw [zmod_2n_eq_n_add n x (by omega)]
              exact hpN_p (x.val - n) (by omega)
            · rw [zmod_eq_neg_sub (2 * n) x (by omega)]
              exact mem_propStep_of_mem _ (hn0 (2 * n - x.val) (by omega))
    · let q := k / 2
      have hq_def : q = k / 2 := rfl
      have hkeq : k = 2 * q := by omega
      have hq2 : 2 ≤ q := by omega
      have ht_eq : k + 2 = 2 * q + 2 := by omega
      rcases (mobiusBase_inv n hn4 q hq2).2 with ⟨hp0, hn0, hpN, hnN, htip⟩
      rw [← ht_eq] at hp0 hn0 hpN hnN htip
      have hn0_p : neg0M n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2))) (2 * q + 1) := by
        have h1 : (2 * q - 1) + 2 = 2 * q + 1 := by omega
        rw [← h1]; exact neg0M_jump2 n hn3 hn0 (by rw [h1]; exact htip)
      have hpN_p : posNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2))) (2 * q - 1) := by
        have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
        rw [← h1]; exact posNM_step1 n hn3 hpN (by rw [h1]; exact hp0 (2 * q - 1) (by omega))
      have hnN_p : negNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 2))) (2 * q - 1) := by
        have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
        rw [← h1]; exact negNM_step1 n hn3 hnN (by rw [h1]; exact hn0 (2 * q - 1) (le_refl _))
      by_cases hmid : x.val = k + 1
      · have hs_eq : mobiusZipperSeeds n (k + 2) = x := by
          unfold mobiusZipperSeeds
          have hn_mod : n % 2 = 1 := by omega
          have hn7 : 7 ≤ n := by omega
          have hT : (n + 1) / 2 + 2 - 1 = k + 2 := by omega
          have hk_div : (n - 1) / 2 = k := by omega
          simp [hn_mod, hn7, hT, hk_div, hkodd]
          rw [← ZMod.natCast_zmod_val x, hmid]
          push_cast; ring
        rw [← hs_eq]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases hle1 : x.val ≤ 2 * q
        · rw [← ZMod.natCast_zmod_val x]; exact mem_propStep_of_mem _ (hp0 x.val hle1)
        · by_cases hle2 : x.val ≤ n
          · rw [zmod_2n_eq_n_sub n x hle2]
            exact hnN_p (n - x.val) (by omega)
          · by_cases hle3 : x.val ≤ n + (2 * q - 1)
            · rw [zmod_2n_eq_n_add n x (by omega)]
              exact hpN_p (x.val - n) (by omega)
            · rw [zmod_eq_neg_sub (2 * n) x (by omega)]
              exact hn0_p (2 * n - x.val) (by omega)

theorem mobius_even_b2_upper_bound (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ∃ s : ℕ → ZMod (2 * (2 * k)),
      burnSet (mobiusGraph (2 * k) (by omega)) s (k + 2) = Finset.univ := by
  set n := 2 * k
  have hn4 : 4 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨mobiusBaseSeed n, ?_⟩
  change insert (mobiusBaseSeed n (k + 1))
    (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) = Finset.univ
  refine Finset.eq_univ_iff_forall.mpr ?_
  intro x
  have hv : x.val < 2 * n := ZMod.val_lt x
  have h2n := mobius_2n_zero n
  by_cases hk2 : k = 2
  · subst hk2
    rcases mobiusBase_t3 4 (by omega) with ⟨hp0, hn0, hpN, hnN, h2⟩
    have hp0_2 := pos0M_jump2 4 (by omega) hp0 (by simpa using h2)
    have h80 : ((8 : ℕ) : ZMod (2 * 4)) = 0 := ZMod.natCast_self 8
    push_cast at h80
    by_cases hv5 : x.val = 5
    · have hs3 : mobiusBaseSeed 4 3 = x := by
        simp [mobiusBaseSeed]
        rw [← ZMod.natCast_zmod_val x, hv5]
        push_cast; linear_combination -h80
      rw [← hs3]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      by_cases hv2 : x.val ≤ 2
      · rw [← ZMod.natCast_zmod_val x]; exact hp0_2 x.val hv2
      · by_cases hv4 : x.val ≤ 4
        · rw [zmod_2n_eq_n_sub 4 x hv4]
          exact mem_propStep_of_mem _ (hnN (4 - x.val) (by omega))
        · by_cases hv6 : x.val = 6
          · rw [← ZMod.natCast_zmod_val x, hv6]
            refine mobius_burn_spoke_horz 4 (by omega) (y := -(((1 : ℕ) : ZMod (2 * 4))))
              (Or.inl (by push_cast; linear_combination -h80)) (hn0 1 (by omega)) ?_
            convert h2 using 1; push_cast; linear_combination h80
          · rw [zmod_eq_neg_sub (2 * 4) x (by omega)]
            exact mem_propStep_of_mem _ (hn0 (8 - x.val) (by omega))
  · by_cases hk3 : k = 3
    · subst hk3
      rcases mobiusBase_t4 6 (by omega) with ⟨hp0, hn0, hpN, hnN, hm3⟩
      have hn0_3 := neg0M_jump2 6 (by omega) hn0 (by simpa using hm3)
      have hpN_1 := posNM_step1 6 (by omega) hpN (by simpa using hp0 1 (by omega))
      have h12_0 : ((12 : ℕ) : ZMod (2 * 6)) = 0 := ZMod.natCast_self 12
      push_cast at h12_0
      by_cases hv4 : x.val = 4
      · rw [← ZMod.natCast_zmod_val x, hv4]
        simp [mobiusBaseSeed]
      · refine Finset.mem_insert_of_mem ?_
        by_cases hv2 : x.val ≤ 2
        · rw [← ZMod.natCast_zmod_val x]; exact mem_propStep_of_mem _ (hp0 x.val hv2)
        · by_cases hv3 : x.val = 3
          · rw [← ZMod.natCast_zmod_val x, hv3]
            refine mobius_burn_spoke_horz 6 (by omega) (y := (((2 : ℕ) : ZMod (2 * 6))))
              (Or.inr (by push_cast; ring)) (hp0 2 (by omega)) ?_
            convert hm3 using 1; push_cast; linear_combination h12_0
          · by_cases hv6 : x.val ≤ 6
            · rw [zmod_2n_eq_n_sub 6 x hv6]
              exact mem_propStep_of_mem _ (hnN (6 - x.val) (by omega))
            · by_cases hv7 : x.val ≤ 7
              · rw [zmod_2n_eq_n_add 6 x (by omega)]
                exact hpN_1 (x.val - 6) (by omega)
              · by_cases hv8 : x.val = 8
                · rw [← ZMod.natCast_zmod_val x, hv8]
                  refine mobius_burn_spoke_horz 6 (by omega) (y := -(((3 : ℕ) : ZMod (2 * 6))))
                    (Or.inl (by push_cast; linear_combination -h12_0)) hm3 ?_
                  convert hp0 2 (by omega) using 1; push_cast; linear_combination h12_0
                · rw [zmod_eq_neg_sub (2 * 6) x (by omega)]
                  exact hn0_3 (12 - x.val) (by omega)
    · have hk4 : 4 ≤ k := by omega
      by_cases hkeven : k % 2 = 0
      · let q := k / 2
        have hq_def : q = k / 2 := rfl
        have hkeq : k = 2 * q := by omega
        have hq2 : 2 ≤ q := by omega
        have ht_eq : k + 1 = 2 * q + 1 := by omega
        rcases (mobiusBase_inv n hn4 q hq2).1 with ⟨hp0, hn0, hpN, hnN, htip⟩
        rw [← ht_eq] at hp0 hn0 hpN hnN htip
        have hp0_p : pos0M n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) (2 * q) := by
          have h1 : (2 * q - 2) + 2 = 2 * q := by omega
          rw [← h1]; exact pos0M_jump2 n hn3 hp0 (by rw [h1]; exact htip)
        have hpN_p : posNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) (2 * q - 2) := by
          have h1 : (2 * q - 3) + 1 = 2 * q - 2 := by omega
          rw [← h1]; exact posNM_step1 n hn3 hpN (by rw [h1]; exact hp0 (2 * q - 2) (le_refl _))
        have hnN_p : negNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) (2 * q - 2) := by
          have h1 : (2 * q - 3) + 1 = 2 * q - 2 := by omega
          rw [← h1]; exact negNM_step1 n hn3 hnN (by rw [h1]; exact hn0 (2 * q - 2) (by omega))
        have h8q0 : ((8 * q : ℕ) : ZMod (2 * n)) = 0 := by
          have : 2 * n = 8 * q := by omega
          rw [← this]; exact ZMod.natCast_self (2 * n)
        by_cases hseed : x.val = 6 * q - 1
        · have hs_eq : mobiusBaseSeed n (k + 1) = x := by
            unfold mobiusBaseSeed
            have h1 : ¬ (k + 1 = 0) := by omega
            have h2 : ¬ (k + 1 = 1) := by omega
            have h3 : ¬ ((k + 1) % 2 = 0) := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            rw [← ZMod.natCast_zmod_val x, hseed, hkeq]
            have hsum : (((6 * q - 1 : ℕ) : ZMod (2 * n))) + (((2 * q + 1 : ℕ) : ZMod (2 * n))) = 0 := by
              rw [← Nat.cast_add]
              have hnat : (6 * q - 1) + (2 * q + 1) = 8 * q := by omega
              rw [hnat]; exact h8q0
            linear_combination -hsum
          rw [← hs_eq]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hle1 : x.val ≤ 2 * q
          · rw [← ZMod.natCast_zmod_val x]; exact hp0_p x.val hle1
          · by_cases heq1 : x.val = 2 * q + 1
            · rw [← ZMod.natCast_zmod_val x, heq1]
              refine mobius_burn_spoke_horz n hn3 (y := (((2 * q : ℕ) : ZMod (2 * n))))
                (Or.inr (by push_cast; ring)) htip ?_
              have heq : (((2 * q + 1 : ℕ) : ZMod (2 * n))) + (n : ZMod (2 * n)) = -(((2 * q - 1 : ℕ) : ZMod (2 * n))) := by
                have hnat : (2 * q + 1) + n + (2 * q - 1) = 8 * q := by omega
                have hc : ((( (2 * q + 1) + n + (2 * q - 1) : ℕ) : ZMod (2 * n))) = 0 := by rw [hnat]; exact h8q0
                push_cast at hc ⊢; linear_combination hc
              rw [heq]; exact hn0 (2 * q - 1) (le_refl _)
            · by_cases hle2 : x.val ≤ n
              · rw [zmod_2n_eq_n_sub n x hle2]
                exact hnN_p (n - x.val) (by omega)
              · by_cases hle3 : x.val ≤ n + (2 * q - 2)
                · rw [zmod_2n_eq_n_add n x (by omega)]
                  exact hpN_p (x.val - n) (by omega)
                · by_cases heq2 : x.val = 6 * q
                  · rw [← ZMod.natCast_zmod_val x, heq2]
                    refine mobius_burn_spoke_horz n hn3 (y := -(((2 * q - 1 : ℕ) : ZMod (2 * n))))
                      (Or.inl ?_) (hn0 (2 * q - 1) (le_refl _)) ?_
                    · have hc : ((2 * q - 1 : ℕ) : ZMod (2 * n)) = ((2 * q : ℕ) : ZMod (2 * n)) - 1 := by
                        rw [Nat.cast_sub (by omega)]; simp
                      rw [hc]; push_cast at h8q0 ⊢; linear_combination -h8q0
                    · have heq : (((6 * q : ℕ) : ZMod (2 * n))) + (n : ZMod (2 * n)) = (((2 * q : ℕ) : ZMod (2 * n))) := by
                        have hnat : 6 * q + n = 8 * q + 2 * q := by omega
                        have hc : (((6 * q + n : ℕ) : ZMod (2 * n))) = (((8 * q + 2 * q : ℕ) : ZMod (2 * n))) := by rw [hnat]
                        push_cast at hc h8q0 ⊢; linear_combination hc + h8q0
                      rw [heq]; exact htip
                  · rw [zmod_eq_neg_sub (2 * n) x (by omega)]
                    exact mem_propStep_of_mem _ (hn0 (2 * n - x.val) (by omega))
      · let q := (k - 1) / 2
        have hq_def : q = (k - 1) / 2 := rfl
        have hkeq : k = 2 * q + 1 := by omega
        have hq2 : 2 ≤ q := by omega
        have ht_eq : k + 1 = 2 * q + 2 := by omega
        rcases (mobiusBase_inv n hn4 q hq2).2 with ⟨hp0, hn0, hpN, hnN, htip⟩
        rw [← ht_eq] at hp0 hn0 hpN hnN htip
        have hn0_p : neg0M n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) (2 * q + 1) := by
          have h1 : (2 * q - 1) + 2 = 2 * q + 1 := by omega
          rw [← h1]; exact neg0M_jump2 n hn3 hn0 (by rw [h1]; exact htip)
        have hpN_p : posNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) (2 * q - 1) := by
          have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
          rw [← h1]; exact posNM_step1 n hn3 hpN (by rw [h1]; exact hp0 (2 * q - 1) (by omega))
        have hnN_p : negNM n (propStep (mobiusGraph n hn3) (burnSet (mobiusGraph n hn3) (mobiusBaseSeed n) (k + 1))) (2 * q - 1) := by
          have h1 : (2 * q - 2) + 1 = 2 * q - 1 := by omega
          rw [← h1]; exact negNM_step1 n hn3 hnN (by rw [h1]; exact hn0 (2 * q - 1) (le_refl _))
        have h8q4 : ((8 * q + 4 : ℕ) : ZMod (2 * n)) = 0 := by
          have : 2 * n = 8 * q + 4 := by omega
          rw [← this]; exact ZMod.natCast_self (2 * n)
        by_cases hseed : x.val = 2 * q + 2
        · have hs_eq : mobiusBaseSeed n (k + 1) = x := by
            unfold mobiusBaseSeed
            have h1 : ¬ (k + 1 = 0) := by omega
            have h2 : ¬ (k + 1 = 1) := by omega
            have h3 : (k + 1) % 2 = 0 := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            rw [← ZMod.natCast_zmod_val x, hseed, ht_eq]
          rw [← hs_eq]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hle1 : x.val ≤ 2 * q
          · rw [← ZMod.natCast_zmod_val x]; exact mem_propStep_of_mem _ (hp0 x.val hle1)
          · by_cases heq1 : x.val = 2 * q + 1
            · rw [← ZMod.natCast_zmod_val x, heq1]
              refine mobius_burn_spoke_horz n hn3 (y := (((2 * q : ℕ) : ZMod (2 * n))))
                (Or.inr (by push_cast; ring)) (hp0 (2 * q) (le_refl _)) ?_
              have heq : (((2 * q + 1 : ℕ) : ZMod (2 * n))) + (n : ZMod (2 * n)) = -(((2 * q + 1 : ℕ) : ZMod (2 * n))) := by
                have hnat : (2 * q + 1) + n + (2 * q + 1) = 8 * q + 4 := by omega
                have hc : ((( (2 * q + 1) + n + (2 * q + 1) : ℕ) : ZMod (2 * n))) = 0 := by rw [hnat]; exact h8q4
                push_cast at hc ⊢; linear_combination hc
              rw [heq]; exact htip
            · by_cases hle2 : x.val ≤ n
              · rw [zmod_2n_eq_n_sub n x hle2]
                exact hnN_p (n - x.val) (by omega)
              · by_cases hle3 : x.val ≤ n + (2 * q - 1)
                · rw [zmod_2n_eq_n_add n x (by omega)]
                  exact hpN_p (x.val - n) (by omega)
                · by_cases heq2 : x.val = 6 * q + 2
                  · rw [← ZMod.natCast_zmod_val x, heq2]
                    refine mobius_burn_spoke_horz n hn3 (y := -(((2 * q + 1 : ℕ) : ZMod (2 * n))))
                      (Or.inl (by push_cast at h8q4 ⊢; linear_combination -h8q4)) htip ?_
                    have heq : (((6 * q + 2 : ℕ) : ZMod (2 * n))) + (n : ZMod (2 * n)) = (((2 * q : ℕ) : ZMod (2 * n))) := by
                      have hnat : (6 * q + 2) + n = (8 * q + 4) + 2 * q := by omega
                      have hc : ((((6 * q + 2) + n : ℕ) : ZMod (2 * n))) = ((((8 * q + 4) + 2 * q : ℕ) : ZMod (2 * n))) := by rw [hnat]
                      push_cast at hc h8q4 ⊢; linear_combination hc + h8q4
                    rw [heq]; exact hp0 (2 * q) (le_refl _)
                  · rw [zmod_eq_neg_sub (2 * n) x (by omega)]
                    exact hn0_p (2 * n - x.val) (by omega)

theorem mobius_odd_b2_exact (k : ℕ) (hk : 2 ≤ k) :
    HasExactB2 (mobiusGraph (2 * k + 1) (by omega)) (k + 3) :=
  ⟨mobius_odd_b2_upper_bound k hk, mobius_odd_b2_lower_bound k hk⟩

theorem mobius_even_b2_exact (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    HasExactB2 (mobiusGraph (2 * k) (by omega)) (k + 2) :=
  ⟨mobius_even_b2_upper_bound k hk, mobius_even_b2_lower_bound k hk⟩

theorem mobius_b2_exact_all (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    HasExactB2 (mobiusGraph n (by omega)) ((n + 1) / 2 + 2) := by
  by_cases hodd : n % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have hTeq : (2 * k + 1 + 1) / 2 + 2 = k + 3 := by omega
    rw [hTeq]
    exact mobius_odd_b2_exact k hk2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hk2 : 2 ≤ k := by omega
    have : NeZero k := ⟨by omega⟩
    have hTeq : (2 * k + 1) / 2 + 2 = k + 2 := by omega
    rw [hTeq]
    exact mobius_even_b2_exact k hk2

end MobiusLadders

end PrismMobiusExactB2

#print axioms PrismMobiusExactB2.burnSet_card_le_cubic
#print axioms PrismMobiusExactB2.cubic_b2_lower_bound
#print axioms PrismMobiusExactB2.cubic_odd_half_lower_bound
#print axioms PrismMobiusExactB2.cubic_c4free_odd_half_lower_bound
#print axioms PrismMobiusExactB2.odd_half_zero_slack_all_rounds
#print axioms PrismMobiusExactB2.zeroSlackTubeGraph_b2_exact
#print axioms PrismMobiusExactB2.prism_odd_b2_lower_bound
#print axioms PrismMobiusExactB2.prism_even_b2_lower_bound
#print axioms PrismMobiusExactB2.prism_odd_b2_upper_bound
#print axioms PrismMobiusExactB2.prism_even_b2_upper_bound
#print axioms PrismMobiusExactB2.prism_odd_b2_exact
#print axioms PrismMobiusExactB2.prism_even_b2_exact
#print axioms PrismMobiusExactB2.prism_b2_exact_all
#print axioms PrismMobiusExactB2.mobius_m6_b2_exact
#print axioms PrismMobiusExactB2.mobius_odd_b2_lower_bound
#print axioms PrismMobiusExactB2.mobius_even_b2_lower_bound
#print axioms PrismMobiusExactB2.mobius_odd_b2_upper_bound
#print axioms PrismMobiusExactB2.mobius_even_b2_upper_bound
#print axioms PrismMobiusExactB2.mobius_odd_b2_exact
#print axioms PrismMobiusExactB2.mobius_even_b2_exact
#print axioms PrismMobiusExactB2.mobius_b2_exact_all
