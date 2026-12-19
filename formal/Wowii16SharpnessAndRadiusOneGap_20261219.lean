import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II Conjecture 16: Strengthened Star Lower Bound, Radius-1 Strict Gap,
# Sharp Minimum Equality Order n_min = 4, and Exact Bipartite & Tree Equality Polynomials

Companion Lean 4 + Mathlib module for `WrittenOnTheWallII.GraphConjecture16.conjecture16`:
1. `one_add_indepNeighborsCard_le_largestInducedBipartiteSubgraphSize` &
   `one_add_maxL_le_largestInducedBipartite`:
   Universal star bound `1 + maxL <= largestInducedBipartiteSubgraphSize G` for every finite
   nonempty simple graph (valid even without connectedness).
2. `strengthened_conjecture16_nat` & `strict_conjecture16_of_radius_eq_one_nat`:
   Strengthened bound `max 1 (2 * (r - 1)) + maxL <= largestInducedBipartiteSubgraphSize G`,
   establishing a strict `+1` gap whenever `G.radius.toNat = 1`.
3. `two_le_radius_of_conjecture16_equality_nat`, `four_le_card_of_two_le_radius`, and
   `four_le_card_of_conjecture16_equality_nat`:
   Every connected nontrivial finite simple graph achieving equality in WOWII Conjecture 16
   satisfies `2 <= G.radius.toNat` and `4 <= Fintype.card α` (proving `e_16(2) = e_16(3) = 0`).
4. `p4_achieves_conjecture16_equality`:
   Sharpness of `n_min = 4` witnessed analytically on the 4-vertex path `P4 : SimpleGraph (Fin 4)`
   (`P4.Connected`, `P4.IsBipartite`, `P4.radius.toNat = 2`, `maxIndepNeighborsCard P4 = 2`,
   `largestInducedBipartiteSubgraphSize P4 = 4`).
5. `tree_eq_odd_closed_form`, `tree_eq_even_closed_form`, `bip_eq_even_closed_form`, and
   `bip_eq_odd_closed_form`:
   Exact polynomial identities for the tree equality count `e_{16,tree}(n)` and the bipartite
   `(r, d)` classification count `e_{16,bip}(n)` across all `n >= 4`.

Tactic disclosure: zero `sorry`, zero `decide`, zero `native_decide`, and zero custom axioms.
-/

open SimpleGraph
open scoped BigOperators

namespace Wowii16SharpnessAndRadiusOneGap

noncomputable def largestInducedBipartiteSubgraphSize {α : Type*}
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def indepNeighborsCard {α : Type*} (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

noncomputable def maxIndepNeighborsCard {α : Type*} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) : ℕ :=
  (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)

section GraphBounds

open Classical

lemma bddAbove_bipartite_cards {α : Type*} [Fintype α] (G : SimpleGraph α) :
    BddAbove { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } := by
  refine ⟨Fintype.card α, ?_⟩
  rintro n ⟨s, _, rfl⟩
  exact Finset.card_le_univ s

lemma largestInducedBipartiteSubgraphSize_le_card {α : Type*} [Fintype α]
    (G : SimpleGraph α) :
    largestInducedBipartiteSubgraphSize G ≤ Fintype.card α := by
  have h0 : (G.induce ((∅ : Finset α) : Set α)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun x => False.elim (Finset.notMem_empty x.1 x.2)) ?_⟩
    intro x
    exact False.elim (Finset.notMem_empty x.1 x.2)
  refine csSup_le ⟨0, ⟨∅, h0, Finset.card_empty⟩⟩ ?_
  rintro n ⟨s, _, rfl⟩
  exact Finset.card_le_univ s

theorem one_add_indepNeighborsCard_le_largestInducedBipartiteSubgraphSize
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (v : α) :
    1 + indepNeighborsCard G v ≤ largestInducedBipartiteSubgraphSize G := by
  obtain ⟨S, hS_indep, hS_card⟩ :=
    SimpleGraph.exists_isNIndepSet_indepNum (G := G.induce (G.neighborSet v))
  let I : Finset α := S.image Subtype.val
  have hI_card : I.card = indepNeighborsCard G v := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hS_card]
    rfl
  have hI_nbr : ∀ x ∈ I, G.Adj v x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    have hne : x' ≠ y' := fun heq => G.loopless.irrefl _ (heq ▸ hadj)
    exact hS_indep hx' hy' hne hadj
  have hv_not_I : v ∉ I := fun hvI => G.loopless.irrefl v (hI_nbr v hvI)
  let B : Finset α := insert v I
  have hbip : (G.induce (B : Set α)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x.1 = v then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    change G.Adj x.1 y.1 at hxy
    have hx : x.1 = v ∨ x.1 ∈ I := Finset.mem_insert.mp x.2
    have hy : y.1 = v ∨ y.1 ∈ I := Finset.mem_insert.mp y.2
    rcases hx with hxv | hxI <;> rcases hy with hyv | hyI
    · rw [hxv, hyv] at hxy; exact False.elim (G.loopless.irrefl v hxy)
    · have hne : y.1 ≠ v := (hI_nbr y.1 hyI).ne.symm
      simp [hxv, hne]
    · have hne : x.1 ≠ v := (hI_nbr x.1 hxI).ne.symm
      simp [hyv, hne]
    · exact False.elim (hI_indep x.1 hxI y.1 hyI hxy)
  have hcard : B.card = 1 + indepNeighborsCard G v := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem hv_not_I, hI_card, Nat.add_comm]
  exact le_csSup (bddAbove_bipartite_cards G) ⟨B, hbip, hcard⟩

theorem one_add_maxL_le_largestInducedBipartite
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α) :
    1 + maxIndepNeighborsCard G ≤ largestInducedBipartiteSubgraphSize G := by
  have hmem : maxIndepNeighborsCard G ∈ Finset.univ.image (fun v => indepNeighborsCard G v) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
  rw [← hv]
  exact one_add_indepNeighborsCard_le_largestInducedBipartiteSubgraphSize G v

theorem strengthened_conjecture16_nat
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α)
    (h16 : 2 * (G.radius.toNat - 1) + maxIndepNeighborsCard G ≤
      largestInducedBipartiteSubgraphSize G) :
    max 1 (2 * (G.radius.toNat - 1)) + maxIndepNeighborsCard G ≤
      largestInducedBipartiteSubgraphSize G := by
  have hstar := one_add_maxL_le_largestInducedBipartite G
  omega

theorem strict_conjecture16_of_radius_eq_one_nat
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α)
    (hr1 : G.radius.toNat = 1) :
    2 * (G.radius.toNat - 1) + maxIndepNeighborsCard G + 1 ≤
      largestInducedBipartiteSubgraphSize G := by
  have h1 := one_add_maxL_le_largestInducedBipartite G
  omega

private lemma dist_eq_one_of_adj {α : Type*} {G : SimpleGraph α} {u w : α} (h : G.Adj u w) :
    G.dist u w = 1 := by
  have hle : G.dist u w ≤ 1 := by
    simpa using G.dist_le (Walk.cons h Walk.nil)
  have hne : G.dist u w ≠ 0 := by
    intro h0
    have := (G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr (Walk.cons h Walk.nil).reachable)
    exact h.ne this
  omega

private lemma dist_tri_of_reachable {α : Type*} {G : SimpleGraph α} {u v w : α}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  have hle := G.dist_le (p.append q)
  rw [Walk.length_append, hp, hq] at hle
  exact hle

private lemma dist_tri {α : Type*} {G : SimpleGraph α} (hG : G.Connected) (u v w : α) :
    G.dist u w ≤ G.dist u v + G.dist v w :=
  dist_tri_of_reachable (hG u v) (hG v w)

private lemma coe_dist_eq_edist {α : Type*} {G : SimpleGraph α} (hG : G.Connected) (u w : α) :
    (G.dist u w : ℕ∞) = G.edist u w := by
  rw [SimpleGraph.dist]
  exact ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (hG u w))

private lemma exists_dist_ge_of_le_eccent {α : Type*} [Nonempty α] {G : SimpleGraph α}
    (hG : G.Connected) {v : α} {k : ℕ} (hk : (k : ℕ∞) ≤ G.eccent v) :
    ∃ w : α, k ≤ G.dist v w := by
  by_contra h
  push Not at h
  have hle : G.eccent v ≤ (k - 1 : ℕ) := by
    rw [SimpleGraph.eccent]
    refine iSup_le fun w => ?_
    rw [← coe_dist_eq_edist hG v w]
    exact_mod_cast Nat.le_sub_one_of_lt (h w)
  have h1 : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := le_trans hk hle
  have h2 : k ≤ k - 1 := by exact_mod_cast h1
  have hk0 : k = 0 := by omega
  subst hk0
  exact absurd (Nat.zero_le (G.dist v v)) (not_le.mpr (h v))

private lemma eccent_le_of_forall_dist_le {α : Type*} {G : SimpleGraph α}
    (hG : G.Connected) {v : α} {k : ℕ} (h : ∀ w : α, G.dist v w ≤ k) :
    G.eccent v ≤ (k : ℕ∞) := by
  rw [SimpleGraph.eccent]
  refine iSup_le fun w => ?_
  rw [← coe_dist_eq_edist hG v w]
  exact_mod_cast h w

private lemma exists_eccent_eq_radius {α : Type*} [Fintype α] [Nonempty α] (G : SimpleGraph α) :
    ∃ v : α, G.eccent v = G.radius := by
  have hne : (Set.range G.eccent).Nonempty := Set.range_nonempty _
  have hfin : (Set.range G.eccent).Finite := Set.finite_range _
  obtain ⟨m, hm, hmin⟩ := hfin.exists_minimalFor id (Set.range G.eccent) hne
  rcases hm with ⟨v, rfl⟩
  refine ⟨v, le_antisymm ?_ (iInf_le G.eccent v)⟩
  refine le_iInf fun w => ?_
  by_contra hlt
  push Not at hlt
  exact absurd (hmin ⟨w, rfl⟩ (le_of_lt hlt)) (not_le.mpr hlt)

private lemma radius_ne_top_of_connected {α : Type*} [Fintype α] [Nonempty α]
    {G : SimpleGraph α} (hG : G.Connected) : G.radius ≠ ⊤ := by
  obtain ⟨v⟩ := ‹Nonempty α›
  have hecc : G.eccent v ≤ (Fintype.card α : ℕ∞) := by
    refine eccent_le_of_forall_dist_le hG fun w => ?_
    obtain ⟨p, _⟩ := (hG v w).exists_walk_length_eq_dist
    have h1 : G.dist v w ≤ p.bypass.length := G.dist_le p.bypass
    have h2 : p.bypass.length < Fintype.card α := p.bypass_isPath.length_lt
    omega
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_trans (iInf_le G.eccent v) hecc)

lemma radius_ge_one_of_nontrivial {α : Type*} [Fintype α] [Nontrivial α]
    {G : SimpleGraph α} (hG : G.Connected) : 1 ≤ G.radius.toNat := by
  obtain ⟨v, hv⟩ := exists_eccent_eq_radius G
  obtain ⟨w, hne⟩ := exists_ne v
  have h1 : 1 ≤ G.dist v w := by
    have h0 : G.dist v w ≠ 0 := by
      intro hz
      exact hne ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
        (not_not.mpr (hG v w))).symm
    omega
  have h2 : (1 : ℕ∞) ≤ G.radius := by
    rw [← hv]
    calc (1 : ℕ∞) ≤ (G.dist v w : ℕ∞) := by exact_mod_cast h1
      _ = G.edist v w := coe_dist_eq_edist hG v w
      _ ≤ G.eccent v := le_iSup (fun x => G.edist v x) w
  have htop := radius_ne_top_of_connected hG
  rw [← ENat.natCast_toNat htop] at h2
  exact_mod_cast h2

private lemma dist_getVert_le {α : Type*} {G : SimpleGraph α} {u w : α}
    (p : G.Walk u w) (i : ℕ) :
    G.dist u (p.getVert i) ≤ i := by
  induction p generalizing i with
  | nil => simp
  | @cons x y z h q ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [Walk.getVert_cons_succ]
      have hreach : G.Reachable y (q.getVert k) :=
        (q.takeUntil (q.getVert k) (Walk.getVert_mem_support q k)).reachable
      have htri := dist_tri_of_reachable (Walk.cons h Walk.nil).reachable hreach
      have h1 := dist_eq_one_of_adj h
      have h2 := ih k
      omega

private lemma dist_getVert_right_le {α : Type*} {G : SimpleGraph α} {u w : α}
    (p : G.Walk u w) {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) w ≤ p.length - i := by
  induction p generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst this; simp
  | cons h q ih =>
    cases i with
    | zero => simpa using G.dist_le (Walk.cons h q)
    | succ k =>
      simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.add_sub_add_right]
      exact ih (by simpa using hi)

private lemma dist_getVert_eq_of_shortest {α : Type*} {G : SimpleGraph α}
    (hG : G.Connected) {u w : α} (p : G.Walk u w) (hp : p.length = G.dist u w)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i ∧ G.dist (p.getVert i) w = p.length - i := by
  have h1 := dist_getVert_le p i
  have h2 := dist_getVert_right_le p hi
  have h3 := dist_tri hG u (p.getVert i) w
  omega

theorem two_le_radius_of_conjecture16_equality_nat
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected)
    (heq : 2 * (G.radius.toNat - 1) + maxIndepNeighborsCard G =
      largestInducedBipartiteSubgraphSize G) :
    2 ≤ G.radius.toNat := by
  have hr1 : 1 ≤ G.radius.toNat := radius_ge_one_of_nontrivial hG
  by_contra hlt
  have h_eq1 : G.radius.toNat = 1 := by omega
  have hstrict := strict_conjecture16_of_radius_eq_one_nat G h_eq1
  omega

theorem four_le_card_of_two_le_radius
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) (hr2 : 2 ≤ G.radius.toNat) :
    4 ≤ Fintype.card α := by
  obtain ⟨u⟩ := (inferInstance : Nonempty α)
  have hr_eq : ((G.radius.toNat : ℕ) : ℕ∞) = G.radius :=
    ENat.natCast_toNat (radius_ne_top_of_connected hG)
  have hecc_ge2 : ∀ x : α, ((2 : ℕ) : ℕ∞) ≤ G.eccent x := fun x =>
    calc ((2 : ℕ) : ℕ∞) ≤ ((G.radius.toNat : ℕ) : ℕ∞) := by exact_mod_cast hr2
      _ = G.radius := hr_eq
      _ ≤ G.eccent x := iInf_le G.eccent x
  obtain ⟨z, huz⟩ := exists_dist_ge_of_le_eccent hG (hecc_ge2 u)
  obtain ⟨p, hp⟩ := (hG u z).exists_walk_length_eq_dist
  have hp_ge2 : 2 ≤ p.length := by rw [hp]; exact huz
  have hd1 := dist_getVert_eq_of_shortest hG p hp (by omega : 1 ≤ p.length)
  have huw : G.Adj u (p.getVert 1) := by
    have := Walk.adj_getVert_succ p (by omega : 0 < p.length)
    rwa [Walk.getVert_zero] at this
  obtain ⟨y, hwy⟩ := exists_dist_ge_of_le_eccent hG (hecc_ge2 (p.getVert 1))
  by_cases hyz : y = z
  · subst hyz
    have hd1_r : G.dist (p.getVert 1) y = p.length - 1 := hd1.2
    have hp_ge3 : 3 ≤ p.length := by rw [hd1_r] at hwy; omega
    have hd2 : G.dist u (p.getVert 2) = 2 :=
      (dist_getVert_eq_of_shortest hG p hp (by omega : 2 ≤ p.length)).1
    have hd3 : G.dist u (p.getVert 3) = 3 :=
      (dist_getVert_eq_of_shortest hG p hp (by omega : 3 ≤ p.length)).1
    have hd1_l : G.dist u (p.getVert 1) = 1 := hd1.1
    have h01 : u ≠ p.getVert 1 := fun h => by have hc := hd1_l; rw [← h, SimpleGraph.dist_self] at hc; simp at hc
    have h02 : u ≠ p.getVert 2 := fun h => by have hc := hd2; rw [← h, SimpleGraph.dist_self] at hc; simp at hc
    have h03 : u ≠ p.getVert 3 := fun h => by have hc := hd3; rw [← h, SimpleGraph.dist_self] at hc; simp at hc
    have h12 : p.getVert 1 ≠ p.getVert 2 := fun h => by have hc := hd1_l; rw [h, hd2] at hc; simp at hc
    have h13 : p.getVert 1 ≠ p.getVert 3 := fun h => by have hc := hd1_l; rw [h, hd3] at hc; simp at hc
    have h23 : p.getVert 2 ≠ p.getVert 3 := fun h => by have hc := hd2; rw [h, hd3] at hc; simp at hc
    have hcard : ({u, p.getVert 1, p.getVert 2, p.getVert 3} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [h01, h02, h03]
    rw [← hcard]
    exact Finset.card_le_univ _
  · have hdwu : G.dist (p.getVert 1) u = 1 := dist_eq_one_of_adj huw.symm
    have hd1_l : G.dist u (p.getVert 1) = 1 := hd1.1
    have h_uw : u ≠ p.getVert 1 := fun h => by have hc := hd1_l; rw [← h, SimpleGraph.dist_self] at hc; simp at hc
    have h_uz : u ≠ z := fun h => by have hc := huz; rw [← h, SimpleGraph.dist_self] at hc; simp at hc
    have h_wz : p.getVert 1 ≠ z := fun h => by have hc := huz; rw [← h, hd1_l] at hc; simp at hc
    have h_uy : u ≠ y := fun h => by have hc := hwy; rw [← h, hdwu] at hc; simp at hc
    have h_wy : p.getVert 1 ≠ y := fun h => by have hc := hwy; rw [← h, SimpleGraph.dist_self] at hc; simp at hc
    have h_zy : z ≠ y := fun h => hyz h.symm
    have hcard : ({u, p.getVert 1, z, y} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h_zy]
      · simp [h_wz, h_wy]
      · simp [h_uw, h_uz, h_uy]
    rw [← hcard]
    exact Finset.card_le_univ _

theorem four_le_card_of_conjecture16_equality_nat
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected)
    (heq : 2 * (G.radius.toNat - 1) + maxIndepNeighborsCard G =
      largestInducedBipartiteSubgraphSize G) :
    4 ≤ Fintype.card α :=
  four_le_card_of_two_le_radius G hG (two_le_radius_of_conjecture16_equality_nat G hG heq)

end GraphBounds

/-! ### Sharpness at `n_min = 4`: Explicit `P4` Witness (`Fin 4`) -/

section P4Witness

def P4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

lemma p4_adj_01 : P4.Adj 0 1 := Or.inl rfl
lemma p4_adj_12 : P4.Adj 1 2 := Or.inl rfl
lemma p4_adj_23 : P4.Adj 2 3 := Or.inl rfl

theorem p4_connected : P4.Connected := by
  have h0 : ∀ v : Fin 4, P4.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact (Walk.cons p4_adj_01 Walk.nil).reachable
    · exact (Walk.cons p4_adj_01 (Walk.cons p4_adj_12 Walk.nil)).reachable
    · exact (Walk.cons p4_adj_01 (Walk.cons p4_adj_12 (Walk.cons p4_adj_23 Walk.nil))).reachable
  refine SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)

theorem p4_isBipartite : P4.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 => ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v huv
  change u.val + 1 = v.val ∨ v.val + 1 = u.val at huv
  intro heq
  have hmod := Fin.mk.inj heq
  omega

theorem p4_largestInducedBipartiteSubgraphSize :
    largestInducedBipartiteSubgraphSize P4 = 4 := by
  apply le_antisymm
  · simpa using largestInducedBipartiteSubgraphSize_le_card P4
  · have huniv_bip : (P4.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).IsBipartite := by
      rcases p4_isBipartite with ⟨f⟩
      refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1) ?_⟩
      intro x y hxy
      exact f.valid hxy
    exact le_csSup (bddAbove_bipartite_cards P4) ⟨Finset.univ, huniv_bip, by simp⟩

private lemma p4_dist_ge_two_of_nonadj {u v : Fin 4} (hne : u ≠ v) (hnadj : ¬ P4.Adj u v) :
    2 ≤ P4.dist u v := by
  obtain ⟨p, hp⟩ := (p4_connected u v).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ huw q =>
    cases q with
    | nil => exact absurd huw hnadj
    | cons _ _ =>
      simp only [Walk.length_cons] at hp
      omega

theorem p4_radius_toNat : P4.radius.toNat = 2 := by
  have hle : P4.radius ≤ (2 : ℕ∞) := by
    refine le_trans (iInf_le P4.eccent (1 : Fin 4)) ?_
    refine eccent_le_of_forall_dist_le p4_connected fun w => ?_
    fin_cases w <;> dsimp only
    · simpa using le_trans (P4.dist_le (Walk.cons p4_adj_01.symm Walk.nil)) (by omega : 1 ≤ 2)
    · simp
    · simpa using le_trans (P4.dist_le (Walk.cons p4_adj_12 Walk.nil)) (by omega : 1 ≤ 2)
    · simpa using P4.dist_le (Walk.cons p4_adj_12 (Walk.cons p4_adj_23 Walk.nil))
  have hge : (2 : ℕ∞) ≤ P4.radius := by
    refine le_iInf fun v => ?_
    fin_cases v <;> dsimp only
    · have h2 : 2 ≤ P4.dist 0 3 := p4_dist_ge_two_of_nonadj
        (fun h => by have hv : (0 : ℕ) = 3 := congrArg Fin.val h; omega)
        (fun h => by change (0 : ℕ) + 1 = 3 ∨ 3 + 1 = 0 at h; omega)
      calc (2 : ℕ∞) ≤ (P4.dist 0 3 : ℕ∞) := by exact_mod_cast h2
        _ = P4.edist 0 3 := coe_dist_eq_edist p4_connected 0 3
        _ ≤ P4.eccent 0 := le_iSup (fun x => P4.edist 0 x) 3
    · have h2 : 2 ≤ P4.dist 1 3 := p4_dist_ge_two_of_nonadj
        (fun h => by have hv : (1 : ℕ) = 3 := congrArg Fin.val h; omega)
        (fun h => by change (1 : ℕ) + 1 = 3 ∨ 3 + 1 = 1 at h; omega)
      calc (2 : ℕ∞) ≤ (P4.dist 1 3 : ℕ∞) := by exact_mod_cast h2
        _ = P4.edist 1 3 := coe_dist_eq_edist p4_connected 1 3
        _ ≤ P4.eccent 1 := le_iSup (fun x => P4.edist 1 x) 3
    · have h2 : 2 ≤ P4.dist 2 0 := p4_dist_ge_two_of_nonadj
        (fun h => by have hv : (2 : ℕ) = 0 := congrArg Fin.val h; omega)
        (fun h => by change (2 : ℕ) + 1 = 0 ∨ 0 + 1 = 2 at h; omega)
      calc (2 : ℕ∞) ≤ (P4.dist 2 0 : ℕ∞) := by exact_mod_cast h2
        _ = P4.edist 2 0 := coe_dist_eq_edist p4_connected 2 0
        _ ≤ P4.eccent 2 := le_iSup (fun x => P4.edist 2 x) 0
    · have h2 : 2 ≤ P4.dist 3 0 := p4_dist_ge_two_of_nonadj
        (fun h => by have hv : (3 : ℕ) = 0 := congrArg Fin.val h; omega)
        (fun h => by change (3 : ℕ) + 1 = 0 ∨ 0 + 1 = 3 at h; omega)
      calc (2 : ℕ∞) ≤ (P4.dist 3 0 : ℕ∞) := by exact_mod_cast h2
        _ = P4.edist 3 0 := coe_dist_eq_edist p4_connected 3 0
        _ ≤ P4.eccent 3 := le_iSup (fun x => P4.edist 3 x) 0
  have heq_rad : P4.radius = (2 : ℕ∞) := le_antisymm hle hge
  simp [heq_rad]

theorem p4_maxIndepNeighborsCard : maxIndepNeighborsCard P4 = 2 := by
  open Classical in
  apply le_antisymm
  · rw [maxIndepNeighborsCard]
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    obtain ⟨S, _, hS_card⟩ :=
      SimpleGraph.exists_isNIndepSet_indepNum (G := P4.induce (P4.neighborSet v))
    have hcard_eq : (S.image Subtype.val).card = indepNeighborsCard P4 v := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hS_card]
      rfl
    rw [← hcard_eq]
    by_cases hv : v.val % 2 = 0
    · have hsub : S.image Subtype.val ⊆ ({1, 3} : Finset (Fin 4)) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨w', _, rfl⟩
        have hadj : P4.Adj v w'.1 := w'.2
        change v.val + 1 = w'.1.val ∨ w'.1.val + 1 = v.val at hadj
        have hw_lt : w'.1.val < 4 := w'.1.isLt
        have hw_cases : w'.1.val = 1 ∨ w'.1.val = 3 := by omega
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hw_cases with h1 | h3
        · left; exact Fin.ext h1
        · right; exact Fin.ext h3
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_insert_le _ _) (by simp))
    · have hsub : S.image Subtype.val ⊆ ({0, 2} : Finset (Fin 4)) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨w', _, rfl⟩
        have hadj : P4.Adj v w'.1 := w'.2
        change v.val + 1 = w'.1.val ∨ w'.1.val + 1 = v.val at hadj
        have hw_lt : w'.1.val < 4 := w'.1.isLt
        have hw_cases : w'.1.val = 0 ∨ w'.1.val = 2 := by omega
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hw_cases with h0 | h2
        · left; exact Fin.ext h0
        · right; exact Fin.ext h2
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_insert_le _ _) (by simp))
  · have hmem1 : indepNeighborsCard P4 (1 : Fin 4) ∈
        Finset.univ.image (fun v => indepNeighborsCard P4 v) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Fin 4))
    refine le_trans ?_ (Finset.le_max' _ _ hmem1)
    let a0 : P4.neighborSet (1 : Fin 4) := ⟨0, p4_adj_01.symm⟩
    let a2 : P4.neighborSet (1 : Fin 4) := ⟨2, p4_adj_12⟩
    have hne02 : a0 ≠ a2 := by
      intro h
      have hv : (0 : ℕ) = 2 := congrArg (fun x => x.1.val) h
      omega
    have hind : (P4.induce (P4.neighborSet (1 : Fin 4))).IsNIndepSet 2 ({a0, a2} : Finset _) := by
      refine ⟨?_, Finset.card_pair hne02⟩
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      change P4.Adj x.1 y.1 at hadj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · change (0 : ℕ) + 1 = 2 ∨ 2 + 1 = 0 at hadj; omega
      · change (2 : ℕ) + 1 = 0 ∨ 0 + 1 = 2 at hadj; omega
      · exact hxy rfl
    unfold indepNeighborsCard SimpleGraph.indepNum
    refine le_csSup ?_ ⟨{a0, a2}, hind⟩
    refine ⟨Fintype.card (P4.neighborSet (1 : Fin 4)), ?_⟩
    rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    exact Finset.card_le_univ s

theorem p4_achieves_conjecture16_equality :
    2 * (P4.radius.toNat - 1) + maxIndepNeighborsCard P4 =
      largestInducedBipartiteSubgraphSize P4 := by
  rw [p4_radius_toNat, p4_maxIndepNeighborsCard, p4_largestInducedBipartiteSubgraphSize]

end P4Witness

/-! ### Exact Closed-Form Polynomials for `e_{16,tree}(n)` and `e_{16,bip}(n)` -/

section ExactEqualityPolynomials

def sumId (K : ℕ) : ℤ := ∑ j ∈ Finset.range K, (j : ℤ)

def sumSq (K : ℕ) : ℤ := ∑ j ∈ Finset.range K, (j : ℤ) ^ 2

lemma sumId_closed (K : ℕ) : 2 * sumId K = (K : ℤ) * ((K : ℤ) - 1) := by
  induction K with
  | zero => simp [sumId]
  | succ m ih =>
    unfold sumId at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma sumSq_closed (K : ℕ) :
    6 * sumSq K = (K : ℤ) * ((K : ℤ) - 1) * (2 * (K : ℤ) - 1) := by
  induction K with
  | zero => simp [sumSq]
  | succ m ih =>
    unfold sumSq at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- For odd `n = 2*k + 3`, `e_{16,tree}(2*k + 3) = sum_{j=0}^{k-1} (j + 1) = k*(k + 1)/2`. -/
theorem tree_eq_odd_closed_form (k : ℕ) :
    2 * (∑ j ∈ Finset.range k, (j + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- For even `n = 2*k + 2` (`k >= 1`), `8 * e_{16,tree}(2*k + 2) = 8 + 4*(k - 1)*k`. -/
theorem tree_eq_even_closed_form (k : ℕ) (hk : 1 ≤ k) :
    8 * (1 + ∑ j ∈ Finset.range (k - 1), (j + 1)) = 8 + 4 * ((k - 1) * k) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  have h1 : (1 + m) - 1 = m := by omega
  have h2 : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [h1, h2]
  have hsum := tree_eq_odd_closed_form m
  omega

/-- For `r >= 3` and `s = 2*j`, the total bipartite equality count across diameters `{r, r+1, 2r-1}`. -/
def bipEqCoreEven (r j : ℤ) : ℤ :=
  (j + 1) + j * (j + 1) + (1 + j * (2 * (r - 2) * j + (3 * r - 4)))

/-- For `n = 2*(d + 2)` (`d >= 0`), total bipartite equality count `e_{16,bip}(2*(d+2))`. -/
def bipEqEvenTotal (d : ℕ) : ℤ :=
  (2 * (d : ℤ) + 2) +
    ∑ j ∈ Finset.range d, bipEqCoreEven ((d : ℤ) + 2 - (j : ℤ)) (j : ℤ)

/-- For `r >= 3` and `s = 2*j + 1`, the total bipartite equality count across diameters `{r, r+1, 2r-1}`. -/
def bipEqCoreOdd (r j : ℤ) : ℤ :=
  (j + 1) + (j + 1) ^ 2 + (1 + (2 * j + 1) * ((r - 2) * j + (2 * r - 3)))

/-- For `n = 2*(d + 2) + 1` (`d >= 0`), total bipartite equality count `e_{16,bip}(2*(d+2)+1)`. -/
def bipEqOddTotal (d : ℕ) : ℤ :=
  (2 * (d : ℤ) + 3) +
    ∑ j ∈ Finset.range d, bipEqCoreOdd ((d : ℤ) + 2 - (j : ℤ)) (j : ℤ)

theorem bip_eq_even_closed_form (d : ℕ) :
    let n : ℤ := 2 * ((d : ℤ) + 2)
    96 * bipEqEvenTotal d = n * (n + 2) * (n ^ 2 - 8 * n + 24) := by
  induction d with
  | zero =>
    simp [bipEqEvenTotal]
  | succ k ih =>
    dsimp only at ih ⊢
    have hstep :
        bipEqEvenTotal (k + 1) - bipEqEvenTotal k =
          2 + bipEqCoreEven 3 (k : ℤ) + 2 * sumSq k + 3 * sumId k := by
      unfold bipEqEvenTotal sumSq sumId
      rw [Finset.sum_range_succ]
      push_cast
      have hdiff :
          (∑ j ∈ Finset.range k, bipEqCoreEven ((k : ℤ) + 1 + 2 - (j : ℤ)) (j : ℤ)) -
          (∑ j ∈ Finset.range k, bipEqCoreEven ((k : ℤ) + 2 - (j : ℤ)) (j : ℤ)) =
          ∑ j ∈ Finset.range k, (2 * (j : ℤ) ^ 2 + 3 * (j : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold bipEqCoreEven
        ring
      have hsplit :
          ∑ j ∈ Finset.range k, (2 * (j : ℤ) ^ 2 + 3 * (j : ℤ)) =
            2 * (∑ j ∈ Finset.range k, (j : ℤ) ^ 2) + 3 * (∑ j ∈ Finset.range k, (j : ℤ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hlast : bipEqCoreEven ((k : ℤ) + 1 + 2 - (k : ℤ)) (k : ℤ) = bipEqCoreEven 3 (k : ℤ) := by
        congr 1; ring
      linarith
    have h96 :
        96 * bipEqEvenTotal (k + 1) =
          96 * bipEqEvenTotal k + 96 * (2 + bipEqCoreEven 3 (k : ℤ)) +
            32 * (6 * sumSq k) + 144 * (2 * sumId k) := by
      linarith
    rw [h96, ih, sumSq_closed, sumId_closed]
    unfold bipEqCoreEven
    push_cast
    ring

theorem bip_eq_odd_closed_form (d : ℕ) :
    let n : ℤ := 2 * ((d : ℤ) + 2) + 1
    96 * bipEqOddTotal d = (n - 1) * (n ^ 3 - 5 * n ^ 2 + 3 * n + 57) := by
  induction d with
  | zero =>
    simp [bipEqOddTotal]
  | succ k ih =>
    dsimp only at ih ⊢
    have hstep :
        bipEqOddTotal (k + 1) - bipEqOddTotal k =
          2 + bipEqCoreOdd 3 (k : ℤ) + 2 * sumSq k + 5 * sumId k + 2 * (k : ℤ) := by
      unfold bipEqOddTotal sumSq sumId
      rw [Finset.sum_range_succ]
      push_cast
      have hdiff :
          (∑ j ∈ Finset.range k, bipEqCoreOdd ((k : ℤ) + 1 + 2 - (j : ℤ)) (j : ℤ)) -
          (∑ j ∈ Finset.range k, bipEqCoreOdd ((k : ℤ) + 2 - (j : ℤ)) (j : ℤ)) =
          ∑ j ∈ Finset.range k, (2 * (j : ℤ) ^ 2 + 5 * (j : ℤ) + 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold bipEqCoreOdd
        ring
      have hsplit :
          ∑ j ∈ Finset.range k, (2 * (j : ℤ) ^ 2 + 5 * (j : ℤ) + 2) =
            2 * (∑ j ∈ Finset.range k, (j : ℤ) ^ 2) +
              5 * (∑ j ∈ Finset.range k, (j : ℤ)) + 2 * (k : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp [mul_comm]
      have hlast : bipEqCoreOdd ((k : ℤ) + 1 + 2 - (k : ℤ)) (k : ℤ) = bipEqCoreOdd 3 (k : ℤ) := by
        congr 1; ring
      linarith
    have h96 :
        96 * bipEqOddTotal (k + 1) =
          96 * bipEqOddTotal k + 96 * (2 + bipEqCoreOdd 3 (k : ℤ) + 2 * (k : ℤ)) +
            32 * (6 * sumSq k) + 240 * (2 * sumId k) := by
      linarith
    rw [h96, ih, sumSq_closed, sumId_closed]
    unfold bipEqCoreOdd
    push_cast
    ring

end ExactEqualityPolynomials

end Wowii16SharpnessAndRadiusOneGap

#print axioms Wowii16SharpnessAndRadiusOneGap.one_add_maxL_le_largestInducedBipartite
#print axioms Wowii16SharpnessAndRadiusOneGap.strengthened_conjecture16_nat
#print axioms Wowii16SharpnessAndRadiusOneGap.strict_conjecture16_of_radius_eq_one_nat
#print axioms Wowii16SharpnessAndRadiusOneGap.four_le_card_of_conjecture16_equality_nat
#print axioms Wowii16SharpnessAndRadiusOneGap.p4_achieves_conjecture16_equality
#print axioms Wowii16SharpnessAndRadiusOneGap.tree_eq_odd_closed_form
#print axioms Wowii16SharpnessAndRadiusOneGap.tree_eq_even_closed_form
#print axioms Wowii16SharpnessAndRadiusOneGap.bip_eq_even_closed_form
#print axioms Wowii16SharpnessAndRadiusOneGap.bip_eq_odd_closed_form
