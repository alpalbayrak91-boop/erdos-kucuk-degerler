import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
SPDX-License-Identifier: MIT

Target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/1182.lean
Theorem: Erdos1182.erdos_1182.variants.ramsey_ge

What this file proves:
  Unconditionally proves `Erdos1182.erdos_1182.variants.ramsey_ge`: for every `n : ℕ` and
  every connected simple graph `G : SimpleGraph (Fin n)`,
    `2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G`,
  using the exact upstream definition of `SimpleGraph.graphRamsey` from
  `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`.
  Includes a self-contained elementary proof that the Ramsey witness set is nonempty
  (`n * n` belongs to it via a greedy independent-set / neighborhood-clique dichotomy)
  and the bipartite `K_{n-1, m-(n-1)}` lower-bound construction for every `m < 2 * n - 1`.

What this file does NOT prove:
  Does not prove `erdos_1182.variants.chvatal` or the asymptotic parts `parts.i`..`iii`.
-/

namespace SimpleGraph

/-- Exact upstream definition from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos1182

open SimpleGraph

/-- Greedy independent set of size `k` in a graph `C` where every vertex has `< n` neighbors. -/
private lemma exists_indep_finset_of_max_deg_lt {m n : ℕ} (hn : 0 < n)
    (C : SimpleGraph (Fin m)) [DecidableRel C.Adj]
    (hdeg : ∀ v : Fin m, (Finset.univ.filter (fun w => C.Adj v w)).card < n) :
    ∀ k : ℕ, ∀ S : Finset (Fin m), k * n ≤ S.card →
      ∃ T : Finset (Fin m), T ⊆ S ∧ T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ C.Adj u v := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨∅, Finset.empty_subset S, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    intro S hS
    have hpos : 0 < S.card := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos k) hn) hS
    obtain ⟨v, hvS⟩ := Finset.card_pos.mp hpos
    let nbrs := Finset.univ.filter (fun w => C.Adj v w)
    let closed := insert v nbrs
    let S' := S \ closed
    have hclosed_le : closed.card ≤ n := by
      have h1 : closed.card ≤ nbrs.card + 1 := Finset.card_insert_le v nbrs
      have h2 : nbrs.card < n := hdeg v
      omega
    have hS'_card : k * n ≤ S'.card := by
      have hsub : S.card - closed.card ≤ (S \ closed).card := Finset.le_card_sdiff closed S
      have hkn : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
      change k * n ≤ (S \ closed).card
      omega
    obtain ⟨T, hTS', hTcard, hTind⟩ := ih S' hS'_card
    have hv_not_T : v ∉ T := by
      intro hvT
      have hvS' := hTS' hvT
      simp only [S', closed, Finset.mem_sdiff, Finset.mem_insert, true_or, not_true_eq_false, and_false] at hvS'
    refine ⟨insert v T, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hvS
      · exact (Finset.mem_sdiff.mp (hTS' hxT)).1
    · rw [Finset.card_insert_of_notMem hv_not_T, hTcard]
    · intro u hu w hw
      rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hw with rfl | hwT
      · exact C.loopless.irrefl _
      · intro hadj
        have hwS' := hTS' hwT
        have hw_cl : w ∈ closed := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
        exact (Finset.mem_sdiff.mp hwS').2 hw_cl
      · intro hadj
        have huS' := hTS' huT
        have hu_cl : u ∈ closed := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.symm⟩)
        exact (Finset.mem_sdiff.mp huS').2 hu_cl
      · exact hTind u huT w hwT

/-- An independent set of size `n` in `C` yields a copy of any `G : SimpleGraph (Fin n)` in `Cᶜ`. -/
private lemma isContained_compl_of_indep_finset {m n : ℕ} {G : SimpleGraph (Fin n)}
    {C : SimpleGraph (Fin m)} (T : Finset (Fin m)) (hTcard : T.card = n)
    (hTind : ∀ u ∈ T, ∀ v ∈ T, ¬ C.Adj u v) : G.IsContained Cᶜ := by
  classical
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨⟨⟨fun i => (e i).val, ?_⟩, ?_⟩⟩
  · intro i j hadj
    refine ⟨fun h => hadj.ne (e.injective (Subtype.ext h)), ?_⟩
    exact hTind (e i).val (e i).property (e j).val (e j).property
  · intro i j hij
    exact e.injective (Subtype.ext hij)

/-- Elementary Ramsey upper bound: `n * n` belongs to the Ramsey set for `(K_3, G)` when `0 < n`. -/
private lemma ramsey_set_nonempty {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    { m : ℕ | ∀ (C : SimpleGraph (Fin m)), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ }.Nonempty := by
  classical
  refine ⟨n * n, ?_⟩
  intro C
  by_cases hdeg : ∃ v : Fin (n * n), n ≤ (Finset.univ.filter (fun w => C.Adj v w)).card
  · obtain ⟨v, hv⟩ := hdeg
    let N := Finset.univ.filter (fun w => C.Adj v w)
    by_cases hedge : ∃ x ∈ N, ∃ y ∈ N, C.Adj x y
    · obtain ⟨x, hxN, y, hyN, hxy⟩ := hedge
      left
      have hvx : C.Adj v x := (Finset.mem_filter.mp hxN).2
      have hvy : C.Adj v y := (Finset.mem_filter.mp hyN).2
      let f : Fin 3 → Fin (n * n) := fun i =>
        match i with
        | ⟨0, _⟩ => v
        | ⟨1, _⟩ => x
        | ⟨2, _⟩ => y
      have hmap : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j → C.Adj (f i) (f j) := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        have hne : i ≠ j := fun h => hij (Fin.ext h)
        match i, j with
        | 0, 1 => exact hvx
        | 0, 2 => exact hvy
        | 1, 0 => exact hvx.symm
        | 1, 2 => exact hxy
        | 2, 0 => exact hvy.symm
        | 2, 1 => exact hxy.symm
        | 0, 0 => exact (hne rfl).elim
        | 1, 1 => exact (hne rfl).elim
        | 2, 2 => exact (hne rfl).elim
      have hfinj : Function.Injective f := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        match i, j with
        | 0, 0 => rfl
        | 1, 1 => rfl
        | 2, 2 => rfl
        | 0, 1 => exact absurd hij hvx.ne
        | 0, 2 => exact absurd hij hvy.ne
        | 1, 0 => exact absurd hij.symm hvx.ne
        | 1, 2 => exact absurd hij hxy.ne
        | 2, 0 => exact absurd hij.symm hvy.ne
        | 2, 1 => exact absurd hij.symm hxy.ne
      exact ⟨⟨⟨f, fun {i j} hij => hmap i j hij⟩, hfinj⟩⟩
    · push Not at hedge
      right
      obtain ⟨T, hTN, hTcard⟩ := Finset.exists_subset_card_eq hv
      exact isContained_compl_of_indep_finset T hTcard (fun u hu w hw => hedge u (hTN hu) w (hTN hw))
  · push Not at hdeg
    right
    have huniv : n * n ≤ (Finset.univ : Finset (Fin (n * n))).card := by simp
    obtain ⟨T, _, hTcard, hTind⟩ := exists_indep_finset_of_max_deg_lt hn C hdeg n Finset.univ huniv
    exact isContained_compl_of_indep_finset T hTcard hTind

/--
It is trivial that $R(K_3,G)\geq 2n-1$ for any connected graph $G$ on $n$ vertices
([BEFRS80, p. 193]).
-/
theorem erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  have hn_pos : 0 < n := by
    have hne : Nonempty (Fin n) := hG.nonempty
    have := Fintype.card_pos_iff.mpr hne
    simpa using this
  refine le_csInf (ramsey_set_nonempty hn_pos G) ?_
  intro m hm
  by_contra hlt
  push Not at hlt
  let C : SimpleGraph (Fin m) :=
    { Adj := fun u v => (u.val < n - 1) ≠ (v.val < n - 1)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  rcases hm C with hK3 | hGc
  · obtain ⟨f⟩ := hK3
    have h01 : C.Adj (f.toHom 0) (f.toHom 1) := f.toHom.map_rel (by decide)
    have h02 : C.Adj (f.toHom 0) (f.toHom 2) := f.toHom.map_rel (by decide)
    have h12 : C.Adj (f.toHom 1) (f.toHom 2) := f.toHom.map_rel (by decide)
    change ((f.toHom 0).val < n - 1) ≠ ((f.toHom 1).val < n - 1) at h01
    change ((f.toHom 0).val < n - 1) ≠ ((f.toHom 2).val < n - 1) at h02
    change ((f.toHom 1).val < n - 1) ≠ ((f.toHom 2).val < n - 1) at h12
    by_cases h0 : (f.toHom 0).val < n - 1
    · have h1 : ¬ (f.toHom 1).val < n - 1 := fun h => h01 (propext ⟨fun _ => h, fun _ => h0⟩)
      have h2 : ¬ (f.toHom 2).val < n - 1 := fun h => h02 (propext ⟨fun _ => h, fun _ => h0⟩)
      exact h12 (propext ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩)
    · have h1 : (f.toHom 1).val < n - 1 := by
        by_contra h1'
        exact h01 (propext ⟨fun h => (h0 h).elim, fun h => (h1' h).elim⟩)
      have h2 : (f.toHom 2).val < n - 1 := by
        by_contra h2'
        exact h02 (propext ⟨fun h => (h0 h).elim, fun h => (h2' h).elim⟩)
      exact h12 (propext ⟨fun _ => h2, fun _ => h1⟩)
  · obtain ⟨f⟩ := hGc
    have hsame : ∀ u v : Fin n, ((f.toHom u).val < n - 1) ↔ ((f.toHom v).val < n - 1) := by
      intro u v
      obtain ⟨p⟩ := hG u v
      induction p with
      | nil => exact Iff.rfl
      | @cons a b c hab _ ih =>
        have hnotC : ¬ C.Adj (f.toHom a) (f.toHom b) := (f.toHom.map_rel hab).2
        change ¬ (((f.toHom a).val < n - 1) ≠ ((f.toHom b).val < n - 1)) at hnotC
        have hab_eq : ((f.toHom a).val < n - 1) = ((f.toHom b).val < n - 1) := not_ne_iff.mp hnotC
        exact hab_eq.to_iff.trans ih
    let v0 : Fin n := ⟨0, hn_pos⟩
    by_cases hv0 : (f.toHom v0).val < n - 1
    · let g : Fin n → Fin (n - 1) := fun v => ⟨(f.toHom v).val, (hsame v v0).mpr hv0⟩
      have hginj : Function.Injective g := by
        intro u v huv
        have hval : (g u).val = (g v).val := congrArg Fin.val huv
        exact f.injective (Fin.ext hval)
      have hcard := Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at hcard
      omega
    · let g : Fin n → Fin (n - 1) := fun v =>
        ⟨(f.toHom v).val - (n - 1), by
          have hnv : ¬ (f.toHom v).val < n - 1 := fun h => hv0 ((hsame v v0).mp h)
          have hfm : (f.toHom v).val < m := (f.toHom v).isLt
          omega⟩
      have hginj : Function.Injective g := by
        intro u v huv
        have hnu : ¬ (f.toHom u).val < n - 1 := fun h => hv0 ((hsame u v0).mp h)
        have hnv : ¬ (f.toHom v).val < n - 1 := fun h => hv0 ((hsame v v0).mp h)
        have hval : (f.toHom u).val - (n - 1) = (f.toHom v).val - (n - 1) := congrArg Fin.val huv
        exact f.injective (Fin.ext (by omega))
      have hcard := Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at hcard
      omega

#print axioms Erdos1182.erdos_1182.variants.ramsey_ge

end Erdos1182
