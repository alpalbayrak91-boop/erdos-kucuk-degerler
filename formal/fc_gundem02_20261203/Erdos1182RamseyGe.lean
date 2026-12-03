/-
# Erdos1182.erdos_1182.variants.ramsey_ge (IS-GUNDEM-02 / SAAT-mahokardas1-202612030250)

* Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/1182.lean
* What this file proves: Universal lower bound `erdos_1182.variants.ramsey_ge` showing 2*n - 1 <= R(K_3, G) for every
  connected graph G on Fin n, including a self-contained proof that the Ramsey set is nonempty (R(K_3, K_m) exists)
  and the bipartite-vs-two-cliques witness on N < 2*n - 1 vertices.
* What this file does NOT prove: Does NOT prove Chvatal's theorem, BEFRS/Brandt/Nikiforov-Rousseau bounds, or `erdos_1182.parts.i`.
-/

import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

namespace Erdos1182

private lemma ramsey_k3_complete_exists (m : ℕ) :
    ∃ N : ℕ, ∀ (C : SimpleGraph (Fin N)),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨
      (⊤ : SimpleGraph (Fin m)).IsContained Cᶜ := by
  classical
  induction m with
  | zero =>
    refine ⟨0, fun _ => Or.inr ⟨{ toHom := { toFun := Fin.elim0, map_rel' := fun {a} _ _ => a.elim0 }, injective' := fun a => a.elim0 }⟩⟩
  | succ m ih =>
    rcases ih with ⟨Nm, hNm⟩
    refine ⟨Nm + m + 1, fun C => ?_⟩
    let v0 : Fin (Nm + m + 1) := ⟨0, by omega⟩
    let adjSet : Finset (Fin (Nm + m + 1)) := Finset.univ.filter (fun u => C.Adj v0 u)
    by_cases hbig : m + 1 ≤ adjSet.card
    · by_cases htri : ∃ u ∈ adjSet, ∃ w ∈ adjSet, C.Adj u w
      · rcases htri with ⟨u, hu, w, hw, huw⟩
        left
        rw [Finset.mem_filter] at hu hw
        have hv0u : v0 ≠ u := C.ne_of_adj hu.2
        have hv0w : v0 ≠ w := C.ne_of_adj hw.2
        have huw_ne : u ≠ w := C.ne_of_adj huw
        let f : Fin 3 → Fin (Nm + m + 1) := fun i =>
          match i.val with
          | 0 => v0
          | 1 => u
          | _ => w
        have hfinj : Function.Injective f := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
          match a, ha, b, hb with
          | 0, _, 0, _ => rfl
          | 0, _, 1, _ => exact absurd hab hv0u
          | 0, _, 2, _ => exact absurd hab hv0w
          | 1, _, 0, _ => exact absurd hab.symm hv0u
          | 1, _, 1, _ => rfl
          | 1, _, 2, _ => exact absurd hab huw_ne
          | 2, _, 0, _ => exact absurd hab.symm hv0w
          | 2, _, 1, _ => exact absurd hab.symm huw_ne
          | 2, _, 2, _ => rfl
        refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := hfinj }⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        match a, ha, b, hb with
        | 0, _, 0, _ => exact absurd rfl hab
        | 0, _, 1, _ => exact hu.2
        | 0, _, 2, _ => exact hw.2
        | 1, _, 0, _ => exact hu.2.symm
        | 1, _, 1, _ => exact absurd rfl hab
        | 1, _, 2, _ => exact huw
        | 2, _, 0, _ => exact hw.2.symm
        | 2, _, 1, _ => exact huw.symm
        | 2, _, 2, _ => exact absurd rfl hab
      · push Not at htri
        right
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hbig
        let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
        let f : Fin (m + 1) → Fin (Nm + m + 1) := fun i => (e i).val
        have hfinj : Function.Injective f := fun a b hab => e.injective (Subtype.ext hab)
        refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := hfinj }⟩
        intro a b hab
        have hne : f a ≠ f b := fun h => hab (hfinj h)
        exact ⟨hne, htri (f a) (hSsub (e a).property) (f b) (hSsub (e b).property)⟩
    · let nonAdj : Finset (Fin (Nm + m + 1)) := Finset.univ.filter (fun u => u ≠ v0 ∧ ¬ C.Adj v0 u)
      have hcard_ge : Nm ≤ nonAdj.card := by
        have hdisj : Disjoint (insert v0 adjSet) nonAdj := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rw [Finset.mem_filter] at hu2
          rw [Finset.mem_insert, Finset.mem_filter] at hu1
          rcases hu1 with rfl | ⟨-, hadj⟩
          · exact hu2.2.1 rfl
          · exact hu2.2.2 hadj
        have hunion : (insert v0 adjSet) ∪ nonAdj = Finset.univ := by
          ext u
          simp only [adjSet, nonAdj, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hu0 : u = v0
          · exact Or.inl (Or.inl hu0)
          · by_cases hadj : C.Adj v0 u
            · exact Or.inl (Or.inr hadj)
            · exact Or.inr ⟨hu0, hadj⟩
        have htot : (insert v0 adjSet).card + nonAdj.card = Nm + m + 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hv0_not : v0 ∉ adjSet := by
          rw [Finset.mem_filter]; exact fun h => C.loopless.irrefl v0 h.2
        rw [Finset.card_insert_of_notMem hv0_not] at htot
        omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_ge
      let e : Fin Nm ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      let ι : Fin Nm → Fin (Nm + m + 1) := fun i => (e i).val
      have hι_inj : Function.Injective ι := fun a b hab => e.injective (Subtype.ext hab)
      let C' : SimpleGraph (Fin Nm) := C.comap ι
      rcases hNm C' with h3 | hm
      · rcases h3 with ⟨emb3⟩
        left
        refine ⟨{ toHom := { toFun := ι ∘ emb3, map_rel' := fun hab => emb3.toHom.map_rel' hab }, injective' := hι_inj.comp emb3.injective' }⟩
      · rcases hm with ⟨embm⟩
        right
        let f : Fin (m + 1) → Fin (Nm + m + 1) :=
          Fin.cases v0 (fun i => ι (embm i))
        have hfinj : Function.Injective f := by
          intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => rfl
            | succ j =>
              have hj := Finset.mem_filter.mp (hSsub (e (embm j)).property)
              exact absurd hab.symm hj.2.1
          | succ i =>
            cases b using Fin.cases with
            | zero =>
              have hi := Finset.mem_filter.mp (hSsub (e (embm i)).property)
              exact absurd hab hi.2.1
            | succ j =>
              exact congrArg Fin.succ (embm.injective' (hι_inj hab))
        refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := hfinj }⟩
        intro a b hab
        have hne : f a ≠ f b := fun h => hab (hfinj h)
        refine ⟨hne, ?_⟩
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact absurd rfl hab
          | succ j =>
            exact (Finset.mem_filter.mp (hSsub (e (embm j)).property)).2.2
        | succ i =>
          cases b using Fin.cases with
          | zero =>
            intro h
            exact (Finset.mem_filter.mp (hSsub (e (embm i)).property)).2.2 h.symm
          | succ j =>
            have hij : i ≠ j := fun h => hab (congrArg Fin.succ h)
            have hcc := embm.toHom.map_rel' hij
            exact hcc.2

theorem erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨⟨_, hlt⟩⟩ := hG.nonempty
    omega
  unfold SimpleGraph.graphRamsey
  apply le_csInf
  · rcases ramsey_k3_complete_exists n with ⟨N, hN⟩
    refine ⟨N, fun C => ?_⟩
    rcases hN C with h3 | hm
    · exact Or.inl h3
    · right
      rcases hm with ⟨emb⟩
      refine ⟨{ toHom := { toFun := emb, map_rel' := fun hab => emb.toHom.map_rel' (G.ne_of_adj hab) }, injective' := emb.injective' }⟩
  · intro N hN
    by_contra hlt
    push Not at hlt
    let C : SimpleGraph (Fin N) :=
      { Adj := fun u v => (u.val < n - 1 ∧ n - 1 ≤ v.val) ∨ (n - 1 ≤ u.val ∧ v.val < n - 1)
        symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
    rcases hN C with h3 | hG_c
    · rcases h3 with ⟨emb3⟩
      have h01 := emb3.toHom.map_rel' (show (0 : Fin 3) ≠ 1 by decide)
      have h02 := emb3.toHom.map_rel' (show (0 : Fin 3) ≠ 2 by decide)
      have h12 := emb3.toHom.map_rel' (show (1 : Fin 3) ≠ 2 by decide)
      dsimp [C] at h01 h02 h12
      omega
    · rcases hG_c with ⟨embG⟩
      let v0 : Fin n := ⟨0, by omega⟩
      have hwalk : ∀ {u v : Fin n}, G.Walk u v → ((embG v).val < n - 1 ↔ (embG u).val < n - 1) := by
        intro u v p
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih =>
          have hcc := embG.toHom.map_rel' hab
          have hnotC : ¬ C.Adj (embG a) (embG b) := hcc.2
          dsimp [C] at hnotC
          have hab_same : ((embG b).val < n - 1 ↔ (embG a).val < n - 1) := by
            constructor <;> intro h <;> by_contra h' <;> apply hnotC <;> omega
          exact ih.trans hab_same
      have hsame : ∀ v : Fin n, ((embG v).val < n - 1 ↔ (embG v0).val < n - 1) := fun v => by
        obtain ⟨p⟩ := hG v0 v
        exact hwalk p
      by_cases hv0 : (embG v0).val < n - 1
      · have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin (n - 1)) :=
          Fintype.card_le_of_injective
            (fun v => ⟨(embG v).val, (hsame v).mpr hv0⟩)
            (fun a b hab => embG.injective' (Fin.ext (congrArg (fun x : Fin (n - 1) => x.val) hab)))
        simp only [Fintype.card_fin] at hle
        omega
      · have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin (n - 1)) :=
          Fintype.card_le_of_injective
            (fun v => ⟨(embG v).val - (n - 1), by
              have hge : ¬ (embG v).val < n - 1 := fun h => hv0 ((hsame v).mp h)
              have hltN : (embG v).val < N := (embG v).isLt
              omega⟩)
            (fun a b hab => by
              have hga : ¬ (embG a).val < n - 1 := fun h => hv0 ((hsame a).mp h)
              have hgb : ¬ (embG b).val < n - 1 := fun h => hv0 ((hsame b).mp h)
              have heq : (embG a).val - (n - 1) = (embG b).val - (n - 1) := congrArg (fun x : Fin (n - 1) => x.val) hab
              exact embG.injective' (Fin.ext (show (embG a).val = (embG b).val by omega)))
        simp only [Fintype.card_fin] at hle
        omega

end Erdos1182
