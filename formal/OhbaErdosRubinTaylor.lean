import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

open SimpleGraph Finset

namespace OhbaConjecture

variable {V : Type*}

/-- `G` is **`k`-choosable** if for every assignment `L` of a list of `k` colours to each
vertex there is a proper colouring `c` with `c v ∈ L v` for all `v`. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/--
**Complete multipartite graphs with parts of size at most 2 (Erdős–Rubin–Taylor 1979).**

The complete multipartite graph K_{2,2,...,2} with `k` parts has `2k` vertices
and is `k`-choosable, as shown by Erdős, Rubin and Taylor.
-/
theorem ohba_conjecture.variants.erdos_rubin_taylor (k : ℕ) :
    Choosable (completeMultipartiteGraph (fun _ : Fin k => Fin 2)) k := by
  induction k with
  | zero =>
    intro L _
    exact ⟨fun v => Fin.elim0 v.1, fun v => Fin.elim0 v.1, fun u => Fin.elim0 u.1⟩
  | succ k ih =>
    intro L hL
    by_cases hshared : ∃ i : Fin (k + 1), ¬ Disjoint (L ⟨i, 0⟩) (L ⟨i, 1⟩)
    · rcases hshared with ⟨i, hnd⟩
      rcases Finset.not_disjoint_iff.mp hnd with ⟨c₀, hc₀0, hc₀1⟩
      have hsub : ∀ v : (Σ _ : Fin k, Fin 2),
          ∃ s : Finset ℕ, s ⊆ (L ⟨i.succAbove v.1, v.2⟩).erase c₀ ∧ s.card = k := by
        intro v
        apply Finset.exists_subset_card_eq
        have hle := Finset.pred_card_le_card_erase (s := L ⟨i.succAbove v.1, v.2⟩) (a := c₀)
        have hcard := hL ⟨i.succAbove v.1, v.2⟩
        omega
      let L' : (Σ _ : Fin k, Fin 2) → Finset ℕ := fun v => (hsub v).choose
      have hL'_sub : ∀ v, L' v ⊆ (L ⟨i.succAbove v.1, v.2⟩).erase c₀ := fun v => (hsub v).choose_spec.1
      have hL'_card : ∀ v, (L' v).card = k := fun v => (hsub v).choose_spec.2
      obtain ⟨c', hc'_mem, hc'_adj⟩ := ih L' hL'_card
      let c : (Σ _ : Fin (k + 1), Fin 2) → ℕ := fun v =>
        if hv : v.1 = i then c₀ else c' ⟨(Fin.exists_succAbove_eq hv).choose, v.2⟩
      refine ⟨c, ?_, ?_⟩
      · intro v
        rcases v with ⟨j, b⟩
        dsimp only [c]
        by_cases hj : j = i
        · simp only [hj, ↓reduceDIte]
          subst hj
          fin_cases b
          · exact hc₀0
          · exact hc₀1
        · simp only [hj, ↓reduceDIte]
          have hmem := hL'_sub ⟨(Fin.exists_succAbove_eq hj).choose, b⟩ (hc'_mem _)
          rw [(Fin.exists_succAbove_eq hj).choose_spec] at hmem
          exact Finset.mem_of_mem_erase hmem
      · intro u v huv
        have hne : u.1 ≠ v.1 := huv
        dsimp only [c]
        by_cases hu : u.1 = i <;> by_cases hv : v.1 = i <;> simp only [hu, hv, ↓reduceDIte]
        · exact absurd (hu.trans hv.symm) hne
        · have hmem := hL'_sub ⟨(Fin.exists_succAbove_eq hv).choose, v.2⟩ (hc'_mem _)
          exact (Finset.ne_of_mem_erase hmem).symm
        · have hmem := hL'_sub ⟨(Fin.exists_succAbove_eq hu).choose, u.2⟩ (hc'_mem _)
          exact Finset.ne_of_mem_erase hmem
        · apply hc'_adj
          show (Fin.exists_succAbove_eq hu).choose ≠ (Fin.exists_succAbove_eq hv).choose
          intro heq
          apply hne
          calc u.1 = i.succAbove (Fin.exists_succAbove_eq hu).choose := (Fin.exists_succAbove_eq hu).choose_spec.symm
            _ = i.succAbove (Fin.exists_succAbove_eq hv).choose := congrArg i.succAbove heq
            _ = v.1 := (Fin.exists_succAbove_eq hv).choose_spec
    · push Not at hshared
      have hhall : ∀ s : Finset (Σ _ : Fin (k + 1), Fin 2), s.card ≤ (s.biUnion L).card := by
        intro s
        by_cases hemp : s.Nonempty
        · by_cases hpair : ∃ i : Fin (k + 1), (⟨i, 0⟩ : Σ _ : Fin (k + 1), Fin 2) ∈ s ∧ ⟨i, 1⟩ ∈ s
          · rcases hpair with ⟨i, h0, h1⟩
            have hsub : L ⟨i, 0⟩ ∪ L ⟨i, 1⟩ ⊆ s.biUnion L := by
              refine Finset.union_subset ?_ ?_
              · exact Finset.subset_biUnion_of_mem L h0
              · exact Finset.subset_biUnion_of_mem L h1
            have hcard_u : (L ⟨i, 0⟩ ∪ L ⟨i, 1⟩).card = 2 * (k + 1) := by
              rw [Finset.card_union_of_disjoint (hshared i), hL ⟨i, 0⟩, hL ⟨i, 1⟩]
              omega
            have hcard_s : s.card ≤ 2 * (k + 1) := by
              have hle := Finset.card_le_univ s
              simp [Fintype.card_sigma] at hle
              omega
            exact le_trans hcard_s (le_trans (le_of_eq hcard_u.symm) (Finset.card_le_card hsub))
          · push Not at hpair
            have hinj : Set.InjOn (fun v : (Σ _ : Fin (k + 1), Fin 2) => v.1) s := by
              intro u hu v hv huv
              rcases u with ⟨iu, bu⟩
              rcases v with ⟨iv, bv⟩
              dsimp only at huv
              subst huv
              fin_cases bu <;> fin_cases bv
              · rfl
              · exact absurd hv (hpair iu hu)
              · exact absurd hu (hpair iu hv)
              · rfl
            have hcard_s : s.card ≤ k + 1 := by
              rw [← Finset.card_image_of_injOn hinj]
              have hle := Finset.card_le_univ (s.image (fun v : (Σ _ : Fin (k + 1), Fin 2) => v.1))
              simpa using hle
            rcases hemp with ⟨v, hv⟩
            have hsub : L v ⊆ s.biUnion L := Finset.subset_biUnion_of_mem L hv
            exact le_trans hcard_s (le_trans (le_of_eq (hL v).symm) (Finset.card_le_card hsub))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
          simp
      obtain ⟨c, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hhall
      refine ⟨c, hmem, ?_⟩
      intro u v huv hcu
      exact huv (congrArg Sigma.fst (hinj hcu))

end OhbaConjecture
