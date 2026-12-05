import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Erdős Problem 78 (`erdos_78.variants.nonconstructive`)

Standalone Lean 4 + Mathlib proof of `Erdos78.erdos_78.variants.nonconstructive` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/78.lean`).

Proves Erdős's 1947 non-constructive lower bound: `∃ C > 1, ∀ᶠ k in atTop, C ^ k < diagonalRamsey k`
with explicit constant `C = 5 / 4 > 1`, using finite graph counting over `SimpleGraph (Fin n)`
and the elementary Erdős–Szekeres finite Ramsey upper bound for nonemptiness of the Ramsey set.
Does NOT prove the constructive/explicit variants (`erdos_78`, `cohen`, `li`, etc.).
Zero `sorry`, zero `admit`, zero `decide`, zero `native_decide`.
-/

namespace SimpleGraph

/-- The two-color Ramsey number `graphRamsey G H`. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

/-- The diagonal classical Ramsey number `R(k) = R(K_k, K_k)`. -/
noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end SimpleGraph

open Filter Real

namespace Erdos78

/-- Pullback of a `K_k`-copy along an injective map `ι : Fin m ↪ Fin n`. -/
private lemma completeGraph_isContained_of_comap {k m n : ℕ} (ι : Fin m ↪ Fin n)
    {C : SimpleGraph (Fin n)}
    (h : (SimpleGraph.completeGraph (Fin k)).IsContained (C.comap ι)) :
    (SimpleGraph.completeGraph (Fin k)).IsContained C := by
  rcases h with ⟨f⟩
  exact ⟨⟨⟨fun i => ι (f i), fun {a b} hab => f.toHom.map_rel' hab⟩, ι.injective.comp f.injective'⟩⟩

/-- Finite Ramsey theorem (Erdős–Szekeres): for all `r, s`, there exists `N` such that
    every 2-coloring `C : SimpleGraph (Fin N)` contains `K_r` in `C` or `K_s` in `Cᶜ`. -/
private lemma exists_ramsey_upper (r s : ℕ) :
    ∃ N : ℕ, ∀ (C : SimpleGraph (Fin N)),
      (SimpleGraph.completeGraph (Fin r)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin s)).IsContained Cᶜ := by
  induction hsum : r + s generalizing r s with
  | zero =>
    have hr : r = 0 := by omega
    subst hr
    refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩⟩
  | succ d ih =>
    cases r with
    | zero =>
      refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩⟩
    | succ r' =>
      cases s with
      | zero =>
        refine ⟨0, fun C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩⟩
      | succ s' =>
        obtain ⟨N₁, hN₁⟩ := ih r' (s' + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (r' + 1) s' (by omega)
        refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
        classical
        let v₀ : Fin (N₁ + N₂ + 1) := ⟨0, by omega⟩
        let rest : Finset (Fin (N₁ + N₂ + 1)) := Finset.univ.erase v₀
        let A : Finset (Fin (N₁ + N₂ + 1)) := rest.filter fun v => C.Adj v₀ v
        let B : Finset (Fin (N₁ + N₂ + 1)) := rest.filter fun v => ¬ C.Adj v₀ v
        have hrest_card : rest.card = N₁ + N₂ := by
          simp [rest, Finset.card_erase_of_mem]
        have hAB_card : A.card + B.card = N₁ + N₂ := by
          exact (Finset.card_filter_add_card_filter_not (fun v => C.Adj v₀ v)).trans hrest_card
        by_cases hA : N₁ ≤ A.card
        · -- Restrict to N₁ neighbors of v₀
          obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hA
          let e : Fin N₁ ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
          let ι : Fin N₁ ↪ Fin (N₁ + N₂ + 1) :=
            ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
          rcases hN₁ (C.comap ι) with hcopy | hcomp
          · rcases hcopy with ⟨f⟩
            -- Extend K_{r'} in A to K_{r'+1} by adding v₀
            refine Or.inl ⟨⟨⟨fun i => if h : i.val < r' then ι (f ⟨i.val, h⟩) else v₀, ?_⟩, ?_⟩⟩
            · intro a b hab
              split_ifs with ha hb hb
              · exact f.toHom.map_rel' (by intro heq; apply hab; exact Fin.ext (by simpa using congrArg Fin.val heq))
              · have hmem : ι (f ⟨a.val, ha⟩) ∈ A := hSA (e (f ⟨a.val, ha⟩)).property
                exact (C.adj_comm _ _).mp (Finset.mem_filter.mp hmem).2
              · have hmem : ι (f ⟨b.val, hb⟩) ∈ A := hSA (e (f ⟨b.val, hb⟩)).property
                exact (Finset.mem_filter.mp hmem).2
              · exfalso; apply hab; apply Fin.ext; omega
            · intro a b hab
              change (if h : a.val < _ then _ else v₀) = (if h : b.val < _ then _ else v₀) at hab
              split_ifs at hab with ha hb hb
              · have := f.injective' (ι.injective hab)
                exact Fin.ext (by simpa using congrArg Fin.val this)
              · exfalso
                have hmem : ι (f ⟨a.val, ha⟩) ∈ rest := (Finset.mem_filter.mp (hSA (e (f ⟨a.val, ha⟩)).property)).1
                exact (Finset.mem_erase.mp hmem).1 hab
              · exfalso
                have hmem : ι (f ⟨b.val, hb⟩) ∈ rest := (Finset.mem_filter.mp (hSA (e (f ⟨b.val, hb⟩)).property)).1
                exact (Finset.mem_erase.mp hmem).1 hab.symm
              · exact Fin.ext (by omega)
          · exact Or.inr (completeGraph_isContained_of_comap ι (by
              rcases hcomp with ⟨f⟩
              refine ⟨⟨⟨f, fun {a b} hab => ?_⟩, f.injective'⟩⟩
              have h1 := f.toHom.map_rel' hab
              simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj] at h1 ⊢
              exact ⟨fun h => h1.1 (ι.injective h), h1.2⟩))
        · -- Restrict to N₂ non-neighbors of v₀
          have hB : N₂ ≤ B.card := by omega
          obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hB
          let e : Fin N₂ ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
          let ι : Fin N₂ ↪ Fin (N₁ + N₂ + 1) :=
            ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
          rcases hN₂ (C.comap ι) with hcopy | hcomp
          · exact Or.inl (completeGraph_isContained_of_comap ι hcopy)
          · rcases hcomp with ⟨f⟩
            -- Extend K_{s'} in B to K_{s'+1} in Cᶜ by adding v₀
            refine Or.inr ⟨⟨⟨fun i => if h : i.val < s' then ι (f ⟨i.val, h⟩) else v₀, ?_⟩, ?_⟩⟩
            · intro a b hab
              split_ifs with ha hb hb
              · have h1 := f.toHom.map_rel' (show (⟨a.val, ha⟩ : Fin s') ≠ ⟨b.val, hb⟩ by intro heq; apply hab; exact Fin.ext (congrArg (Fin.val : Fin s' → ℕ) heq))
                simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj] at h1 ⊢
                exact ⟨fun h => h1.1 (ι.injective h), h1.2⟩
              · have hmem := Finset.mem_filter.mp (hSB (e (f ⟨a.val, ha⟩)).property)
                have hne : ι (f ⟨a.val, ha⟩) ≠ v₀ := (Finset.mem_erase.mp hmem.1).1
                exact ⟨hne, fun hadj => hmem.2 ((C.adj_comm _ _).mp hadj)⟩
              · have hmem := Finset.mem_filter.mp (hSB (e (f ⟨b.val, hb⟩)).property)
                have hne : ι (f ⟨b.val, hb⟩) ≠ v₀ := (Finset.mem_erase.mp hmem.1).1
                exact ⟨hne.symm, hmem.2⟩
              · exfalso; apply hab; apply Fin.ext; omega
            · intro a b hab
              change (if h : a.val < _ then _ else v₀) = (if h : b.val < _ then _ else v₀) at hab
              split_ifs at hab with ha hb hb
              · have := f.injective' (ι.injective hab)
                exact Fin.ext (by simpa using congrArg Fin.val this)
              · exfalso
                have hmem : ι (f ⟨a.val, ha⟩) ∈ rest := (Finset.mem_filter.mp (hSB (e (f ⟨a.val, ha⟩)).property)).1
                exact (Finset.mem_erase.mp hmem).1 hab
              · exfalso
                have hmem : ι (f ⟨b.val, hb⟩) ∈ rest := (Finset.mem_filter.mp (hSB (e (f ⟨b.val, hb⟩)).property)).1
                exact (Finset.mem_erase.mp hmem).1 hab.symm
              · exact Fin.ext (by omega)

/-- Erdős (1947) counting lemma: if `2 * n.choose k < 2 ^ (k.choose 2)`, then there exists
    a simple graph on `Fin n` with no `K_k` in `C` and no `K_k` in `Cᶜ`. -/
private lemma exists_ramsey_avoiding_graph {n k : ℕ}
    (hcount : 2 * n.choose k < 2 ^ (k.choose 2)) :
    ∃ C : SimpleGraph (Fin n),
      ¬ (SimpleGraph.completeGraph (Fin k)).IsContained C ∧
      ¬ (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ := by
  classical
  -- All unordered pairs of distinct vertices in Fin n
  let E : Finset (Sym2 (Fin n)) := Finset.univ.filter (fun e => ¬ e.IsDiag)
  -- For a subset S of Fin n, its induced unordered pairs
  let pairsOf (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    E.filter fun e => ∀ v ∈ e, v ∈ S
  have hcard_pairsOf : ∀ (S : Finset (Fin n)), (pairsOf S).card = S.card.choose 2 := by
    intro S
    -- Bijection with S.powersetCard 2
    have hbij : (pairsOf S).card = (S.powersetCard 2).card := by
      refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hsub⟩
        have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp heE).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun v hv => hsub v (Sym2.mem_toFinset.mp hv), ?_⟩
        exact Sym2.card_toFinset_of_not_isDiag e hnd
      · intro e₁ he₁ e₂ he₂ heq
        have hnd₁ : ¬ e₁.IsDiag := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
        have hnd₂ : ¬ e₂.IsDiag := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
        induction e₁ using Sym2.ind with | _ a b =>
        induction e₂ using Sym2.ind with | _ c d =>
        have h1 : ({a, b} : Finset (Fin n)) = {c, d} := by
          simpa [Sym2.toFinset_mk_eq] using heq
        have ha : a ∈ ({c, d} : Finset (Fin n)) := h1 ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({c, d} : Finset (Fin n)) := h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab rfl).elim
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        rcases Finset.card_eq_two.mp hT.2 with ⟨a, b, hab, rfl⟩
        refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Sym2.mk_isDiag_iff] using hab⟩, ?_⟩
        intro v hv
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hT.1 (Finset.mem_insert_self _ _)
        · exact hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hbij, Finset.card_powersetCard]
  -- Represent graphs as subsets G ⊆ E
  let allGraphs : Finset (Finset (Sym2 (Fin n))) := E.powerset
  let badRed (S : Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
    allGraphs.filter fun G => pairsOf S ⊆ G
  let badBlue (S : Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
    allGraphs.filter fun G => Disjoint (pairsOf S) G
  have hcard_badRed : ∀ S : Finset (Fin n), (badRed S).card = 2 ^ (E.card - (pairsOf S).card) := by
    intro S
    have hsub : pairsOf S ⊆ E := Finset.filter_subset _ _
    have hbij : (badRed S).card = (E \ pairsOf S).powerset.card := by
      refine Finset.card_bij (fun G _ => G \ pairsOf S) ?_ ?_ ?_
      · intro G hG
        rw [Finset.mem_powerset]
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heG, heS⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hG).1 heG, heS⟩
      · intro G₁ hG₁ G₂ hG₂ heq
        have hs₁ := (Finset.mem_filter.mp hG₁).2
        have hs₂ := (Finset.mem_filter.mp hG₂).2
        rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, heq]
      · intro H hH
        rw [Finset.mem_powerset] at hH
        refine ⟨H ∪ pairsOf S, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.union_subset (hH.trans Finset.sdiff_subset) hsub, Finset.subset_union_right⟩
        · ext e
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, h3⟩
            · exact h1
            · exact (h3 h2).elim
          · intro he
            exact ⟨Or.inl he, (Finset.mem_sdiff.mp (hH he)).2⟩
    rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset hsub]
  have hcard_badBlue : ∀ S : Finset (Fin n), (badBlue S).card = 2 ^ (E.card - (pairsOf S).card) := by
    intro S
    have hsub : pairsOf S ⊆ E := Finset.filter_subset _ _
    have heq : badBlue S = (E \ pairsOf S).powerset := by
      ext G
      simp only [badBlue, allGraphs, Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    rw [heq, Finset.card_powerset, Finset.card_sdiff_of_subset hsub]
  let kSets : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let badAll : Finset (Finset (Sym2 (Fin n))) :=
    kSets.biUnion badRed ∪ kSets.biUnion badBlue
  have hbad_lt : badAll.card < allGraphs.card := by
    have h1 : badAll.card ≤ (kSets.biUnion badRed).card + (kSets.biUnion badBlue).card :=
      Finset.card_union_le _ _
    have h2 : (kSets.biUnion badRed).card ≤ ∑ S ∈ kSets, (badRed S).card := Finset.card_biUnion_le
    have h3 : (kSets.biUnion badBlue).card ≤ ∑ S ∈ kSets, (badBlue S).card := Finset.card_biUnion_le
    have hk_le_E : ∀ S ∈ kSets, (pairsOf S).card = k.choose 2 ∧ k.choose 2 ≤ E.card := by
      intro S hS
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hp : (pairsOf S).card = k.choose 2 := by rw [hcard_pairsOf, hSc]
      exact ⟨hp, hp ▸ Finset.card_le_card (Finset.filter_subset _ _)⟩
    have hsumR : ∑ S ∈ kSets, (badRed S).card = kSets.card * 2 ^ (E.card - k.choose 2) := by
      rw [Finset.sum_congr rfl fun S hS => by rw [hcard_badRed, (hk_le_E S hS).1]]
      simp
    have hsumB : ∑ S ∈ kSets, (badBlue S).card = kSets.card * 2 ^ (E.card - k.choose 2) := by
      rw [Finset.sum_congr rfl fun S hS => by rw [hcard_badBlue, (hk_le_E S hS).1]]
      simp
    have hkSets_card : kSets.card = n.choose k := by simp [kSets]
    by_cases hkn : k ≤ n
    · have hkne : kSets.Nonempty := by
        rw [← Finset.card_pos, hkSets_card]
        exact Nat.choose_pos hkn
      rcases hkne with ⟨S₀, hS₀⟩
      have hleE : k.choose 2 ≤ E.card := (hk_le_E S₀ hS₀).2
      have hpow_split : 2 ^ E.card = 2 ^ (k.choose 2) * 2 ^ (E.card - k.choose 2) := by
        rw [← pow_add, Nat.add_sub_of_le hleE]
      have hall_card : allGraphs.card = 2 ^ E.card := Finset.card_powerset E
      rw [hall_card, hpow_split]
      have hpos : 0 < 2 ^ (E.card - k.choose 2) := by positivity
      have hlt : (2 * n.choose k) * 2 ^ (E.card - k.choose 2) < 2 ^ (k.choose 2) * 2 ^ (E.card - k.choose 2) :=
        Nat.mul_lt_mul_of_pos_right hcount hpos
      have hle : badAll.card ≤ (2 * n.choose k) * 2 ^ (E.card - k.choose 2) := by
        rw [hsumR, hkSets_card] at h2
        rw [hsumB, hkSets_card] at h3
        calc badAll.card ≤ (kSets.biUnion badRed).card + (kSets.biUnion badBlue).card := h1
          _ ≤ n.choose k * 2 ^ (E.card - k.choose 2) + n.choose k * 2 ^ (E.card - k.choose 2) := Nat.add_le_add h2 h3
          _ = (2 * n.choose k) * 2 ^ (E.card - k.choose 2) := by ring
      exact lt_of_le_of_lt hle hlt
    · have hcz : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hkz : kSets.card = 0 := by rw [hkSets_card, hcz]
      have hkemp : kSets = ∅ := Finset.card_eq_zero.mp hkz
      simp [badAll, hkemp, allGraphs, Finset.card_powerset]
  -- Therefore there exists G ∈ allGraphs \ badAll
  have hdiff_ne : (allGraphs \ badAll).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : badAll ⊆ allGraphs := by
      refine Finset.union_subset ?_ ?_
      · intro G hG
        rcases Finset.mem_biUnion.mp hG with ⟨S, _, hGS⟩
        exact (Finset.mem_filter.mp hGS).1
      · intro G hG
        rcases Finset.mem_biUnion.mp hG with ⟨S, _, hGS⟩
        exact (Finset.mem_filter.mp hGS).1
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  rcases hdiff_ne with ⟨G, hG⟩
  rcases Finset.mem_sdiff.mp hG with ⟨hGall, hGnotbad⟩
  let C : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨f⟩
    let S : Finset (Fin n) := Finset.univ.image f
    have hScard : S.card = k := by
      have hfinj : Function.Injective (fun i : Fin k => (f i : Fin n)) := f.injective'
      exact (Finset.card_image_of_injective Finset.univ hfinj).trans (Finset.card_fin k)
    have hSk : S ∈ kSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    apply hGnotbad
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSk, Finset.mem_filter.mpr ⟨hGall, ?_⟩⟩)
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hsub⟩
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp heE).2
    induction e using Sym2.ind with | _ u v =>
    have hu : u ∈ S := hsub u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hsub v (Sym2.mem_mk_right u v)
    rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    have hij : i ≠ j := by
      intro h; subst h; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
    have hadj : C.Adj (f i) (f j) := f.toHom.map_rel' hij
    simpa [C] using hadj.1
  · rintro ⟨f⟩
    let S : Finset (Fin n) := Finset.univ.image f
    have hScard : S.card = k := by
      have hfinj : Function.Injective (fun i : Fin k => (f i : Fin n)) := f.injective'
      exact (Finset.card_image_of_injective Finset.univ hfinj).trans (Finset.card_fin k)
    have hSk : S ∈ kSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    apply hGnotbad
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hSk, Finset.mem_filter.mpr ⟨hGall, ?_⟩⟩)
    rw [Finset.disjoint_left]
    intro e he heG
    rcases Finset.mem_filter.mp he with ⟨heE, hsub⟩
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp heE).2
    induction e using Sym2.ind with | _ u v =>
    have hu : u ∈ S := hsub u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hsub v (Sym2.mem_mk_right u v)
    rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    have hij : i ≠ j := by
      intro h; subst h; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
    have hadj : Cᶜ.Adj (f i) (f j) := f.toHom.map_rel' hij
    have hnot : ¬ C.Adj (f i) (f j) := hadj.2
    apply hnot
    exact ⟨heG, fun h => hij (f.injective' h)⟩

/-- Erdős [Er47] gave a simple probabilistic, non-constructive proof that `R(k) > C^k` for some
constant `C > 1`. -/
theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨(5 / 4 : ℝ), by norm_num, Filter.eventually_atTop.mpr ⟨20, fun k hk => ?_⟩⟩
  set n : ℕ := ⌊(5 / 4 : ℝ) ^ k⌋₊ + 1
  have hlt_n : (5 / 4 : ℝ) ^ k < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one _
  -- Bound n ≤ 2 ^ (k / 3 + 2) using (5/4)^3 = 125/64 < 2
  have hpow54 : (5 / 4 : ℝ) ^ k ≤ (2 : ℝ) ^ (k / 3 + 1) := by
    have h3 : (5 / 4 : ℝ) ^ 3 ≤ 2 := by norm_num
    have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have hrem : (5 / 4 : ℝ) ^ (k % 3) ≤ 2 := by
      have hmod : k % 3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt k (by omega))
      calc (5 / 4 : ℝ) ^ (k % 3) ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hmod
        _ ≤ 2 := by norm_num
    calc (5 / 4 : ℝ) ^ k = (5 / 4 : ℝ) ^ (3 * (k / 3) + k % 3) := by rw [← hdiv]
      _ = ((5 / 4 : ℝ) ^ 3) ^ (k / 3) * (5 / 4 : ℝ) ^ (k % 3) := by rw [pow_add, pow_mul]
      _ ≤ (2 : ℝ) ^ (k / 3) * 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) h3 _) hrem (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k / 3 + 1) := by rw [pow_succ]
  have hn_le : n ≤ 2 ^ (k / 3 + 2) := by
    have hfl : ⌊(5 / 4 : ℝ) ^ k⌋₊ ≤ 2 ^ (k / 3 + 1) := by
      exact Nat.floor_le_of_le (by exact_mod_cast hpow54)
    have hpos : 1 ≤ 2 ^ (k / 3 + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k / 3 + 2) = 2 ^ (k / 3 + 1) + 2 ^ (k / 3 + 1) := by
      rw [show k / 3 + 2 = (k / 3 + 1) + 1 by omega, pow_succ]; omega
    dsimp only [n]; omega
  have hcount : 2 * n.choose k < 2 ^ (k.choose 2) := by
    have hch : n.choose k ≤ n ^ k := (by rw [Nat.choose_eq_descFactorial_div_factorial]; exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k))
    have hnk : n ^ k ≤ (2 ^ (k / 3 + 2)) ^ k := Nat.pow_le_pow_left hn_le k
    have hexp_eq : 2 * (2 ^ (k / 3 + 2)) ^ k = 2 ^ ((k / 3 + 2) * k + 1) := by
      rw [← pow_mul, pow_succ']
    have hexp_lt : (k / 3 + 2) * k + 1 < k.choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
      have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have hkm : k * (k - 1) + k = k * k := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      nlinarith
    have hpow_lt : 2 ^ ((k / 3 + 2) * k + 1) < 2 ^ (k.choose 2) :=
      Nat.pow_lt_pow_right (by omega) hexp_lt
    calc 2 * n.choose k ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 hch
      _ ≤ 2 * (2 ^ (k / 3 + 2)) ^ k := Nat.mul_le_mul_left 2 hnk
      _ = 2 ^ ((k / 3 + 2) * k + 1) := hexp_eq
      _ < 2 ^ (k.choose 2) := hpow_lt
  -- Therefore n < SimpleGraph.diagonalRamsey k
  obtain ⟨C₀, hC₀_red, hC₀_blue⟩ := exists_ramsey_avoiding_graph hcount
  have hramsey_gt : n < SimpleGraph.diagonalRamsey k := by
    unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
    have hne : { m : ℕ | ∀ (C : SimpleGraph (Fin m)),
        (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ }.Nonempty := exists_ramsey_upper k k
    have hmem := Nat.sInf_mem hne
    by_contra hle
    push Not at hle
    set m := sInf { m : ℕ | ∀ (C : SimpleGraph (Fin m)),
        (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ }
    let ι : Fin m ↪ Fin n := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
    rcases hmem (C₀.comap ι) with hred | hblue
    · exact hC₀_red (completeGraph_isContained_of_comap ι hred)
    · apply hC₀_blue
      refine completeGraph_isContained_of_comap ι ?_
      rcases hblue with ⟨f⟩
      refine ⟨⟨⟨f, fun {a b} hab => ?_⟩, f.injective'⟩⟩
      have h1 := f.toHom.map_rel' hab
      simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj] at h1 ⊢
      exact ⟨fun h => h1.1 (ι.injective h), h1.2⟩
  exact lt_trans hlt_n (by exact_mod_cast hramsey_gt)

end Erdos78
