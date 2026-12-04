/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
-/
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #712 — Katona–Nemetz–Simonovits Limit Existence (`erdos_712.variants.limit_exists`)

Proves the `@[category textbook, AMS 5]` statement `Erdos712.erdos_712.variants.limit_exists`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/712.lean`):
for all `r k : ℕ`, there exists `π ∈ Set.Icc (0 : ℝ) 1` such that
`Hypergraph.cliqueExtremalNumber n r k / n.choose r → π` as `n → ∞`.

## What this file proves
- Universal proof (no `sorry`, no `decide`, no `native_decide`, standard axioms only) for ALL
  `r k : ℕ` using the Katona–Nemetz–Simonovits (1964) vertex-deletion averaging inequality
  `(n + 1 - r) * ex_r(n + 1, K_k^r) ≤ (n + 1) * ex_r(n, K_k^r)` and `tendsto_atTop_ciInf`.
- Directly imports `FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite` and uses the
  exact upstream `Hypergraph.cliqueExtremalNumber` definition.

## What this file does NOT prove
- Does NOT determine the value of the Turán density `π(K_k^r)` for `k > r > 2` (open Erdős #712).
- Does NOT re-prove `erdos_712.variants.graph_case` (already covered by upstream PR #8346).
-/

namespace Erdos712

open Filter
open scoped Topology Classical

private lemma cliqueExtremalNumber_le_choose (n r k : ℕ) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine Finset.sup_le fun H hH => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  calc H.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card := Finset.card_le_card hH.1
    _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sub_mul_choose_succ (n r : ℕ) (hr : r ≤ n) :
    (n + 1 - r) * (n + 1).choose r = (n + 1) * n.choose r := by
  have hpos : 0 < r.factorial * (n - r).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (n + 1 - r) * (n - r).factorial = (n + 1 - r).factorial := by
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  have hL : (n + 1 - r) * (n + 1).choose r * (r.factorial * (n - r).factorial) =
      (n + 1).choose r * r.factorial * (n + 1 - r).factorial := by
    calc (n + 1 - r) * (n + 1).choose r * (r.factorial * (n - r).factorial)
        = (n + 1).choose r * r.factorial * ((n + 1 - r) * (n - r).factorial) := by ring
      _ = (n + 1).choose r * r.factorial * (n + 1 - r).factorial := by rw [h1]
  have hR : (n + 1) * n.choose r * (r.factorial * (n - r).factorial) =
      (n + 1) * (n.choose r * r.factorial * (n - r).factorial) := by ring
  rw [hL, hR, Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n + 1),
      Nat.choose_mul_factorial_mul_factorial hr, Nat.factorial_succ]

private lemma cliqueExtremalNumber_step_ineq (n r k : ℕ) :
    (n + 1 - r) * Hypergraph.cliqueExtremalNumber (n + 1) r k ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
  let fam : Finset (Finset (Finset (Fin (n + 1)))) :=
    ((Finset.univ : Finset (Fin (n + 1))).powersetCard r).powerset.filter
      fun H => ¬ H.ContainsCompleteHypergraph r k
  have hex : Hypergraph.cliqueExtremalNumber (n + 1) r k = fam.sup Finset.card := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    congr 1
    ext H
    simp [fam]
  rw [hex]
  rcases fam.eq_empty_or_nonempty with hfam | hfam
  · simp [hfam]
  · obtain ⟨H, hH, hHcard⟩ := Finset.exists_mem_eq_sup fam hfam Finset.card
    rw [hHcard]
    have hH' := Finset.mem_filter.mp hH
    have hHsub : H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r :=
      Finset.mem_powerset.mp hH'.1
    have hHfree : ¬ H.ContainsCompleteHypergraph r k := hH'.2
    let Hv : Fin (n + 1) → Finset (Finset (Fin n)) := fun v =>
      ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun e => e.map v.succAboveEmb ∈ H)
    have hle : ∀ v : Fin (n + 1), (Hv v).card ≤ Hypergraph.cliqueExtremalNumber n r k := by
      intro v
      unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
      refine Finset.le_sup (f := Finset.card) ?_
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rintro ⟨T, hTcard, hTsub⟩
      apply hHfree
      refine ⟨T.map v.succAboveEmb, by rw [Finset.card_map, hTcard], ?_⟩
      intro e' he'
      rw [Finset.mem_powersetCard] at he'
      let e : Finset (Fin n) := T.filter fun x => v.succAbove x ∈ e'
      have hmap : e.map v.succAboveEmb = e' := by
        ext y
        simp only [e, Finset.mem_map, Finset.mem_filter, Fin.succAboveEmb_apply]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hy
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp (he'.1 hy)
          exact ⟨x, ⟨hxT, hy⟩, rfl⟩
      have he_card : e.card = r := by
        have := congrArg Finset.card hmap
        rw [Finset.card_map, he'.2] at this
        exact this
      have he_mem : e ∈ T.powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, he_card⟩
      have he_Hv : e ∈ Hv v := hTsub he_mem
      rw [← hmap]
      exact (Finset.mem_filter.mp he_Hv).2
    have hcard_eq : ∀ v : Fin (n + 1), (Hv v).card = (H.filter fun e => v ∉ e).card := by
      intro v
      refine Finset.card_bij (fun e _ => e.map v.succAboveEmb) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter]
        refine ⟨(Finset.mem_filter.mp he).2, ?_⟩
        simp [Finset.mem_map, Fin.succAbove_ne]
      · intro e₁ _ e₂ _ h
        exact Finset.map_injective v.succAboveEmb h
      · intro e' he'
        rw [Finset.mem_filter] at he'
        let e : Finset (Fin n) := Finset.univ.filter fun x => v.succAbove x ∈ e'
        have hmap : e.map v.succAboveEmb = e' := by
          ext y
          simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hne : y ≠ v := fun h => he'.2 (h ▸ hy)
            obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨x, hy, rfl⟩
        have he'_card : e'.card = r := (Finset.mem_powersetCard.mp (hHsub he'.1)).2
        have he_card : e.card = r := by
          have := congrArg Finset.card hmap
          rw [Finset.card_map, he'_card] at this
          exact this
        refine ⟨e, ?_, hmap⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, he_card⟩, hmap.symm ▸ he'.1⟩
    have hdouble : ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card = (n + 1 - r) * H.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ e ∈ H, ∑ v : Fin (n + 1), (if v ∉ e then 1 else 0)
          = ∑ e ∈ H, (n + 1 - r) := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hcard : e.card = r := (Finset.mem_powersetCard.mp (hHsub he)).2
            rw [← Finset.card_filter]
            have hfilt : (Finset.univ.filter fun v : Fin (n + 1) => v ∉ e) = Finset.univ \ e := by
              ext v; simp
            rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ e),
              Finset.card_univ, Fintype.card_fin, hcard]
        _ = H.card * (n + 1 - r) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (n + 1 - r) * H.card := Nat.mul_comm _ _
    calc (n + 1 - r) * H.card
        = ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card := hdouble.symm
      _ = ∑ v : Fin (n + 1), (Hv v).card := Finset.sum_congr rfl fun v _ => (hcard_eq v).symm
      _ ≤ ∑ _v : Fin (n + 1), Hypergraph.cliqueExtremalNumber n r k :=
          Finset.sum_le_sum fun v _ => hle v
      _ = (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by simp

/-- The normalized extremal numbers have a limit in `[0, 1]`. This existence result
(Katona–Nemetz–Simonovits 1964) does not determine the value asked for in Erdős Problem 712. -/
theorem erdos_712.variants.limit_exists (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) := by
  let g : ℕ → ℝ := fun m =>
    (Hypergraph.cliqueExtremalNumber (m + r) r k : ℝ) / ((m + r).choose r : ℝ)
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m => by
    dsimp only [g]; positivity
  have hg_le_one : ∀ m, g m ≤ 1 := fun m => by
    dsimp only [g]
    have hpos : (0 : ℝ) < ((m + r).choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left r m)
    rw [div_le_one hpos]
    exact_mod_cast cliqueExtremalNumber_le_choose (m + r) r k
  have hg_anti : Antitone g := by
    refine antitone_nat_of_succ_le fun m => ?_
    dsimp only [g]
    set n := m + r
    have hmr : m + 1 + r = n + 1 := by omega
    rw [hmr]
    have hr : r ≤ n := Nat.le_add_left r m
    have hpos₁ : (0 : ℝ) < ((n + 1).choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ n + 1)
    have hpos₂ : (0 : ℝ) < (n.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos hr
    have hpos₃ : (0 : ℝ) < ((n + 1 - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n + 1 - r)
    rw [div_le_div_iff₀ hpos₁ hpos₂]
    have hstep : ((n + 1 - r : ℕ) : ℝ) * (Hypergraph.cliqueExtremalNumber (n + 1) r k : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * (Hypergraph.cliqueExtremalNumber n r k : ℝ) := by
      exact_mod_cast cliqueExtremalNumber_step_ineq n r k
    have hbinom : ((n + 1 - r : ℕ) : ℝ) * ((n + 1).choose r : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast sub_mul_choose_succ n r hr
    nlinarith
  have hg_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨m, rfl⟩; exact hg_nonneg m⟩
  refine ⟨⨅ m, g m, ⟨le_ciInf hg_nonneg, ciInf_le_of_le hg_bdd 0 (hg_le_one 0)⟩, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat r]
  exact tendsto_atTop_ciInf hg_anti hg_bdd

#print axioms erdos_712.variants.limit_exists

end Erdos712
