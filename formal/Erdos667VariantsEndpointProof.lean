import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdos Problem 667 — `Erdos667.erdos_667.variants.endpoint`

Upstream target: `google-deepmind/formal-conjectures`
`FormalConjectures/ErdosProblems/667.lean`.
Proves that for every `p ≥ 2`, `c p (Nat.choose (p - 1) 2 + 1) = 1`.
-/

open SimpleGraph Filter Topology

namespace Erdos667

def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

open Classical in
private lemma nonadj_card_lt {p n : ℕ} (hp : 2 ≤ p) {G : SimpleGraph (Fin n)}
    (hG : LocallyDense p (Nat.choose (p - 1) 2 + 1) G) (v : Fin n) :
    (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)).card < p - 1 := by
  by_contra hlt
  have hge : p - 1 ≤ (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)).card :=
    Nat.le_of_not_lt hlt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge
  have hv_not_mem : v ∉ t := by
    intro hv
    have hmem := ht_sub hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.1 rfl
  let s : Finset (Fin n) := insert v t
  have hs_card : s.card = p := by
    rw [Finset.card_insert_of_notMem hv_not_mem, ht_card]
    omega
  have hdense : Nat.choose (p - 1) 2 + 1 ≤ (G.induce s).edgeSet.ncard := hG s hs_card
  let f : Sym2 ↑(s : Set (Fin n)) → Finset (Fin n) :=
    Sym2.lift ⟨fun x y => ({x.1, y.1} : Finset (Fin n)), fun x y => Finset.pair_comm x.1 y.1⟩
  have hmaps : Set.MapsTo f (G.induce s).edgeSet ((t.powersetCard 2 : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x.1 y.1 := he
      have hne : x.1 ≠ y.1 := hadj.ne
      have hx_mem : x.1 ∈ t := by
        have hxs : x.1 ∈ s := x.2
        rcases Finset.mem_insert.mp hxs with hxv | hxt
        · exfalso
          have hys : y.1 ∈ s := y.2
          rcases Finset.mem_insert.mp hys with hyv | hyt
          · exact hne (hxv.trans hyv.symm)
          · have hyf := ht_sub hyt
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyf
            exact hyf.2 (hxv ▸ hadj)
        · exact hxt
      have hy_mem : y.1 ∈ t := by
        have hys : y.1 ∈ s := y.2
        rcases Finset.mem_insert.mp hys with hyv | hyt
        · exfalso
          have hxf := ht_sub hx_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxf
          exact hxf.2 (hyv ▸ hadj.symm)
        · exact hyt
      simp only [Finset.mem_coe, Finset.mem_powersetCard, f, Sym2.lift_mk]
      refine ⟨?_, Finset.card_pair hne⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx_mem
      · rw [Finset.mem_singleton.mp hz']
        exact hy_mem
  have hinj : Set.InjOn f (G.induce s).edgeSet := by
    intro e₁ _ e₂ _ hfe
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [f, Sym2.lift_mk] at hfe
        have hx₁ : x₁.1 ∈ ({x₂.1, y₂.1} : Finset (Fin n)) := by
          rw [← hfe]; exact Finset.mem_insert_self _ _
        have hy₁ : y₁.1 ∈ ({x₂.1, y₂.1} : Finset (Fin n)) := by
          rw [← hfe]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hx₂ : x₂.1 ∈ ({x₁.1, y₁.1} : Finset (Fin n)) := by
          rw [hfe]; exact Finset.mem_insert_self _ _
        have hy₂ : y₂.1 ∈ ({x₁.1, y₁.1} : Finset (Fin n)) := by
          rw [hfe]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁ hx₂ hy₂
        rcases hx₁ with h1 | h1 <;> rcases hy₁ with h2 | h2
        · rcases hy₂ with h3 | h3
          · have : x₁ = x₂ := Subtype.ext h1
            have : y₁ = y₂ := Subtype.ext (h2.trans (h1.symm.trans h3.symm))
            subst_vars; rfl
          · have : x₁ = x₂ := Subtype.ext h1
            have : y₁ = y₂ := Subtype.ext h3.symm
            subst_vars; rfl
        · have : x₁ = x₂ := Subtype.ext h1
          have : y₁ = y₂ := Subtype.ext h2
          subst_vars; rfl
        · have : x₁ = y₂ := Subtype.ext h1
          have : y₁ = x₂ := Subtype.ext h2
          subst_vars; exact Sym2.eq_swap
        · rcases hx₂ with h3 | h3
          · have : x₁ = y₂ := Subtype.ext h1
            have : y₁ = x₂ := Subtype.ext (h2.trans (h1.symm.trans h3.symm))
            subst_vars; exact Sym2.eq_swap
          · have : x₁ = y₂ := Subtype.ext h1
            have : y₁ = x₂ := Subtype.ext h3.symm
            subst_vars; exact Sym2.eq_swap
  have hcard_le : (G.induce s).edgeSet.ncard ≤ Nat.choose (p - 1) 2 := by
    have h1 : (G.induce s).edgeSet.ncard ≤ ((t.powersetCard 2 : Finset (Finset (Fin n))) : Set (Finset (Fin n))).ncard :=
      Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, ht_card] at h1
    exact h1
  omega

open Classical in
private lemma exists_clique_of_nonadj_lt {p n : ℕ} (hp : 2 ≤ p) {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)).card < p - 1)
    (m : ℕ) : ∀ A : Finset (Fin n), m * (p - 1) ≤ A.card → ∃ C ⊆ A, G.IsNClique m C := by
  induction m with
  | zero =>
    intro A _
    exact ⟨∅, Finset.empty_subset _, by rw [SimpleGraph.isNClique_iff]; exact ⟨by simp, by simp⟩⟩
  | succ m ih =>
    intro A hA
    have hA_pos : 0 < A.card := by
      have : 1 ≤ p - 1 := by omega
      nlinarith
    obtain ⟨v, hvA⟩ := Finset.card_pos.mp hA_pos
    let A' : Finset (Fin n) := A.filter (fun u => G.Adj v u)
    let B : Finset (Fin n) := A.filter (fun u => ¬ G.Adj v u)
    have hsplit : A'.card + B.card = A.card :=
      Finset.card_filter_add_card_filter_not (fun u => G.Adj v u)
    have hB_sub : B ⊆ insert v (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u)) := by
      intro u hu
      simp only [B, Finset.mem_filter] at hu
      by_cases huv : u = v
      · rw [huv]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by simp [huv, hu.2])
    have hB_le : B.card ≤ p - 1 := by
      have h1 := Finset.card_le_card hB_sub
      have h2 := Finset.card_insert_le v (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ ¬ G.Adj v u))
      have h3 := hdeg v
      omega
    have hA'_ge : m * (p - 1) ≤ A'.card := by
      have hmul : (m + 1) * (p - 1) = m * (p - 1) + (p - 1) := by ring
      omega
    obtain ⟨C, hC_sub, hC_clique⟩ := ih A' hA'_ge
    have hv_not_C : v ∉ C := by
      intro hvC
      have hvA' := hC_sub hvC
      simp only [A', Finset.mem_filter] at hvA'
      exact G.loopless.irrefl v hvA'.2
    refine ⟨insert v C, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huC
      · exact hvA
      · exact (Finset.mem_filter.mp (hC_sub huC)).1
    · rw [SimpleGraph.isNClique_iff] at hC_clique ⊢
      refine ⟨?_, by rw [Finset.card_insert_of_notMem hv_not_C, hC_clique.2]⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp (hC_sub hyC)).2
      · exact ((Finset.mem_filter.mp (hC_sub hxC)).2).symm
      · exact hC_clique.1 hxC hyC hxy

private lemma div_le_H_endpoint (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    n / (p - 1) ≤ H p (Nat.choose (p - 1) 2 + 1) n := by
  classical
  unfold H
  refine Nat.le_findGreatest (Nat.div_le_self n (p - 1)) ?_
  intro G hG hcf
  have hdeg := nonadj_card_lt hp hG
  have hmul : (n / (p - 1)) * (p - 1) ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.div_mul_le_self n (p - 1)
  obtain ⟨C, _, hC⟩ := exists_clique_of_nonadj_lt hp hdeg (n / (p - 1)) Finset.univ hmul
  exact hcf C hC

private lemma H_le (p q n : ℕ) : H p q n ≤ n := by
  classical
  exact Nat.findGreatest_le n

theorem erdos_667.variants.endpoint (p : ℕ) (hp : 2 ≤ p) :
    c p (Nat.choose (p - 1) 2 + 1) = 1 := by
  unfold c
  set q := Nat.choose (p - 1) 2 + 1
  have h_lower : Tendsto (fun n : ℕ => 1 - Real.log ((2 * (p - 1) : ℕ) : ℝ) / Real.log n) atTop (𝓝 1) := by
    have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun n : ℕ => Real.log ((2 * (p - 1) : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    simpa using tendsto_const_nhds.sub hdiv
  have h_tendsto : Tendsto (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨max 2 (p - 1), fun n hn => ?_⟩
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hnp : p - 1 ≤ n := le_trans (le_max_right _ _) hn
      have hp1 : 0 < p - 1 := by omega
      have hdiv_pos : 1 ≤ n / (p - 1) := Nat.div_pos hnp hp1
      have hH_ge : n / (p - 1) ≤ H p q n := div_le_H_endpoint p hp n
      have hH_pos : (0 : ℝ) < H p q n := by exact_mod_cast (by omega : 0 < H p q n)
      have h2p_pos : (0 : ℝ) < ((2 * (p - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (p - 1))
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn_le_nat : n ≤ 2 * (p - 1) * H p q n := by
        have hdm := Nat.div_add_mod n (p - 1)
        have hml := Nat.mod_lt n hp1
        nlinarith
      have hn_le_real : (n : ℝ) ≤ ((2 * (p - 1) : ℕ) : ℝ) * (H p q n : ℝ) := by
        exact_mod_cast hn_le_nat
      have hlog_le : Real.log (n : ℝ) ≤ Real.log ((2 * (p - 1) : ℕ) : ℝ) + Real.log (H p q n : ℝ) := by
        calc Real.log (n : ℝ)
            ≤ Real.log (((2 * (p - 1) : ℕ) : ℝ) * (H p q n : ℝ)) := Real.log_le_log hn_pos hn_le_real
          _ = Real.log ((2 * (p - 1) : ℕ) : ℝ) + Real.log (H p q n : ℝ) :=
              Real.log_mul (ne_of_gt h2p_pos) (ne_of_gt hH_pos)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [sub_le_iff_le_add, ← add_div, one_le_div hlogn_pos]
      linarith
    · refine Filter.eventually_atTop.mpr ⟨max 2 (p - 1), fun n hn => ?_⟩
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hnp : p - 1 ≤ n := le_trans (le_max_right _ _) hn
      have hp1 : 0 < p - 1 := by omega
      have hdiv_pos : 1 ≤ n / (p - 1) := Nat.div_pos hnp hp1
      have hH_ge : n / (p - 1) ≤ H p q n := div_le_H_endpoint p hp n
      have hH_pos : (0 : ℝ) < H p q n := by exact_mod_cast (by omega : 0 < H p q n)
      have hH_le : (H p q n : ℝ) ≤ n := by exact_mod_cast H_le p q n
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [div_le_one hlogn_pos]
      exact Real.log_le_log hH_pos hH_le
  exact h_tendsto.liminf_eq

#print axioms erdos_667.variants.endpoint

end Erdos667
