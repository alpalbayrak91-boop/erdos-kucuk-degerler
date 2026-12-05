import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Erdos Problem #21 — Erdos-Lovasz (1975) Lower Bound `(8 / 3 : ℝ) * n - 3 ≤ f n`

Upstream target:
- Repository: `google-deepmind/formal-conjectures`
- File: `FormalConjectures/ErdosProblems/21.lean` (blob SHA `db775cc493d651db3b58ce48c751e4d4ece8c0a9`)
- Declaration: `Erdos21.erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n`

## What this file proves
- Exact upstream definitions `Erdos21.IsErdosLovaszFamily` and `Erdos21.f` (unchanged).
- Existence of an Erdos-Lovasz family of order `n` for every `n ≥ 1` via `(Finset.range (2 * n - 1)).powersetCard n`.
- Universal peeling-and-pairing cover bound `12 * S.card ≤ 3 * F.card + 4 * r + 9` for every `r`-uniform
  intersecting family `F` (`r ≥ 1`), combining degree-≥4 peeling, the `Δ(J) ≤ 3` size bound `|J| ≤ 2r + 1`,
  and degree-3 peeling with edge-pairing (following the elementary peeling presentation of
  Erdos-Lovasz 1975 / Sivashankar arXiv:2606.24878 Section 2).
- Full universal proof of `Erdos21.erdos_21.variants.lower` for all `n : ℕ` using only
  `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).

## What this file does NOT prove
- Does not prove Kahn's linear upper bound `erdos_21`.
- Does not prove the open conjecture `erdos_21.variants.three_n`.
- Does not prove the exact small values `erdos_21.variants.small_values` (`f 1..5`).
- Does not formalize Sivashankar's stronger `3n - 4` or `(61/20 - ε)n` bounds.
-/

namespace Erdos21

def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

private def IsUniformIntersecting (r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = r) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)

private def IsCover (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ¬ Disjoint S A

private def deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (fun A => v ∈ A)).card

private lemma deg_add_card_not_mem (F : Finset (Finset ℕ)) (v : ℕ) :
    deg F v + (F.filter (fun A => v ∉ A)).card = F.card := by
  have hdisj : Disjoint (F.filter (fun A => v ∈ A)) (F.filter (fun A => v ∉ A)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : F.filter (fun A => v ∈ A) ∪ F.filter (fun A => v ∉ A) = F := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hv : v ∈ A <;> simp [hv]
  unfold deg
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma isUniformIntersecting_subset {r : ℕ} {F' F : Finset (Finset ℕ)}
    (hsub : F' ⊆ F) (hF : IsUniformIntersecting r F) : IsUniformIntersecting r F' :=
  ⟨fun A hA => hF.1 A (hsub hA), fun A hA B hB => hF.2 A (hsub hA) B (hsub hB)⟩

private lemma deg_mono {F' F : Finset (Finset ℕ)} (hsub : F' ⊆ F) (v : ℕ) :
    deg F' v ≤ deg F v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

private lemma exists_cover_pairing {r : ℕ} (hr : 1 ≤ r) :
    ∀ n : ℕ, ∀ F : Finset (Finset ℕ), F.card = n → IsUniformIntersecting r F →
      ∃ S : Finset ℕ, IsCover S F ∧ 2 * S.card ≤ F.card + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcard hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
    · exact ⟨∅, fun B hB => (Finset.notMem_empty B hB).elim, by simp⟩
    · rcases (F.erase A).eq_empty_or_nonempty with hEA | ⟨B, hB⟩
      · have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hF.1 A hA]; omega)
        rcases hAne with ⟨v, hv⟩
        refine ⟨{v}, ?_, ?_⟩
        · intro C hC hdisj
          have hCA : C = A := by
            by_contra hne
            have : C ∈ F.erase A := Finset.mem_erase.mpr ⟨hne, hC⟩
            rw [hEA] at this
            exact Finset.notMem_empty C this
          subst hCA
          exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self v) hv
        · have hFcard : 1 ≤ F.card := Finset.card_pos.mpr ⟨A, hA⟩
          simp only [Finset.card_singleton]
          omega
      · have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
        have hBF : B ∈ F := (Finset.mem_erase.mp hB).2
        rcases hF.2 A hA B hBF with ⟨v, hv⟩
        have hvA : v ∈ A := (Finset.mem_inter.mp hv).1
        have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
        let F' := (F.erase A).erase B
        have hsub : F' ⊆ F := Finset.Subset.trans (Finset.erase_subset B _) (Finset.erase_subset A F)
        have hF'card : F'.card + 2 = F.card := by
          have h1 : (F.erase A).card + 1 = F.card := Finset.card_erase_add_one hA
          have h2 : F'.card + 1 = (F.erase A).card := Finset.card_erase_add_one hB
          omega
        have hlt : F'.card < n := by omega
        rcases ih F'.card hlt F' rfl (isUniformIntersecting_subset hsub hF) with ⟨S', hS'cov, hS'card⟩
        refine ⟨insert v S', ?_, ?_⟩
        · intro C hC hdisj
          by_cases hCA : C = A
          · subst hCA
            exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v S') hvA
          · by_cases hCB : C = B
            · subst hCB
              exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v S') hvB
            · have hCF' : C ∈ F' := Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC⟩⟩
              exact hS'cov C hCF' (Disjoint.mono_left (Finset.subset_insert v S') hdisj)
        · have hcard_ins : (insert v S').card ≤ S'.card + 1 := Finset.card_insert_le v S'
          omega

private lemma card_erase_le_sum_deg_pred {r : ℕ} {F : Finset (Finset ℕ)} {E : Finset ℕ}
    (hF : IsUniformIntersecting r F) (hE : E ∈ F) :
    F.card - 1 ≤ ∑ v ∈ E, (deg F v - 1) := by
  let F₀ := F.erase E
  have hF₀card : F₀.card = F.card - 1 := Finset.card_erase_of_mem hE
  have hsub : F₀ ⊆ E.biUnion (fun v => F₀.filter (fun A => v ∈ A)) := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_erase.mp hA).2
    rcases hF.2 E hE A hAF with ⟨v, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1,
      Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hv).2⟩⟩
  have hle1 : F₀.card ≤ ∑ v ∈ E, (F₀.filter (fun A => v ∈ A)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  rw [hF₀card] at hle1
  refine le_trans hle1 (Finset.sum_le_sum fun v hv => ?_)
  have hfilt : F₀.filter (fun A => v ∈ A) = (F.filter (fun A => v ∈ A)).erase E := by
    ext A
    simp only [F₀, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt]
  have hEmem : E ∈ F.filter (fun A => v ∈ A) := Finset.mem_filter.mpr ⟨hE, hv⟩
  rw [Finset.card_erase_of_mem hEmem]
  rfl

private lemma card_le_two_mul_add_one {r : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsUniformIntersecting r F) (hdeg : ∀ v, deg F v ≤ 3) :
    F.card ≤ 2 * r + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨E, hE⟩
  · simp
  · have h1 := card_erase_le_sum_deg_pred hF hE
    have h2 : ∑ v ∈ E, (deg F v - 1) ≤ ∑ _v ∈ E, 2 :=
      Finset.sum_le_sum fun v _ => by have := hdeg v; omega
    have h3 : ∑ _v ∈ E, 2 = 2 * E.card := by simp [mul_comm]
    have hEcard : E.card = r := hF.1 E hE
    omega

private lemma exists_cover_max_deg_le_three {r : ℕ} (hr : 1 ≤ r) :
    ∀ n : ℕ, ∀ F : Finset (Finset ℕ), F.card = n → IsUniformIntersecting r F →
      (∀ v, deg F v ≤ 3) →
      ∃ S : Finset ℕ, IsCover S F ∧ 6 * S.card ≤ 2 * F.card + r + 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcard hF hdeg
    by_cases hle : F.card ≤ r + 1
    · rcases exists_cover_pairing hr F.card F rfl hF with ⟨S, hScov, hScard⟩
      exact ⟨S, hScov, by omega⟩
    · have hge : r + 2 ≤ F.card := by omega
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      rcases hFne with ⟨E, hE⟩
      have hsum : r + 1 ≤ ∑ v ∈ E, (deg F v - 1) := by
        have := card_erase_le_sum_deg_pred hF hE
        omega
      have hexv : ∃ v ∈ E, 3 ≤ deg F v := by
        by_contra hno
        push Not at hno
        have hle1 : ∑ v ∈ E, (deg F v - 1) ≤ ∑ _v ∈ E, 1 :=
          Finset.sum_le_sum fun v hv => by have := hno v hv; omega
        have hsum1 : ∑ _v ∈ E, 1 = E.card := by simp
        have hEcard : E.card = r := hF.1 E hE
        omega
      rcases hexv with ⟨v, _, hvdeg⟩
      let F' := F.filter (fun A => v ∉ A)
      have hsplit : deg F v + F'.card = F.card := deg_add_card_not_mem F v
      have hF'card : F'.card + 3 ≤ F.card := by omega
      have hsub : F' ⊆ F := Finset.filter_subset _ F
      have hlt : F'.card < n := by omega
      rcases ih F'.card hlt F' rfl (isUniformIntersecting_subset hsub hF)
        (fun w => le_trans (deg_mono hsub w) (hdeg w)) with ⟨S', hS'cov, hS'card⟩
      refine ⟨insert v S', ?_, ?_⟩
      · intro A hA hdisj
        by_cases hvA : v ∈ A
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v S') hvA
        · have hAF' : A ∈ F' := Finset.mem_filter.mpr ⟨hA, hvA⟩
          exact hS'cov A hAF' (Disjoint.mono_left (Finset.subset_insert v S') hdisj)
      · have hcard_ins : (insert v S').card ≤ S'.card + 1 := Finset.card_insert_le v S'
        omega

private lemma exists_cover_general {r : ℕ} (hr : 1 ≤ r) :
    ∀ n : ℕ, ∀ F : Finset (Finset ℕ), F.card = n → IsUniformIntersecting r F →
      ∃ S : Finset ℕ, IsCover S F ∧ 12 * S.card ≤ 3 * F.card + 4 * r + 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcard hF
    by_cases hdeg4 : ∃ v : ℕ, 4 ≤ deg F v
    · rcases hdeg4 with ⟨v, hvdeg⟩
      let F' := F.filter (fun A => v ∉ A)
      have hsplit : deg F v + F'.card = F.card := deg_add_card_not_mem F v
      have hF'card : F'.card + 4 ≤ F.card := by omega
      have hsub : F' ⊆ F := Finset.filter_subset _ F
      have hlt : F'.card < n := by omega
      rcases ih F'.card hlt F' rfl (isUniformIntersecting_subset hsub hF) with ⟨S', hS'cov, hS'card⟩
      refine ⟨insert v S', ?_, ?_⟩
      · intro A hA hdisj
        by_cases hvA : v ∈ A
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v S') hvA
        · have hAF' : A ∈ F' := Finset.mem_filter.mpr ⟨hA, hvA⟩
          exact hS'cov A hAF' (Disjoint.mono_left (Finset.subset_insert v S') hdisj)
      · have hcard_ins : (insert v S').card ≤ S'.card + 1 := Finset.card_insert_le v S'
        omega
    · push Not at hdeg4
      have hdeg3 : ∀ v, deg F v ≤ 3 := fun v => Nat.lt_succ_iff.mp (hdeg4 v)
      have hFm : F.card ≤ 2 * r + 1 := card_le_two_mul_add_one hF hdeg3
      rcases exists_cover_max_deg_le_three hr F.card F rfl hF hdeg3 with ⟨S, hScov, hScard⟩
      exact ⟨S, hScov, by omega⟩

private lemma exists_erdosLovaszFamily {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F := by
  let U := Finset.range (2 * n - 1)
  refine ⟨U.powersetCard n, ?_, ?_, ?_⟩
  · intro A hA
    exact (Finset.mem_powersetCard.mp hA).2
  · intro A hA B hB
    have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
    have hBU : B ⊆ U := (Finset.mem_powersetCard.mp hB).1
    have hAcard : A.card = n := (Finset.mem_powersetCard.mp hA).2
    have hBcard : B.card = n := (Finset.mem_powersetCard.mp hB).2
    have hunion : (A ∪ B).card ≤ 2 * n - 1 := by
      calc (A ∪ B).card ≤ U.card := Finset.card_le_card (Finset.union_subset hAU hBU)
        _ = 2 * n - 1 := Finset.card_range _
    have hinter : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
      Finset.card_union_add_card_inter A B
    exact Finset.card_pos.mp (by omega)
  · intro S hS
    have hcard_sdiff : n ≤ (U \ S).card := by
      have hUcard : U.card = 2 * n - 1 := Finset.card_range _
      have h1 : U.card ≤ (U \ S).card + S.card := by
        calc U.card ≤ (U \ S ∪ S).card := Finset.card_le_card (by
              intro x hx
              by_cases hxS : x ∈ S
              · exact Finset.mem_union_right _ hxS
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))
          _ ≤ (U \ S).card + S.card := Finset.card_union_le _ _
      omega
    rcases Finset.exists_subset_card_eq hcard_sdiff with ⟨A, hAsub, hAcard⟩
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hAsub Finset.sdiff_subset, hAcard⟩, ?_⟩
    exact Finset.disjoint_left.mpr fun x hxS hxA => (Finset.mem_sdiff.mp (hAsub hxA)).2 hxS

theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf0 : (0 : ℝ) ≤ (f 0 : ℝ) := Nat.cast_nonneg (f 0)
    linarith
  · have hne : {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}.Nonempty := by
      rcases exists_erdosLovaszFamily hn with ⟨F, hF⟩
      exact ⟨F.card, F, hF, rfl⟩
    have hmem : f n ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m} :=
      Nat.sInf_mem hne
    rcases hmem with ⟨F, hEL, hFcard⟩
    rcases exists_cover_general hn F.card F rfl ⟨hEL.1, hEL.2.1⟩ with ⟨S, hScov, hScard⟩
    have hnS : n ≤ S.card := by
      by_contra hlt
      have hle : S.card ≤ n - 1 := by omega
      rcases hEL.2.2 S hle with ⟨A, hAF, hdisj⟩
      exact hScov A hAF hdisj
    have hnat : 8 * n ≤ 3 * f n + 9 := by omega
    have hreal : (8 : ℝ) * (n : ℝ) ≤ 3 * (f n : ℝ) + 9 := by exact_mod_cast hnat
    linarith

end Erdos21
