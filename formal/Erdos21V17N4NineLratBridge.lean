import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

private lemma disjoint_iff_disjoint_inter_biUnion {F : Finset (Finset ℕ)} {S A : Finset ℕ}
    (hA : A ∈ F) :
    Disjoint S A ↔ Disjoint (S ∩ F.biUnion id) A := by
  constructor
  · intro h
    exact h.mono_left Finset.inter_subset_left
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro x hxS hxA
    exact h (Finset.mem_inter.mpr ⟨hxS, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩⟩) hxA

private lemma isErdosLovaszFamily_iff_powerset (n : ℕ) (F : Finset (Finset ℕ)) :
    IsErdosLovaszFamily n F ↔
      (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
        ∀ S ∈ (F.biUnion id).powerset, S.card ≤ n - 1 → ∃ A ∈ F, S ∩ A = ∅ := by
  unfold IsErdosLovaszFamily
  constructor
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S _ hScard => ?_⟩
    obtain ⟨A, hA, hdisj⟩ := hcov S hScard
    exact ⟨A, hA, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S hScard => ?_⟩
    have hsub : S ∩ F.biUnion id ∈ (F.biUnion id).powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_right
    have hcard' : (S ∩ F.biUnion id).card ≤ n - 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hScard
    obtain ⟨A, hA, hdisj⟩ := hcov (S ∩ F.biUnion id) hsub hcard'
    exact ⟨A, hA, (disjoint_iff_disjoint_inter_biUnion hA).mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)⟩

/-! ## Core Combinatorial Helpers (Degree, Covers, Double Counting) -/

private def deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

private def avoid (F : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  F.filter (v ∉ ·)

private def HitsAll (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, (S ∩ A).Nonempty

private lemma sum_const_nat_eq {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _x ∈ s, c = s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.sum_cons, ih, Finset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter, sum_const_nat_eq, mul_one]

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h),
    Finset.filter_union_filter_not_eq]

private lemma deg_add_avoid_card (F : Finset (Finset ℕ)) (v : ℕ) :
    deg F v + (avoid F v).card = F.card :=
  card_filter_add_card_filter_not F (fun A => v ∈ A)

private lemma exists_superset_subset_card_eq {S U : Finset ℕ} {k : ℕ}
    (hsub : S ⊆ U) (hSk : S.card ≤ k) (hkU : k ≤ U.card) :
    ∃ T, S ⊆ T ∧ T ⊆ U ∧ T.card = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSk
  induction d generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hsub, by omega⟩
  | succ d ih =>
    have hne : (U \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    obtain ⟨x, hx⟩ := hne
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hsub' : insert x S ⊆ U := Finset.insert_subset hxU hsub
    have hcard' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
    obtain ⟨T, hST, hTU, hTk⟩ := ih hsub' (by omega) (by omega)
    exact ⟨T, (Finset.subset_insert x S).trans hST, hTU, hTk⟩

private lemma not_hitsAll_of_isErdosLovaszFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {S : Finset ℕ} (hS : S.card ≤ n - 1)
    (hHit : HitsAll S F) : False := by
  obtain ⟨A, hA, hdisj⟩ := hF.2.2 S hS
  obtain ⟨x, hx⟩ := hHit A hA
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

private lemma hitsAll_insert_of_avoid {F : Finset (Finset ℕ)} {v : ℕ} {C : Finset ℕ}
    (hC : HitsAll C (avoid F v)) : HitsAll (insert v C) F := by
  intro A hA
  by_cases hv : v ∈ A
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v C, hv⟩⟩
  · have hA' : A ∈ avoid F v := Finset.mem_filter.mpr ⟨hA, hv⟩
    obtain ⟨y, hy⟩ := hC A hA'
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp hy).2⟩⟩

private lemma exists_cover_of_intersecting :
    ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
      (∀ A ∈ G, A.Nonempty) →
      G.card ≤ 2 * k →
      ∃ C : Finset ℕ, C.card ≤ k ∧ HitsAll C G := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hle
    have hG : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨∅, le_rfl, ?_⟩
    intro A hA
    simp [hG] at hA
  | succ k ih =>
    intro G hInt hNE hle
    rcases G.eq_empty_or_nonempty with hG0 | ⟨A, hA⟩
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      intro A hA
      simp [hG0] at hA
    · rcases (G.erase A).eq_empty_or_nonempty with hG1 | ⟨B, hB'⟩
      · obtain ⟨x, hxA⟩ := hNE A hA
        refine ⟨{x}, by simp, ?_⟩
        intro E hE
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA⟩⟩
        · exfalso
          have hmem : E ∈ G.erase A := Finset.mem_erase.mpr ⟨hEA, hE⟩
          simp [hG1] at hmem
      · have hBA : B ≠ A := (Finset.mem_erase.mp hB').1
        have hB : B ∈ G := (Finset.mem_erase.mp hB').2
        obtain ⟨x, hxAB⟩ := hInt A hA B hB
        have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
        let G' := (G.erase A).erase B
        have hG'sub : G' ⊆ G := (Finset.erase_subset B _).trans (Finset.erase_subset A G)
        have hG'card : G'.card ≤ 2 * k := by
          have h1 : (G.erase A).card = G.card - 1 := Finset.card_erase_of_mem hA
          have h2 : G'.card = (G.erase A).card - 1 := Finset.card_erase_of_mem hB'
          omega
        obtain ⟨C, hCcard, hChit⟩ := ih G'
          (fun X hX Y hY => hInt X (hG'sub hX) Y (hG'sub hY))
          (fun X hX => hNE X (hG'sub hX))
          hG'card
        refine ⟨insert x C, ?_, ?_⟩
        · exact (Finset.card_insert_le x C).trans (Nat.succ_le_succ hCcard)
        · intro E hE
          by_cases hEA : E = A
          · subst hEA
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxA⟩⟩
          · by_cases hEB : E = B
            · subst hEB
              exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxB⟩⟩
            · have hEG' : E ∈ G' :=
                Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hE⟩⟩
              obtain ⟨y, hy⟩ := hChit E hEG'
              exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
                (Finset.mem_inter.mp hy).2⟩⟩

private lemma two_le_deg_of_isErdosLovaszFamily {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {v : ℕ} (hv : v ∈ F.biUnion id) :
    2 ≤ deg F v := by
  obtain ⟨A, hAF, hvA⟩ := Finset.mem_biUnion.mp hv
  simp only [id_eq] at hvA
  by_contra hlt
  have huniq : ∀ B ∈ F, v ∈ B → B = A := by
    intro B hBF hvB
    by_contra hBA
    have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ F.filter (v ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAF, hvA⟩
      · exact Finset.mem_filter.mpr ⟨hBF, hvB⟩
    have h2 : 2 ≤ deg F v := by
      have hc : ({A, B} : Finset (Finset ℕ)).card = 2 := Finset.card_pair (Ne.symm hBA)
      exact hc ▸ Finset.card_le_card hsub
    exact hlt h2
  let S := A.erase v
  have hScard : S.card = n - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hvA, hF.1 A hAF]
  have hHit : HitsAll S F := by
    intro B hBF
    by_cases hBA : B = A
    · rw [hBA]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyS⟩ := hSne
      exact ⟨y, Finset.mem_inter.mpr ⟨hyS, Finset.erase_subset v A hyS⟩⟩
    · have hvB : v ∉ B := fun hvB => hBA (huniq B hBF hvB)
      obtain ⟨y, hy⟩ := hF.2.1 A hAF B hBF
      have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      have hyv : y ≠ v := fun h => hvB (h ▸ hyB)
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hyA⟩, hyB⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHit

private lemma sum_deg_eq {n : ℕ} {F : Finset (Finset ℕ)} (hU : ∀ A ∈ F, A.card = n) :
    ∑ v ∈ F.biUnion id, deg F v = n * F.card := by
  have h1 : ∑ v ∈ F.biUnion id, deg F v =
      ∑ v ∈ F.biUnion id, ∑ A ∈ F, if v ∈ A then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    exact card_filter_eq_sum_ite F (v ∈ ·)
  rw [h1, Finset.sum_comm]
  have h2 : ∀ A ∈ F, (∑ v ∈ F.biUnion id, if v ∈ A then 1 else 0) = n := by
    intro A hA
    rw [← card_filter_eq_sum_ite]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      intro hxA
      exact ⟨A, hA, hxA⟩
    rw [hfilt, hU A hA]
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma sum_deg_sub_one_ge {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) {A : Finset ℕ} (hA : A ∈ F) :
    F.card - 1 ≤ ∑ v ∈ A, (deg F v - 1) := by
  have h1 : ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hvA => ?_
    rw [← card_filter_eq_sum_ite]
    have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
    rfl
  rw [h1, Finset.sum_comm]
  have h2 : ∑ _B ∈ F.erase A, 1 ≤ ∑ B ∈ F.erase A, ∑ v ∈ A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_le_sum fun B hB => ?_
    rw [← card_filter_eq_sum_ite]
    obtain ⟨x, hx⟩ := hInt A hA B (Finset.mem_of_mem_erase hB)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr (Finset.mem_inter.mp hx)⟩
  simpa [Finset.card_erase_of_mem hA] using h2

private lemma exists_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hU : ∀ A ∈ F, A.card = n)
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hcard : n + 2 ≤ F.card) :
    ∃ v ∈ F.biUnion id, 3 ≤ deg F v := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := hFne
  by_contra hno
  push Not at hno
  have hle : ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 1 := by
    refine Finset.sum_le_sum fun v hvA => ?_
    have hv : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have := hno v hv
    omega
  have hge := sum_deg_sub_one_ge hInt hA
  have hsum1 : ∑ _v ∈ A, 1 = n := by simp [hU A hA]
  omega

private lemma double_count_pairs {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card * (F.card - 1) ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have h1 : F.card * (F.card - 1) ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
    calc F.card * (F.card - 1)
        = ∑ _A ∈ F, (F.card - 1) := by simp
      _ ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) :=
          Finset.sum_le_sum fun A hA => sum_deg_sub_one_ge hInt hA
  have h2 : ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hAeq : ∀ A ∈ F,
        ∑ v ∈ A, (deg F v - 1) =
          ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
      intro A hA
      rw [← Finset.sum_filter]
      have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
        intro hxA
        exact ⟨A, hA, hxA⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, sum_const_nat_eq]
    rfl
  omega

/-! ## Exact Values f(1) = 1, f(2) = 3, f(3) = 6 -/

theorem f_one : f 1 = 1 := by
  let F₁ : Finset (Finset ℕ) := {{0}}
  have hmem : 1 ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 1 F ∧ F.card = m} := by
    refine ⟨F₁, ?_, by decide⟩
    exact (isErdosLovaszFamily_iff_powerset 1 F₁).mpr (by decide)
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨1, hmem⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    obtain ⟨A, hA, _⟩ := hF.2.2 ∅ (by simp)
    exact Finset.Nonempty.card_pos ⟨A, hA⟩

private lemma card_ge_three_of_isErdosLovaszFamily_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 2 F) : 3 ≤ F.card := by
  by_contra hlt
  have hle : F.card ≤ 2 * 1 := by omega
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 F hF.2.1
    (fun A hA => Finset.card_pos.mp (by rw [hF.1 A hA]; omega)) hle
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hChit

theorem f_two : f 2 = 3 := by
  let F₂ : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
  have hmem : 3 ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 2 F ∧ F.card = m} := by
    refine ⟨F₂, ?_, by decide⟩
    exact (isErdosLovaszFamily_iff_powerset 2 F₂).mpr (by decide)
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨3, hmem⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact card_ge_three_of_isErdosLovaszFamily_two hF

private lemma card_ge_six_of_isErdosLovaszFamily_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 3 F) : 6 ≤ F.card := by
  by_contra hlt
  by_cases hle4 : F.card ≤ 4
  · obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 F hF.2.1
      (fun A hA => Finset.card_pos.mp (by rw [hF.1 A hA]; omega)) (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hChit
  · have hcard5 : F.card = 5 := by omega
    obtain ⟨v, _, hv3⟩ := exists_deg_ge_three hF.1 hF.2.1 (by omega)
    have hav : (avoid F v).card ≤ 2 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 (avoid F v)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => Finset.card_pos.mp (by rw [hF.1 A (Finset.mem_filter.mp hA).1]; omega))
      (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)

theorem f_three : f 3 = 6 := by
  let F₃ : Finset (Finset ℕ) := {{0, 1, 2}, {0, 1, 3}, {0, 4, 5}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}}
  have hmem : 6 ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 3 F ∧ F.card = m} := by
    refine ⟨F₃, ?_, by decide⟩
    exact (isErdosLovaszFamily_iff_powerset 3 F₃).mpr (by decide)
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf ⟨6, hmem⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact card_ge_six_of_isErdosLovaszFamily_three hF

/-! ## Exact Value f(4) = 9 (Tripathi 2014, arXiv:1409.4610) -/

private def F₄_list : List (List ℕ) := [[0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7, 8], [2, 5, 7, 9], [3, 6, 8, 9], [0, 7, 8, 10], [1, 5, 6, 10], [2, 3, 4, 10], [0, 1, 4, 9]]
private def F₄ : Finset (Finset ℕ) := (F₄_list.map List.toFinset).toFinset
private def F₄_masks : List ℕ := [15, 113, 402, 676, 840, 1409, 1122, 1052, 531]
private def edgeMask4 (e : List ℕ) : ℕ := e.foldl (fun acc v => acc ||| (1 <<< v)) 0
private lemma F₄_masks_eq : F₄_masks = F₄_list.map edgeMask4 := by decide
private lemma F₄_list_props :
    (∀ e ∈ F₄_list, e.length = 4 ∧ e.Nodup ∧ ∀ x ∈ e, x < 11) ∧
    (∀ e₁ ∈ F₄_list, ∀ e₂ ∈ F₄_list, ∃ x ∈ e₁, x ∈ e₂) := by decide
private lemma F₄_list_not_mem_of_mask_zero :
    ∀ e ∈ F₄_list, ∀ x < 11, (edgeMask4 e &&& (1 <<< x)) = 0 → x ∉ e := by decide
private def avoidsTripleMask4 (a b c : ℕ) : Bool :=
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  F₄_masks.any (fun em => (em &&& m) == 0)
private def checkNo3CoverF4 : Bool :=
  (List.range 11).all fun c => (List.range c).all fun b => (List.range b).all fun a => avoidsTripleMask4 a b c
private lemma checkNo3CoverF4_true : checkNo3CoverF4 = true := by decide
private lemma and_eq_zero_of_and_or_eq_zero4 {m x y : ℕ} (h : (m &&& (x ||| y)) = 0) :
    (m &&& x) = 0 ∧ (m &&& y) = 0 := by
  constructor <;> · apply Nat.eq_of_testBit_eq; intro i; have hi := congrArg (fun n => Nat.testBit n i) h; simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢; cases hm : Nat.testBit m i <;> cases hx : Nat.testBit x i <;> cases hy : Nat.testBit y i <;> simp_all
private lemma F₄_isErdosLovaszFamily : IsErdosLovaszFamily 4 F₄ := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA; rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e, he, rfl⟩
    have ⟨hl, hn, _⟩ := F₄_list_props.1 e he; rw [List.toFinset_card_of_nodup hn, hl]
  · intro A hA B hB
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨e₂, he₂, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := F₄_list_props.2 e₁ he₁ e₂ he₂
    exact ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx₁, List.mem_toFinset.mpr hx₂⟩⟩
  · intro S hScard
    have hVsub : F₄.biUnion id ⊆ Finset.range 11 := by
      intro x hx; obtain ⟨A, hAF, hxA⟩ := Finset.mem_biUnion.mp hx; simp only [id_eq] at hxA
      rcases List.mem_map.mp (List.mem_toFinset.mp hAF) with ⟨e, he, rfl⟩
      exact Finset.mem_range.mpr ((F₄_list_props.1 e he).2.2 x (List.mem_toFinset.mp hxA))
    obtain ⟨T, hST, hTr, hTcard⟩ := exists_superset_subset_card_eq (Finset.inter_subset_right.trans hVsub) ((Finset.card_le_card Finset.inter_subset_left).trans hScard) (by simp)
    let L := T.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort, hTcard]
    have hLsorted : L.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
    have hLnodup : L.Nodup := T.sort_nodup (· ≤ ·)
    match hL : L with
    | [a, b, c] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hLsorted
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hLnodup
      have hmemT : ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c := by intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL]; simp
      have hc11 : c < 11 := Finset.mem_range.mp (hTr ((hmemT c).mpr (by simp)))
      have hbc : b < c := by omega
      have hab : a < b := by omega
      have h1 := List.all_eq_true.mp checkNo3CoverF4_true c (List.mem_range.mpr hc11)
      have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hbc)
      have h3 := List.all_eq_true.mp h2 a (List.mem_range.mpr hab)
      unfold avoidsTripleMask4 at h3
      rcases List.any_eq_true.mp h3 with ⟨em, hem, hzero⟩
      rw [F₄_masks_eq] at hem
      rcases List.mem_map.mp hem with ⟨e, he, rfl⟩
      have hz := beq_iff_eq.mp hzero
      have ⟨hz_ab, hz_c⟩ := and_eq_zero_of_and_or_eq_zero4 hz
      have ⟨hz_a, hz_b⟩ := and_eq_zero_of_and_or_eq_zero4 hz_ab
      have haA : a ∉ e.toFinset := by simpa using F₄_list_not_mem_of_mask_zero e he a (by omega) hz_a
      have hbA : b ∉ e.toFinset := by simpa using F₄_list_not_mem_of_mask_zero e he b (by omega) hz_b
      have hcA : c ∉ e.toFinset := by simpa using F₄_list_not_mem_of_mask_zero e he c hc11 hz_c
      have hAe : e.toFinset ∈ F₄ := List.mem_toFinset.mpr (List.mem_map_of_mem he)
      refine ⟨e.toFinset, hAe, (disjoint_iff_disjoint_inter_biUnion hAe).mpr ?_⟩
      rw [Finset.disjoint_left]; intro x hxS hxA
      rcases (hmemT x).mp (hST hxS) with rfl | rfl | rfl <;> [exact haA hxA; exact hbA hxA; exact hcA hxA]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLlen

private lemma card_ge_nine_of_isErdosLovaszFamily_four {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) : 9 ≤ F.card := by
  by_contra hlt
  have hNE : ∀ A ∈ F, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [hF.1 A hA]; omega)
  by_cases hle6 : F.card ≤ 6
  · obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 3 F hF.2.1 hNE (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hChit
  have hdeg_le3 : ∀ v, deg F v ≤ 3 := by
    intro v
    by_contra hgt
    have hav : (avoid F v).card ≤ 4 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 (avoid F v)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  obtain ⟨x, hxV, hx3⟩ := exists_deg_ge_three hF.1 hF.2.1 (by omega)
  have hxdeg : deg F x = 3 := Nat.le_antisymm (hdeg_le3 x) hx3
  by_cases h7 : F.card = 7
  · have hav4 : (avoid F x).card = 4 := by
      have := deg_add_avoid_card F x
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 (avoid F x)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le x C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  have h8 : F.card = 8 := by omega
  let Fx := avoid F x
  have hFx_card : Fx.card = 5 := by
    dsimp only [Fx]
    have := deg_add_avoid_card F x
    omega
  have hFx_U : ∀ A ∈ Fx, A.card = 4 := fun A hA => hF.1 A (Finset.mem_filter.mp hA).1
  have hFx_Int : ∀ A ∈ Fx, ∀ B ∈ Fx, (A ∩ B).Nonempty :=
    fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  have hFx_NE : ∀ A ∈ Fx, A.Nonempty := fun A hA => hNE A (Finset.mem_filter.mp hA).1
  have hFx_deg_le2 : ∀ v, deg Fx v ≤ 2 := by
    intro v
    by_contra hgt
    have hav2 : (avoid Fx v).card ≤ 2 := by
      have := deg_add_avoid_card Fx v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 (avoid Fx v)
      (fun A hA B hB => hFx_Int A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hFx_NE A (Finset.mem_filter.mp hA).1)
      (by omega)
    have hHitFx : HitsAll (insert v C) Fx := hitsAll_insert_of_avoid hChit
    have hHitF : HitsAll (insert x (insert v C)) F := hitsAll_insert_of_avoid hHitFx
    have hcardC : (insert x (insert v C)).card ≤ 3 := by
      have h1 := Finset.card_insert_le x (insert v C)
      have h2 := Finset.card_insert_le v C
      omega
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHitF
  have hFx_deg_eq2 : ∀ v ∈ Fx.biUnion id, deg Fx v = 2 := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
    simp only [id_eq] at hvA
    have hge := sum_deg_sub_one_ge hFx_Int hA
    have hle : ∑ u ∈ A, (deg Fx u - 1) ≤ ∑ _u ∈ A, 1 :=
      Finset.sum_le_sum fun u _ => by have := hFx_deg_le2 u; omega
    have hsum1 : ∑ _u ∈ A, 1 = 4 := by simp [hFx_U A hA]
    have hpt : ∀ u ∈ A, deg Fx u - 1 = 1 := by
      intro u hu
      by_contra hne
      have hlt' : deg Fx u - 1 < 1 := by have := hFx_deg_le2 u; omega
      have hstrict : ∑ w ∈ A, (deg Fx w - 1) < ∑ _w ∈ A, 1 :=
        Finset.sum_lt_sum (fun w _ => by have := hFx_deg_le2 w; omega) ⟨u, hu, hlt'⟩
      omega
    have := hpt v hvA
    have := hFx_deg_le2 v
    omega
  have hVFx_card : (Fx.biUnion id).card = 10 := by
    have hsum := sum_deg_eq hFx_U
    have hsum2 : ∑ v ∈ Fx.biUnion id, deg Fx v = 2 * (Fx.biUnion id).card := by
      rw [Finset.sum_congr rfl hFx_deg_eq2, sum_const_nat_eq, mul_comm]
    omega
  have hx_not_VFx : x ∉ Fx.biUnion id := by
    intro hx
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    simp only [id_eq] at hxB
    exact (Finset.mem_filter.mp hB).2 hxB
  have hVF_eq : F.biUnion id = insert x (Fx.biUnion id) := by
    apply Finset.Subset.antisymm
    · intro u hu
      obtain ⟨E, hEF, huE⟩ := Finset.mem_biUnion.mp hu
      simp only [id_eq] at huE
      by_cases hxE : x ∈ E
      · by_cases hux : u = x
        · rw [hux]; exact Finset.mem_insert_self x _
        · have h5 : Fx.card ≤ ∑ v ∈ E ∩ Fx.biUnion id, deg Fx v := by
            have hstep : ∑ _B ∈ Fx, 1 ≤
                ∑ B ∈ Fx, ∑ v ∈ E ∩ Fx.biUnion id, if v ∈ B then 1 else 0 := by
              refine Finset.sum_le_sum fun B hB => ?_
              rw [← card_filter_eq_sum_ite]
              obtain ⟨y, hy⟩ := hF.2.1 E hEF B (Finset.mem_filter.mp hB).1
              have hyE := (Finset.mem_inter.mp hy).1
              have hyB := (Finset.mem_inter.mp hy).2
              have hyVFx : y ∈ Fx.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hyB⟩
              exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
                ⟨Finset.mem_inter.mpr ⟨hyE, hyVFx⟩, hyB⟩⟩
            have hswap : ∑ B ∈ Fx, ∑ v ∈ E ∩ Fx.biUnion id, (if v ∈ B then 1 else 0) =
                ∑ v ∈ E ∩ Fx.biUnion id, deg Fx v := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              exact (card_filter_eq_sum_ite Fx (v ∈ ·)).symm
            rw [hswap, sum_const_nat_eq, mul_one] at hstep
            exact hstep
          have hsum_deg : ∑ v ∈ E ∩ Fx.biUnion id, deg Fx v = 2 * (E ∩ Fx.biUnion id).card := by
            rw [Finset.sum_congr rfl (fun v hv => hFx_deg_eq2 v (Finset.mem_inter.mp hv).2),
              sum_const_nat_eq, mul_comm]
          have hsub_erase : E ∩ Fx.biUnion id ⊆ E.erase x := by
            intro y hy
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hy).1⟩
            intro hyx
            exact hx_not_VFx (hyx ▸ (Finset.mem_inter.mp hy).2)
          have herase_card : (E.erase x).card = 3 := by
            rw [Finset.card_erase_of_mem hxE, hF.1 E hEF]
          have heq_set : E ∩ Fx.biUnion id = E.erase x :=
            Finset.eq_of_subset_of_card_le hsub_erase (by omega)
          have hu_in : u ∈ E ∩ Fx.biUnion id := by
            rw [heq_set]
            exact Finset.mem_erase.mpr ⟨hux, huE⟩
          exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hu_in).2
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨E, Finset.mem_filter.mpr ⟨hEF, hxE⟩, huE⟩)
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hxV
      · obtain ⟨B, hB, huB⟩ := Finset.mem_biUnion.mp hu'
        simp only [id_eq] at huB
        exact Finset.mem_biUnion.mpr ⟨B, (Finset.mem_filter.mp hB).1, huB⟩
  have hVF_card : (F.biUnion id).card = 11 := by
    rw [hVF_eq, Finset.card_insert_of_notMem hx_not_VFx, hVFx_card]
  let V := F.biUnion id
  let U := V.filter (fun v => deg F v = 3)
  let W := V.filter (fun v => ¬(deg F v = 3))
  have hUW_card : U.card + W.card = 11 := by
    have h1 : U.card + W.card = V.card := card_filter_add_card_filter_not V (fun v => deg F v = 3)
    have h2 : V.card = 11 := hVF_card
    omega
  have hW_deg2 : ∀ v ∈ W, deg F v = 2 := by
    intro v hv
    have hvV := (Finset.mem_filter.mp hv).1
    have hne3 := (Finset.mem_filter.mp hv).2
    have hge2 := two_le_deg_of_isErdosLovaszFamily (by omega) hF hvV
    have hle3 := hdeg_le3 v
    omega
  have hsum_degF : ∑ v ∈ V, deg F v = 32 := by
    have h1 : ∑ v ∈ V, deg F v = 4 * F.card := sum_deg_eq hF.1
    omega
  have hsum_split : ∑ v ∈ V, deg F v = 3 * U.card + 2 * W.card := by
    have hpart : ∑ v ∈ V, deg F v = (∑ v ∈ U, deg F v) + (∑ v ∈ W, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 3) (deg F)).symm
    have hUsum : ∑ v ∈ U, deg F v = 3 * U.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        sum_const_nat_eq, mul_comm]
    have hWsum : ∑ v ∈ W, deg F v = 2 * W.card := by
      rw [Finset.sum_congr rfl hW_deg2, sum_const_nat_eq, mul_comm]
    omega
  have hU_card : U.card = 10 := by omega
  have hW_card : W.card = 1 := by omega
  obtain ⟨w, hwW⟩ := Finset.card_eq_one.mp hW_card
  have hw_mem_W : w ∈ W := by rw [hwW]; simp
  have hw_deg2 : deg F w = 2 := hW_deg2 w hw_mem_W
  have hmissing : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ∀ E ∈ F, ¬(a ∈ E ∧ b ∈ E) := by
    by_contra hall
    push Not at hall
    have hcov_pairs : U.offDiag ⊆ F.biUnion (fun E => (E ∩ U).offDiag) := by
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      obtain ⟨E, hEF, hp1E, hp2E⟩ := hall p.1 hp1 p.2 hp2 hne
      exact Finset.mem_biUnion.mpr ⟨E, hEF,
        Finset.mem_offDiag.mpr ⟨Finset.mem_inter.mpr ⟨hp1E, hp1⟩,
          Finset.mem_inter.mpr ⟨hp2E, hp2⟩, hne⟩⟩
    have h90 : 90 ≤ ∑ E ∈ F, ((E ∩ U).offDiag).card := by
      have hcard_off : U.offDiag.card = 90 := by
        rw [Finset.offDiag_card, hU_card]
      exact (hcard_off ▸ Finset.card_le_card hcov_pairs).trans Finset.card_biUnion_le
    have hE_bound : ∀ E ∈ F, ((E ∩ U).offDiag).card = if w ∈ E then 6 else 12 := by
      intro E hEF
      rw [Finset.offDiag_card]
      have hEU : E ∩ U = E.erase w := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hyE, hyU⟩
          refine ⟨?_, hyE⟩
          intro hyw
          subst hyw
          exact (Finset.mem_filter.mp hw_mem_W).2 (Finset.mem_filter.mp hyU).2
        · rintro ⟨hyw, hyE⟩
          refine ⟨hyE, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E, hEF, hyE⟩, ?_⟩⟩
          by_contra hne3
          have hyW : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E, hEF, hyE⟩, hne3⟩
          rw [hwW, Finset.mem_singleton] at hyW
          exact hyw hyW
      rw [hEU]
      split_ifs with hwE
      · have : (E.erase w).card = 3 := by rw [Finset.card_erase_of_mem hwE, hF.1 E hEF]
        rw [this]
      · have : (E.erase w).card = 4 := by rw [Finset.erase_eq_of_notMem hwE, hF.1 E hEF]
        rw [this]
    have h84 : ∑ E ∈ F, ((E ∩ U).offDiag).card = 84 := by
      rw [Finset.sum_congr rfl hE_bound]
      have hsplit := (Finset.sum_filter_add_sum_filter_not F (w ∈ ·)
        (fun E => if w ∈ E then 6 else 12)).symm
      rw [hsplit]
      have hs1 : ∑ E ∈ F.filter (w ∈ ·), (if w ∈ E then 6 else 12) = 6 * deg F w := by
        have : ∀ E ∈ F.filter (w ∈ ·), (if w ∈ E then 6 else 12) = 6 := fun E hE => by
          simp [(Finset.mem_filter.mp hE).2]
        rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
        rfl
      have hs2 : ∑ E ∈ F.filter (w ∉ ·), (if w ∈ E then 6 else 12) = 12 * (avoid F w).card := by
        have : ∀ E ∈ F.filter (w ∉ ·), (if w ∈ E then 6 else 12) = 12 := fun E hE => by
          simp [(Finset.mem_filter.mp hE).2]
        rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
        rfl
      have hadd := deg_add_avoid_card F w
      omega
    omega
  obtain ⟨a, haU, b, hbU, _, hno_ab⟩ := hmissing
  have ha3 : deg F a = 3 := (Finset.mem_filter.mp haU).2
  have hb3 : deg F b = 3 := (Finset.mem_filter.mp hbU).2
  let Fa := F.filter (a ∈ ·)
  let Fb := F.filter (b ∈ ·)
  have hdisj_ab : Disjoint Fa Fb := by
    rw [Finset.disjoint_left]
    intro E hEa hEb
    exact hno_ab E (Finset.mem_filter.mp hEa).1
      ⟨(Finset.mem_filter.mp hEa).2, (Finset.mem_filter.mp hEb).2⟩
  let Fab := Fa ∪ Fb
  have hFab_card : Fab.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj_ab]
    exact by unfold Fa Fb deg at *; omega
  let Frem := F \ Fab
  have hFab_sub : Fab ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
  have hFrem_card : Frem.card = 2 := by
    dsimp only [Frem]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFab_sub]
    omega
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 Frem
    (fun A hA B hB => hF.2.1 A (Finset.sdiff_subset hA) B (Finset.sdiff_subset hB))
    (fun A hA => hNE A (Finset.sdiff_subset hA))
    (by omega)
  let S := insert a (insert b C)
  have hScard : S.card ≤ 3 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le a (insert b C)
    have h2 := Finset.card_insert_le b C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases haE : a ∈ E
    · exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self a _, haE⟩⟩
    · by_cases hbE : b ∈ E
      · exact ⟨b, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self b C), hbE⟩⟩
      · have hErem : E ∈ Frem := by
          refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
          intro hEab
          rcases Finset.mem_union.mp hEab with hEa | hEb
          · exact haE (Finset.mem_filter.mp hEa).2
          · exact hbE (Finset.mem_filter.mp hEb).2
        obtain ⟨y, hy⟩ := hChit E hErem
        exact ⟨y, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1),
            (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

theorem f_four : f 4 = 9 := by
  have hmem : F₄.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 4 F ∧ F.card = m} := ⟨F₄, F₄_isErdosLovaszFamily, rfl⟩
  have hle9 : F₄.card ≤ 9 := (List.toFinset_card_le _).trans (by decide)
  apply le_antisymm
  · exact (Nat.sInf_le hmem).trans hle9
  · refine le_csInf ⟨F₄.card, hmem⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact card_ge_nine_of_isErdosLovaszFamily_four hF

/-! ## Bounds for f(5) (Barát–Wanless 2021, arXiv:2011.04444): 12 ≤ f 5 ≤ 13 -/

/-- Barát–Wanless (2021) extremal 5-uniform intersecting hypergraph `B₁` on 17 vertices
with 13 edges and covering number 5. -/
private def F₅_list : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 5, 6, 7], [0, 2, 8, 9, 10], [0, 5, 8, 11, 12],
   [2, 5, 13, 14, 15], [3, 6, 8, 13, 16], [4, 5, 9, 10, 13], [2, 4, 6, 11, 12],
   [4, 7, 8, 14, 16], [3, 7, 9, 11, 15], [1, 10, 12, 15, 16], [1, 6, 9, 11, 14],
   [3, 7, 10, 12, 14]]

private def F₅ : Finset (Finset ℕ) :=
  (F₅_list.map List.toFinset).toFinset

private def edgeMask (e : List ℕ) : ℕ :=
  e.foldl (fun acc v => acc ||| (1 <<< v)) 0

private def F₅_masks : List ℕ := [31, 227, 1797, 6433, 57380, 74056, 9776, 6228, 82320, 35464, 103426, 19010, 21640]

private lemma F₅_masks_eq : F₅_masks = F₅_list.map edgeMask := by decide

private def avoidsQuadMask (a b c d : ℕ) : Bool :=
  let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
  F₅_masks.any (fun em => (em &&& m) == 0)

private def checkNo4CoverF5 : Bool :=
  (List.range 17).all fun d =>
    (List.range d).all fun c =>
      (List.range c).all fun b =>
        (List.range b).all fun a =>
          avoidsQuadMask a b c d

private lemma checkNo4CoverF5_true : checkNo4CoverF5 = true := by decide

private lemma F₅_list_len : F₅_list.length = 13 := rfl

private lemma F₅_list_props :
    (∀ e ∈ F₅_list, e.length = 5 ∧ e.Nodup ∧ ∀ x ∈ e, x < 17) ∧
    (∀ e₁ ∈ F₅_list, ∀ e₂ ∈ F₅_list, ∃ x ∈ e₁, x ∈ e₂) := by
  decide

private lemma F₅_list_not_mem_of_mask_zero :
    ∀ e ∈ F₅_list, ∀ x < 17, (edgeMask e &&& (1 <<< x)) = 0 → x ∉ e := by
  decide

private lemma and_eq_zero_of_and_or_eq_zero {m x y : ℕ} (h : (m &&& (x ||| y)) = 0) :
    (m &&& x) = 0 ∧ (m &&& y) = 0 := by
  constructor <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
    cases hm : Nat.testBit m i <;> cases hx : Nat.testBit x i <;>
      cases hy : Nat.testBit y i <;> simp_all

private lemma mem_F₅_of_mask_disjoint {a b c d : ℕ}
    (ha : a < 17) (hb : b < 17) (hc : c < 17) (hd : d < 17)
    (h : avoidsQuadMask a b c d = true) :
    ∃ A ∈ F₅, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧ d ∉ A := by
  unfold avoidsQuadMask at h
  rcases List.any_eq_true.mp h with ⟨em, hem, hzero⟩
  rw [F₅_masks_eq] at hem
  rcases List.mem_map.mp hem with ⟨e, he, rfl⟩
  have hz : (edgeMask e &&& (((1 <<< a) ||| (1 <<< b)) ||| (1 <<< c) ||| (1 <<< d))) = 0 :=
    beq_iff_eq.mp hzero
  have ⟨hz_abc, hz_d⟩ := and_eq_zero_of_and_or_eq_zero hz
  have ⟨hz_ab, hz_c⟩ := and_eq_zero_of_and_or_eq_zero hz_abc
  have ⟨hz_a, hz_b⟩ := and_eq_zero_of_and_or_eq_zero hz_ab
  refine ⟨e.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem he), ?_, ?_, ?_, ?_⟩
  · simpa using F₅_list_not_mem_of_mask_zero e he a ha hz_a
  · simpa using F₅_list_not_mem_of_mask_zero e he b hb hz_b
  · simpa using F₅_list_not_mem_of_mask_zero e he c hc hz_c
  · simpa using F₅_list_not_mem_of_mask_zero e he d hd hz_d

private lemma exists_ordered_quad_superset {S : Finset ℕ} (hS : S.card ≤ 4)
    (hsub : S ⊆ Finset.range 17) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < 17 ∧ S ⊆ {a, b, c, d} := by
  obtain ⟨T, hST, hTr, hTcard⟩ := exists_superset_subset_card_eq hsub hS (by simp)
  let L := T.sort (· ≤ ·)
  have hLlen : L.length = 4 := by
    rw [Finset.length_sort, hTcard]
  have hLsorted : L.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := T.sort_nodup (· ≤ ·)
  match hL : L with
  | [a, b, c, d] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hLsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hLnodup
    have hmemT : ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      change x ∈ L ↔ _
      rw [hL]
      simp
    have hd17 : d < 17 := Finset.mem_range.mp (hTr ((hmemT d).mpr (by simp)))
    refine ⟨a, b, c, d, by omega, by omega, by omega, hd17, ?_⟩
    intro x hxS
    have hxT := hST hxS
    rw [hmemT] at hxT
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hxT
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hLlen

private lemma F₅_isErdosLovaszFamily : IsErdosLovaszFamily 5 F₅ := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e, he, rfl⟩
    have ⟨hlen, hnodup, _⟩ := F₅_list_props.1 e he
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  · intro A hA B hB
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨e₂, he₂, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := F₅_list_props.2 e₁ he₁ e₂ he₂
    exact ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx₁, List.mem_toFinset.mpr hx₂⟩⟩
  · intro S hScard
    have hV5_sub : F₅.biUnion id ⊆ Finset.range 17 := by
      intro x hx
      obtain ⟨A, hAF, hxA⟩ := Finset.mem_biUnion.mp hx
      simp only [id_eq] at hxA
      rcases List.mem_map.mp (List.mem_toFinset.mp hAF) with ⟨e, he, rfl⟩
      exact Finset.mem_range.mpr ((F₅_list_props.1 e he).2.2 x (List.mem_toFinset.mp hxA))
    have hsub : S ∩ F₅.biUnion id ⊆ Finset.range 17 :=
      Finset.inter_subset_right.trans hV5_sub
    have hcard' : (S ∩ F₅.biUnion id).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hScard
    obtain ⟨a, b, c, d, hab, hbc, hcd, hd17, hT⟩ := exists_ordered_quad_superset hcard' hsub
    have ha17 : a < 17 := by omega
    have hb17 : b < 17 := by omega
    have hc17 : c < 17 := by omega
    have h1 := List.all_eq_true.mp checkNo4CoverF5_true d (List.mem_range.mpr hd17)
    have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr hcd)
    have h3 := List.all_eq_true.mp h2 b (List.mem_range.mpr hbc)
    have h4 := List.all_eq_true.mp h3 a (List.mem_range.mpr hab)
    obtain ⟨A, hA, haA, hbA, hcA, hdA⟩ := mem_F₅_of_mask_disjoint ha17 hb17 hc17 hd17 h4
    refine ⟨A, hA, (disjoint_iff_disjoint_inter_biUnion hA).mpr ?_⟩
    rw [Finset.disjoint_left]
    intro x hxS hxA
    have hxT := hT hxS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl | rfl
    · exact haA hxA
    · exact hbA hxA
    · exact hcA hxA
    · exact hdA hxA

private lemma card_map_toFinset_le (L : List (List ℕ)) :
    (L.map List.toFinset).toFinset.card ≤ L.length :=
  (List.toFinset_card_le _).trans (by rw [List.length_map])

private lemma F₅_card_le_13 : F₅.card ≤ 13 :=
  Nat.le_trans (card_map_toFinset_le F₅_list) (Nat.le_of_eq F₅_list_len)

theorem f_five_le : f 5 ≤ 13 := by
  have hmem : F₅.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F ∧ F.card = m} :=
    ⟨F₅, F₅_isErdosLovaszFamily, rfl⟩
  exact (Nat.sInf_le hmem).trans F₅_card_le_13

/-- Any 5-uniform intersecting family with at most 7 edges has a 3-cover. -/
private lemma exists_three_cover_of_five_le_seven {G : Finset (Finset ℕ)}
    (hU : ∀ A ∈ G, A.card = 5)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hcard : G.card ≤ 7) :
    ∃ C : Finset ℕ, C.card ≤ 3 ∧ HitsAll C G := by
  have hNE : ∀ A ∈ G, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hU A hA]; omega)
  by_cases hle6 : G.card ≤ 6
  · exact exists_cover_of_intersecting 3 G hInt hNE (by omega)
  · have h7 : G.card = 7 := by omega
    obtain ⟨u, _, hu3⟩ := exists_deg_ge_three hU hInt (by omega)
    have hav : (avoid G u).card ≤ 4 := by
      have := deg_add_avoid_card G u
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 (avoid G u)
      (fun A hA B hB => hInt A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact ⟨insert u C, (Finset.card_insert_le u C).trans (by omega), hitsAll_insert_of_avoid hChit⟩

/-- Barát–Wanless (2021) Proposition 6.3 + degree peeling: every Erdős–Lovász 5-family
has at least 12 edges. -/
private lemma card_ge_twelve_of_isErdosLovaszFamily_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) : 12 ≤ F.card := by
  by_contra hlt
  have hNE : ∀ A ∈ F, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hF.1 A hA]; omega)
  by_cases hle8 : F.card ≤ 8
  · obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 4 F hF.2.1 hNE (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hChit
  by_cases h9 : F.card = 9
  · obtain ⟨v, _, hv3⟩ := exists_deg_ge_three hF.1 hF.2.1 (by omega)
    have hav : (avoid F v).card ≤ 6 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 3 (avoid F v)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  by_cases h10 : F.card = 10
  · obtain ⟨v, _, hv3⟩ := exists_deg_ge_three hF.1 hF.2.1 (by omega)
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  have h11 : F.card = 11 := by omega
  have hdeg_le3 : ∀ v, deg F v ≤ 3 := by
    intro v
    by_contra hgt
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  let V := F.biUnion id
  let U := V.filter (fun v => deg F v = 3)
  let W := V.filter (fun v => ¬(deg F v = 3))
  have hW_deg2 : ∀ v ∈ W, deg F v = 2 := by
    intro v hv
    have hvV := (Finset.mem_filter.mp hv).1
    have hne3 := (Finset.mem_filter.mp hv).2
    have hge2 := two_le_deg_of_isErdosLovaszFamily (by omega) hF hvV
    have hle3 := hdeg_le3 v
    omega
  have hsum_deg : ∑ v ∈ V, deg F v = 55 := by
    have h1 : ∑ v ∈ V, deg F v = 5 * F.card := sum_deg_eq hF.1
    omega
  have hsum_split : 3 * U.card + 2 * W.card = 55 := by
    have hpart : ∑ v ∈ V, deg F v = (∑ v ∈ U, deg F v) + (∑ v ∈ W, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 3) (deg F)).symm
    have hUsum : ∑ v ∈ U, deg F v = 3 * U.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        sum_const_nat_eq, mul_comm]
    have hWsum : ∑ v ∈ W, deg F v = 2 * W.card := by
      rw [Finset.sum_congr rfl hW_deg2, sum_const_nat_eq, mul_comm]
    omega
  have hpairs : 110 ≤ ∑ v ∈ V, deg F v * (deg F v - 1) := by
    have h1 : F.card * (F.card - 1) ≤ ∑ v ∈ V, deg F v * (deg F v - 1) :=
      double_count_pairs hF.2.1
    rw [h11] at h1
    omega
  have hpairs_split : ∑ v ∈ V, deg F v * (deg F v - 1) = 6 * U.card + 2 * W.card := by
    have hpart : ∑ v ∈ V, deg F v * (deg F v - 1) =
        (∑ v ∈ U, deg F v * (deg F v - 1)) + (∑ v ∈ W, deg F v * (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 3)
        (fun v => deg F v * (deg F v - 1))).symm
    have hUsum : ∑ v ∈ U, deg F v * (deg F v - 1) = 6 * U.card := by
      have : ∀ v ∈ U, deg F v * (deg F v - 1) = 6 := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    have hWsum : ∑ v ∈ W, deg F v * (deg F v - 1) = 2 * W.card := by
      have : ∀ v ∈ W, deg F v * (deg F v - 1) = 2 := fun v hv => by
        rw [hW_deg2 v hv]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    omega
  omega

theorem f_five_ge_twelve : 12 ≤ f 5 := by
  have hmem : F₅.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F ∧ F.card = m} :=
    ⟨F₅, F₅_isErdosLovaszFamily, rfl⟩
  refine le_csInf ⟨F₅.card, hmem⟩ ?_
  rintro m ⟨F, hF, rfl⟩
  exact card_ge_twelve_of_isErdosLovaszFamily_five hF

/-- Structural reduction for the remaining `|F| = 12` case (Barát–Wanless 2021, Section 6.2 &
Lemma 6.4): any hypothetical 12-edge Erdős–Lovász 5-family has vertex degrees in `{2, 3, 4}`
and `15 ≤ |V(F)| ≤ 21`. -/
theorem card_twelve_five_structural_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (v ∈ ·)).card ∧ (F.filter (v ∈ ·)).card ≤ 4) ∧
      15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 21 := by
  have hdeg_le4 : ∀ v, deg F v ≤ 4 := by
    intro v
    by_contra hgt
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    fun v hv => ⟨two_le_deg_of_isErdosLovaszFamily (by omega) hF hv, hdeg_le4 v⟩
  have hsum_deg : ∑ v ∈ F.biUnion id, deg F v = 60 := by
    have := sum_deg_eq hF.1
    omega
  have hV_ge15 : 15 ≤ (F.biUnion id).card := by
    have hle : ∑ v ∈ F.biUnion id, deg F v ≤ ∑ _v ∈ F.biUnion id, 4 :=
      Finset.sum_le_sum fun v _ => hdeg_le4 v
    rw [sum_const_nat_eq] at hle
    omega
  have hV_le21 : (F.biUnion id).card ≤ 21 := by
    have hpairs : 132 ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
      have h1 := double_count_pairs hF.2.1
      rw [h12] at h1
      omega
    have hlin : ∑ v ∈ F.biUnion id, (deg F v * (deg F v - 1) + 8) ≤
        ∑ v ∈ F.biUnion id, 5 * deg F v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have ⟨h2, h4⟩ := hdeg_bounds v hv
      have hd : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4 := by omega
      rcases hd with h | h | h <;> simp [h]
    rw [Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hlin
    omega
  exact ⟨hdeg_bounds, hV_ge15, hV_le21⟩

private lemma sum_deg_sub_one_eq_sum_inter_card {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ F) :
    ∑ v ∈ A, (deg F v - 1) = ∑ B ∈ F.erase A, (A ∩ B).card := by
  have h1 : ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hvA => ?_
    rw [← card_filter_eq_sum_ite]
    have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← card_filter_eq_sum_ite]
  have heq : A.filter (· ∈ B) = A ∩ B := by
    ext x
    simp [Finset.mem_inter]
  rw [heq]

private lemma sum_deg_mul_sub_one_eq_sum_edge_sum (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) = ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have hAeq : ∀ A ∈ F,
      ∑ v ∈ A, (deg F v - 1) =
        ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
    intro A hA
    rw [← Finset.sum_filter]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      intro hxA
      exact ⟨A, hA, hxA⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, sum_const_nat_eq]
  rfl

/-- Exact vertex-count and degree-multiplicity equations for any hypothetical 12-edge
Erdős–Lovász 5-family (`n2 + n3 + n4 = |V|`, `2*n2 + 3*n3 + 4*n4 = 60`, `2*|V| + n3 + 2*n4 = 60`). -/
theorem card_twelve_five_vertex_count_eq {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let V2 := V.filter (fun v => (F.filter (v ∈ ·)).card = 2)
    let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
    let V4 := V.filter (fun v => (F.filter (v ∈ ·)).card = 4)
    V.card = V2.card + V3.card + V4.card ∧
      2 * V2.card + 3 * V3.card + 4 * V4.card = 60 ∧
      2 * V.card + V3.card + 2 * V4.card = 60 := by
  intro V V2 V3 V4
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 := by
    have ⟨hb, _, _⟩ := card_twelve_five_structural_bounds hF h12
    exact hb
  let Vne4 := V.filter (fun v => ¬(deg F v = 4))
  have hV_split4 : V4.card + Vne4.card = V.card :=
    card_filter_add_card_filter_not V (fun v => deg F v = 4)
  have hV3_eq : Vne4.filter (fun v => deg F v = 3) = V3 := by
    ext v
    simp only [Vne4, V3, Finset.mem_filter]
    change (v ∈ V ∧ ¬deg F v = 4) ∧ deg F v = 3 ↔ v ∈ V ∧ deg F v = 3
    constructor
    · rintro ⟨⟨hv, _⟩, h3⟩; exact ⟨hv, h3⟩
    · rintro ⟨hv, h3⟩; exact ⟨⟨hv, by omega⟩, h3⟩
  have hV2_eq : Vne4.filter (fun v => ¬(deg F v = 3)) = V2 := by
    ext v
    simp only [Vne4, V2, Finset.mem_filter]
    change (v ∈ V ∧ ¬deg F v = 4) ∧ ¬deg F v = 3 ↔ v ∈ V ∧ deg F v = 2
    constructor
    · rintro ⟨⟨hv, hne4⟩, hne3⟩
      have ⟨h2, h4⟩ := hdeg_bounds v hv
      exact ⟨hv, by omega⟩
    · rintro ⟨hv, h2⟩
      exact ⟨⟨hv, by omega⟩, by omega⟩
  have hVne4_split : V3.card + V2.card = Vne4.card := by
    have h := card_filter_add_card_filter_not Vne4 (fun v => deg F v = 3)
    rw [hV3_eq, hV2_eq] at h
    exact h
  have hsum_deg : ∑ v ∈ V, deg F v = 60 := by
    have h := sum_deg_eq hF.1
    change ∑ v ∈ V, deg F v = 5 * F.card at h
    omega
  have hsum_split : ∑ v ∈ V, deg F v = 2 * V2.card + 3 * V3.card + 4 * V4.card := by
    have hs4 : ∑ v ∈ V, deg F v = (∑ v ∈ V4, deg F v) + (∑ v ∈ Vne4, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 4) (deg F)).symm
    have hs3 : ∑ v ∈ Vne4, deg F v = (∑ v ∈ V3, deg F v) + (∑ v ∈ V2, deg F v) := by
      have h := (Finset.sum_filter_add_sum_filter_not Vne4 (fun v => deg F v = 3) (deg F)).symm
      rw [hV3_eq, hV2_eq] at h
      exact h
    have h4sum : ∑ v ∈ V4, deg F v = 4 * V4.card := by
      have h4 : ∀ v ∈ V4, deg F v = 4 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h4, sum_const_nat_eq, mul_comm]
    have h3sum : ∑ v ∈ V3, deg F v = 3 * V3.card := by
      have h3 : ∀ v ∈ V3, deg F v = 3 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h3, sum_const_nat_eq, mul_comm]
    have h2sum : ∑ v ∈ V2, deg F v = 2 * V2.card := by
      have h2 : ∀ v ∈ V2, deg F v = 2 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
    omega
  omega

/-- Exact ordered-pair excess identity and bound for any hypothetical 12-edge Erdős–Lovász
5-family: `excess + n3 = 8 * (21 - |V|)` and `excess ≤ 8 * (21 - |V|)`. -/
theorem card_twelve_five_excess_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let pairSum := ∑ v ∈ V, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    132 ≤ pairSum ∧
      (pairSum - 132) + n3 = 8 * (21 - V.card) ∧
      pairSum - 132 ≤ 8 * (21 - V.card) := by
  intro V pairSum n3
  have hstruct := card_twelve_five_structural_bounds hF h12
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 := hstruct.1
  have hV21 : V.card ≤ 21 := hstruct.2.2
  have hpairs : 132 ≤ pairSum := by
    have h1 := double_count_pairs hF.2.1
    rw [h12] at h1
    change 12 * (12 - 1) ≤ pairSum at h1
    omega
  have hsum_deg : ∑ v ∈ V, deg F v = 60 := by
    have h := sum_deg_eq hF.1
    change ∑ v ∈ V, deg F v = 5 * F.card at h
    omega
  have hpt_id : ∑ v ∈ V, (deg F v * (deg F v - 1) + (if deg F v = 3 then 1 else 0) + 8) =
      ∑ v ∈ V, 5 * deg F v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have ⟨h2, h4⟩ := hdeg_bounds v hv
    have hd : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4 := by omega
    rcases hd with h | h | h <;> simp [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hpt_id
  have hn3_eq : ∑ v ∈ V, (if deg F v = 3 then 1 else 0) = n3 := by
    rw [← card_filter_eq_sum_ite]
    rfl
  rw [hn3_eq] at hpt_id
  change pairSum + n3 + V.card * 8 = 5 * ∑ v ∈ V, deg F v at hpt_id
  omega

/-- Elimination of the extremal `|V| = 21` (`n2 = 12, n3 = 0, n4 = 9`) profile:
zero excess forces linearity (`|A ∩ B| = 1`), every edge has 3 degree-4 vertices covering
`1 + 3 + 3 + 3 = 10` edges, and the remaining 2 intersecting edges yield a 4-cover. -/
theorem card_twelve_five_v21_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 21 := by
  intro h21
  let V := F.biUnion id
  have hV21 : V.card = 21 := h21
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  have ⟨hpairs_ge, hexcess_eq, _⟩ := card_twelve_five_excess_bound hF h12
  change 132 ≤ ∑ v ∈ V, deg F v * (deg F v - 1) at hpairs_ge
  change (∑ v ∈ V, deg F v * (deg F v - 1) - 132) +
    (V.filter (fun v => deg F v = 3)).card = 8 * (21 - V.card) at hexcess_eq
  have hpair_eq : ∑ v ∈ V, deg F v * (deg F v - 1) = 132 := by omega
  have hn3_zero : (V.filter (fun v => deg F v = 3)).card = 0 := by omega
  have hdeg_2_or_4 : ∀ v ∈ V, deg F v = 2 ∨ deg F v = 4 := by
    intro v hv
    have ⟨h2, h4⟩ := hdeg_bounds v hv
    have hne3 : deg F v ≠ 3 := by
      intro h3
      have hpos : 0 < (V.filter (fun u => deg F u = 3)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h3⟩⟩
      omega
    omega
  have hA_sum : ∀ A ∈ F, ∑ v ∈ A, (deg F v - 1) = 11 := by
    intro A hA
    have hge : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
      have h := sum_deg_sub_one_ge hF.2.1 hA
      omega
    by_contra hne
    have hlt : 11 < ∑ v ∈ A, (deg F v - 1) := by omega
    have hstrict : ∑ _B ∈ F, 11 < ∑ B ∈ F, ∑ v ∈ B, (deg F v - 1) :=
      Finset.sum_lt_sum (fun B hB => by have h := sum_deg_sub_one_ge hF.2.1 hB; omega)
        ⟨A, hA, hlt⟩
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hstrict
    change 12 * 11 < ∑ v ∈ V, deg F v * (deg F v - 1) at hstrict
    omega
  have hlin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 := by
    intro A hA B hB hne
    have hBerase : B ∈ F.erase A := Finset.mem_erase.mpr ⟨Ne.symm hne, hB⟩
    have hge1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr (hF.2.1 A hA B hB)
    by_contra hne1
    have hlt1 : 1 < (A ∩ B).card := by omega
    have hstrict : ∑ _E ∈ F.erase A, 1 < ∑ E ∈ F.erase A, (A ∩ E).card :=
      Finset.sum_lt_sum
        (fun E hE => Finset.card_pos.mpr (hF.2.1 A hA E (Finset.mem_of_mem_erase hE)))
        ⟨B, hBerase, hlt1⟩
    rw [sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one,
      ← sum_deg_sub_one_eq_sum_inter_card hA, hA_sum A hA] at hstrict
    omega
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let UA := A.filter (fun v => deg F v = 4)
  let WA := A.filter (fun v => ¬(deg F v = 4))
  have hUA_WA : UA.card + WA.card = 5 := by
    have h := card_filter_add_card_filter_not A (fun v => deg F v = 4)
    rw [hF.1 A hA] at h
    exact h
  have hWA_deg2 : ∀ v ∈ WA, deg F v = 2 := by
    intro v hv
    have hvA := (Finset.mem_filter.mp hv).1
    have hne4 := (Finset.mem_filter.mp hv).2
    have hvV : v ∈ V := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    rcases hdeg_2_or_4 v hvV with h2 | h4
    · exact h2
    · exact False.elim (hne4 h4)
  have hA_split : ∑ v ∈ A, (deg F v - 1) = 3 * UA.card + WA.card := by
    have hs : ∑ v ∈ A, (deg F v - 1) =
        (∑ v ∈ UA, (deg F v - 1)) + (∑ v ∈ WA, (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not A (fun v => deg F v = 4)
        (fun v => deg F v - 1)).symm
    have hsU : ∑ v ∈ UA, (deg F v - 1) = 3 * UA.card := by
      have : ∀ v ∈ UA, deg F v - 1 = 3 := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    have hsW : ∑ v ∈ WA, (deg F v - 1) = WA.card := by
      have : ∀ v ∈ WA, deg F v - 1 = 1 := fun v hv => by rw [hWA_deg2 v hv]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_one]
    omega
  have hUA_card : UA.card = 3 := by
    have := hA_sum A hA
    omega
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hUA_eq⟩ := Finset.card_eq_three.mp hUA_card
  have hu1_mem : u₁ ∈ UA := by rw [hUA_eq]; simp
  have hu2_mem : u₂ ∈ UA := by rw [hUA_eq]; simp
  have hu3_mem : u₃ ∈ UA := by rw [hUA_eq]; simp
  have hu1A : u₁ ∈ A := (Finset.mem_filter.mp hu1_mem).1
  have hu2A : u₂ ∈ A := (Finset.mem_filter.mp hu2_mem).1
  have hu3A : u₃ ∈ A := (Finset.mem_filter.mp hu3_mem).1
  have hu1_deg : deg F u₁ = 4 := (Finset.mem_filter.mp hu1_mem).2
  have hu2_deg : deg F u₂ = 4 := (Finset.mem_filter.mp hu2_mem).2
  have hu3_deg : deg F u₃ = 4 := (Finset.mem_filter.mp hu3_mem).2
  let G₁ := (F.erase A).filter (u₁ ∈ ·)
  let G₂ := (F.erase A).filter (u₂ ∈ ·)
  let G₃ := (F.erase A).filter (u₃ ∈ ·)
  have hG_card : ∀ u ∈ A, deg F u = 4 → ((F.erase A).filter (u ∈ ·)).card = 3 := by
    intro u huA hudeg
    have heq : (F.erase A).filter (u ∈ ·) = (F.filter (u ∈ ·)).erase A := by
      ext B; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, huA⟩)]
    change deg F u - 1 = 3
    rw [hudeg]
  have hG1_card : G₁.card = 3 := hG_card u₁ hu1A hu1_deg
  have hG2_card : G₂.card = 3 := hG_card u₂ hu2A hu2_deg
  have hG3_card : G₃.card = 3 := hG_card u₃ hu3A hu3_deg
  have hG_disj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Disjoint ((F.erase A).filter (x ∈ ·)) ((F.erase A).filter (y ∈ ·)) := by
    intro x hxA y hyA hxy
    rw [Finset.disjoint_left]
    intro B hBx hBy
    have hBA : B ≠ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hBx).1).1
    have hBF : B ∈ F := (Finset.mem_erase.mp (Finset.mem_filter.mp hBx).1).2
    have hxB : x ∈ B := (Finset.mem_filter.mp hBx).2
    have hyB : y ∈ B := (Finset.mem_filter.mp hBy).2
    have hsub : ({x, y} : Finset ℕ) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
      · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
      exact hc ▸ Finset.card_le_card hsub
    have h1 := hlin A hA B hBF (Ne.symm hBA)
    omega
  have hd12 : Disjoint G₁ G₂ := hG_disj u₁ hu1A u₂ hu2A hu12
  have hd13 : Disjoint G₁ G₃ := hG_disj u₁ hu1A u₃ hu3A hu13
  have hd23 : Disjoint G₂ G₃ := hG_disj u₂ hu2A u₃ hu3A hu23
  have hd12_3 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let G123 := (G₁ ∪ G₂) ∪ G₃
  have hG123_card : G123.card = 9 := by
    dsimp only [G123]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hG1_card, hG2_card, hG3_card]
  have hA_not_G123 : A ∉ G123 := by
    intro hmem
    simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hmem
    rcases hmem with (⟨⟨hne, _⟩, _⟩ | ⟨⟨hne, _⟩, _⟩) | ⟨⟨hne, _⟩, _⟩ <;> exact hne rfl
  let H := insert A G123
  have hH_card : H.card = 10 := by
    dsimp only [H]
    rw [Finset.card_insert_of_notMem hA_not_G123, hG123_card]
  have hH_sub : H ⊆ F := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hA
    · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hB'
      rcases hB' with (⟨⟨_, hBF⟩, _⟩ | ⟨⟨_, hBF⟩, _⟩) | ⟨⟨_, hBF⟩, _⟩ <;> exact hBF
  let R := F \ H
  have hR_card : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, h12, hH_card]
  have hNE : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u₁ (insert u₂ (insert u₃ C))
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u₁ (insert u₂ (insert u₃ C))
    have h2 := Finset.card_insert_le u₂ (insert u₃ C)
    have h3 := Finset.card_insert_le u₃ C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases hEA : E = A
    · subst hEA
      exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, hu1A⟩⟩
    · by_cases h1 : u₁ ∈ E
      · exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, h1⟩⟩
      · by_cases h2 : u₂ ∈ E
        · exact ⟨u₂, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _), h2⟩⟩
        · by_cases h3 : u₃ ∈ E
          · exact ⟨u₃, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self u₃ C)),
                h3⟩⟩
          · have hER : E ∈ R := by
              refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
              intro hEH
              rcases Finset.mem_insert.mp hEH with rfl | hEG
              · exact hEA rfl
              · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter] at hEG
                rcases hEG with (⟨_, hu1E⟩ | ⟨_, hu2E⟩) | ⟨_, hu3E⟩
                · exact h1 hu1E
                · exact h2 hu2E
                · exact h3 hu3E
            obtain ⟨y, hy⟩ := hChit E hER
            exact ⟨y, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1)),
                (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

/-- Tightened vertex upper bound after eliminating `|V| = 21`: any hypothetical 12-edge
Erdős–Lovász 5-family satisfies `15 ≤ |V(F)| ≤ 20`. -/
theorem card_twelve_five_vertex_le_twenty {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 20 := by
  have ⟨_, h15, h21⟩ := card_twelve_five_structural_bounds hF h12
  have hne := card_twelve_five_v21_impossible hF h12
  omega

/-! ## Analytic Elimination of `|V| = 20` and `|V| = 18, n4 ∈ {11, 12}` -/

private noncomputable def deg4Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (F.biUnion id).filter (fun v => deg F v = 4)

private noncomputable def edgeDeg4 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 4)

private lemma deg4Set_filter_mem_eq {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (deg4Set F).filter (· ∈ A) = edgeDeg4 F A := by
  ext x
  simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨_, hd4⟩, hxA⟩; exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd4⟩, hxA⟩

private lemma deg_four_pair_cooccur {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {u v : ℕ} (hu : deg F u = 4) (hv : deg F v = 4) :
    ∃ A ∈ F, u ∈ A ∧ v ∈ A := by
  by_contra hno
  let Fu := F.filter (u ∈ ·)
  let Fv := F.filter (v ∈ ·)
  have hFu_card : Fu.card = 4 := hu
  have hFv_card : Fv.card = 4 := hv
  have hdisj : Disjoint Fu Fv := by
    rw [Finset.disjoint_left]
    intro A hAu hAv
    exact hno ⟨A, (Finset.mem_filter.mp hAu).1,
      (Finset.mem_filter.mp hAu).2, (Finset.mem_filter.mp hAv).2⟩
  have hunion_card : (Fu ∪ Fv).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hFu_card, hFv_card]
  have hunion_sub : Fu ∪ Fv ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
  let R := F \ (Fu ∪ Fv)
  have hR_card : R.card = 4 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hunion_sub, h12, hunion_card]
  have hNE : ∀ E ∈ F, E.Nonempty :=
    fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u (insert v C)
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u (insert v C)
    have h2 := Finset.card_insert_le v C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases huE : u ∈ E
    · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, huE⟩⟩
    · by_cases hvE : v ∈ E
      · exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v C), hvE⟩⟩
      · have hER : E ∈ R := by
          refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
          intro hEU
          rcases Finset.mem_union.mp hEU with hEu | hEv
          · exact huE (Finset.mem_filter.mp hEu).2
          · exact hvE (Finset.mem_filter.mp hEv).2
        obtain ⟨y, hy⟩ := hChit E hER
        exact ⟨y, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1),
            (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

private lemma sum_edgeDeg4_card_eq (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, (edgeDeg4 F A).card = 4 * (deg4Set F).card := by
  have h1 : ∀ A ∈ F, (edgeDeg4 F A).card = ∑ v ∈ deg4Set F, if v ∈ A then 1 else 0 := by
    intro A hA
    rw [← deg4Set_filter_mem_eq hA, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ v ∈ deg4Set F, (∑ A ∈ F, if v ∈ A then 1 else 0) = 4 := by
    intro v hv
    rw [← card_filter_eq_sum_ite]
    exact (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma v4_pairs_le_sum_edgeDeg4_pairs {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (deg4Set F).card * ((deg4Set F).card - 1) ≤
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
  have hu_bound : ∀ u ∈ deg4Set F,
      (deg4Set F).card - 1 ≤
        ∑ A ∈ F, if u ∈ A then (edgeDeg4 F A).card - 1 else 0 := by
    intro u hu
    have hu4 : deg F u = 4 := (Finset.mem_filter.mp hu).2
    have hstep1 : (deg4Set F).card - 1 ≤
        ∑ v ∈ (deg4Set F).erase u, ∑ A ∈ F, if u ∈ A ∧ v ∈ A then 1 else 0 := by
      calc (deg4Set F).card - 1
          = ((deg4Set F).erase u).card := (Finset.card_erase_of_mem hu).symm
        _ = ∑ _v ∈ (deg4Set F).erase u, 1 := by rw [sum_const_nat_eq, mul_one]
        _ ≤ ∑ v ∈ (deg4Set F).erase u, ∑ A ∈ F, if u ∈ A ∧ v ∈ A then 1 else 0 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv4 : deg F v = 4 :=
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
            obtain ⟨A, hAF, huA, hvA⟩ := deg_four_pair_cooccur hF h12 hu4 hv4
            rw [← card_filter_eq_sum_ite]
            exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, huA, hvA⟩⟩
    rw [Finset.sum_comm] at hstep1
    have hstep2 : ∀ A ∈ F,
        (∑ v ∈ (deg4Set F).erase u, if u ∈ A ∧ v ∈ A then 1 else 0) =
          if u ∈ A then (edgeDeg4 F A).card - 1 else 0 := by
      intro A hA
      by_cases huA : u ∈ A
      · simp only [huA, true_and, ↓reduceIte]
        rw [← card_filter_eq_sum_ite]
        have heq : ((deg4Set F).erase u).filter (· ∈ A) = (edgeDeg4 F A).erase u := by
          ext x
          simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨⟨hxne, _, hxd4⟩, hxA⟩; exact ⟨hxne, hxA, hxd4⟩
          · rintro ⟨hxne, hxA, hxd4⟩; exact ⟨⟨hxne, ⟨A, hA, hxA⟩, hxd4⟩, hxA⟩
        have hu_edge : u ∈ edgeDeg4 F A := Finset.mem_filter.mpr ⟨huA, hu4⟩
        rw [heq, Finset.card_erase_of_mem hu_edge]
      · simp only [huA, false_and, ↓reduceIte, Finset.sum_const_zero]
    exact Nat.le_trans hstep1 (Nat.le_of_eq (Finset.sum_congr rfl hstep2))
  calc (deg4Set F).card * ((deg4Set F).card - 1)
      = ∑ _u ∈ deg4Set F, ((deg4Set F).card - 1) := (sum_const_nat_eq _ _).symm
    _ ≤ ∑ u ∈ deg4Set F, ∑ A ∈ F, if u ∈ A then (edgeDeg4 F A).card - 1 else 0 :=
        Finset.sum_le_sum hu_bound
    _ = ∑ A ∈ F, ∑ u ∈ deg4Set F, if u ∈ A then (edgeDeg4 F A).card - 1 else 0 :=
        Finset.sum_comm
    _ = ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [← Finset.sum_filter, deg4Set_filter_mem_eq hA, sum_const_nat_eq]

private lemma sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) (hUA_card : (edgeDeg4 F A).card = 3) :
    12 ≤ ∑ v ∈ A, (deg F v - 1) := by
  have hge11 : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
    have h := sum_deg_sub_one_ge hF.2.1 hA
    omega
  by_contra hlt12
  have hA_sum : (∑ v ∈ A, (deg F v - 1)) = 11 := by omega
  have hlinA : ∀ B ∈ F.erase A, (A ∩ B).card = 1 := by
    intro B hBerase
    have hB : B ∈ F := Finset.mem_of_mem_erase hBerase
    have hge1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr (hF.2.1 A hA B hB)
    by_contra hne1
    have hlt1 : 1 < (A ∩ B).card := by omega
    have hstrict : ∑ _E ∈ F.erase A, 1 < ∑ E ∈ F.erase A, (A ∩ E).card :=
      Finset.sum_lt_sum
        (fun E hE => Finset.card_pos.mpr (hF.2.1 A hA E (Finset.mem_of_mem_erase hE)))
        ⟨B, hBerase, hlt1⟩
    rw [sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one,
      ← sum_deg_sub_one_eq_sum_inter_card hA, hA_sum] at hstrict
    omega
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hUA_eq⟩ := Finset.card_eq_three.mp hUA_card
  have hu1_mem : u₁ ∈ edgeDeg4 F A := by rw [hUA_eq]; simp
  have hu2_mem : u₂ ∈ edgeDeg4 F A := by rw [hUA_eq]; simp
  have hu3_mem : u₃ ∈ edgeDeg4 F A := by rw [hUA_eq]; simp
  have hu1A : u₁ ∈ A := (Finset.mem_filter.mp hu1_mem).1
  have hu2A : u₂ ∈ A := (Finset.mem_filter.mp hu2_mem).1
  have hu3A : u₃ ∈ A := (Finset.mem_filter.mp hu3_mem).1
  have hu1_deg : deg F u₁ = 4 := (Finset.mem_filter.mp hu1_mem).2
  have hu2_deg : deg F u₂ = 4 := (Finset.mem_filter.mp hu2_mem).2
  have hu3_deg : deg F u₃ = 4 := (Finset.mem_filter.mp hu3_mem).2
  let G₁ := (F.erase A).filter (u₁ ∈ ·)
  let G₂ := (F.erase A).filter (u₂ ∈ ·)
  let G₃ := (F.erase A).filter (u₃ ∈ ·)
  have hG_card : ∀ u ∈ A, deg F u = 4 → ((F.erase A).filter (u ∈ ·)).card = 3 := by
    intro u huA hudeg
    have heq : (F.erase A).filter (u ∈ ·) = (F.filter (u ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, huA⟩)]
    change deg F u - 1 = 3
    rw [hudeg]
  have hG1_card : G₁.card = 3 := hG_card u₁ hu1A hu1_deg
  have hG2_card : G₂.card = 3 := hG_card u₂ hu2A hu2_deg
  have hG3_card : G₃.card = 3 := hG_card u₃ hu3A hu3_deg
  have hG_disj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Disjoint ((F.erase A).filter (x ∈ ·)) ((F.erase A).filter (y ∈ ·)) := by
    intro x hxA y hyA hxy
    rw [Finset.disjoint_left]
    intro B hBx hBy
    have hBerase : B ∈ F.erase A := (Finset.mem_filter.mp hBx).1
    have hxB : x ∈ B := (Finset.mem_filter.mp hBx).2
    have hyB : y ∈ B := (Finset.mem_filter.mp hBy).2
    have hsub : ({x, y} : Finset ℕ) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
      · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
      exact hc ▸ Finset.card_le_card hsub
    have h1 := hlinA B hBerase
    omega
  have hd12 : Disjoint G₁ G₂ := hG_disj u₁ hu1A u₂ hu2A hu12
  have hd13 : Disjoint G₁ G₃ := hG_disj u₁ hu1A u₃ hu3A hu13
  have hd23 : Disjoint G₂ G₃ := hG_disj u₂ hu2A u₃ hu3A hu23
  have hd12_3 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let G123 := (G₁ ∪ G₂) ∪ G₃
  have hG123_card : G123.card = 9 := by
    dsimp only [G123]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hG1_card, hG2_card, hG3_card]
  have hA_not_G123 : A ∉ G123 := by
    intro hmem
    simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hmem
    rcases hmem with (⟨⟨hne, _⟩, _⟩ | ⟨⟨hne, _⟩, _⟩) | ⟨⟨hne, _⟩, _⟩ <;> exact hne rfl
  let H := insert A G123
  have hH_card : H.card = 10 := by
    dsimp only [H]
    rw [Finset.card_insert_of_notMem hA_not_G123, hG123_card]
  have hH_sub : H ⊆ F := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hA
    · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hB'
      rcases hB' with (⟨⟨_, hBF⟩, _⟩ | ⟨⟨_, hBF⟩, _⟩) | ⟨⟨_, hBF⟩, _⟩ <;> exact hBF
  let R := F \ H
  have hR_card : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, h12, hH_card]
  have hNE : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u₁ (insert u₂ (insert u₃ C))
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u₁ (insert u₂ (insert u₃ C))
    have h2 := Finset.card_insert_le u₂ (insert u₃ C)
    have h3 := Finset.card_insert_le u₃ C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases hEA : E = A
    · subst hEA
      exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, hu1A⟩⟩
    · by_cases h1 : u₁ ∈ E
      · exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, h1⟩⟩
      · by_cases h2 : u₂ ∈ E
        · exact ⟨u₂, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _), h2⟩⟩
        · by_cases h3 : u₃ ∈ E
          · exact ⟨u₃, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self u₃ C)),
                h3⟩⟩
          · have hER : E ∈ R := by
              refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
              intro hEH
              rcases Finset.mem_insert.mp hEH with rfl | hEG
              · exact hEA rfl
              · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter] at hEG
                rcases hEG with (⟨_, hu1E⟩ | ⟨_, hu2E⟩) | ⟨_, hu3E⟩
                · exact h1 hu1E
                · exact h2 hu2E
                · exact h3 hu3E
            obtain ⟨y, hy⟩ := hChit E hER
            exact ⟨y, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1)),
                (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

private lemma edge_deg4_local_excess_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F) :
    (edgeDeg4 F A).card ≤ (∑ v ∈ A, (deg F v - 1) - 11) + 2 ∧
      (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) ≤
        4 * (∑ v ∈ A, (deg F v - 1) - 11) + (edgeDeg4 F A).card := by
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  let UA := edgeDeg4 F A
  let WA := A.filter (fun v => ¬(deg F v = 4))
  have hUA_WA : UA.card + WA.card = 5 := by
    have h := card_filter_add_card_filter_not A (fun v => deg F v = 4)
    rw [hF.1 A hA] at h
    exact h
  have hWA_ge1 : ∀ v ∈ WA, 1 ≤ deg F v - 1 := by
    intro v hv
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, (Finset.mem_filter.mp hv).1⟩
    have ⟨h2, _⟩ := hdeg_bounds v hvV
    omega
  have hsum_ge : 2 * UA.card + 5 ≤ ∑ v ∈ A, (deg F v - 1) := by
    have hs : ∑ v ∈ A, (deg F v - 1) =
        (∑ v ∈ UA, (deg F v - 1)) + (∑ v ∈ WA, (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not A (fun v => deg F v = 4)
        (fun v => deg F v - 1)).symm
    have hsU : ∑ v ∈ UA, (deg F v - 1) = 3 * UA.card := by
      have : ∀ v ∈ UA, deg F v - 1 = 3 := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    have hsW : WA.card ≤ ∑ v ∈ WA, (deg F v - 1) := by
      calc WA.card = ∑ _v ∈ WA, 1 := by rw [sum_const_nat_eq, mul_one]
        _ ≤ ∑ v ∈ WA, (deg F v - 1) := Finset.sum_le_sum hWA_ge1
    omega
  change UA.card ≤ (∑ v ∈ A, (deg F v - 1) - 11) + 2 ∧
    UA.card * (UA.card - 1) ≤ 4 * (∑ v ∈ A, (deg F v - 1) - 11) + UA.card
  have hcases : UA.card = 0 ∨ UA.card = 1 ∨ UA.card = 2 ∨ UA.card = 3 ∨
      UA.card = 4 ∨ UA.card = 5 := by omega
  rcases hcases with hk | hk | hk | hk | hk | hk
  · rw [hk]; omega
  · rw [hk]; omega
  · rw [hk]; omega
  · have h12ge : 12 ≤ ∑ v ∈ A, (deg F v - 1) :=
      sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three hF h12 hA hk
    rw [hk]; omega
  · rw [hk] at hsum_ge ⊢; omega
  · rw [hk] at hsum_ge ⊢; omega

/-- Global degree-4 excess inequalities for any 12-edge Erdős–Lovász 5-family:
`4 * n4 ≤ excess + 24` and `n4 * (n4 - 1) ≤ 4 * excess + 4 * n4`. -/
theorem card_twelve_five_v4_excess_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let pairSum := ∑ v ∈ V, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)
    4 * n4 ≤ (pairSum - 132) + 24 ∧
      n4 * (n4 - 1) ≤ 4 * (pairSum - 132) + 4 * n4 := by
  intro V n4 pairSum
  have hloc_sum : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132 = pairSum := by
    have hadd : ∀ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) + 11 = ∑ v ∈ A, (deg F v - 1) := by
      intro A hA
      have hge := sum_deg_sub_one_ge hF.2.1 hA
      omega
    calc (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132
        = (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + ∑ _A ∈ F, 11 := by
            rw [sum_const_nat_eq, h12]
      _ = ∑ A ∈ F, ((∑ v ∈ A, (deg F v - 1) - 11) + 11) := Finset.sum_add_distrib.symm
      _ = ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := Finset.sum_congr rfl hadd
      _ = pairSum := sum_deg_mul_sub_one_eq_sum_edge_sum F
  have hb1 : ∑ A ∈ F, (edgeDeg4 F A).card ≤
      ∑ A ∈ F, ((∑ v ∈ A, (deg F v - 1) - 11) + 2) :=
    Finset.sum_le_sum fun A hA => (edge_deg4_local_excess_bounds hF h12 hA).1
  rw [sum_edgeDeg4_card_eq, Finset.sum_add_distrib, sum_const_nat_eq, h12] at hb1
  change 4 * n4 ≤ (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 12 * 2 at hb1
  have hb2 : n4 * (n4 - 1) ≤
      ∑ A ∈ F, (4 * (∑ v ∈ A, (deg F v - 1) - 11) + (edgeDeg4 F A).card) :=
    (v4_pairs_le_sum_edgeDeg4_pairs hF h12).trans
      (Finset.sum_le_sum fun A hA => (edge_deg4_local_excess_bounds hF h12 hA).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hb2
  change n4 * (n4 - 1) ≤ 4 * (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 4 * n4 at hb2
  omega

/-- Analytic elimination of `|V(F)| = 20` for 12-edge Erdős–Lovász 5-families. -/
theorem card_twelve_five_v20_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 20 := by
  intro h20
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have ⟨hv4_1, hv4_2⟩ := card_twelve_five_v4_excess_bounds hF h12
  dsimp only at hvc hex
  rw [h20] at hvc hex
  have hn4_eq6 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 6 := by
    omega
  rw [hn4_eq6] at hv4_1 hv4_2
  omega

/-- Tightened vertex range `15 ≤ |V(F)| ≤ 19` and degree-4 lower bound `3 * (20 - |V|) ≤ n4`. -/
theorem card_twelve_five_vertex_le_nineteen {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 19 ∧
      3 * (20 - (F.biUnion id).card) ≤
        ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ∧
      ((F.biUnion id).card = 19 →
        4 ≤ ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ∧
          ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 9) := by
  have ⟨h15, h20⟩ := card_twelve_five_vertex_le_twenty hF h12
  have hne20 := card_twelve_five_v20_impossible hF h12
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have ⟨hv4_1, _⟩ := card_twelve_five_v4_excess_bounds hF h12
  dsimp only at hvc hex
  refine ⟨h15, by omega, by omega, fun h19 => ⟨?_, by omega⟩⟩
  by_contra hlt4
  rw [h19] at hvc hex
  have hn4_eq3 : (deg4Set F).card = 3 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3
    omega
  have hn2_zero : ((F.biUnion id).filter (fun v => deg F v = 2)).card = 0 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0
    omega
  have hpair_132 : ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) = 132 := by
    change ∑ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1) = 132
    omega
  have hA_sum : ∀ A ∈ F, ∑ v ∈ A, (deg F v - 1) = 11 := by
    intro A hA
    have hge : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
      have h := sum_deg_sub_one_ge hF.2.1 hA; omega
    by_contra hne
    have hlt : 11 < ∑ v ∈ A, (deg F v - 1) := by omega
    have hstrict : ∑ _B ∈ F, 11 < ∑ B ∈ F, ∑ v ∈ B, (deg F v - 1) :=
      Finset.sum_lt_sum (fun B hB => by have h := sum_deg_sub_one_ge hF.2.1 hB; omega)
        ⟨A, hA, hlt⟩
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hstrict
    omega
  have hHit : HitsAll (deg4Set F) F := by
    intro A hA
    have hk_pos : 0 < (edgeDeg4 F A).card := by
      by_contra hk0
      have hk_eq0 : (edgeDeg4 F A).card = 0 := by omega
      have hle2 : ∀ v ∈ A, deg F v - 1 ≤ 2 := by
        intro v hvA
        have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
        have ⟨h2, h4⟩ := (card_twelve_five_structural_bounds hF h12).1 v hvV
        change 2 ≤ deg F v at h2
        change deg F v ≤ 4 at h4
        have hne4 : deg F v ≠ 4 := by
          intro hd4
          have hpos : 0 < (edgeDeg4 F A).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hd4⟩⟩
          omega
        have hne2 : deg F v ≠ 2 := by
          intro hd2
          have hpos : 0 < ((F.biUnion id).filter (fun u => deg F u = 2)).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hd2⟩⟩
          omega
        omega
      have hsum_le10 : ∑ v ∈ A, (deg F v - 1) ≤ 10 := by
        calc ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 2 := Finset.sum_le_sum hle2
          _ = 10 := by rw [sum_const_nat_eq, hF.1 A hA]
      have := hA_sum A hA
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hk_pos
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hvd4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
    exact ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd4⟩, hvA⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHit

/-- Local degree-partition and excess identity on every edge `A ∈ F`. -/
theorem card_twelve_five_local_excess_identity {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F) :
    let k2 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let k3 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let k4 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let sA := ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1)
    k2 + k3 + k4 = 5 ∧
      sA + k2 = 10 + k4 ∧
      (sA - 11) + k2 + 1 = k4 ∧
      k2 ≤ 1 ∧
      k2 + 1 ≤ k4 := by
  intro k2 k3 k4 sA
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  have hpt_part : ∀ v ∈ A,
      (if deg F v = 2 then 1 else 0) +
        (if deg F v = 3 then 1 else 0) +
        (if deg F v = 4 then 1 else 0) = 1 := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum5 : k2 + k3 + k4 = 5 := by
    have hs := Finset.sum_congr rfl hpt_part
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA, mul_one,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hpt1 : ∀ v ∈ A,
      (deg F v - 1) + (if deg F v = 2 then 1 else 0) = 2 + (if deg F v = 4 then 1 else 0) := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum_id : sA + k2 = 10 + k4 := by
    have hs := Finset.sum_congr rfl hpt1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hge11 : 11 ≤ sA := by
    have h := sum_deg_sub_one_ge hF.2.1 hA
    change F.card - 1 ≤ sA at h
    omega
  have hk2_le1 : k2 ≤ 1 := by
    by_contra hgt1
    have hk4_eq3 : (edgeDeg4 F A).card = 3 := by
      change k4 = 3
      omega
    have hge12 : 12 ≤ sA := sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three hF h12 hA hk4_eq3
    omega
  exact ⟨hsum5, hsum_id, by omega, hk2_le1, by omega⟩

/-- Exact partition of `F` by degree-2 incidence: `F_d2_1.card = 2 * n2` and
`F_d2_0.card + 2 * n2 = 12`. -/
theorem card_twelve_five_deg2_edges_card_eq_two_mul {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let n2 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let F_d2_1 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)
    let F_d2_0 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0)
    F_d2_1.card = 2 * n2 ∧ F_d2_0.card + 2 * n2 = 12 := by
  intro n2 F_d2_1 F_d2_0
  let deg2Set := (F.biUnion id).filter (fun v => deg F v = 2)
  have hfilter_eq : ∀ A ∈ F, deg2Set.filter (· ∈ A) = A.filter (fun v => deg F v = 2) := by
    intro A hA
    ext x
    simp only [deg2Set, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨_, hd2⟩, hxA⟩; exact ⟨hxA, hd2⟩
    · rintro ⟨hxA, hd2⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd2⟩, hxA⟩
  have hdouble : ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 2 * n2 := by
    have h1 : ∀ A ∈ F,
        (A.filter (fun v => deg F v = 2)).card = ∑ v ∈ deg2Set, if v ∈ A then 1 else 0 := by
      intro A hA
      rw [← hfilter_eq A hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ v ∈ deg2Set, (∑ A ∈ F, if v ∈ A then 1 else 0) = 2 := by
      intro v hv
      rw [← card_filter_eq_sum_ite]
      exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
    rfl
  have h01 : ∀ A ∈ F,
      (A.filter (fun v => deg F v = 2)).card =
        if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0 := by
    intro A hA
    have hk2_le1 : (A.filter (fun v => deg F v = 2)).card ≤ 1 :=
      (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
    change (A.filter (fun v => deg F v = 2)).card ≤ 1 at hk2_le1
    split_ifs <;> omega
  have hcard1 : F_d2_1.card = ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card := by
    change (F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)).card = _
    rw [card_filter_eq_sum_ite]
    exact (Finset.sum_congr rfl h01).symm
  have hnot1_eq0 : F.filter (fun A => ¬((A.filter (fun v => deg F v = 2)).card = 1)) = F_d2_0 := by
    ext A
    simp only [F_d2_0, Finset.mem_filter]
    change A ∈ F ∧ ¬(A.filter (fun v => deg F v = 2)).card = 1 ↔
      A ∈ F ∧ (A.filter (fun v => deg F v = 2)).card = 0
    constructor
    · rintro ⟨hA, hne1⟩
      have hk2_le1 : (A.filter (fun v => deg F v = 2)).card ≤ 1 :=
        (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
      exact ⟨hA, by omega⟩
    · rintro ⟨hA, h0⟩
      exact ⟨hA, by omega⟩
  have hsplit : F_d2_1.card + F_d2_0.card = 12 := by
    have h := card_filter_add_card_filter_not F
      (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    rw [hnot1_eq0, h12] at h
    exact h
  omega

/-- Every set `T` of at most `3` vertices misses at least `3` edges of `F`. -/
theorem erdosLovasz_five_triple_avoid_ge_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {T : Finset ℕ} (hT : T.card ≤ 3) :
    3 ≤ (F.filter (fun A => Disjoint T A)).card := by
  by_contra hlt
  let R := F.filter (fun A => Disjoint T A)
  have hRle : R.card ≤ 2 * 1 := by
    change (F.filter (fun A => Disjoint T A)).card ≤ 2 at *
    omega
  have hNE : ∀ X ∈ R, X.Nonempty := fun X hX =>
    Finset.card_pos.mp (by rw [hF.1 X (Finset.mem_filter.mp hX).1]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1)
    hNE hRle
  let S := T ∪ C
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have hu := Finset.card_union_le T C
    omega
  have hHit : HitsAll S F := by
    intro E hEF
    by_cases hTE : (T ∩ E).Nonempty
    · obtain ⟨y, hy⟩ := hTE
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left C (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩
    · have hdisj : Disjoint T E :=
        Finset.disjoint_left.mpr fun y hyT hyE => hTE ⟨y, Finset.mem_inter.mpr ⟨hyT, hyE⟩⟩
      obtain ⟨y, hy⟩ := hChit E (Finset.mem_filter.mpr ⟨hEF, hdisj⟩)
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_right T (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF hScard hHit


private lemma even_sum_offDiag_of_symm {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → α → ℕ) (hsymm : ∀ x y, g x y = g y x) :
    ∃ m : ℕ, (∑ x ∈ S, ∑ y ∈ S.erase x, g x y) = 2 * m := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s ha ih =>
    obtain ⟨m, hm⟩ := ih
    have her_a : (Finset.cons a s ha).erase a = s := by
      ext y; simp only [Finset.mem_erase, Finset.mem_cons]
      constructor
      · rintro ⟨hne, rfl | hy⟩
        · exact False.elim (hne rfl)
        · exact hy
      · intro hy
        exact ⟨fun h => ha (h ▸ hy), Or.inr hy⟩
    have her_x : ∀ x ∈ s, (Finset.cons a s ha).erase x = insert a (s.erase x) := by
      intro x hx
      ext y; simp only [Finset.mem_erase, Finset.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨hne, rfl | hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hy⟩
      · rintro (rfl | ⟨hne, hy⟩)
        · exact ⟨fun h => ha (h ▸ hx), Or.inl rfl⟩
        · exact ⟨hne, Or.inr hy⟩
    have hsplit : (∑ x ∈ Finset.cons a s ha, ∑ y ∈ (Finset.cons a s ha).erase x, g x y) =
        (∑ y ∈ s, g a y) + (∑ x ∈ s, (g x a + ∑ y ∈ s.erase x, g x y)) := by
      rw [Finset.sum_cons, her_a]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [her_x x hx, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hsplit, Finset.sum_add_distrib, hm]
    have hsym_sum : ∑ x ∈ s, g x a = ∑ y ∈ s, g a y :=
      Finset.sum_congr rfl fun x _ => hsymm x a
    rw [hsym_sum]
    exact ⟨(∑ y ∈ s, g a y) + m, by omega⟩

/-- Triple co-occurrence lower bound inside any edge `A ∈ F`: for distinct degree-4 vertices
`x, y, z ∈ edgeDeg4 F A`, `4 ≤ c(x,y) + c(x,z) + c(y,z)`. -/
private lemma card_twelve_five_v4_triple_cooccur_ge_four {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) {x y z : ℕ}
    (hx : x ∈ edgeDeg4 F A) (hy : y ∈ edgeDeg4 F A) (hz : z ∈ edgeDeg4 F A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    4 ≤ (F.filter (fun B => x ∈ B ∧ y ∈ B)).card +
      (F.filter (fun B => x ∈ B ∧ z ∈ B)).card +
      (F.filter (fun B => y ∈ B ∧ z ∈ B)).card := by
  let T : Finset ℕ := {x, y, z}
  have hT_card : T.card ≤ 3 := by
    dsimp only [T]
    have h1 := Finset.card_insert_le x ({y, z} : Finset ℕ)
    have h2 := Finset.card_insert_le y ({z} : Finset ℕ)
    simp at h2; omega
  have h3avoid : 3 ≤ (F.filter (fun B => Disjoint T B)).card :=
    erdosLovasz_five_triple_avoid_ge_three hF hT_card
  have hpt : ∀ B ∈ F,
      (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) + (if z ∈ B then 1 else 0) +
        (if Disjoint T B then 1 else 0) + (if x ∈ B ∧ y ∈ B ∧ z ∈ B then 1 else 0) =
      1 + (if x ∈ B ∧ y ∈ B then 1 else 0) + (if x ∈ B ∧ z ∈ B then 1 else 0) +
        (if y ∈ B ∧ z ∈ B then 1 else 0) := by
    intro B _
    have hdisj_iff : Disjoint T B ↔ x ∉ B ∧ y ∉ B ∧ z ∉ B := by
      simp only [T, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; exact ⟨h (Or.inl rfl), h (Or.inr (Or.inl rfl)), h (Or.inr (Or.inr rfl))⟩
      · rintro ⟨hnx, hny, hnz⟩ w (rfl | rfl | rfl) <;> assumption
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> by_cases hzB : z ∈ B <;>
      simp [hdisj_iff, hxB, hyB, hzB]
  have hsum := Finset.sum_congr (rfl : F = F) hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_const_nat_eq, h12, mul_one,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hsum
  have hx4 : (F.filter (fun B => x ∈ B)).card = 4 := (Finset.mem_filter.mp hx).2
  have hy4 : (F.filter (fun B => y ∈ B)).card = 4 := (Finset.mem_filter.mp hy).2
  have hz4 : (F.filter (fun B => z ∈ B)).card = 4 := (Finset.mem_filter.mp hz).2
  rw [hx4, hy4, hz4] at hsum
  have hsum_eq : 4 + 4 + 4 + (F.filter (fun B => Disjoint T B)).card +
      (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B)).card =
      12 + (F.filter (fun B => x ∈ B ∧ y ∈ B)).card +
      (F.filter (fun B => x ∈ B ∧ z ∈ B)).card +
      (F.filter (fun B => y ∈ B ∧ z ∈ B)).card := by convert hsum
  have hA_in : A ∈ F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B) :=
    Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hz).1⟩
  have hxyz_pos : 1 ≤ (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B)).card :=
    Finset.card_pos.mpr ⟨A, hA_in⟩
  omega

private def mantelG2Lower (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4

private def mantelCap (k : ℕ) : ℕ :=
  k * (k - 1) - mantelG2Lower k



/-! ## Universal Indicator Mantel Bound & Analytic Elimination of `|V| ∈ {15, 16}` and `|V| = 17, n4 ∈ {12, 13}` -/

private lemma offDiag_mantelG2Lower_of_triple_pos (S : Finset ℕ) (hS_le5 : S.card ≤ 5)
    (g : ℕ → ℕ → ℕ) (hgsymm : ∀ x y, g x y = g y x)
    (htri : ∀ x ∈ S, ∀ y ∈ S.erase x, ∀ z ∈ (S.erase x).erase y, 1 ≤ g x y + g x z + g y z) :
    2 * mantelG2Lower S.card ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, g x y := by
  by_cases hle2 : S.card ≤ 2
  · simp [mantelG2Lower, hle2]
  obtain ⟨e, he⟩ := even_sum_offDiag_of_symm S g hgsymm
  have htriple_lb : S.card * (S.card - 1) * (S.card - 2) ≤
      ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z) := by
    have hinner : ∀ x ∈ S, (S.card - 1) * (S.card - 2) ≤
        ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z) := by
      intro x hx
      have hy_b : ∀ y ∈ S.erase x, S.card - 2 ≤
          ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z) := by
        intro y hy
        have hs := Finset.sum_le_sum (s := (S.erase x).erase y) (fun z hz => htri x hx y hy z hz)
        rw [sum_const_nat_eq, mul_one, Finset.card_erase_of_mem hy,
          Finset.card_erase_of_mem hx, Nat.sub_sub] at hs
        exact hs
      have hs := Finset.sum_le_sum (s := S.erase x) hy_b
      rw [sum_const_nat_eq, Finset.card_erase_of_mem hx] at hs
      exact hs
    have hs := Finset.sum_le_sum (s := S) hinner
    rw [sum_const_nat_eq, ← Nat.mul_assoc] at hs
    exact hs
  have hT1 : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ _z ∈ (S.erase x).erase y, g x y) =
      (S.card - 2) * ∑ x ∈ S, ∑ y ∈ S.erase x, g x y := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S.erase x, ∑ _z ∈ (S.erase x).erase y, g x y) =
        (S.card - 2) * ∑ y ∈ S.erase x, g x y := by
      intro x hx
      have h2 : ∀ y ∈ S.erase x, (∑ _z ∈ (S.erase x).erase y, g x y) = (S.card - 2) * g x y := by
        intro y hy
        rw [sum_const_nat_eq, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, Nat.sub_sub]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hT2 : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x z) =
      (S.card - 2) * ∑ x ∈ S, ∑ z ∈ S.erase x, g x z := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x z) =
        (S.card - 2) * ∑ z ∈ S.erase x, g x z := by
      intro x hx
      have hrew : ∀ y ∈ S.erase x,
          (∑ z ∈ (S.erase x).erase y, g x z) =
            ∑ z ∈ S.erase x, if z ≠ y then g x z else 0 := by
        intro y _
        rw [← Finset.sum_filter]
        congr 1; ext z; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      have h2 : ∀ z ∈ S.erase x,
          (∑ y ∈ S.erase x, if z ≠ y then g x z else 0) = (S.card - 2) * g x z := by
        intro z hz
        have hf : ∀ y ∈ S.erase x,
            (if z ≠ y then g x z else 0) = if y ≠ z then g x z else 0 := by
          intro y _; by_cases h : y = z
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl hf, ← Finset.sum_filter]
        have hfeq : (S.erase x).filter (· ≠ z) = (S.erase x).erase z := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
        rw [hfeq, sum_const_nat_eq, Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hx,
          Nat.sub_sub]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hT3 : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g y z) =
      (S.card - 2) * ∑ y ∈ S, ∑ z ∈ S.erase y, g y z := by
    have hrew1 : ∀ x ∈ S,
        (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g y z) =
          ∑ y ∈ S, ∑ z ∈ S.erase y, if x ≠ y ∧ x ≠ z then g y z else 0 := by
      intro x _
      have hinner : ∀ y ∈ S.erase x,
          (∑ z ∈ (S.erase x).erase y, g y z) =
            ∑ z ∈ S.erase y, if x ≠ z then g y z else 0 := by
        intro y _
        rw [← Finset.sum_filter]
        congr 1; ext z; simp only [Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hzy, hzx, hzS⟩; exact ⟨⟨hzy, hzS⟩, Ne.symm hzx⟩
        · rintro ⟨⟨hzy, hzS⟩, hxz⟩; exact ⟨hzy, Ne.symm hxz, hzS⟩
      rw [Finset.sum_congr rfl hinner]
      have houter : ∀ y ∈ S,
          (if y ≠ x then ∑ z ∈ S.erase y, if x ≠ z then g y z else 0 else 0) =
            ∑ z ∈ S.erase y, if x ≠ y ∧ x ≠ z then g y z else 0 := by
        intro y _
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [ne_eq, hyx, not_false_eq_true, ↓reduceIte]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp [Ne.symm hyx]
      rw [← Finset.sum_congr rfl houter, ← Finset.sum_filter]
      congr 1; ext y; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    have hswap : ∀ y ∈ S,
        (∑ x ∈ S, ∑ z ∈ S.erase y, if x ≠ y ∧ x ≠ z then g y z else 0) =
          (S.card - 2) * ∑ z ∈ S.erase y, g y z := by
      intro y hy
      rw [Finset.sum_comm]
      have h2 : ∀ z ∈ S.erase y,
          (∑ x ∈ S, if x ≠ y ∧ x ≠ z then g y z else 0) = (S.card - 2) * g y z := by
        intro z hz
        rw [← Finset.sum_filter]
        have hfeq : S.filter (fun x => x ≠ y ∧ x ≠ z) = (S.erase y).erase z := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, sum_const_nat_eq, Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy,
          Nat.sub_sub]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
  have hsum_split : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z)) =
      3 * (S.card - 2) * (∑ x ∈ S, ∑ y ∈ S.erase x, g x y) := by
    have h1 : ∀ x ∈ S,
        (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z)) =
          (∑ y ∈ S.erase x, ∑ _z ∈ (S.erase x).erase y, g x y) +
          (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x z) +
          (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g y z) := by
      intro x _
      simp only [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hT1, hT2, hT3]
    have h3mul : ∀ a b : ℕ, a * b + a * b + a * b = 3 * a * b := fun a b => by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    exact h3mul (S.card - 2) (∑ x ∈ S, ∑ y ∈ S.erase x, g x y)
  rw [hsum_split, he] at htriple_lb
  have hk_cases : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases hk_cases with hk | hk | hk
  · rw [hk] at htriple_lb ⊢; simp [mantelG2Lower]; omega
  · rw [hk] at htriple_lb ⊢; simp [mantelG2Lower]; omega
  · rw [hk] at htriple_lb ⊢; simp [mantelG2Lower]; omega

private lemma sum_deg4_cooccur_mul_eq_sum_edgeDeg4 (F : Finset (Finset ℕ)) (w : ℕ → ℕ → ℕ) :
    ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x,
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card * w x y =
    ∑ A ∈ F, ∑ x ∈ edgeDeg4 F A, ∑ y ∈ (edgeDeg4 F A).erase x, w x y := by
  have hrew1 : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x,
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card * w x y =
        ∑ A ∈ F, if x ∈ A ∧ y ∈ A then w x y else 0 := by
    intro _ _ _ _
    rw [← Finset.sum_filter, sum_const_nat_eq]
  have hrew2 : ∀ x ∈ deg4Set F,
      (∑ y ∈ (deg4Set F).erase x, (F.filter (fun A => x ∈ A ∧ y ∈ A)).card * w x y) =
        ∑ A ∈ F, ∑ y ∈ (deg4Set F).erase x, if x ∈ A ∧ y ∈ A then w x y else 0 := by
    intro x hx
    rw [Finset.sum_congr rfl (hrew1 x hx), Finset.sum_comm]
  rw [Finset.sum_congr rfl hrew2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hinner : ∀ x ∈ deg4Set F,
      (∑ y ∈ (deg4Set F).erase x, if x ∈ A ∧ y ∈ A then w x y else 0) =
        if x ∈ edgeDeg4 F A then ∑ y ∈ (edgeDeg4 F A).erase x, w x y else 0 := by
    intro x hx
    by_cases hxE : x ∈ edgeDeg4 F A
    · simp only [hxE, ↓reduceIte]
      have hxA : x ∈ A := (Finset.mem_filter.mp hxE).1
      have hs : ∀ y ∈ (deg4Set F).erase x,
          (if x ∈ A ∧ y ∈ A then w x y else 0) = if y ∈ A then w x y else 0 :=
        fun _ _ => by simp [hxA]
      rw [Finset.sum_congr rfl hs, ← Finset.sum_filter]
      congr 1
      rw [← deg4Set_filter_mem_eq hA]
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    · simp only [hxE, ↓reduceIte]
      have hxA : x ∉ A := fun h => hxE (by rw [← deg4Set_filter_mem_eq hA]; exact Finset.mem_filter.mpr ⟨hx, h⟩)
      simp [hxA]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1
  ext x; simp only [Finset.mem_filter, ← deg4Set_filter_mem_eq hA]; tauto

/-- Universal unconditional Mantel inequality for any 12-edge Erdős–Lovász 5-family
(requiring NO upper bound on pair co-occurrence `c(x, y)`): replacing `c(x,y) - 1` by the
indicator `h(x,y) = [2 ≤ c(x,y)]` and applying `c * [2 ≤ c] + 2 ≤ 2 * c` for all `c ≥ 1` yields
`n4 * (n4 - 1) + ∑ A ∈ F, mantelG2Lower (k4 A) ≤ ∑ A ∈ F, k4 A * (k4 A - 1)` and
`n4 * (n4 - 1) ≤ ∑ A ∈ F, mantelCap (k4 A)`. -/
theorem card_twelve_five_universal_mantel_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (deg4Set F).card * ((deg4Set F).card - 1) +
      ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card ≤
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) ∧
    (deg4Set F).card * ((deg4Set F).card - 1) ≤
      ∑ A ∈ F, mantelCap (edgeDeg4 F A).card := by
  let c (x y : ℕ) := (F.filter (fun B => x ∈ B ∧ y ∈ B)).card
  let h (x y : ℕ) := if 2 ≤ c x y then 1 else 0
  have hhsymm : ∀ x y, h x y = h y x := by
    intro x y
    have hceq : c x y = c y x := by
      dsimp only [c]; apply congrArg Finset.card; ext B; simp [and_comm]
    dsimp only [h]; rw [hceq]
  have hA_ind : ∀ A ∈ F,
      2 * mantelG2Lower (edgeDeg4 F A).card ≤
        ∑ x ∈ edgeDeg4 F A, ∑ y ∈ (edgeDeg4 F A).erase x, h x y := by
    intro A hA
    have hS_le5 : (edgeDeg4 F A).card ≤ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])
    refine offDiag_mantelG2Lower_of_triple_pos (edgeDeg4 F A) hS_le5 h hhsymm ?_
    intro x hx y hy z hz
    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyS : y ∈ edgeDeg4 F A := (Finset.mem_erase.mp hy).2
    have hz_ne_y : z ≠ y := (Finset.mem_erase.mp hz).1
    have hz_erx : z ∈ (edgeDeg4 F A).erase x := (Finset.mem_erase.mp hz).2
    have hz_ne_x : z ≠ x := (Finset.mem_erase.mp hz_erx).1
    have hzS : z ∈ edgeDeg4 F A := (Finset.mem_erase.mp hz_erx).2
    have h4 := card_twelve_five_v4_triple_cooccur_ge_four hF h12 hA hx hyS hzS
      hy_ne_x.symm hz_ne_x.symm hz_ne_y.symm
    change 4 ≤ c x y + c x z + c y z at h4
    dsimp only [h]
    split_ifs <;> omega
  have hsum_ind : 2 * ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card ≤
      ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * h x y := by
    calc 2 * ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card
        = ∑ A ∈ F, 2 * mantelG2Lower (edgeDeg4 F A).card := Finset.mul_sum F (fun A => mantelG2Lower (edgeDeg4 F A).card) 2
      _ ≤ ∑ A ∈ F, ∑ x ∈ edgeDeg4 F A, ∑ y ∈ (edgeDeg4 F A).erase x, h x y :=
          Finset.sum_le_sum hA_ind
      _ = ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * h x y :=
          (sum_deg4_cooccur_mul_eq_sum_edgeDeg4 F h).symm
  have hpt_c : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x,
      c x y * h x y + 2 ≤ 2 * c x y := by
    intro x hx y hy
    have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp hx).2
    have hy4 : deg F y = 4 := (Finset.mem_filter.mp hyV4).2
    obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 hy4
    have hc1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
    dsimp only [h]
    split_ifs <;> omega
  have hsum_pt : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * h x y) +
      2 * ((deg4Set F).card * ((deg4Set F).card - 1)) ≤
      2 * ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y := by
    have h1 : ∀ x ∈ deg4Set F,
        (∑ y ∈ (deg4Set F).erase x, c x y * h x y) + 2 * ((deg4Set F).card - 1) ≤
          2 * ∑ y ∈ (deg4Set F).erase x, c x y := by
      intro x hx
      have hs := Finset.sum_le_sum (hpt_c x hx)
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hx,
        ← Finset.mul_sum] at hs
      omega
    have hs := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hs
    have hmul2 : (deg4Set F).card * (2 * ((deg4Set F).card - 1)) = 2 * ((deg4Set F).card * ((deg4Set F).card - 1)) := Nat.mul_left_comm _ _ _
    rw [hmul2] at hs
    omega
  have hsum_c : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y) =
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
    have hw1 := sum_deg4_cooccur_mul_eq_sum_edgeDeg4 F (fun _ _ => 1)
    simp only [mul_one] at hw1
    rw [hw1]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h1 : ∀ x ∈ edgeDeg4 F A, (∑ _y ∈ (edgeDeg4 F A).erase x, 1) = (edgeDeg4 F A).card - 1 := by
      intro x hx
      rw [sum_const_nat_eq, mul_one, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl h1, sum_const_nat_eq]
  rw [hsum_c] at hsum_pt
  have hmain : (deg4Set F).card * ((deg4Set F).card - 1) +
      ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card ≤
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by omega
  have hcap_eq : (∑ A ∈ F, mantelCap (edgeDeg4 F A).card) +
      ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card =
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hle5 : (edgeDeg4 F A).card ≤ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])
    dsimp only [mantelCap]
    rcases (by omega : (edgeDeg4 F A).card = 0 ∨ (edgeDeg4 F A).card = 1 ∨
        (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨
        (edgeDeg4 F A).card = 4 ∨ (edgeDeg4 F A).card = 5) with hk | hk | hk | hk | hk | hk <;>
      rw [hk] <;> simp [mantelG2Lower]
  exact ⟨hmain, by omega⟩

private lemma edgeDeg3_card_le_deg3Set_card {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤
      ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card := by
  refine Finset.card_le_card fun v hv => ?_
  rcases Finset.mem_filter.mp hv with ⟨hvA, hd3⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hd3⟩

/-- Linearized Mantel barrier whenever `n3 ≤ 2`:
`n4 * (n4 - 1) + 108 ≤ 20 * n4 + 2 * n2`. -/
theorem card_twelve_five_n3_le_two_mantel_linear {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hn3 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2) :
    let n2 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n4 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    n4 * (n4 - 1) + 108 ≤ 20 * n4 + 2 * n2 := by
  intro n2 n4
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  have hlin : ∀ A ∈ F,
      mantelCap (edgeDeg4 F A).card +
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 8 else 9) ≤
      5 * (edgeDeg4 F A).card := by
    intro A hA
    rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
    have hk3_le2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 :=
      (edgeDeg3_card_le_deg3Set_card hA).trans hn3
    have hk4_eq : (edgeDeg4 F A).card = (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card := rfl
    rw [hk4_eq]
    by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4) with hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 5) with hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
  have hsum_lin := Finset.sum_le_sum hlin
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hsum_lin
  have hpen : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 8 else 9) +
      2 * n2 = 108 := by
    have hpt : ∀ A ∈ F,
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 8 else 9) +
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) = 9 := by
      intro A _; split_ifs <;> omega
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, sum_const_nat_eq, h12, ← card_filter_eq_sum_ite,
      (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1] at hs
    dsimp only [n2]; omega
  change (deg4Set F).card * ((deg4Set F).card - 1) + 108 ≤ 20 * (deg4Set F).card + 2 * n2
  omega

/-- Computer-free elimination of `|V(F)| = 15` (`n2 = 0, n3 = 0, n4 = 15`). -/
theorem card_twelve_five_v15_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 15 := by
  intro h15
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [h15] at hvc
  have hn3_le2 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 := by omega
  have hlin := card_twelve_five_n3_le_two_mantel_linear hF h12 hn3_le2
  dsimp only at hlin
  have hn4_15 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 15 := by omega
  have hn2_0 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0 := by omega
  rw [hn4_15, hn2_0] at hlin
  omega

/-- Computer-free elimination of all three `|V(F)| = 16` profiles:
`n4 ∈ {13, 14}` fall to `card_twelve_five_n3_le_two_mantel_linear`, and `n4 = 12` (`n2 = 0, n3 = 4`)
falls to the `11 * k4 - 23` Mantel tangent combined with linear-edge (`k4 = 1`) and `V3`-pigeonhole
(`k4 = 2`) contradictions. -/
theorem card_twelve_five_v16_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 16 := by
  intro h16
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [h16] at hvc
  let V := F.biUnion id
  let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
  let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
  let n3 := V3.card
  let n4 := (deg4Set F).card
  have hvc' : 16 = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 ∧ 2 * 16 + n3 + 2 * n4 = 60 :=
    hvc
  by_cases hn4_ge13 : 13 ≤ n4
  · have hn3_le2 : n3 ≤ 2 := by omega
    have hlin := card_twelve_five_n3_le_two_mantel_linear hF h12 hn3_le2
    change n4 * (n4 - 1) + 108 ≤ 20 * n4 + 2 * n2 at hlin
    rcases (by omega : n4 = 13 ∨ n4 = 14) with hn4_13 | hn4_14
    · have hn2_1 : n2 = 1 := by omega
      rw [hn4_13, hn2_1] at hlin; omega
    · have hn2_2 : n2 = 2 := by omega
      rw [hn4_14, hn2_2] at hlin; omega
  have hn4_12 : n4 = 12 := by omega
  have hn3_4 : n3 = 4 := by omega
  have hn2_0 : n2 = 0 := by omega
  have hmantel : 132 ≤ ∑ A ∈ F, mantelCap (edgeDeg4 F A).card := by
    have hm := (card_twelve_five_universal_mantel_bound hF h12).2
    change n4 * (n4 - 1) ≤ _ at hm
    rw [hn4_12] at hm; exact hm
  have hk2_zero : ∀ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0 := by
    intro A hA
    by_contra hk2_ne
    have hk2_le1 := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
    have hk2_1 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 := by omega
    have hpos : 0 < (F.filter (fun E => (E.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)).card :=
      Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hk2_1⟩⟩
    have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
    change (F.filter (fun E => (E.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)).card = 2 * n2 at hd2
    omega
  have hk4_range : ∀ A ∈ F, 1 ≤ (edgeDeg4 F A).card ∧ (edgeDeg4 F A).card ≤ 5 := by
    intro A hA
    rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, _, _⟩
    have hk2_0 := hk2_zero A hA
    have hk3_le4 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 4 := by
      have hle := edgeDeg3_card_le_deg3Set_card hA
      change _ ≤ n3 at hle; omega
    have hle5 : (edgeDeg4 F A).card ≤ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])
    change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
    omega
  let F1 := F.filter (fun A => (edgeDeg4 F A).card = 1)
  let F2 := F.filter (fun A => (edgeDeg4 F A).card = 2)
  have htan : ∀ A ∈ F,
      2 * mantelCap (edgeDeg4 F A).card + 23 ≤
        11 * (edgeDeg4 F A).card +
          5 * (if (edgeDeg4 F A).card = 2 then 1 else 0) +
          12 * (if (edgeDeg4 F A).card = 1 then 1 else 0) := by
    intro A hA
    have ⟨hge1, hle5⟩ := hk4_range A hA
    rcases (by omega : (edgeDeg4 F A).card = 1 ∨ (edgeDeg4 F A).card = 2 ∨
        (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4 ∨ (edgeDeg4 F A).card = 5)
      with hk | hk | hk | hk | hk <;> rw [hk] <;> simp [mantelCap, mantelG2Lower]
  have hsum_tan := Finset.sum_le_sum htan
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_const_nat_eq, h12, sum_edgeDeg4_card_eq,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hsum_tan
  change 2 * (∑ A ∈ F, mantelCap (edgeDeg4 F A).card) + 12 * 23 ≤
    11 * (4 * n4) + 5 * F2.card + 12 * F1.card at hsum_tan
  have hm12_lb : 12 ≤ 5 * F2.card + 12 * F1.card := by omega
  by_cases hF1_pos : 0 < F1.card
  · obtain ⟨E0, hE0_mem⟩ := Finset.card_pos.mp hF1_pos
    have hE0F : E0 ∈ F := (Finset.mem_filter.mp hE0_mem).1
    have hk4_E0 : (edgeDeg4 F E0).card = 1 := (Finset.mem_filter.mp hE0_mem).2
    rcases card_twelve_five_local_excess_identity hF h12 hE0F with ⟨h5_E0, hsA_E0, _, _, _⟩
    have hk2_E0 := hk2_zero E0 hE0F
    change (E0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (E0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F E0).card = 5 at h5_E0
    have hk3_E0 : (E0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 4 := by omega
    have hsA_11 : ∑ v ∈ E0, (deg F v - 1) = 11 := by
      change (∑ v ∈ E0, (deg F v - 1)) + (E0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card =
        10 + (edgeDeg4 F E0).card at hsA_E0
      omega
    have hlin_E0 : ∀ B ∈ F.erase E0, (E0 ∩ B).card = 1 := by
      intro B hBer
      have hBF : B ∈ F := Finset.mem_of_mem_erase hBer
      have hge1 : 1 ≤ (E0 ∩ B).card := Finset.card_pos.mpr (hF.2.1 E0 hE0F B hBF)
      by_contra hne1
      have hlt1 : 1 < (E0 ∩ B).card := by omega
      have hstrict : ∑ _E ∈ F.erase E0, 1 < ∑ E ∈ F.erase E0, (E0 ∩ E).card :=
        Finset.sum_lt_sum
          (fun E hE => Finset.card_pos.mpr (hF.2.1 E0 hE0F E (Finset.mem_of_mem_erase hE)))
          ⟨B, hBer, hlt1⟩
      rw [sum_const_nat_eq, Finset.card_erase_of_mem hE0F, h12, mul_one,
        ← sum_deg_sub_one_eq_sum_inter_card hE0F, hsA_11] at hstrict
      omega
    have hV3_eq : E0.filter (fun v => (F.filter (v ∈ ·)).card = 3) = V3 :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E0, hE0F, (Finset.mem_filter.mp hv).1⟩,
          (Finset.mem_filter.mp hv).2⟩)
        (by omega)
    have hV3_sub_E0 : V3 ⊆ E0 := by
      rw [← hV3_eq]; exact Finset.filter_subset _ E0
    have hk4_rest : ∀ B ∈ F.erase E0,
        mantelCap (edgeDeg4 F B).card + 14 ≤ 6 * (edgeDeg4 F B).card := by
      intro B hBer
      have hBF : B ∈ F := Finset.mem_of_mem_erase hBer
      have hsub_inter : B.filter (fun v => (F.filter (v ∈ ·)).card = 3) ⊆ E0 ∩ B := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvB, hd3⟩
        have hvV3 : v ∈ V3 := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hBF, hvB⟩, hd3⟩
        exact Finset.mem_inter.mpr ⟨hV3_sub_E0 hvV3, hvB⟩
      have hk3_B_le1 : (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 1 :=
        (Finset.card_le_card hsub_inter).trans (Nat.le_of_eq (hlin_E0 B hBer))
      rcases card_twelve_five_local_excess_identity hF h12 hBF with ⟨h5_B, _, _, _, _⟩
      have hk2_B := hk2_zero B hBF
      have ⟨_, hle5_B⟩ := hk4_range B hBF
      change (B.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B).card = 5 at h5_B
      rcases (by omega : (edgeDeg4 F B).card = 4 ∨ (edgeDeg4 F B).card = 5) with hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
    have hsum_rest := Finset.sum_le_sum hk4_rest
    rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hE0F, h12,
      ← Finset.mul_sum] at hsum_rest
    have hsplit_cap : ∑ A ∈ F, mantelCap (edgeDeg4 F A).card =
        mantelCap (edgeDeg4 F E0).card + ∑ B ∈ F.erase E0, mantelCap (edgeDeg4 F B).card :=
      (Finset.add_sum_erase F (fun A => mantelCap (edgeDeg4 F A).card) hE0F).symm
    have hsplit_k4 : ∑ A ∈ F, (edgeDeg4 F A).card =
        (edgeDeg4 F E0).card + ∑ B ∈ F.erase E0, (edgeDeg4 F B).card :=
      (Finset.add_sum_erase F (fun A => (edgeDeg4 F A).card) hE0F).symm
    rw [sum_edgeDeg4_card_eq] at hsplit_k4
    change 4 * n4 = _ at hsplit_k4
    have hmE0 : mantelCap (edgeDeg4 F E0).card = 0 := by rw [hk4_E0]; simp [mantelCap, mantelG2Lower]
    omega
  · have hF2_ge3 : 3 ≤ F2.card := by omega
    obtain ⟨E1, hE1_F2⟩ := Finset.card_pos.mp (by omega : 0 < F2.card)
    have hF2_er1 : 2 ≤ (F2.erase E1).card := by rw [Finset.card_erase_of_mem hE1_F2]; omega
    obtain ⟨E2, hE2_er1⟩ := Finset.card_pos.mp (by omega : 0 < (F2.erase E1).card)
    have hF2_er2 : 1 ≤ ((F2.erase E1).erase E2).card := by rw [Finset.card_erase_of_mem hE2_er1]; omega
    obtain ⟨E3, hE3_er2⟩ := Finset.card_pos.mp (by omega : 0 < ((F2.erase E1).erase E2).card)
    have hE1F : E1 ∈ F := (Finset.mem_filter.mp hE1_F2).1
    have hk4_E1 : (edgeDeg4 F E1).card = 2 := (Finset.mem_filter.mp hE1_F2).2
    have hE2_ne_E1 : E2 ≠ E1 := (Finset.mem_erase.mp hE2_er1).1
    have hE2_F2 : E2 ∈ F2 := (Finset.mem_erase.mp hE2_er1).2
    have hE3_ne_E2 : E3 ≠ E2 := (Finset.mem_erase.mp hE3_er2).1
    have hE3_er1 : E3 ∈ F2.erase E1 := (Finset.mem_erase.mp hE3_er2).2
    have hE3_ne_E1 : E3 ≠ E1 := (Finset.mem_erase.mp hE3_er1).1
    have hE3_F2 : E3 ∈ F2 := (Finset.mem_erase.mp hE3_er1).2
    rcases card_twelve_five_local_excess_identity hF h12 hE1F with ⟨h5_E1, hsA_E1, _, _, _⟩
    have hk2_E1 := hk2_zero E1 hE1F
    change (E1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (E1.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F E1).card = 5 at h5_E1
    have hk3_E1 : (E1.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 3 := by omega
    have hsA_12 : ∑ B ∈ F.erase E1, (E1 ∩ B).card = 12 := by
      rw [← sum_deg_sub_one_eq_sum_inter_card hE1F]
      change (∑ v ∈ E1, (deg F v - 1)) + (E1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card =
        10 + (edgeDeg4 F E1).card at hsA_E1
      omega
    have hinter_ge2 : ∀ B ∈ F2, 2 ≤ (E1 ∩ B).card := by
      intro B hB_F2
      have hBF : B ∈ F := (Finset.mem_filter.mp hB_F2).1
      have hk4_B : (edgeDeg4 F B).card = 2 := (Finset.mem_filter.mp hB_F2).2
      rcases card_twelve_five_local_excess_identity hF h12 hBF with ⟨h5_B, _, _, _, _⟩
      have hk2_B := hk2_zero B hBF
      change (B.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B).card = 5 at h5_B
      have hk3_B : (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 3 := by omega
      let U1 := E1.filter (fun v => (F.filter (v ∈ ·)).card = 3)
      let UB := B.filter (fun v => (F.filter (v ∈ ·)).card = 3)
      have hU_sub : U1 ∪ UB ⊆ V3 := by
        refine Finset.union_subset ?_ ?_
        · exact fun v hv => Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨E1, hE1F, (Finset.mem_filter.mp hv).1⟩, (Finset.mem_filter.mp hv).2⟩
        · exact fun v hv => Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨B, hBF, (Finset.mem_filter.mp hv).1⟩, (Finset.mem_filter.mp hv).2⟩
      have hunion_le : (U1 ∪ UB).card ≤ 4 := (Finset.card_le_card hU_sub).trans (by omega)
      have hcu := Finset.card_union_add_card_inter U1 UB
      have hinter_U : 2 ≤ (U1 ∩ UB).card := by
        change U1.card = 3 at hk3_E1; change UB.card = 3 at hk3_B; omega
      have hsub_EB : U1 ∩ UB ⊆ E1 ∩ B := fun v hv =>
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1⟩
      exact hinter_U.trans (Finset.card_le_card hsub_EB)
    have hE2_erF : E2 ∈ F.erase E1 := Finset.mem_erase.mpr ⟨hE2_ne_E1, (Finset.mem_filter.mp hE2_F2).1⟩
    have hE3_erF : E3 ∈ F.erase E1 := Finset.mem_erase.mpr ⟨hE3_ne_E1, (Finset.mem_filter.mp hE3_F2).1⟩
    have hpt_lb : ∀ B ∈ F.erase E1,
        1 + (if B = E2 then 1 else 0) + (if B = E3 then 1 else 0) ≤ (E1 ∩ B).card := by
      intro B hBer
      have hge1 : 1 ≤ (E1 ∩ B).card :=
        Finset.card_pos.mpr (hF.2.1 E1 hE1F B (Finset.mem_of_mem_erase hBer))
      by_cases h2 : B = E2
      · subst h2; simp [hE3_ne_E2.symm]; exact hinter_ge2 B hE2_F2
      · by_cases h3 : B = E3
        · subst h3; simp [hE3_ne_E2]; exact hinter_ge2 B hE3_F2
        · simp [h2, h3, hge1]
    have hsum_lb := Finset.sum_le_sum hpt_lb
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq,
      Finset.card_erase_of_mem hE1F, h12, mul_one,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hsum_lb
    have hc2 : 1 ≤ ((F.erase E1).filter (· = E2)).card :=
      Finset.card_pos.mpr ⟨E2, Finset.mem_filter.mpr ⟨hE2_erF, rfl⟩⟩
    have hc3 : 1 ≤ ((F.erase E1).filter (· = E3)).card :=
      Finset.card_pos.mpr ⟨E3, Finset.mem_filter.mpr ⟨hE3_erF, rfl⟩⟩
    omega

/-- Computer-free elimination of `n4 ∈ {12, 13}` at `|V(F)| = 17`, tightening `n4` to `{9, 10, 11}`. -/
theorem card_twelve_five_v17_n4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv17 : (F.biUnion id).card = 17) :
    let V := F.biUnion id
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    9 ≤ n4 ∧ n4 ≤ 11 := by
  intro V n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [hv17] at hvc
  let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
  let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
  let n3 := V3.card
  have hvc' : 17 = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 ∧ 2 * 17 + n3 + 2 * n4 = 60 :=
    hvc
  refine ⟨by omega, ?_⟩
  by_contra hgt11
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  change n4 * (n4 - 1) ≤ ∑ A ∈ F, mantelCap (edgeDeg4 F A).card at hmantel
  rcases (by omega : n4 = 13 ∨ n4 = 12) with hn4_13 | hn4_12
  · have hn3_0 : n3 = 0 := by omega
    have hn2_4 : n2 = 4 := by omega
    have hlin : ∀ A ∈ F,
        mantelCap (edgeDeg4 F A).card +
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 10 else 9) ≤
        5 * (edgeDeg4 F A).card := by
      intro A hA
      rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, _⟩
      have hk3_0 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 := by
        have hle := edgeDeg3_card_le_deg3Set_card hA
        change _ ≤ n3 at hle; omega
      change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
      by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
      · have hk4_4 : (edgeDeg4 F A).card = 4 := by omega
        simp [hk2, hk4_4, mantelCap, mantelG2Lower]
      · have hk4_5 : (edgeDeg4 F A).card = 5 := by omega
        simp [hk2, hk4_5, mantelCap, mantelG2Lower]
    have hs := Finset.sum_le_sum hlin
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hs
    have hpen : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 10 else 9) =
        108 + 2 * n2 := by
      have hpt : ∀ A ∈ F,
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 10 else 9) =
            9 + (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) := by
        intro A _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_const_nat_eq, h12,
        ← card_filter_eq_sum_ite, (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1]
    have hn4_eq : (deg4Set F).card = n4 := rfl
    rw [hpen, hn4_eq, hn4_13, hn2_4] at hs
    rw [hn4_13] at hmantel
    omega
  · have hn3_2 : n3 = 2 := by omega
    have hn2_3 : n2 = 3 := by omega
    have hdouble_k3 : ∑ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 3 * n3 := by
      have hfilt : ∀ A ∈ F, V3.filter (· ∈ A) = A.filter (fun v => (F.filter (v ∈ ·)).card = 3) := by
        intro A hA; ext x; simp only [V3, V, Finset.mem_filter, Finset.mem_biUnion, id_eq]
        constructor
        · rintro ⟨⟨_, hd3⟩, hxA⟩; exact ⟨hxA, hd3⟩
        · rintro ⟨hxA, hd3⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd3⟩, hxA⟩
      have h1 : ∀ A ∈ F,
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = ∑ v ∈ V3, if v ∈ A then 1 else 0 := by
        intro A hA; rw [← hfilt A hA, card_filter_eq_sum_ite]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ v ∈ V3, (∑ A ∈ F, if v ∈ A then 1 else 0) = 3 := by
        intro v hv; rw [← card_filter_eq_sum_ite]; exact (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
    let remTerm (A : Finset ℕ) :=
      if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then
        (if (edgeDeg4 F A).card = 3 then 1 else 0)
      else (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    have hlin4 : ∀ A ∈ F,
        mantelCap (edgeDeg4 F A).card +
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) +
          remTerm A ≤ 4 * (edgeDeg4 F A).card := by
      intro A hA
      rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
      have hk3_le2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 := by
        have hle := edgeDeg3_card_le_deg3Set_card hA; change _ ≤ n3 at hle; omega
      change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
      change _ + 1 ≤ (edgeDeg4 F A).card at hk4_ge
      dsimp only [remTerm]
      by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
      · simp only [hk2, ↓reduceIte]
        rcases (by omega : (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨
            (edgeDeg4 F A).card = 4) with hk | hk | hk <;> rw [hk] <;> simp [mantelCap, mantelG2Lower]
      · simp only [hk2, ↓reduceIte]
        rcases (by omega : (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4 ∨
            (edgeDeg4 F A).card = 5) with hk | hk | hk
        · have hk3 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 2 := by omega
          rw [hk, hk3]; simp [mantelCap, mantelG2Lower]
        · have hk3 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 1 := by omega
          rw [hk, hk3]; simp [mantelCap, mantelG2Lower]
        · have hk3 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 := by omega
          rw [hk, hk3]; simp [mantelCap, mantelG2Lower]
    have hs4 := Finset.sum_le_sum hlin4
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hs4
    have hpen64 : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
        48 + 4 * n2 := by
      have hpt : ∀ A ∈ F,
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
            4 + 2 * (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) := by
        intro A _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_const_nat_eq, h12,
        ← Finset.mul_sum, ← card_filter_eq_sum_ite,
        (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1]
      dsimp only [n2, V]; omega
    have hn4_eq : (deg4Set F).card = n4 := rfl
    rw [hpen64, hn4_eq, hn4_12, hn2_3] at hs4
    rw [hn4_12] at hmantel
    have hrem_zero : ∑ A ∈ F, remTerm A = 0 := by omega
    have hrem_each : ∀ A ∈ F, remTerm A = 0 := by
      intro A hA
      by_contra hpos
      have hlt : ∑ _B ∈ F, 0 < ∑ B ∈ F, remTerm B :=
        Finset.sum_lt_sum (fun _ _ => Nat.zero_le _) ⟨A, hA, Nat.pos_of_ne_zero hpos⟩
      simp [hrem_zero] at hlt
    let D2 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
      (edgeDeg4 F A).card = 2)
    have hk3_eq_two_ind : ∀ A ∈ F,
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card =
          2 * (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
            (edgeDeg4 F A).card = 2 then 1 else 0) := by
      intro A hA
      rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
      have hr0 := hrem_each A hA
      dsimp only [remTerm] at hr0
      change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
      change _ + 1 ≤ (edgeDeg4 F A).card at hk4_ge
      by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
      · simp only [hk2, true_and, ↓reduceIte] at hr0 ⊢
        by_cases hk4_3 : (edgeDeg4 F A).card = 3
        · simp [hk4_3] at hr0
        · split_ifs <;> omega
      · simp only [hk2, false_and, ↓reduceIte] at hr0 ⊢
        omega
    rw [Finset.sum_congr rfl hk3_eq_two_ind, ← Finset.mul_sum, ← card_filter_eq_sum_ite,
      hn3_2] at hdouble_k3
    change 2 * D2.card = 3 * 2 at hdouble_k3
    obtain ⟨B1, hB1_D2⟩ := Finset.card_pos.mp (by omega : 0 < D2.card)
    have hD2_er1 : 1 ≤ (D2.erase B1).card := by rw [Finset.card_erase_of_mem hB1_D2]; omega
    obtain ⟨B2, hB2_er1⟩ := Finset.card_pos.mp (by omega : 0 < (D2.erase B1).card)
    have hB1F : B1 ∈ F := (Finset.mem_filter.mp hB1_D2).1
    have hk2_B1 : (B1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 :=
      (Finset.mem_filter.mp hB1_D2).2.1
    have hk4_B1 : (edgeDeg4 F B1).card = 2 := (Finset.mem_filter.mp hB1_D2).2.2
    have hB2_ne_B1 : B2 ≠ B1 := (Finset.mem_erase.mp hB2_er1).1
    have hB2_D2 : B2 ∈ D2 := (Finset.mem_erase.mp hB2_er1).2
    have hB2F : B2 ∈ F := (Finset.mem_filter.mp hB2_D2).1
    have hk2_B2 : (B2.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 :=
      (Finset.mem_filter.mp hB2_D2).2.1
    have hk4_B2 : (edgeDeg4 F B2).card = 2 := (Finset.mem_filter.mp hB2_D2).2.2
    rcases card_twelve_five_local_excess_identity hF h12 hB1F with ⟨h5_B1, hsA_B1, _, _, _⟩
    rcases card_twelve_five_local_excess_identity hF h12 hB2F with ⟨h5_B2, _, _, _, _⟩
    change (B1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (B1.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B1).card = 5 at h5_B1
    change (B2.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (B2.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B2).card = 5 at h5_B2
    have hsA_11 : ∑ v ∈ B1, (deg F v - 1) = 11 := by
      change (∑ v ∈ B1, (deg F v - 1)) + (B1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card =
        10 + (edgeDeg4 F B1).card at hsA_B1
      omega
    have hB2_erF : B2 ∈ F.erase B1 := Finset.mem_erase.mpr ⟨hB2_ne_B1, hB2F⟩
    have hinter_1 : (B1 ∩ B2).card = 1 := by
      have hge1 : 1 ≤ (B1 ∩ B2).card := Finset.card_pos.mpr (hF.2.1 B1 hB1F B2 hB2F)
      by_contra hne1
      have hlt1 : 1 < (B1 ∩ B2).card := by omega
      have hstrict : ∑ _E ∈ F.erase B1, 1 < ∑ E ∈ F.erase B1, (B1 ∩ E).card :=
        Finset.sum_lt_sum
          (fun E hE => Finset.card_pos.mpr (hF.2.1 B1 hB1F E (Finset.mem_of_mem_erase hE)))
          ⟨B2, hB2_erF, hlt1⟩
      rw [sum_const_nat_eq, Finset.card_erase_of_mem hB1F, h12, mul_one,
        ← sum_deg_sub_one_eq_sum_inter_card hB1F, hsA_11] at hstrict
      omega
    have hV3_B1 : B1.filter (fun v => (F.filter (v ∈ ·)).card = 3) = V3 :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B1, hB1F, (Finset.mem_filter.mp hv).1⟩,
          (Finset.mem_filter.mp hv).2⟩)
        (by omega)
    have hV3_B2 : B2.filter (fun v => (F.filter (v ∈ ·)).card = 3) = V3 :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B2, hB2F, (Finset.mem_filter.mp hv).1⟩,
          (Finset.mem_filter.mp hv).2⟩)
        (by omega)
    have hV3_sub : V3 ⊆ B1 ∩ B2 := by
      intro v hv
      have hv1 : v ∈ B1.filter (fun u => (F.filter (u ∈ ·)).card = 3) := hV3_B1.symm ▸ hv
      have hv2 : v ∈ B2.filter (fun u => (F.filter (u ∈ ·)).card = 3) := hV3_B2.symm ▸ hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv1).1, (Finset.mem_filter.mp hv2).1⟩
    have h2_le_1 : 2 ≤ (B1 ∩ B2).card := hn3_2 ▸ Finset.card_le_card hV3_sub
    omega


/-! ## Part (a) Additional Corollaries: `|V(F)| ≥ 20` Impossible and Exact `(17, 9, 0, 8)` Multiplicity -/

/-- Ground vertex set `V(F) = ⋃ A ∈ F, A`. -/
def vertexSet (F : Finset (Finset ℕ)) : Finset ℕ := F.biUnion id

/-- Count of degree-2 vertices in `V(F)`. -/
def n2Count (F : Finset (Finset ℕ)) : ℕ :=
  ((vertexSet F).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card

/-- Count of degree-3 vertices in `V(F)`. -/
def n3Count (F : Finset (Finset ℕ)) : ℕ :=
  ((vertexSet F).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card

/-- Count of degree-4 vertices in `V(F)`. -/
def n4Count (F : Finset (Finset ℕ)) : ℕ :=
  ((vertexSet F).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card

/-- Computer-free elimination of all `|V(F)| ≥ 20` profiles for 12-edge Erdős–Lovász 5-families. -/
theorem card_twelve_five_v_ge_20_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    ¬ (20 ≤ (vertexSet F).card) := by
  have hv19 := card_twelve_five_vertex_le_nineteen hF h12
  change ¬ (20 ≤ (F.biUnion id).card)
  omega

/-- Exact Diophantine degree multiplicities for `|V(F)| = 17, n4 = 9`: `n2 = 0` and `n3 = 8`. -/
theorem card_twelve_five_v17_n4_nine_profile {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv17 : (vertexSet F).card = 17) (hn4 : n4Count F = 9) :
    n2Count F = 0 ∧ n3Count F = 8 := by
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  change (F.biUnion id).card = 17 at hv17
  change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 9 at hn4
  change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0 ∧
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 8
  omega

private lemma card_twelve_five_deg4Set_hitsAll {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    HitsAll (deg4Set F) F := by
  intro A hA
  have hk4_ge := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
  have hk4_pos : 0 < (edgeDeg4 F A).card := by
    change _ + 1 ≤ (edgeDeg4 F A).card at hk4_ge
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hk4_pos
  have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
  have hvd4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
  exact ⟨v, Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd4⟩, hvA⟩⟩

/-- Universal degree-4 lower bound `5 ≤ n4Count F` for any 12-edge Erdős–Lovász 5-family,
eliminating `|V(F)| = 19, n4 = 4` without casework or computer search. -/
theorem card_twelve_five_n4_ge_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    5 ≤ n4Count F := by
  by_contra hlt5
  have hle4 : (deg4Set F).card ≤ 5 - 1 := by
    change n4Count F ≤ 4
    omega
  exact not_hitsAll_of_isErdosLovaszFamily hF hle4 (card_twelve_five_deg4Set_hitsAll hF h12)

/-- Universal slope-4 Mantel linear inequality for any 12-edge Erdős–Lovász 5-family:
`n4Count F * (n4Count F - 1) + 48 + 4 * n2Count F ≤ 16 * n4Count F`. -/
theorem card_twelve_five_mantel_slope_four_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    n4Count F * (n4Count F - 1) + 48 + 4 * n2Count F ≤ 16 * n4Count F := by
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  have hlin4 : ∀ A ∈ F,
      mantelCap (edgeDeg4 F A).card +
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) ≤
      4 * (edgeDeg4 F A).card := by
    intro A hA
    rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
    have hle5 : (edgeDeg4 F A).card ≤ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])
    change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
    change _ + 1 ≤ (edgeDeg4 F A).card at hk4_ge
    by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨
          (edgeDeg4 F A).card = 4) with hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (edgeDeg4 F A).card = 1 ∨ (edgeDeg4 F A).card = 2 ∨
          (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4 ∨
          (edgeDeg4 F A).card = 5) with hk | hk | hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
  have hs4 := Finset.sum_le_sum hlin4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hs4
  have hpen64 : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
      48 + 4 * n2Count F := by
    have hpt : ∀ A ∈ F,
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
          4 + 2 * (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) := by
      intro A _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_const_nat_eq, h12,
      ← Finset.mul_sum, ← card_filter_eq_sum_ite,
      (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1]
    dsimp only [n2Count, vertexSet]; omega
  change (deg4Set F).card * ((deg4Set F).card - 1) ≤ _ at hmantel
  have hn4_eq : (deg4Set F).card = n4Count F := rfl
  rw [hpen64, hn4_eq] at hs4
  rw [hn4_eq] at hmantel
  omega

/-- Tightened computer-free degree-4 bounds for `|V(F)| = 18`: `6 ≤ n4Count F ∧ n4Count F ≤ 10`,
eliminating both `n4 = 11` (`178 ≤ 176`) and `n4 = 12` (`204 ≤ 192`). -/
theorem card_twelve_five_v18_n4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv18 : (vertexSet F).card = 18) :
    6 ≤ n4Count F ∧ n4Count F ≤ 10 := by
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  have hv19 := card_twelve_five_vertex_le_nineteen hF h12
  have hlb : 3 * (20 - (F.biUnion id).card) ≤ n4Count F := hv19.2.2.1
  change (F.biUnion id).card = 18 at hv18
  rw [hv18] at hvc hlb
  have hslope4 := card_twelve_five_mantel_slope_four_bound hF h12
  have hn2_eq : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = n2Count F := rfl
  have hn4_eq : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = n4Count F := rfl
  rw [hn2_eq, hn4_eq] at hvc
  refine ⟨by omega, ?_⟩
  by_contra hgt10
  have h11_12 : n4Count F = 11 ∨ n4Count F = 12 := by omega
  rcases h11_12 with hn11 | hn12
  · have hn2_5 : n2Count F = 5 := by omega
    rw [hn11, hn2_5] at hslope4
    omega
  · have hn2_6 : n2Count F = 6 := by omega
    rw [hn12, hn2_6] at hslope4
    omega


/-! ## Part (a.2): Computer-Free `|V(F)| = 19` Eliminations (`n4 ≠ 5` and `n4 ≠ 9`) -/

/-- Every edge `A ∈ F` containing a degree-2 vertex (`k2(A) = 1`) must contain at least two and
at most four degree-4 vertices (`2 ≤ k4(A) ≤ 4`), at most two degree-3 vertices (`k3(A) ≤ 2`),
and satisfy `k3(A) + k4(A) = 4`. -/
theorem card_twelve_five_deg2_edge_deg4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F)
    (hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1) :
    let k3 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let k4 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    2 ≤ k4 ∧ k4 ≤ 4 ∧ k3 ≤ 2 ∧ k3 + k4 = 4 := by
  intro k3 k4
  have hloc := card_twelve_five_local_excess_identity hF h12 hA
  dsimp only at hloc
  omega


/-- Universal linear-edge lower bound and degree structure: in any 12-edge Erdős–Lovász 5-family,
the number of strictly linear edges (`∑ v ∈ A, (deg F v - 1) = 11`) plus the global pair excess
`pairSum - 132` is at least `12`, and every linear edge has `k4(A) = k2(A) + 1 ∈ {1, 2}`. -/
theorem card_twelve_five_linear_edges_lower_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let pairSum := ∑ v ∈ V, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)
    let linEdges := F.filter (fun A => ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) = 11)
    12 ≤ linEdges.card + (pairSum - 132) ∧
      ∀ A ∈ linEdges,
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card =
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card + 1 ∧
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 2 := by
  intro V pairSum linEdges
  have hloc_sum : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132 = pairSum := by
    have hadd : ∀ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) + 11 = ∑ v ∈ A, (deg F v - 1) := by
      intro A hA
      have hge := sum_deg_sub_one_ge hF.2.1 hA
      omega
    calc (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132
        = (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + ∑ _A ∈ F, 11 := by
            rw [sum_const_nat_eq, h12]
      _ = ∑ A ∈ F, ((∑ v ∈ A, (deg F v - 1) - 11) + 11) := Finset.sum_add_distrib.symm
      _ = ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := Finset.sum_congr rfl hadd
      _ = pairSum := sum_deg_mul_sub_one_eq_sum_edge_sum F
  let nonLin := F.filter (fun A => ¬(∑ v ∈ A, (deg F v - 1) = 11))
  have hsplit : linEdges.card + nonLin.card = 12 := by
    have h := card_filter_add_card_filter_not F (fun A => ∑ v ∈ A, (deg F v - 1) = 11)
    rw [h12] at h
    exact h
  have hpt_nonlin : ∀ A ∈ F,
      (if ¬(∑ v ∈ A, (deg F v - 1) = 11) then 1 else 0) ≤ ∑ v ∈ A, (deg F v - 1) - 11 := by
    intro A hA
    have hge11 : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
      have h := sum_deg_sub_one_ge hF.2.1 hA
      omega
    split_ifs <;> omega
  have hnonlin_le : nonLin.card ≤ ∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) := by
    rw [card_filter_eq_sum_ite]
    exact Finset.sum_le_sum hpt_nonlin
  refine ⟨by omega, fun A hAlin => ?_⟩
  have hAF : A ∈ F := (Finset.mem_filter.mp hAlin).1
  have hAsum : ∑ v ∈ A, (deg F v - 1) = 11 := (Finset.mem_filter.mp hAlin).2
  have hloc := card_twelve_five_local_excess_identity hF h12 hAF
  dsimp only at hloc
  change ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) = 11 at hAsum
  omega

/-- Tightened structural consequences at `|V(F)| = 19` for the two extremal profiles `n4 = 5`
(`excess = 4`) and `n4 = 9` (`excess = 12`): at `n4 = 5`, at least `8` of the `12` edges of `F`
are strictly linear (`∑ v ∈ A, (deg F v - 1) = 11`) and exactly `4` edges hit `V2`; at `n4 = 9`,
every edge `A ∈ F` has `2 ≤ k4(A) ≤ 4`, `k3(A) ≤ 2`, and `k3(A) + k4(A) = 4`. -/
theorem card_twelve_five_v19_extremal_profile_constraints {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let linEdges := F.filter (fun A => ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) = 11)
    let deg2Edges := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)
    (n4 = 5 → 8 ≤ linEdges.card ∧ deg2Edges.card = 4) ∧
      (n4 = 9 →
        ∀ A ∈ F,
          2 ≤ (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ∧
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 4 ∧
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 ∧
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card +
            (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4) := by
  intro V n4 linEdges deg2Edges
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
  have hlin_lb := (card_twelve_five_linear_edges_lower_bound hF h12).1
  dsimp only [V, n4, linEdges, deg2Edges] at hvc hex hd2_part hlin_lb ⊢
  rw [hv19] at hvc hex
  refine ⟨fun hn4_5 => ⟨by omega, by omega⟩, fun hn4_9 A hA => ?_⟩
  have hd2_12 : deg2Edges.card = 12 := by
    dsimp only [deg2Edges]
    omega
  have hA_in_deg2 : A ∈ deg2Edges := by
    have hsub : deg2Edges ⊆ F := Finset.filter_subset _ F
    have heq : deg2Edges = F := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    exact hA
  have hk2_1 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 :=
    (Finset.mem_filter.mp hA_in_deg2).2
  exact card_twelve_five_deg2_edge_deg4_bounds hF h12 hA hk2_1




lemma sum_card_inter_erase_eq {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    ∑ B ∈ F.erase A, (A ∩ B).card = ∑ v ∈ A, (deg F v - 1) := by
  have h1 : ∀ B ∈ F.erase A, (A ∩ B).card = ∑ v ∈ A, if v ∈ B then 1 else 0 := by
    intro B _
    have hf : A ∩ B = A.filter (· ∈ B) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
    rw [hf, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hvA => ?_
  rw [← card_filter_eq_sum_ite]
  have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
  rfl

/-- Ordered pairwise intersection excess identity: for every `A ∈ F` in a 12-edge
Erdős–Lovász 5-family, `∑ B ∈ F.erase A, ((A ∩ B).card - 1) = (∑ v ∈ A, (deg F v - 1)) - 11`,
and globally `∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1) = pairSum - 132`. -/
theorem card_twelve_five_ordered_inter_excess_eq {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (∀ A ∈ F,
      ∑ B ∈ F.erase A, ((A ∩ B).card - 1) =
        (∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1)) - 11) ∧
      ∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1) =
        (∑ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)) - 132 := by
  have hloc : ∀ A ∈ F,
      (∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 11 = ∑ v ∈ A, (deg F v - 1) := by
    intro A hA
    have hadd : ∀ B ∈ F.erase A, ((A ∩ B).card - 1) + 1 = (A ∩ B).card := by
      intro B hB
      have hpos : 1 ≤ (A ∩ B).card :=
        Finset.card_pos.mpr (hF.2.1 A hA B (Finset.mem_of_mem_erase hB))
      omega
    have hc : (F.erase A).card = 11 := by rw [Finset.card_erase_of_mem hA, h12]
    calc (∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 11
        = (∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + ∑ _B ∈ F.erase A, 1 := by
            rw [sum_const_nat_eq, hc, mul_one]
      _ = ∑ B ∈ F.erase A, (((A ∩ B).card - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ B ∈ F.erase A, (A ∩ B).card := Finset.sum_congr rfl hadd
      _ = ∑ v ∈ A, (deg F v - 1) := sum_card_inter_erase_eq hA
  refine ⟨fun A hA => ?_, ?_⟩
  · have h := hloc A hA
    change ∑ B ∈ F.erase A, ((A ∩ B).card - 1) = (∑ v ∈ A, (deg F v - 1)) - 11
    omega
  · have hglob : (∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 132 =
        ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
      calc (∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 132
          = (∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + ∑ _A ∈ F, 11 := by
              rw [sum_const_nat_eq, h12]
        _ = ∑ A ∈ F, ((∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 11) := Finset.sum_add_distrib.symm
        _ = ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := Finset.sum_congr rfl hloc
        _ = ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := sum_deg_mul_sub_one_eq_sum_edge_sum F
    change ∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1) =
      (∑ v ∈ F.biUnion id, deg F v * (deg F v - 1)) - 132
    omega

/-- Every strictly linear edge `L ∈ F` (`∑ v ∈ L, (deg F v - 1) = 11`) in a 12-edge
Erdős–Lovász 5-family intersects every other edge `B ∈ F.erase L` in exactly `1` vertex. -/
theorem card_twelve_five_linear_edge_inter_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {L B : Finset ℕ}
    (hL : L ∈ F) (hlin : ∑ v ∈ L, ((F.filter (v ∈ ·)).card - 1) = 11) (hB : B ∈ F.erase L) :
    (L ∩ B).card = 1 := by
  have hsum0 : ∑ X ∈ F.erase L, ((L ∩ X).card - 1) = 0 := by
    have h := (card_twelve_five_ordered_inter_excess_eq hF h12).1 L hL
    omega
  have hle : (L ∩ B).card - 1 ≤ ∑ X ∈ F.erase L, ((L ∩ X).card - 1) :=
    Finset.single_le_sum (f := fun X => (L ∩ X).card - 1) (fun _ _ => Nat.zero_le _) hB
  have hpos : 1 ≤ (L ∩ B).card :=
    Finset.card_pos.mpr (hF.2.1 L hL B (Finset.mem_of_mem_erase hB))
  omega



noncomputable def core24 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 2 ∨ deg F v = 4)

noncomputable def zPair (F : Finset (Finset ℕ)) (A B : Finset ℕ) : ℕ :=
  if (core24 F A ∩ core24 F B).card = 0 then 1 else 0

lemma three_mul_le_sq_add_two (x : ℕ) : 3 * x ≤ x * x + 2 := by
  by_cases h : x < 3
  · rcases x with _ | _ | _ | x <;> omega
  · have h3 : 3 ≤ x := by omega
    have hm : 3 * x ≤ x * x := Nat.mul_le_mul_right x h3
    omega

lemma edgeDeg4_eq_filter_deg4Set {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (deg4Set F).filter (· ∈ A) = edgeDeg4 F A := by
  ext x
  simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨_, hd4⟩, hxA⟩; exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd4⟩, hxA⟩

/-- Sum of triple-avoidance inequalities over all `20` ordered pairs of distinct degree-4
vertices at `n4 = 5`: `30 ≤ 4 * F1.card + F2.card`. -/
theorem card_twelve_five_v19_n4_five_triple_avoid_sum {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hn4 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 5) :
    let F1 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 1)
    let F2 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2)
    30 ≤ 4 * F1.card + F2.card := by
  intro F1 F2
  have hV4_card : (deg4Set F).card = 5 := hn4
  have hF1_sub : F1 ⊆ F := Finset.filter_subset _ F
  have hF2_sub : F2 ⊆ F := Finset.filter_subset _ F
  have hpt : ∀ w1 ∈ deg4Set F, ∀ w2 ∈ (deg4Set F).erase w1, ∀ A ∈ F,
      (if Disjoint (((deg4Set F).erase w1).erase w2) A then 1 else 0) ≤
        (if A ∈ F1 ∧ w1 ∈ A then 1 else 0) +
          (if A ∈ F1 ∧ w2 ∈ A then 1 else 0) +
          (if A ∈ F2 ∧ w1 ∈ A ∧ w2 ∈ A then 1 else 0) := by
    intro w1 hw1 w2 hw2 A hA
    have hw2_ne : w2 ≠ w1 := (Finset.mem_erase.mp hw2).1
    by_cases hdisj : Disjoint (((deg4Set F).erase w1).erase w2) A
    · rw [ite_eq_left hdisj]
      have hsub : edgeDeg4 F A ⊆ ({w1, w2} : Finset ℕ) := by
        intro v hv
        have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
        have hvd4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
        have hvV4 : v ∈ deg4Set F :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd4⟩
        by_cases hv1 : v = w1
        · simp [hv1]
        · by_cases hv2 : v = w2
          · simp [hv2]
          · exfalso
            have hvT : v ∈ ((deg4Set F).erase w1).erase w2 :=
              Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hvV4⟩⟩
            exact Finset.disjoint_left.mp hdisj hvT hvA
      have hle2 : (edgeDeg4 F A).card ≤ 2 := by
        calc (edgeDeg4 F A).card ≤ ({w1, w2} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair hw2_ne.symm
      have hge1 : 1 ≤ (edgeDeg4 F A).card := by
        have hloc := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
        change _ ≤ (edgeDeg4 F A).card at hloc
        omega
      rcases (by omega : (edgeDeg4 F A).card = 1 ∨ (edgeDeg4 F A).card = 2) with hk1 | hk2
      · have hAF1 : A ∈ F1 := Finset.mem_filter.mpr ⟨hA, hk1⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (edgeDeg4 F A).card)
        have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
        have hvw : v = w1 ∨ v = w2 := by simpa using hsub hv
        rcases hvw with rfl | rfl
        · have hp : (if A ∈ F1 ∧ v ∈ A then 1 else 0) = 1 := ite_eq_left ⟨hAF1, hvA⟩; omega
        · have hp : (if A ∈ F1 ∧ v ∈ A then 1 else 0) = 1 := ite_eq_left ⟨hAF1, hvA⟩; omega
      · have hAF2 : A ∈ F2 := Finset.mem_filter.mpr ⟨hA, hk2⟩
        have heq_pair : edgeDeg4 F A = ({w1, w2} : Finset ℕ) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw2_ne.symm, hk2])
        have hw1E : w1 ∈ edgeDeg4 F A := by rw [heq_pair]; simp
        have hw2E : w2 ∈ edgeDeg4 F A := by rw [heq_pair]; simp
        have hw1A : w1 ∈ A := (Finset.mem_filter.mp hw1E).1
        have hw2A : w2 ∈ A := (Finset.mem_filter.mp hw2E).1
        have hp : (if A ∈ F2 ∧ w1 ∈ A ∧ w2 ∈ A then 1 else 0) = 1 := ite_eq_left ⟨hAF2, hw1A, hw2A⟩
        omega
    · rw [ite_eq_right hdisj]; omega
  let g1 (w1 _w2 : ℕ) := ∑ A ∈ F, if A ∈ F1 ∧ w1 ∈ A then 1 else 0
  let g2 (_w1 w2 : ℕ) := ∑ A ∈ F, if A ∈ F1 ∧ w2 ∈ A then 1 else 0
  let g3 (w1 w2 : ℕ) := ∑ A ∈ F, if A ∈ F2 ∧ w1 ∈ A ∧ w2 ∈ A then 1 else 0
  have hw2_bound : ∀ w1 ∈ deg4Set F, ∀ w2 ∈ (deg4Set F).erase w1,
      3 ≤ g1 w1 w2 + g2 w1 w2 + g3 w1 w2 := by
    intro w1 hw1 w2 hw2
    have hc1 : ((deg4Set F).erase w1).card = 4 := by
      rw [Finset.card_erase_of_mem hw1, hV4_card]
    have hc2 : (((deg4Set F).erase w1).erase w2).card ≤ 3 := by
      rw [Finset.card_erase_of_mem hw2, hc1]
    have h3 : 3 ≤ ∑ A ∈ F, (if Disjoint (((deg4Set F).erase w1).erase w2) A then 1 else 0) := by
      rw [← card_filter_eq_sum_ite]
      exact erdosLovasz_five_triple_avoid_ge_three hF hc2
    have hsum_le := Finset.sum_le_sum (hpt w1 hw1 w2 hw2)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
    dsimp only [g1, g2, g3]
    omega
  have h60 : 60 ≤ (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) +
      (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) +
      (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) := by
    have hw1_b : ∀ w1 ∈ deg4Set F,
        12 ≤ (∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) +
            (∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) +
            (∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) := by
      intro w1 hw1
      have hc1 : ((deg4Set F).erase w1).card = 4 := by
        rw [Finset.card_erase_of_mem hw1, hV4_card]
      have hs := Finset.sum_le_sum (f := fun _ => 3)
        (g := fun w2 => g1 w1 w2 + g2 w1 w2 + g3 w1 w2) (hw2_bound w1 hw1)
      rw [sum_const_nat_eq, hc1, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      omega
    have hs2 := Finset.sum_le_sum (f := fun _ => 12)
      (g := fun w1 => (∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) +
        (∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) +
        (∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2)) hw1_b
    rw [sum_const_nat_eq, hV4_card, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs2
    omega
  have hg1_eq : ∀ w, (∑ A ∈ F, if A ∈ F1 ∧ w ∈ A then 1 else 0) = (F1.filter (w ∈ ·)).card := by
    intro w
    rw [← card_filter_eq_sum_ite]
    congr 1; ext A; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hF1_sub h1, h1, h2⟩⟩
  have hsum_F1_v4 : ∑ w ∈ deg4Set F, (F1.filter (w ∈ ·)).card = F1.card := by
    have h1 : ∀ w ∈ deg4Set F, (F1.filter (w ∈ ·)).card = ∑ A ∈ F1, if w ∈ A then 1 else 0 :=
      fun w _ => card_filter_eq_sum_ite F1 (w ∈ ·)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ A ∈ F1, (∑ w ∈ deg4Set F, if w ∈ A then 1 else 0) = 1 := by
      intro A hAF1
      rw [← card_filter_eq_sum_ite, edgeDeg4_eq_filter_deg4Set (hF1_sub hAF1)]
      exact (Finset.mem_filter.mp hAF1).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_one]
  have hS1 : (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) = 4 * F1.card := by
    have hw1_s : ∀ w1 ∈ deg4Set F,
        (∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) = 4 * (F1.filter (w1 ∈ ·)).card := by
      intro w1 hw1
      dsimp only [g1]
      rw [sum_const_nat_eq, Finset.card_erase_of_mem hw1, hV4_card, hg1_eq w1]
    rw [Finset.sum_congr rfl hw1_s, ← Finset.mul_sum, hsum_F1_v4]
  have hS2 : (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) = 4 * F1.card := by
    have hw1_s : ∀ w1 ∈ deg4Set F,
        (∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) =
          ∑ w2 ∈ deg4Set F, if w2 ≠ w1 then (F1.filter (w2 ∈ ·)).card else 0 := by
      intro w1 _
      dsimp only [g2]
      have hc2 : ∀ w2 ∈ (deg4Set F).erase w1,
          (∑ A ∈ F, if A ∈ F1 ∧ w2 ∈ A then 1 else 0) = (F1.filter (w2 ∈ ·)).card :=
        fun w2 _ => hg1_eq w2
      rw [Finset.sum_congr rfl hc2, ← Finset.sum_filter]
      congr 1; ext w2; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl hw1_s, Finset.sum_comm]
    have hw2_s : ∀ w2 ∈ deg4Set F,
        (∑ w1 ∈ deg4Set F, if w2 ≠ w1 then (F1.filter (w2 ∈ ·)).card else 0) =
          4 * (F1.filter (w2 ∈ ·)).card := by
      intro w2 hw2
      have hne_eq : ∀ w1 ∈ deg4Set F,
          (if w2 ≠ w1 then (F1.filter (w2 ∈ ·)).card else 0) =
            if w1 ∈ (deg4Set F).erase w2 then (F1.filter (w2 ∈ ·)).card else 0 := by
        intro w1 hw1
        by_cases h : w1 = w2
        · subst h; simp
        · have hm : w1 ∈ (deg4Set F).erase w2 := Finset.mem_erase.mpr ⟨h, hw1⟩
          rw [ite_eq_left (Ne.symm h), ite_eq_left hm]
      rw [Finset.sum_congr rfl hne_eq, ← Finset.sum_filter]
      have hf : (deg4Set F).filter (· ∈ (deg4Set F).erase w2) = (deg4Set F).erase w2 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hf, sum_const_nat_eq, Finset.card_erase_of_mem hw2, hV4_card]
    rw [Finset.sum_congr rfl hw2_s, ← Finset.mul_sum, hsum_F1_v4]
  have hS3 : (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) = 2 * F2.card := by
    have hg3_eq : ∀ w1 w2, g3 w1 w2 = ∑ A ∈ F2, if w1 ∈ A ∧ w2 ∈ A then 1 else 0 := by
      intro w1 w2; dsimp only [g3]
      rw [← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite]
      congr 1; ext A; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hF2_sub h1, h1, h2⟩⟩
    have hw1_s : ∀ w1 ∈ deg4Set F,
        (∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) =
          ∑ A ∈ F2, ∑ w2 ∈ (deg4Set F).erase w1, if w1 ∈ A ∧ w2 ∈ A then 1 else 0 := by
      intro w1 _
      have hc : ∀ w2 ∈ (deg4Set F).erase w1, g3 w1 w2 = ∑ A ∈ F2, if w1 ∈ A ∧ w2 ∈ A then 1 else 0 :=
        fun w2 _ => hg3_eq w1 w2
      rw [Finset.sum_congr rfl hc, Finset.sum_comm]
    rw [Finset.sum_congr rfl hw1_s, Finset.sum_comm]
    have hA_s : ∀ A ∈ F2,
        (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, if w1 ∈ A ∧ w2 ∈ A then 1 else 0) = 2 := by
      intro A hAF2
      have hk2 : (edgeDeg4 F A).card = 2 := (Finset.mem_filter.mp hAF2).2
      have hw1_inner : ∀ w1 ∈ deg4Set F,
          (∑ w2 ∈ (deg4Set F).erase w1, if w1 ∈ A ∧ w2 ∈ A then 1 else 0) =
            if w1 ∈ edgeDeg4 F A then 1 else 0 := by
        intro w1 hw1
        by_cases hw1E : w1 ∈ edgeDeg4 F A
        · have hw1A : w1 ∈ A := (Finset.mem_filter.mp hw1E).1
          rw [ite_eq_left hw1E]
          have hs : ∀ w2 ∈ (deg4Set F).erase w1,
              (if w1 ∈ A ∧ w2 ∈ A then 1 else 0) = if w2 ∈ A then 1 else 0 := fun _ _ => by simp [hw1A]
          rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
          have hfeq : ((deg4Set F).erase w1).filter (· ∈ A) = (edgeDeg4 F A).erase w1 := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, ← edgeDeg4_eq_filter_deg4Set (hF2_sub hAF2)]; tauto
          rw [hfeq, Finset.card_erase_of_mem hw1E, hk2]
        · have hw1nA : w1 ∉ A := fun hw1A => hw1E (by rw [← edgeDeg4_eq_filter_deg4Set (hF2_sub hAF2)]; exact Finset.mem_filter.mpr ⟨hw1, hw1A⟩)
          rw [ite_eq_right hw1E]; simp [hw1nA]
      rw [Finset.sum_congr rfl hw1_inner, ← card_filter_eq_sum_ite]
      have hf : (deg4Set F).filter (· ∈ edgeDeg4 F A) = edgeDeg4 F A := by
        ext x; simp only [Finset.mem_filter, ← edgeDeg4_eq_filter_deg4Set (hF2_sub hAF2)]; tauto
      rw [hf, hk2]
    rw [Finset.sum_congr rfl hA_s, sum_const_nat_eq, mul_comm]
  omega



lemma zPair_symm (F : Finset (Finset ℕ)) (A B : Finset ℕ) :
    zPair F A B = zPair F B A := by
  simp only [zPair, Finset.inter_comm]

lemma core24_eq_edgeDeg4_of_k4_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) (hk1 : (edgeDeg4 F A).card = 1) :
    core24 F A = edgeDeg4 F A := by
  have hloc := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
  change (A.filter (fun v => deg F v = 2)).card + 1 ≤ (edgeDeg4 F A).card at hloc
  have hk2_0 : (A.filter (fun v => deg F v = 2)).card = 0 := by omega
  have hd2_empty : A.filter (fun v => deg F v = 2) = ∅ := Finset.card_eq_zero.mp hk2_0
  ext x
  simp only [core24, edgeDeg4, Finset.mem_filter]
  constructor
  · rintro ⟨hxA, hd2 | hd4⟩
    · exfalso
      have hmem : x ∈ A.filter (fun v => deg F v = 2) := Finset.mem_filter.mpr ⟨hxA, hd2⟩
      simp [hd2_empty] at hmem
    · exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩
    exact ⟨hxA, Or.inr hd4⟩

lemma zPair_of_k4_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) {w : ℕ} (hw_eq : edgeDeg4 F A = {w})
    (B : Finset ℕ) :
    zPair F A B = if w ∉ B then 1 else 0 := by
  have hk1 : (edgeDeg4 F A).card = 1 := by rw [hw_eq]; simp
  have hcoreA : core24 F A = {w} := (core24_eq_edgeDeg4_of_k4_eq_one hF h12 hA hk1).trans hw_eq
  have hw_mem : w ∈ edgeDeg4 F A := by rw [hw_eq]; simp
  have hwd4 : deg F w = 4 := (Finset.mem_filter.mp hw_mem).2
  dsimp only [zPair]
  rw [hcoreA]
  by_cases hwB : w ∈ B
  · have hw_coreB : w ∈ core24 F B := Finset.mem_filter.mpr ⟨hwB, Or.inr hwd4⟩
    have hne0 : (({w} : Finset ℕ) ∩ core24 F B).card ≠ 0 := by
      intro h0
      have hemp := Finset.card_eq_zero.mp h0
      have hmem : w ∈ ({w} : Finset ℕ) ∩ core24 F B :=
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self w, hw_coreB⟩
      simp [hemp] at hmem
    rw [ite_eq_right hne0, ite_eq_right (by simp [hwB])]
  · have h0 : (({w} : Finset ℕ) ∩ core24 F B).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hxB⟩
      exact hwB (Finset.mem_filter.mp hxB).1
    rw [ite_eq_left h0, ite_eq_left hwB]

/-- Computer-free elimination of the extremal profile `n4 = 5` at `|V(F)| = 19` for any
12-edge Erdős–Lovász 5-family `F`: `n4 ≠ 5`. -/
theorem card_twelve_five_v19_n4_ne_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≠ 5 := by
  intro hn4
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  have hV4_card : (deg4Set F).card = 5 := hn4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  change V.card = V2.card + V3.card + (deg4Set F).card ∧
    2 * V2.card + 3 * V3.card + 4 * (deg4Set F).card = 60 ∧
    2 * V.card + V3.card + 2 * (deg4Set F).card = 60 at hvc
  have hV19 : V.card = 19 := hv19
  have hV2_card : V2.card = 2 := by omega
  have hV3_card : V3.card = 12 := by omega
  have hex := card_twelve_five_excess_bound hF h12
  let pairSum := ∑ v ∈ V, deg F v * (deg F v - 1)
  change 132 ≤ pairSum ∧ (pairSum - 132) + V3.card = 8 * (21 - V.card) ∧
    pairSum - 132 ≤ 8 * (21 - V.card) at hex
  have hex4 : pairSum - 132 = 4 := by omega
  let F1 := F.filter (fun A => (edgeDeg4 F A).card = 1)
  let F2 := F.filter (fun A => (edgeDeg4 F A).card = 2)
  have hF1_sub : F1 ⊆ F := Finset.filter_subset _ F
  have hF2_sub : F2 ⊆ F := Finset.filter_subset _ F
  have h30 : 30 ≤ 4 * F1.card + F2.card :=
    card_twelve_five_v19_n4_five_triple_avoid_sum hF h12 hn4
  have hsum_k4 : ∑ A ∈ F, (edgeDeg4 F A).card = 20 := by
    have h1 : ∀ A ∈ F, (edgeDeg4 F A).card = ∑ w ∈ deg4Set F, if w ∈ A then 1 else 0 := by
      intro A hA; rw [← edgeDeg4_eq_filter_deg4Set hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ w ∈ deg4Set F, (∑ A ∈ F, if w ∈ A then 1 else 0) = 4 := by
      intro w hw; rw [← card_filter_eq_sum_ite]; exact (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, hV4_card]
  have hM2_le8 : F2.card ≤ 8 := by
    have hpt2 : ∀ A ∈ F,
        (if (edgeDeg4 F A).card = 2 then 1 else 0) + 1 ≤ (edgeDeg4 F A).card := by
      intro A hA
      have hk1 := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
      change _ ≤ (edgeDeg4 F A).card at hk1
      split_ifs <;> omega
    have hs := Finset.sum_le_sum hpt2
    rw [Finset.sum_add_distrib, ← card_filter_eq_sum_ite, sum_const_nat_eq, h12, mul_one,
      hsum_k4] at hs
    change F2.card + 12 ≤ 20 at hs
    omega
  have hM1_ge7 : 7 ≤ F1.card := by
    by_contra hlt7
    have hdisj12 : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hsub12 : F1 ∪ F2 ⊆ F := Finset.union_subset hF1_sub hF2_sub
    have hcard12 : F1.card + F2.card ≤ 12 := by
      rw [← Finset.card_union_of_disjoint hdisj12, ← h12]
      exact Finset.card_le_card hsub12
    have h6 : F1.card = 6 ∧ F2.card = 6 := by omega
    have heq12 : F1 ∪ F2 = F := Finset.eq_of_subset_of_card_le hsub12
      (by rw [Finset.card_union_of_disjoint hdisj12]; omega)
    have h18 : ∑ A ∈ F1 ∪ F2, (edgeDeg4 F A).card = 18 := by
      rw [Finset.sum_union hdisj12,
        Finset.sum_congr rfl (fun A hA => (Finset.mem_filter.mp hA).2),
        Finset.sum_congr rfl (fun A hA => (Finset.mem_filter.mp hA).2),
        sum_const_nat_eq, sum_const_nat_eq, h6.1, h6.2]
    rw [heq12] at h18
    omega
  have hM1_le8 : F1.card ≤ 8 := by
    let F_d2_0 := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 0)
    have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
    change F_d2_0.card + 2 * V2.card = 12 at hd2
    have hsub0 : F1 ⊆ F_d2_0 := by
      intro A hAF1
      have hA := (Finset.mem_filter.mp hAF1).1
      have hk1 := (Finset.mem_filter.mp hAF1).2
      have hloc := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
      change (A.filter (fun v => deg F v = 2)).card + 1 ≤ (edgeDeg4 F A).card at hloc
      exact Finset.mem_filter.mpr ⟨hA, by omega⟩
    have hle0 : F1.card ≤ F_d2_0.card := Finset.card_le_card hsub0
    omega
  let Zcore := ∑ A ∈ F, ∑ B ∈ F.erase A, zPair F A B
  have hZ_le72 : Zcore ≤ 72 := by
    let U24 := V.filter (fun v => deg F v = 2 ∨ deg F v = 4)
    have hsum_core : ∑ A ∈ F, ∑ B ∈ F.erase A, (core24 F A ∩ core24 F B).card = 64 := by
      have h1 : ∀ A ∈ F, ∀ B ∈ F.erase A,
          (core24 F A ∩ core24 F B).card =
            ∑ v ∈ U24, if v ∈ A ∧ v ∈ B then 1 else 0 := by
        intro A hA B _
        have hset : core24 F A ∩ core24 F B = U24.filter (fun v => v ∈ A ∧ v ∈ B) := by
          ext x
          constructor
          · intro hx
            have hx1 := (Finset.mem_inter.mp hx).1
            have hx2 := (Finset.mem_inter.mp hx).2
            have hxA := (Finset.mem_filter.mp hx1).1
            have hd := (Finset.mem_filter.mp hx1).2
            have hxB := (Finset.mem_filter.mp hx2).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩, hd⟩, hxA, hxB⟩
          · intro hx
            have hxU := (Finset.mem_filter.mp hx).1
            have hAB := (Finset.mem_filter.mp hx).2
            have hd := (Finset.mem_filter.mp hxU).2
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hAB.1, hd⟩, Finset.mem_filter.mpr ⟨hAB.2, hd⟩⟩
        rw [hset, card_filter_eq_sum_ite]
      have h2 : ∀ A ∈ F,
          (∑ B ∈ F.erase A, (core24 F A ∩ core24 F B).card) =
            ∑ v ∈ U24, ∑ B ∈ F.erase A, if v ∈ A ∧ v ∈ B then 1 else 0 := by
        intro A hA
        rw [Finset.sum_congr rfl (h1 A hA), Finset.sum_comm]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      have h3 : ∀ v ∈ U24,
          (∑ A ∈ F, ∑ B ∈ F.erase A, if v ∈ A ∧ v ∈ B then 1 else 0) =
            deg F v * (deg F v - 1) := by
        intro v _
        have hinner : ∀ A ∈ F,
            (∑ B ∈ F.erase A, if v ∈ A ∧ v ∈ B then 1 else 0) =
              if v ∈ A then deg F v - 1 else 0 := by
          intro A hA
          by_cases hvA : v ∈ A
          · rw [ite_eq_left hvA]
            have hs : ∀ B ∈ F.erase A, (if v ∈ A ∧ v ∈ B then 1 else 0) = if v ∈ B then 1 else 0 :=
              fun _ _ => by simp [hvA]
            rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
            have hfeq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
              ext B; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]; rfl
          · rw [ite_eq_right hvA]; simp [hvA]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, sum_const_nat_eq]; rfl
      rw [Finset.sum_congr rfl h3]
      have hsplit24 : ∑ v ∈ U24, deg F v * (deg F v - 1) =
          (∑ v ∈ U24.filter (fun v => deg F v = 2), deg F v * (deg F v - 1)) +
            (∑ v ∈ U24.filter (fun v => ¬(deg F v = 2)), deg F v * (deg F v - 1)) :=
        (Finset.sum_filter_add_sum_filter_not U24 (fun v => deg F v = 2) _).symm
      have hU2 : U24.filter (fun v => deg F v = 2) = V2 := by
        ext x
        constructor
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have h2 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have h2 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, Or.inl h2⟩, h2⟩
      have hU4 : U24.filter (fun v => ¬(deg F v = 2)) = deg4Set F := by
        ext x
        constructor
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have hne2 := (Finset.mem_filter.mp hx).2
          rcases (Finset.mem_filter.mp h1).2 with h2 | h4
          · exact False.elim (hne2 h2)
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h4⟩
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have h4 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, Or.inr h4⟩, by omega⟩
      rw [hsplit24, hU2, hU4]
      have hsV2 : ∑ v ∈ V2, deg F v * (deg F v - 1) = 4 := by
        have hv : ∀ v ∈ V2, deg F v * (deg F v - 1) = 2 := by
          intro v hv; rw [(Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hv, sum_const_nat_eq, hV2_card]
      have hsV4 : ∑ v ∈ deg4Set F, deg F v * (deg F v - 1) = 60 := by
        have hv : ∀ v ∈ deg4Set F, deg F v * (deg F v - 1) = 12 := by
          intro v hv; rw [(Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hv, sum_const_nat_eq, hV4_card]
      omega
    have hpt_z : ∀ A ∈ F, ∀ B ∈ F.erase A,
        (core24 F A ∩ core24 F B).card + zPair F A B ≤ 1 + ((A ∩ B).card - 1) := by
      intro A _ B _
      have hsub_ab : core24 F A ∩ core24 F B ⊆ A ∩ B := fun x hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1⟩
      have hle_ab : (core24 F A ∩ core24 F B).card ≤ (A ∩ B).card := Finset.card_le_card hsub_ab
      dsimp only [zPair]
      split_ifs <;> omega
    have hA_z : ∀ A ∈ F,
        (∑ B ∈ F.erase A, (core24 F A ∩ core24 F B).card) + (∑ B ∈ F.erase A, zPair F A B) ≤
          11 + ∑ B ∈ F.erase A, ((A ∩ B).card - 1) := by
      intro A hA
      have hs := Finset.sum_le_sum (hpt_z A hA)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq,
        Finset.card_erase_of_mem hA, h12, mul_one] at hs
      exact hs
    have htot_z := Finset.sum_le_sum hA_z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, h12,
      hsum_core, (card_twelve_five_ordered_inter_excess_eq hF h12).2] at htot_z
    change 64 + Zcore ≤ 12 * 11 + (pairSum - 132) at htot_z
    omega
  have hz_sum8 : ∀ A ∈ F1, (∑ B ∈ F, zPair F A B) = 8 ∧ (∑ B ∈ F.erase A, zPair F A B) = 8 := by
    intro A hAF1
    have hA : A ∈ F := hF1_sub hAF1
    have hk1 : (edgeDeg4 F A).card = 1 := (Finset.mem_filter.mp hAF1).2
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hk1
    have hw_mem : w ∈ edgeDeg4 F A := by rw [hw_eq]; simp
    have hwA : w ∈ A := (Finset.mem_filter.mp hw_mem).1
    have hwd4 : deg F w = 4 := (Finset.mem_filter.mp hw_mem).2
    have hz_eq : ∀ B, zPair F A B = if w ∉ B then 1 else 0 :=
      zPair_of_k4_eq_one hF h12 hA hw_eq
    have hsF : (∑ B ∈ F, zPair F A B) = 8 := by
      rw [Finset.sum_congr rfl (fun B _ => hz_eq B), ← card_filter_eq_sum_ite]
      have hav := deg_add_avoid_card F w
      change deg F w + (F.filter (w ∉ ·)).card = F.card at hav
      omega
    have hsEr : (∑ B ∈ F.erase A, zPair F A B) = 8 := by
      have hadd := Finset.add_sum_erase F (fun B => zPair F A B) hA
      have hself : zPair F A A = 0 := by rw [hz_eq A, ite_eq_right (by simp [hwA])]
      omega
    exact ⟨hsF, hsEr⟩
  let F_not1 := F.filter (fun A => ¬((edgeDeg4 F A).card = 1))
  have hZ_split : Zcore =
      (∑ A ∈ F1, ∑ B ∈ F.erase A, zPair F A B) +
        (∑ A ∈ F_not1, ∑ B ∈ F.erase A, zPair F A B) :=
    (Finset.sum_filter_add_sum_filter_not F (fun A => (edgeDeg4 F A).card = 1) _).symm
  have hT1 : (∑ A ∈ F1, ∑ B ∈ F.erase A, zPair F A B) = 8 * F1.card := by
    rw [Finset.sum_congr rfl (fun A hA => (hz_sum8 A hA).2), sum_const_nat_eq, mul_comm]
  have hT2_ge : (∑ B ∈ F1, ∑ A ∈ F_not1, zPair F B A) ≤
      ∑ A ∈ F_not1, ∑ B ∈ F.erase A, zPair F A B := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun A hAn1 => ?_
    have hsub_er : F1 ⊆ F.erase A := by
      intro B hBF1
      refine Finset.mem_erase.mpr ⟨?_, hF1_sub hBF1⟩
      intro hBA; subst hBA
      exact (Finset.mem_filter.mp hAn1).2 (Finset.mem_filter.mp hBF1).2
    have heq_symm : ∑ B ∈ F1, zPair F B A = ∑ B ∈ F1, zPair F A B :=
      Finset.sum_congr rfl fun B _ => zPair_symm F B A
    rw [heq_symm]
    exact Finset.sum_le_sum_of_subset hsub_er
  have hF1_split : (∑ B ∈ F1, ∑ A ∈ F1, zPair F B A) +
      (∑ B ∈ F1, ∑ A ∈ F_not1, zPair F B A) = 8 * F1.card := by
    rw [← Finset.sum_add_distrib]
    have hB_s : ∀ B ∈ F1,
        (∑ A ∈ F1, zPair F B A) + (∑ A ∈ F_not1, zPair F B A) = 8 := by
      intro B hBF1
      rw [Finset.sum_filter_add_sum_filter_not F (fun A => (edgeDeg4 F A).card = 1)]
      exact (hz_sum8 B hBF1).1
    rw [Finset.sum_congr rfl hB_s, sum_const_nat_eq, mul_comm]
  let m1 (w : ℕ) := (F1.filter (w ∈ ·)).card
  have hF1_F1 : (∑ B ∈ F1, ∑ A ∈ F1, zPair F B A) +
      (∑ w ∈ deg4Set F, m1 w * m1 w) = F1.card * F1.card := by
    have hpt_BA : ∀ B ∈ F1, ∀ A ∈ F1,
        zPair F B A + (∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) = 1 := by
      intro B hBF1 A _
      have hB : B ∈ F := hF1_sub hBF1
      have hk1 : (edgeDeg4 F B).card = 1 := (Finset.mem_filter.mp hBF1).2
      obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hk1
      have hw0_mem : w0 ∈ edgeDeg4 F B := by rw [hw0_eq]; simp
      have hw0_V4 : w0 ∈ deg4Set F := by
        rw [← edgeDeg4_eq_filter_deg4Set hB] at hw0_mem
        exact (Finset.mem_filter.mp hw0_mem).1
      rw [zPair_of_k4_eq_one hF h12 hB hw0_eq A]
      have hsum_w : (∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
          if w0 ∈ A then 1 else 0 := by
        rw [← card_filter_eq_sum_ite]
        have hfeq : (deg4Set F).filter (fun w => w ∈ B ∧ w ∈ A) = ({w0} : Finset ℕ).filter (· ∈ A) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxV4, hxB, hxA⟩
            have hxE : x ∈ edgeDeg4 F B := by
              rw [← edgeDeg4_eq_filter_deg4Set hB]; exact Finset.mem_filter.mpr ⟨hxV4, hxB⟩
            rw [hw0_eq] at hxE
            exact ⟨Finset.mem_singleton.mp hxE, hxA⟩
          · rintro ⟨rfl, hxA⟩
            exact ⟨hw0_V4, (Finset.mem_filter.mp hw0_mem).1, hxA⟩
        rw [hfeq]
        by_cases hw0A : w0 ∈ A
        · rw [ite_eq_left hw0A]
          have hs1 : ({w0} : Finset ℕ).filter (· ∈ A) = {w0} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw0A⟩⟩
          rw [hs1]; simp
        · rw [ite_eq_right hw0A]
          have hs0 : ({w0} : Finset ℕ).filter (· ∈ A) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hxA⟩; exact hw0A hxA
          rw [hs0]; simp
      rw [hsum_w]
      by_cases hw0A : w0 ∈ A <;> simp [hw0A]
    have hB_eq : ∀ B ∈ F1,
        (∑ A ∈ F1, zPair F B A) +
          (∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) = F1.card := by
      intro B hBF1
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (hpt_BA B hBF1), sum_const_nat_eq, mul_one]
    have htot_eq : (∑ B ∈ F1, ∑ A ∈ F1, zPair F B A) +
        (∑ B ∈ F1, ∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
        F1.card * F1.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hB_eq, sum_const_nat_eq]
    have hswap_sq : (∑ B ∈ F1, ∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
        ∑ w ∈ deg4Set F, m1 w * m1 w := by
      have h1 : ∀ B ∈ F1,
          (∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
            ∑ w ∈ deg4Set F, ∑ A ∈ F1, if w ∈ B ∧ w ∈ A then 1 else 0 :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h2 : ∀ B ∈ F1,
          (∑ A ∈ F1, if w ∈ B ∧ w ∈ A then 1 else 0) = if w ∈ B then m1 w else 0 := by
        intro B _
        by_cases hwB : w ∈ B
        · rw [ite_eq_left hwB]
          have hs : ∀ A ∈ F1, (if w ∈ B ∧ w ∈ A then 1 else 0) = if w ∈ A then 1 else 0 :=
            fun _ _ => by simp [hwB]
          rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
        · rw [ite_eq_right hwB]; simp [hwB]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, sum_const_nat_eq]
    rw [hswap_sq] at htot_eq
    exact htot_eq
  have hm1_sum : ∑ w ∈ deg4Set F, m1 w = F1.card := by
    have h1 : ∀ w ∈ deg4Set F, m1 w = ∑ A ∈ F1, if w ∈ A then 1 else 0 :=
      fun w _ => card_filter_eq_sum_ite F1 (w ∈ ·)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ A ∈ F1, (∑ w ∈ deg4Set F, if w ∈ A then 1 else 0) = 1 := by
      intro A hAF1
      rw [← card_filter_eq_sum_ite, edgeDeg4_eq_filter_deg4Set (hF1_sub hAF1)]
      exact (Finset.mem_filter.mp hAF1).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_one]
  have hsq_lb : 3 * F1.card ≤ (∑ w ∈ deg4Set F, m1 w * m1 w) + 10 := by
    have hs := Finset.sum_le_sum (s := deg4Set F) (fun w _ => three_mul_le_sq_add_two (m1 w))
    rw [← Finset.mul_sum, hm1_sum, Finset.sum_add_distrib, sum_const_nat_eq, hV4_card] at hs
    exact hs
  have hquad : 19 * F1.card ≤ Zcore + F1.card * F1.card + 10 := by omega
  rcases (by omega : F1.card = 7 ∨ F1.card = 8) with h7 | h8
  · rw [h7] at hquad; omega
  · rw [h8] at hquad; omega

/-- Tightened vertex-degree bounds at `|V(F)| = 19`: `6 ≤ n4 ≤ 9`, `3 ≤ n2 ≤ 6`, and
`4 ≤ n3 ≤ 10`. -/
theorem card_twelve_five_v19_tightened_n4_ge_six {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    6 ≤ n4 ∧ n4 ≤ 9 ∧ 3 ≤ n2 ∧ n2 ≤ 6 ∧ 4 ≤ n3 ∧ n3 ≤ 10 ∧
      n2 + 3 = n4 ∧ n3 + 2 * n4 = 22 := by
  intro V n2 n3 n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have hn4_ge5 : 5 ≤ n4 := card_twelve_five_n4_ge_five hF h12
  have hn4_ne5 : n4 ≠ 5 := card_twelve_five_v19_n4_ne_five hF h12 hv19
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
  dsimp only [V, n2, n3, n4] at hvc hex hd2_part hn4_ge5 hn4_ne5 ⊢
  rw [hv19] at hvc hex
  omega

/-- Dual-star singleton-fiber structure at `|V(F)| = 19, n4 = 9`: for any edge `A0 ∈ F`
containing a unique degree-2 vertex `u0` (`W := A0.erase u0`, `W.card = 4`) and the second edge
`B0 ∈ F.erase A0` containing `u0` (`U := B0.erase u0`, `U.card = 4`), `W` and `B0` are disjoint,
`U` and `A0` are disjoint, every residual edge `C ∈ (F.erase A0).erase B0` meets both `W` and
`U`, and every vertex of `W` (resp. `U`) has at least `2` singleton `W`-fibers (resp. `U`-fibers)
in `(F.erase A0).erase B0`. -/
theorem erdosLovasz_five_deg2_dual_star_singleton_fibers {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    {A0 B0 : Finset ℕ} {u0 : ℕ}
    (hA0 : A0 ∈ F) (hB0 : B0 ∈ F.erase A0)
    (hu0A : u0 ∈ A0) (hu0B : u0 ∈ B0) (hdeg_u0 : (F.filter (u0 ∈ ·)).card = 2) :
    let W := A0.erase u0
    let U := B0.erase u0
    let F_rest := (F.erase A0).erase B0
    Disjoint W B0 ∧ Disjoint U A0 ∧
      (∀ C ∈ F_rest, (C ∩ W).Nonempty ∧ (C ∩ U).Nonempty) ∧
      (∀ w ∈ W, 2 ≤ (F_rest.filter (fun C => C ∩ W = {w})).card) ∧
      (∀ x ∈ U, 2 ≤ (F_rest.filter (fun C => C ∩ U = {x})).card) := by
  intro W U F_rest
  have hB0F : B0 ∈ F := Finset.mem_of_mem_erase hB0
  have hB0_ne_A0 : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
  have hW_card : W.card = 4 := by
    dsimp only [W]; rw [Finset.card_erase_of_mem hu0A, hF.1 A0 hA0]
  have hU_card : U.card = 4 := by
    dsimp only [U]; rw [Finset.card_erase_of_mem hu0B, hF.1 B0 hB0F]
  have hu0_not_rest : ∀ C ∈ F_rest, u0 ∉ C := by
    intro C hC hvC
    have hC_ne_B0 : C ≠ B0 := (Finset.mem_erase.mp hC).1
    have hC_erA : C ∈ F.erase A0 := (Finset.mem_erase.mp hC).2
    have hC_ne_A0 : C ≠ A0 := (Finset.mem_erase.mp hC_erA).1
    have hCF : C ∈ F := (Finset.mem_erase.mp hC_erA).2
    have hsub3 : ({A0, B0, C} : Finset (Finset ℕ)) ⊆ F.filter (u0 ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA0, hu0A⟩
      · exact Finset.mem_filter.mpr ⟨hB0F, hu0B⟩
      · exact Finset.mem_filter.mpr ⟨hCF, hvC⟩
    have hc3 : ({A0, B0, C} : Finset (Finset ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hC_ne_B0.symm]
      simp [hB0_ne_A0.symm, hC_ne_A0.symm]
    have hle := Finset.card_le_card hsub3
    omega
  have hrest_hit : ∀ C ∈ F_rest, (C ∩ W).Nonempty ∧ (C ∩ U).Nonempty := by
    intro C hC
    have hCF : C ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
    have hu0nC : u0 ∉ C := hu0_not_rest C hC
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := hF.2.1 C hCF A0 hA0
      have hyC := (Finset.mem_inter.mp hy).1
      have hyA := (Finset.mem_inter.mp hy).2
      have hy_ne : y ≠ u0 := fun h => hu0nC (h ▸ hyC)
      exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨hy_ne, hyA⟩⟩⟩
    · obtain ⟨y, hy⟩ := hF.2.1 C hCF B0 hB0F
      have hyC := (Finset.mem_inter.mp hy).1
      have hyB := (Finset.mem_inter.mp hy).2
      have hy_ne : y ≠ u0 := fun h => hu0nC (h ▸ hyC)
      exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨hy_ne, hyB⟩⟩⟩
  have hdisj_WB0 : Disjoint W B0 := by
    by_contra hnd
    have hWB : (W ∩ B0).Nonempty := by
      by_contra hemp
      exact hnd (Finset.disjoint_left.mpr fun x hxW hxB => hemp ⟨x, Finset.mem_inter.mpr ⟨hxW, hxB⟩⟩)
    have hHitW : HitsAll W F := by
      intro E hEF
      by_cases hEA : E = A0
      · subst hEA
        obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        exact ⟨w, Finset.mem_inter.mpr ⟨hwW, Finset.erase_subset u0 E hwW⟩⟩
      · by_cases hEB : E = B0
        · subst hEB; exact hWB
        · have hEr : E ∈ F_rest :=
            Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
          obtain ⟨w, hw⟩ := (hrest_hit E hEr).1
          exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩⟩
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHitW
  have hdisj_UA0 : Disjoint U A0 := by
    refine Finset.disjoint_left.mpr fun x hxU hxA => ?_
    have hx_ne : x ≠ u0 := (Finset.mem_erase.mp hxU).1
    have hxB : x ∈ B0 := (Finset.mem_erase.mp hxU).2
    have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hx_ne, hxA⟩
    exact Finset.disjoint_left.mp hdisj_WB0 hxW hxB
  have hfibW : ∀ w ∈ W, 2 ≤ (F_rest.filter (fun C => C ∩ W = {w})).card := by
    intro w hwW
    let Tw := W.erase w
    have hTw_card : Tw.card ≤ 3 := by
      dsimp only [Tw]; rw [Finset.card_erase_of_mem hwW, hW_card]
    have h3 := erdosLovasz_five_triple_avoid_ge_three hF hTw_card
    have hA0_not : A0 ∉ F.filter (fun E => Disjoint Tw E) := by
      intro hmem
      have hd := (Finset.mem_filter.mp hmem).2
      have hTw_pos : 0 < Tw.card := by
        dsimp only [Tw]; rw [Finset.card_erase_of_mem hwW, hW_card]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hTw_pos
      exact Finset.disjoint_left.mp hd hz (Finset.erase_subset u0 A0 (Finset.erase_subset w W hz))
    have hsub_ins : F.filter (fun E => Disjoint Tw E) ⊆
        insert B0 (F_rest.filter (fun C => C ∩ W = {w})) := by
      intro E hE
      have hEF : E ∈ F := (Finset.mem_filter.mp hE).1
      have hdE : Disjoint Tw E := (Finset.mem_filter.mp hE).2
      by_cases hEB : E = B0
      · simp [hEB]
      · have hEA : E ≠ A0 := fun h => hA0_not (h ▸ hE)
        have hEr : E ∈ F_rest := Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEr, ?_⟩)
        obtain ⟨z, hz⟩ := (hrest_hit E hEr).1
        have hzE := (Finset.mem_inter.mp hz).1
        have hzW := (Finset.mem_inter.mp hz).2
        have hzw : z = w := by
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hzW⟩) hzE
        subst hzw
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, hyW⟩
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hyW⟩) hyE
        · rintro rfl; exact ⟨hzE, hzW⟩
    have hle_ins := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le B0 _)
    omega
  have hfibU : ∀ x ∈ U, 2 ≤ (F_rest.filter (fun C => C ∩ U = {x})).card := by
    intro x hxU
    let Tx := U.erase x
    have hTx_card : Tx.card ≤ 3 := by
      dsimp only [Tx]; rw [Finset.card_erase_of_mem hxU, hU_card]
    have h3 := erdosLovasz_five_triple_avoid_ge_three hF hTx_card
    have hB0_not : B0 ∉ F.filter (fun E => Disjoint Tx E) := by
      intro hmem
      have hd := (Finset.mem_filter.mp hmem).2
      have hTx_pos : 0 < Tx.card := by
        dsimp only [Tx]; rw [Finset.card_erase_of_mem hxU, hU_card]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hTx_pos
      exact Finset.disjoint_left.mp hd hz (Finset.erase_subset u0 B0 (Finset.erase_subset x U hz))
    have hsub_ins : F.filter (fun E => Disjoint Tx E) ⊆
        insert A0 (F_rest.filter (fun C => C ∩ U = {x})) := by
      intro E hE
      have hEF : E ∈ F := (Finset.mem_filter.mp hE).1
      have hdE : Disjoint Tx E := (Finset.mem_filter.mp hE).2
      by_cases hEA : E = A0
      · simp [hEA]
      · have hEB : E ≠ B0 := fun h => hB0_not (h ▸ hE)
        have hEr : E ∈ F_rest := Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEr, ?_⟩)
        obtain ⟨z, hz⟩ := (hrest_hit E hEr).2
        have hzE := (Finset.mem_inter.mp hz).1
        have hzU := (Finset.mem_inter.mp hz).2
        have hzx : z = x := by
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hzU⟩) hzE
        subst hzx
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, hyU⟩
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hyU⟩) hyE
        · rintro rfl; exact ⟨hzE, hzU⟩
    have hle_ins := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le A0 _)
    omega
  exact ⟨hdisj_WB0, hdisj_UA0, hrest_hit, hfibW, hfibU⟩


/-- Helper: extract the second incident edge of a degree-2 vertex in `A0`. -/
private lemma exists_second_edge_of_deg2 {F : Finset (Finset ℕ)} {A0 : Finset ℕ} {u0 : ℕ}
    (hA0 : A0 ∈ F) (hu0A : u0 ∈ A0) (hdeg : (F.filter (u0 ∈ ·)).card = 2) :
    ∃ B0 ∈ F.erase A0, u0 ∈ B0 := by
  have hmem : A0 ∈ F.filter (u0 ∈ ·) := Finset.mem_filter.mpr ⟨hA0, hu0A⟩
  have hpos : 0 < ((F.filter (u0 ∈ ·)).erase A0).card := by
    rw [Finset.card_erase_of_mem hmem, hdeg]; omega
  obtain ⟨B0, hB0⟩ := Finset.card_pos.mp hpos
  have hne : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
  have hf := Finset.mem_filter.mp (Finset.mem_erase.mp hB0).2
  exact ⟨B0, Finset.mem_erase.mpr ⟨hne, hf.1⟩, hf.2⟩

theorem erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {A0 C : Finset ℕ} {u0 v : ℕ}
    (hA0 : A0 ∈ F) (hu0A : u0 ∈ A0) (hdeg_u0 : (F.filter (u0 ∈ ·)).card = 2)
    (hvA : v ∈ A0) (hdeg_v : (F.filter (v ∈ ·)).card = 3)
    (hC : C ∈ F.erase A0) (hvC : v ∈ C) :
    A0 ∩ C = {v} := by
  obtain ⟨B0, hB0, hu0B⟩ := exists_second_edge_of_deg2 hA0 hu0A hdeg_u0
  have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hA0 hB0 hu0A hu0B hdeg_u0
  dsimp only at hds
  rcases hds with ⟨hdisj_WB0, _, _, hfibW, _⟩
  have hv_ne_u0 : v ≠ u0 := by intro h; subst h; omega
  have hvW : v ∈ A0.erase u0 := Finset.mem_erase.mpr ⟨hv_ne_u0, hvA⟩
  have hv_not_B0 : v ∉ B0 := Finset.disjoint_left.mp hdisj_WB0 hvW
  have hC_ne_B0 : C ≠ B0 := fun h => hv_not_B0 (h ▸ hvC)
  have hC_ne_A0 : C ≠ A0 := (Finset.mem_erase.mp hC).1
  have hCF : C ∈ F := (Finset.mem_erase.mp hC).2
  have hu0_not_C : u0 ∉ C := by
    intro hu0C
    have hB0_ne_A0 : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
    have hB0F : B0 ∈ F := (Finset.mem_erase.mp hB0).2
    have hsub3 : ({A0, B0, C} : Finset (Finset ℕ)) ⊆ F.filter (u0 ∈ ·) := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA0, hu0A⟩
      · exact Finset.mem_filter.mpr ⟨hB0F, hu0B⟩
      · exact Finset.mem_filter.mpr ⟨hCF, hu0C⟩
    have hc3 : ({A0, B0, C} : Finset (Finset ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hC_ne_B0.symm]
      simp [hB0_ne_A0.symm, hC_ne_A0.symm]
    have hle := Finset.card_le_card hsub3
    omega
  let F_rest := (F.erase A0).erase B0
  let F_sing := F_rest.filter (fun X => X ∩ A0.erase u0 = {v})
  have hge2 : 2 ≤ F_sing.card := hfibW v hvW
  have hsub_fv : F_sing ⊆ (F.filter (v ∈ ·)).erase A0 := by
    intro X hX
    have hXr : X ∈ F_rest := (Finset.mem_filter.mp hX).1
    have hXeq : X ∩ A0.erase u0 = {v} := (Finset.mem_filter.mp hX).2
    have hX_erA : X ∈ F.erase A0 := (Finset.mem_erase.mp hXr).2
    have hvX : v ∈ X := by
      have hmem : v ∈ X ∩ A0.erase u0 := by rw [hXeq]; simp
      exact (Finset.mem_inter.mp hmem).1
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hX_erA).1,
      Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hX_erA).2, hvX⟩⟩
  have hfv_card : ((F.filter (v ∈ ·)).erase A0).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA0, hvA⟩), hdeg_v]
  have heq_sing : F_sing = (F.filter (v ∈ ·)).erase A0 :=
    Finset.eq_of_subset_of_card_le hsub_fv (by omega)
  have hC_in : C ∈ F_sing := by
    rw [heq_sing]
    exact Finset.mem_erase.mpr ⟨hC_ne_A0, Finset.mem_filter.mpr ⟨hCF, hvC⟩⟩
  have hCW : C ∩ A0.erase u0 = {v} := (Finset.mem_filter.mp hC_in).2
  have hAC_eq : A0 ∩ C = C ∩ A0.erase u0 := by
    ext z; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hzA, hzC⟩ => ⟨hzC, fun hzu => hu0_not_C (hzu ▸ hzC), hzA⟩,
      fun ⟨hzC, _, hzA⟩ => ⟨hzA, hzC⟩⟩
  rw [hAC_eq, hCW]

theorem erdosLovasz_five_deg2_edge_deg4_cooccur_le_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    (hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2)
    {x y : ℕ} (hne : x ≠ y)
    (hx4 : (F.filter (x ∈ ·)).card = 4) (hy4 : (F.filter (y ∈ ·)).card = 4) :
    (F.filter (fun E => x ∈ E ∧ y ∈ E)).card ≤ 2 := by
  by_contra hlt
  let S := F.filter (fun E => x ∈ E ∧ y ∈ E)
  have hS3 : 3 ≤ S.card := by dsimp only [S]; omega
  obtain ⟨E1, hE1S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS_er1 : 2 ≤ (S.erase E1).card := by rw [Finset.card_erase_of_mem hE1S]; omega
  obtain ⟨E2, hE2S⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase E1).card)
  have hS_er2 : 1 ≤ ((S.erase E1).erase E2).card := by rw [Finset.card_erase_of_mem hE2S]; omega
  obtain ⟨E3, hE3S⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase E1).erase E2).card)
  have hE1F : E1 ∈ F := (Finset.mem_filter.mp hE1S).1
  have hxE1 : x ∈ E1 := (Finset.mem_filter.mp hE1S).2.1
  have hyE1 : y ∈ E1 := (Finset.mem_filter.mp hE1S).2.2
  have hE2_ne_E1 : E2 ≠ E1 := (Finset.mem_erase.mp hE2S).1
  have hE2_in_S : E2 ∈ S := (Finset.mem_erase.mp hE2S).2
  have hE3_ne_E2 : E3 ≠ E2 := (Finset.mem_erase.mp hE3S).1
  have hE3_er1 : E3 ∈ S.erase E1 := (Finset.mem_erase.mp hE3S).2
  have hE3_ne_E1 : E3 ≠ E1 := (Finset.mem_erase.mp hE3_er1).1
  have hE3_in_S : E3 ∈ S := (Finset.mem_erase.mp hE3_er1).2
  obtain ⟨u1, hu1E1, hdeg_u1⟩ := hall_d2 E1 hE1F
  obtain ⟨B1, hB1, hu1B1⟩ := exists_second_edge_of_deg2 hE1F hu1E1 hdeg_u1
  have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hE1F hB1 hu1E1 hu1B1 hdeg_u1
  dsimp only at hds
  rcases hds with ⟨hdisj_WB1, _, _, hfibW, _⟩
  have hx_ne_u1 : x ≠ u1 := by intro h; subst h; omega
  have hy_ne_u1 : y ≠ u1 := by intro h; subst h; omega
  have hxW1 : x ∈ E1.erase u1 := Finset.mem_erase.mpr ⟨hx_ne_u1, hxE1⟩
  have hyW1 : y ∈ E1.erase u1 := Finset.mem_erase.mpr ⟨hy_ne_u1, hyE1⟩
  let F_rest := (F.erase E1).erase B1
  let F_sing := F_rest.filter (fun C => C ∩ E1.erase u1 = {x})
  have hge2 : 2 ≤ F_sing.card := hfibW x hxW1
  have hE2_not_sing : E2 ∉ F_sing := by
    intro hm
    have heq := (Finset.mem_filter.mp hm).2
    have hy_in : y ∈ E2 ∩ E1.erase u1 :=
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hE2_in_S).2.2, hyW1⟩
    rw [heq] at hy_in
    exact hne (Finset.mem_singleton.mp hy_in).symm
  have hE3_not_sing : E3 ∉ F_sing := by
    intro hm
    have heq := (Finset.mem_filter.mp hm).2
    have hy_in : y ∈ E3 ∩ E1.erase u1 :=
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hE3_in_S).2.2, hyW1⟩
    rw [heq] at hy_in
    exact hne (Finset.mem_singleton.mp hy_in).symm
  have hdisj_pair : Disjoint F_sing ({E2, E3} : Finset (Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro C hC hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hE2_not_sing hC
    · exact hE3_not_sing hC
  have hsub_fx : F_sing ∪ ({E2, E3} : Finset (Finset ℕ)) ⊆ (F.filter (x ∈ ·)).erase E1 := by
    intro C hC
    rcases Finset.mem_union.mp hC with hCs | hCp
    · have hCr : C ∈ F_rest := (Finset.mem_filter.mp hCs).1
      have hCeq : C ∩ E1.erase u1 = {x} := (Finset.mem_filter.mp hCs).2
      have hCer : C ∈ F.erase E1 := (Finset.mem_erase.mp hCr).2
      have hxC : x ∈ C := by
        have hm : x ∈ C ∩ E1.erase u1 := by rw [hCeq]; simp
        exact (Finset.mem_inter.mp hm).1
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hCer).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hCer).2, hxC⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hCp
      rcases hCp with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hE2_ne_E1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE2_in_S).1, (Finset.mem_filter.mp hE2_in_S).2.1⟩⟩
      · exact Finset.mem_erase.mpr ⟨hE3_ne_E1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE3_in_S).1, (Finset.mem_filter.mp hE3_in_S).2.1⟩⟩
  have hfx_card : ((F.filter (x ∈ ·)).erase E1).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hE1F, hxE1⟩), hx4]
  have hunion_card : (F_sing ∪ ({E2, E3} : Finset (Finset ℕ))).card = F_sing.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hE3_ne_E2.symm]
  have hle := Finset.card_le_card hsub_fx
  omega

private lemma card_mul_pred_eq_sum_ite {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card * ((s.filter p).card - 1) =
      ∑ a ∈ s, ∑ b ∈ s.erase a, if p a ∧ p b then 1 else 0 := by
  have h1 : ∀ a ∈ s,
      (∑ b ∈ s.erase a, if p a ∧ p b then 1 else 0) =
        if p a then (s.filter p).card - 1 else 0 := by
    intro a ha
    by_cases hpa : p a
    · rw [ite_eq_left hpa]
      have hs : ∀ b ∈ s.erase a, (if p a ∧ p b then 1 else 0) = if p b then 1 else 0 :=
        fun _ _ => by simp [hpa]
      rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
      have hfeq : (s.erase a).filter p = (s.filter p).erase a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hpa⟩)]
    · rw [ite_eq_right hpa]; simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, sum_const_nat_eq]

private lemma double_count_quadruples (S : Finset ℕ) (G : Finset (Finset ℕ)) :
    (∑ x ∈ S, ∑ y ∈ S.erase x,
        (G.filter (fun A => x ∈ A ∧ y ∈ A)).card *
          ((G.filter (fun A => x ∈ A ∧ y ∈ A)).card - 1)) =
      ∑ A ∈ G, ∑ B ∈ G.erase A,
        (S.filter (fun x => x ∈ A ∧ x ∈ B)).card *
          ((S.filter (fun x => x ∈ A ∧ x ∈ B)).card - 1) := by
  have hL : ∀ x ∈ S, ∀ y ∈ S.erase x,
      (G.filter (fun A => x ∈ A ∧ y ∈ A)).card *
          ((G.filter (fun A => x ∈ A ∧ y ∈ A)).card - 1) =
        ∑ A ∈ G, ∑ B ∈ G.erase A, if (x ∈ A ∧ y ∈ A) ∧ (x ∈ B ∧ y ∈ B) then 1 else 0 :=
    fun x _ y _ => card_mul_pred_eq_sum_ite G (fun A => x ∈ A ∧ y ∈ A)
  have hR : ∀ A ∈ G, ∀ B ∈ G.erase A,
      (S.filter (fun x => x ∈ A ∧ x ∈ B)).card *
          ((S.filter (fun x => x ∈ A ∧ x ∈ B)).card - 1) =
        ∑ x ∈ S, ∑ y ∈ S.erase x, if (x ∈ A ∧ x ∈ B) ∧ (y ∈ A ∧ y ∈ B) then 1 else 0 :=
    fun A _ B _ => card_mul_pred_eq_sum_ite S (fun x => x ∈ A ∧ x ∈ B)
  have hL2 : ∀ x ∈ S,
      (∑ y ∈ S.erase x,
          (G.filter (fun A => x ∈ A ∧ y ∈ A)).card *
            ((G.filter (fun A => x ∈ A ∧ y ∈ A)).card - 1)) =
        ∑ A ∈ G, ∑ B ∈ G.erase A, ∑ y ∈ S.erase x,
          if (x ∈ A ∧ y ∈ A) ∧ (x ∈ B ∧ y ∈ B) then 1 else 0 := by
    intro x hx
    rw [Finset.sum_congr rfl (hL x hx), Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hL2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl (hR A hA)]
  refine Finset.sum_congr rfl fun B _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;>
    simp [hxA, hyA, hxB, hyB]

private lemma sum_cooccur_eq_sum_card_mul_pred (S : Finset ℕ) (G : Finset (Finset ℕ)) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, (G.filter (fun A => x ∈ A ∧ y ∈ A)).card) =
      ∑ A ∈ G, (S.filter (· ∈ A)).card * ((S.filter (· ∈ A)).card - 1) := by
  have h1 : ∀ x ∈ S, ∀ y ∈ S.erase x,
      (G.filter (fun A => x ∈ A ∧ y ∈ A)).card = ∑ A ∈ G, if x ∈ A ∧ y ∈ A then 1 else 0 :=
    fun x _ y _ => card_filter_eq_sum_ite G (fun A => x ∈ A ∧ y ∈ A)
  have h2 : ∀ x ∈ S,
      (∑ y ∈ S.erase x, (G.filter (fun A => x ∈ A ∧ y ∈ A)).card) =
        ∑ A ∈ G, ∑ y ∈ S.erase x, if x ∈ A ∧ y ∈ A then 1 else 0 := by
    intro x hx; rw [Finset.sum_congr rfl (h1 x hx), Finset.sum_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => (card_mul_pred_eq_sum_ite S (· ∈ A)).symm

private lemma sum_inter_card_eq_sum_deg_mul_pred (S : Finset ℕ) (G : Finset (Finset ℕ)) :
    (∑ A ∈ G, ∑ B ∈ G.erase A, (S.filter (fun x => x ∈ A ∧ x ∈ B)).card) =
      ∑ x ∈ S, (G.filter (x ∈ ·)).card * ((G.filter (x ∈ ·)).card - 1) := by
  have h1 : ∀ A ∈ G, ∀ B ∈ G.erase A,
      (S.filter (fun x => x ∈ A ∧ x ∈ B)).card = ∑ x ∈ S, if x ∈ A ∧ x ∈ B then 1 else 0 :=
    fun A _ B _ => card_filter_eq_sum_ite S (fun x => x ∈ A ∧ x ∈ B)
  have h2 : ∀ A ∈ G,
      (∑ B ∈ G.erase A, (S.filter (fun x => x ∈ A ∧ x ∈ B)).card) =
        ∑ x ∈ S, ∑ B ∈ G.erase A, if x ∈ A ∧ x ∈ B then 1 else 0 := by
    intro A hA; rw [Finset.sum_congr rfl (h1 A hA), Finset.sum_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => (card_mul_pred_eq_sum_ite G (x ∈ ·)).symm



private lemma two_mul_add_excess_le_mul_pred (m : ℕ) :
    2 * m + (if 3 ≤ m then 2 else 0) ≤ m * (m - 1) + 2 * (if m = 0 then 0 else 1) := by
  rcases m with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have h0 : k + 1 + 1 + 1 ≠ 0 := by omega
    have h3 : 3 ≤ k + 1 + 1 + 1 := by omega
    rw [ite_eq_left h3, ite_eq_right h0]
    have heq : k + 1 + 1 + 1 = k + 3 := rfl
    have hs3 : k + 3 - 1 = k + 2 := rfl; rw [heq, hs3]
    calc 2 * (k + 3) + 2 = (k + 3) * 2 + 2 := by omega
      _ ≤ (k + 3) * (k + 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (k + 3) (by omega)) 2

private lemma four_mul_add_gap_le_mul_pred_add_six (d : ℕ) :
    4 * d + (if d ≠ 2 ∧ d ≠ 3 then 2 else 0) ≤ d * (d - 1) + 6 := by
  rcases d with _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · simp
  · have hne : k + 1 + 1 + 1 + 1 + 1 ≠ 2 ∧ k + 1 + 1 + 1 + 1 + 1 ≠ 3 := ⟨by omega, by omega⟩
    rw [ite_eq_left hne]
    have hs5 : k + 1 + 1 + 1 + 1 + 1 - 1 = k + 4 := rfl
    have heq5 : k + 1 + 1 + 1 + 1 + 1 = k + 5 := rfl
    rw [hs5, heq5]
    have hm : (k + 5) * 4 ≤ (k + 5) * (k + 4) := Nat.mul_le_mul_left (k + 5) (by omega)
    omega

private lemma two_mul_add_zero_pen_le_of_le_two {m : ℕ} (hm : m ≤ 2) :
    2 * m + (if m = 0 then 2 else 0) ≤ m * (m - 1) + 2 := by
  rcases m with _ | _ | _ | k <;> simp at hm ⊢

private noncomputable def edgesK4Two (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter (fun A => (edgeDeg4 F A).card = 2)

private noncomputable def edgesK4Four (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter (fun A => (edgeDeg4 F A).card = 4)

private noncomputable def interDeg4 (F : Finset (Finset ℕ)) (A B : Finset ℕ) : ℕ :=
  ((deg4Set F).filter (fun x => x ∈ A ∧ x ∈ B)).card

private noncomputable def degInF4 (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  ((edgesK4Four F).filter (x ∈ ·)).card

private noncomputable def x2Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (deg4Set F).filter (fun x => degInF4 F x = 2)

private lemma card_twelve_five_v19_n4_nine_forced_six_six {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) (hn4 : (deg4Set F).card = 9) :
    (edgesK4Two F).card = 6 ∧ (edgesK4Four F).card = 6 ∧
      (∀ A ∈ F, (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 4) ∧
      (∀ A ∈ F, ∀ B ∈ F.erase A, interDeg4 F A B ≤ 2) ∧
      (∑ A ∈ F, ∑ B ∈ F.erase A, interDeg4 F A B * (interDeg4 F A B - 1)) = 24 := by
  let F2 := F.filter (fun A => (edgeDeg4 F A).card = 2)
  let F4 := F.filter (fun A => (edgeDeg4 F A).card = 4)
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
  have hext := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2
  dsimp only at hvc hd2_part hext
  have hvc1 : V.card = V2.card + V3.card + (deg4Set F).card := hvc.1
  have hvc2 : 2 * V2.card + 3 * V3.card + 4 * (deg4Set F).card = 60 := hvc.2.1
  rw [hv19, hn4] at hvc1; rw [hn4] at hvc2
  have hV2_card : V2.card = 6 := by omega
  have hV3_card : V3.card = 4 := by omega
  have hall_k2 : ∀ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 1 := by
    let deg2Edges := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    have hd2_12 : deg2Edges.card = 12 := by
      change (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)).card = 12
      rw [hd2_part]; change 2 * V2.card = 12; omega
    have heq : deg2Edges = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
    intro A hA
    have hm : A ∈ deg2Edges := by rw [heq]; exact hA
    exact (Finset.mem_filter.mp hm).2
  have hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2 := by
    intro E hE
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hall_k2 E hE]; omega)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hall_k4 : ∀ A ∈ F,
      2 ≤ (edgeDeg4 F A).card ∧ (edgeDeg4 F A).card ≤ 4 ∧
        (A.filter (fun v => deg F v = 3)).card ≤ 2 ∧
        (A.filter (fun v => deg F v = 3)).card + (edgeDeg4 F A).card = 4 := by
    intro A hA
    exact hext hn4 A hA
  let c (x y : ℕ) := (F.filter (fun A => x ∈ A ∧ y ∈ A)).card
  let m (A B : Finset ℕ) := ((deg4Set F).filter (fun x => x ∈ A ∧ x ∈ B)).card
  have hQ_eq : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * (c x y - 1)) =
      ∑ A ∈ F, ∑ B ∈ F.erase A, m A B * (m A B - 1) :=
    double_count_quadruples (deg4Set F) F
  have hc_bounds : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x, 1 ≤ c x y ∧ c x y ≤ 2 := by
    intro x hx y hy
    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp hx).2
    have hy4 : deg F y = 4 := (Finset.mem_filter.mp hyV4).2
    obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 hy4
    have hge1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
    have hle2 : c x y ≤ 2 :=
      erdosLovasz_five_deg2_edge_deg4_cooccur_le_two hF hall_d2 hy_ne_x.symm hx4 hy4
    exact ⟨hge1, hle2⟩
  have hsum_k4 : ∑ A ∈ F, (edgeDeg4 F A).card = 36 := by
    rw [sum_edgeDeg4_card_eq, hn4]
  have hF4_eq_F2 : F4.card = F2.card := by
    have hpt : ∀ A ∈ F,
        3 + (if (edgeDeg4 F A).card = 4 then 1 else 0) =
          (edgeDeg4 F A).card + (if (edgeDeg4 F A).card = 2 then 1 else 0) := by
      intro A hA; have hb := hall_k4 A hA; split_ifs <;> omega
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, h12, hsum_k4,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    dsimp only [F2, F4]
    omega
  have hF2_le6 : F2.card ≤ 6 := by
    have hdisj : Disjoint F2 F4 := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
    have hsub : F2 ∪ F4 ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, h12] at hle
    omega
  have hsum_c : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y) = 72 + 2 * F2.card := by
    rw [sum_cooccur_eq_sum_card_mul_pred (deg4Set F) F]
    have hrew : ∀ A ∈ F,
        ((deg4Set F).filter (· ∈ A)).card * (((deg4Set F).filter (· ∈ A)).card - 1) =
          (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
      intro A hA; rw [deg4Set_filter_mem_eq hA]
    rw [Finset.sum_congr rfl hrew]
    have hpt : ∀ A ∈ F,
        (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) + 12 =
          6 * (edgeDeg4 F A).card + 2 * (if (edgeDeg4 F A).card = 2 then 1 else 0) := by
      intro A hA
      have hb := hall_k4 A hA
      rcases (by omega : (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4)
        with hk | hk | hk <;> rw [hk] <;> simp
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, sum_const_nat_eq, h12, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_k4, ← Finset.mul_sum, ← card_filter_eq_sum_ite] at hs
    dsimp only [F2]
    omega
  have hQV : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * (c x y - 1)) = 4 * F2.card := by
    have hpt : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x,
        c x y * (c x y - 1) + 2 = 2 * c x y := by
      intro x hx y hy
      have hb := hc_bounds x hx y hy
      rcases (by omega : c x y = 1 ∨ c x y = 2) with hc | hc <;> rw [hc]
    have h1 : ∀ x ∈ deg4Set F,
        (∑ y ∈ (deg4Set F).erase x, c x y * (c x y - 1)) + 16 =
          2 * ∑ y ∈ (deg4Set F).erase x, c x y := by
      intro x hx
      have hs := Finset.sum_congr rfl (hpt x hx)
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hx, hn4,
        ← Finset.mul_sum] at hs
      omega
    have htot := Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib, sum_const_nat_eq, hn4, ← Finset.mul_sum, hsum_c] at htot
    omega
  have hsum_m : (∑ A ∈ F, ∑ B ∈ F.erase A, m A B) = 108 := by
    rw [sum_inter_card_eq_sum_deg_mul_pred (deg4Set F) F]
    have hv : ∀ x ∈ deg4Set F, (F.filter (x ∈ ·)).card * ((F.filter (x ∈ ·)).card - 1) = 12 := by
      intro x hx; have hd : deg F x = 4 := (Finset.mem_filter.mp hx).2; change deg F x * (deg F x - 1) = 12; rw [hd]
    rw [Finset.sum_congr rfl hv, sum_const_nat_eq, hn4]
  let V23 := V.filter (fun w => deg F w = 2 ∨ deg F w = 3)
  have hsum_v23 : (∑ A ∈ F, ∑ B ∈ F.erase A, (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card) = 36 := by
    rw [sum_inter_card_eq_sum_deg_mul_pred V23 F]
    have hsplit : V23 = V2 ∪ V3 := by
      ext w; simp only [V23, V2, V3, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hw, h⟩ => h.elim (fun h2 => Or.inl ⟨hw, h2⟩) (fun h3 => Or.inr ⟨hw, h3⟩),
        fun h => h.elim (fun ⟨hw, h2⟩ => ⟨hw, Or.inl h2⟩) (fun ⟨hw, h3⟩ => ⟨hw, Or.inr h3⟩)⟩
    have hdisj23 : Disjoint V2 V3 := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
    rw [hsplit, Finset.sum_union hdisj23]
    have hs2 : ∑ w ∈ V2, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 12 := by
      have hw : ∀ w ∈ V2, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 2 := by
        intro w hw; have hd := (Finset.mem_filter.mp hw).2; change deg F w * (deg F w - 1) = 2; rw [hd]
      rw [Finset.sum_congr rfl hw, sum_const_nat_eq, hV2_card]
    have hs3 : ∑ w ∈ V3, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 24 := by
      have hw : ∀ w ∈ V3, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 6 := by
        intro w hw; have hd := (Finset.mem_filter.mp hw).2; change deg F w * (deg F w - 1) = 6; rw [hd]
      rw [Finset.sum_congr rfl hw, sum_const_nat_eq, hV3_card]
    omega
  have hpos_m_le96 : (∑ A ∈ F, ∑ B ∈ F.erase A, if m A B = 0 then 0 else 1) ≤ 96 := by
    have hpt_AB : ∀ A ∈ F, ∀ B ∈ F.erase A,
        (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card + (if m A B = 0 then 0 else 1) ≤ 1 := by
      intro A hA B hB
      by_cases hc0 : (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card = 0
      · rw [hc0]; split_ifs <;> omega
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc0)
        have hw23 := (Finset.mem_filter.mp hw).1
        have hwA := (Finset.mem_filter.mp hw).2.1
        have hwB := (Finset.mem_filter.mp hw).2.2
        have hAB_eq : A ∩ B = {w} := by
          rcases (Finset.mem_filter.mp hw23).2 with hd2 | hd3
          · have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hA hB hwA hwB hd2
            dsimp only at hds
            ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
            refine ⟨fun ⟨hzA, hzB⟩ => ?_, fun hzw => hzw ▸ ⟨hwA, hwB⟩⟩
            by_contra hne
            exact Finset.disjoint_left.mp hds.1 (Finset.mem_erase.mpr ⟨hne, hzA⟩) hzB
          · obtain ⟨u0, hu0A, hdeg_u0⟩ := hall_d2 A hA
            exact erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton hF hA hu0A hdeg_u0 hwA hd3 hB hwB
        have hle1 : (V23.filter (fun z => z ∈ A ∧ z ∈ B)).card ≤ 1 := by
          have hsub1 : V23.filter (fun z => z ∈ A ∧ z ∈ B) ⊆ {w} := by
            intro z hz
            have hzAB : z ∈ A ∩ B := Finset.mem_inter.mpr (Finset.mem_filter.mp hz).2
            rwa [hAB_eq] at hzAB
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hm0 : m A B = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
          have hx4 : deg F x = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr (Finset.mem_filter.mp hx).2
          rw [hAB_eq] at hxAB
          have hxw : x = w := Finset.mem_singleton.mp hxAB
          subst hxw
          rcases (Finset.mem_filter.mp hw23).2 with hd2 | hd3 <;> omega
        rw [ite_eq_left hm0]; omega
    have h1 : ∀ A ∈ F,
        (∑ B ∈ F.erase A, (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card) +
          (∑ B ∈ F.erase A, if m A B = 0 then 0 else 1) ≤ 11 := by
      intro A hA
      have hs := Finset.sum_le_sum (hpt_AB A hA)
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one] at hs
      exact hs
    have htot := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, hsum_v23, sum_const_nat_eq, h12] at htot
    omega
  have hQE_lb : 24 + (∑ A ∈ F, ∑ B ∈ F.erase A, if 3 ≤ m A B then 2 else 0) ≤ 4 * F2.card := by
    have h1 : ∀ A ∈ F,
        2 * (∑ B ∈ F.erase A, m A B) + (∑ B ∈ F.erase A, if 3 ≤ m A B then 2 else 0) ≤
          (∑ B ∈ F.erase A, m A B * (m A B - 1)) +
            2 * (∑ B ∈ F.erase A, if m A B = 0 then 0 else 1) := by
      intro A _
      have hs := Finset.sum_le_sum (s := F.erase A) (fun B _ => two_mul_add_excess_le_mul_pred (m A B))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
      exact hs
    have htot := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_m, ← hQ_eq, hQV] at htot
    omega
  have hF2_eq6 : F2.card = 6 := by omega
  have hF4_eq6 : F4.card = 6 := by omega
  have hsum_ex0 : (∑ A ∈ F, ∑ B ∈ F.erase A, if 3 ≤ m A B then 2 else 0) = 0 := by omega
  have hm_le2 : ∀ A ∈ F, ∀ B ∈ F.erase A, m A B ≤ 2 := by
    intro A hA B hB
    have hA0 : (∑ B' ∈ F.erase A, if 3 ≤ m A B' then 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum_ex0) A hA
    have hB0 : (if 3 ≤ m A B then 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hA0) B hB
    by_contra hgt; rw [ite_eq_left (by omega)] at hB0; omega
  have hF_part : ∀ A ∈ F, (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 4 := by
    have hdisj : Disjoint F2 F4 := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
    have hsub : F2 ∪ F4 ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
    have heq : F2 ∪ F4 = F := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_union_of_disjoint hdisj, hF2_eq6, hF4_eq6, h12])
    intro A hA; rw [← heq] at hA
    rcases Finset.mem_union.mp hA with h2 | h4
    · exact Or.inl (Finset.mem_filter.mp h2).2
    · exact Or.inr (Finset.mem_filter.mp h4).2
  have hQE_24 : (∑ A ∈ F, ∑ B ∈ F.erase A, m A B * (m A B - 1)) = 24 := by
    rw [← hQ_eq, hQV, hF2_eq6]
  exact ⟨hF2_eq6, hF4_eq6, hF_part, hm_le2, hQE_24⟩


private lemma f2_unique_v4_neighbor {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    (hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2)
    (hV3_card : ((F.biUnion id).filter (fun v => deg F v = 3)).card = 4)
    {B B1 B2 : Finset ℕ}
    (hBF : B ∈ F) (hB1F : B1 ∈ F.erase B) (hB2F : B2 ∈ F.erase B)
    (hk3B : (B.filter (fun v => deg F v = 3)).card = 2)
    (hk3B1 : (B1.filter (fun v => deg F v = 3)).card = 2)
    (hk3B2 : (B2.filter (fun v => deg F v = 3)).card = 2)
    (hm1 : 1 ≤ ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ B1)).card)
    (hm2 : 1 ≤ ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ B2)).card) :
    B1 = B2 := by
  let V3 := (F.biUnion id).filter (fun v => deg F v = 3)
  let T3 (E : Finset ℕ) := E.filter (fun v => deg F v = 3)
  have hT3_sub : ∀ E ∈ F, T3 E ⊆ V3 := by
    intro E hE v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E, hE, (Finset.mem_filter.mp hv).1⟩,
      (Finset.mem_filter.mp hv).2⟩
  have hdisj_T3 : ∀ E ∈ F.erase B,
      1 ≤ ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ E)).card → Disjoint (T3 B) (T3 E) := by
    intro E hE hm
    rw [Finset.disjoint_left]
    intro v hvB hvE
    obtain ⟨u0, hu0B, hdeg_u0⟩ := hall_d2 B hBF
    have hBE_eq : B ∩ E = {v} :=
      erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton hF hBF hu0B hdeg_u0
        (Finset.mem_filter.mp hvB).1 (Finset.mem_filter.mp hvB).2 hE (Finset.mem_filter.mp hvE).1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ E)).card)
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hxBE : x ∈ B ∩ E := Finset.mem_inter.mpr (Finset.mem_filter.mp hx).2
    rw [hBE_eq] at hxBE
    have hxv : x = v := Finset.mem_singleton.mp hxBE
    subst hxv
    have hv3 : deg F x = 3 := (Finset.mem_filter.mp hvB).2
    omega
  have hd1 := hdisj_T3 B1 hB1F hm1
  have hd2 := hdisj_T3 B2 hB2F hm2
  have hB1_in_F : B1 ∈ F := (Finset.mem_erase.mp hB1F).2
  have hB2_in_F : B2 ∈ F := (Finset.mem_erase.mp hB2F).2
  have hsdiff_card : (V3 \ T3 B).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hT3_sub B hBF), hV3_card, hk3B]
  have hsub1 : T3 B1 ⊆ V3 \ T3 B := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hT3_sub B1 hB1_in_F hv, Finset.disjoint_right.mp hd1 hv⟩
  have hsub2 : T3 B2 ⊆ V3 \ T3 B := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hT3_sub B2 hB2_in_F hv, Finset.disjoint_right.mp hd2 hv⟩
  have heq1 : T3 B1 = V3 \ T3 B := Finset.eq_of_subset_of_card_le hsub1 (by dsimp only [T3] at hsdiff_card ⊢; omega)
  have heq2 : T3 B2 = V3 \ T3 B := Finset.eq_of_subset_of_card_le hsub2 (by dsimp only [T3] at hsdiff_card ⊢; omega)
  have heq12 : T3 B1 = T3 B2 := heq1.trans heq2.symm
  by_contra hne
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by dsimp only [T3] at hsdiff_card ⊢; omega : 0 < (T3 B1).card)
  have hpos2 : 0 < ((T3 B1).erase v1).card := by
    rw [Finset.card_erase_of_mem hv1]; dsimp only [T3]; omega
  obtain ⟨v2, hv2⟩ := Finset.card_pos.mp hpos2
  have hv2_ne : v2 ≠ v1 := (Finset.mem_erase.mp hv2).1
  have hv2_T1 : v2 ∈ T3 B1 := (Finset.mem_erase.mp hv2).2
  have hv1_T2 : v1 ∈ T3 B2 := heq12 ▸ hv1
  have hv2_T2 : v2 ∈ T3 B2 := heq12 ▸ hv2_T1
  obtain ⟨u1, hu1B1, hdeg_u1⟩ := hall_d2 B1 hB1_in_F
  have hB2_er : B2 ∈ F.erase B1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hB2_in_F⟩
  have hinter_eq : B1 ∩ B2 = {v1} :=
    erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton hF hB1_in_F hu1B1 hdeg_u1
      (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp hv1).2 hB2_er (Finset.mem_filter.mp hv1_T2).1
  have hv2_in : v2 ∈ B1 ∩ B2 :=
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv2_T1).1, (Finset.mem_filter.mp hv2_T2).1⟩
  rw [hinter_eq] at hv2_in
  exact hv2_ne (Finset.mem_singleton.mp hv2_in)

private lemma card_twelve_five_v19_n4_nine_f4_degrees {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) (hn4 : (deg4Set F).card = 9) :
    edgesK4Two F ∪ edgesK4Four F = F ∧ Disjoint (edgesK4Two F) (edgesK4Four F) ∧
      (∀ B ∈ edgesK4Two F, ∀ A ∈ F.erase B, interDeg4 F B A ≤ 1) ∧
      (∀ A ∈ edgesK4Four F, ∀ B ∈ (edgesK4Four F).erase A, 1 ≤ interDeg4 F A B) ∧
      (x2Set F).card = 3 ∧
      ((F.biUnion id).filter (fun v => deg F v = 3)).card = 4 ∧
      (∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2) := by
  obtain ⟨hF2_card, hF4_card, hF_part, hm_le2, hQE_24⟩ :=
    card_twelve_five_v19_n4_nine_forced_six_six hF h12 hv19 hn4
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  let c (x y : ℕ) := (F.filter (fun A => x ∈ A ∧ y ∈ A)).card
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
  have hext := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2
  dsimp only at hvc hd2_part hext
  have hvc1 : V.card = V2.card + V3.card + (deg4Set F).card := hvc.1
  have hvc2 : 2 * V2.card + 3 * V3.card + 4 * (deg4Set F).card = 60 := hvc.2.1
  rw [hv19, hn4] at hvc1; rw [hn4] at hvc2
  have hV2_card : V2.card = 6 := by omega
  have hV3_card : V3.card = 4 := by omega
  have hall_k2 : ∀ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 1 := by
    let deg2Edges := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    have hd2_12 : deg2Edges.card = 12 := by
      change (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)).card = 12
      rw [hd2_part]; change 2 * V2.card = 12; omega
    have heq : deg2Edges = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
    intro A hA; have hmA : A ∈ deg2Edges := by rw [heq]; exact hA
    exact (Finset.mem_filter.mp hmA).2
  have hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2 := by
    intro E hE
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hall_k2 E hE]; omega)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hm_symm : ∀ A B, (interDeg4 F) A B = (interDeg4 F) B A := by
    intro A B; unfold interDeg4
    refine congrArg Finset.card (Finset.filter_congr fun x _ => and_comm)
  have hF_union : (edgesK4Two F) ∪ (edgesK4Four F) = F := by
    have hdisj : Disjoint (edgesK4Two F) (edgesK4Four F) := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)) ?_
    rw [Finset.card_union_of_disjoint hdisj]; rw [hF2_card, hF4_card, h12]
  have hF24_disj : Disjoint (edgesK4Two F) (edgesK4Four F) := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
  -- Step 1: Every B in (edgesK4Two F) has (interDeg4 F) B A <= 1 for all A in F.erase B
  have hm_F2_le1 : ∀ B ∈ (edgesK4Two F), ∀ A ∈ F.erase B, (interDeg4 F) B A ≤ 1 := by
    intro B hBF2
    have hBF : B ∈ F := (Finset.mem_filter.mp hBF2).1
    have hk4B : (edgeDeg4 F B).card = 2 := (Finset.mem_filter.mp hBF2).2
    have hk3B : (B.filter (fun v => deg F v = 3)).card = 2 := by
      have hb : (B.filter (fun v => deg F v = 3)).card + (edgeDeg4 F B).card = 4 := (hext hn4 B hBF).2.2.2; omega
    have hk2B : (B.filter (fun v => deg F v = 2)).card = 1 := hall_k2 B hBF
    have hsum_mB : (∑ A ∈ F.erase B, (interDeg4 F) B A) = 6 := by
      have h1 : ∀ A ∈ F.erase B, (interDeg4 F) B A = ∑ x ∈ edgeDeg4 F B, if x ∈ A then 1 else 0 := by
        intro A _
        rw [← card_filter_eq_sum_ite]
        refine congrArg Finset.card ?_
        ext x; simp only [Finset.mem_filter, edgeDeg4, deg4Set, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨_, hd4⟩, hxB, hxA⟩ => ⟨⟨hxB, hd4⟩, hxA⟩,
          fun ⟨⟨hxB, hd4⟩, hxA⟩ => ⟨⟨⟨B, hBF, hxB⟩, hd4⟩, hxB, hxA⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ x ∈ edgeDeg4 F B, (∑ A ∈ F.erase B, if x ∈ A then 1 else 0) = 3 := by
        intro x hx
        rw [← card_filter_eq_sum_ite]
        have hfeq : (F.erase B).filter (x ∈ ·) = (F.filter (x ∈ ·)).erase B := by
          ext A; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBF, (Finset.mem_filter.mp hx).1⟩)]
        have hd4 : deg F x = 4 := (Finset.mem_filter.mp hx).2
        change deg F x - 1 = 3; omega
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, hk4B]
    let LB := B.filter (fun w => deg F w = 2 ∨ deg F w = 3)
    have hB_eq_union : LB ∪ edgeDeg4 F B = B := by
      have hd : Disjoint LB (edgeDeg4 F B) := Finset.disjoint_filter.mpr fun _ _ h23 h4 => by omega
      have hsub : LB ∪ edgeDeg4 F B ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ B) (Finset.filter_subset _ B)
      have hLB_eq : LB = B.filter (fun w => deg F w = 2) ∪ B.filter (fun w => deg F w = 3) := by
        ext w; simp only [LB, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hw, h⟩ => h.elim (fun h2 => Or.inl ⟨hw, h2⟩) (fun h3 => Or.inr ⟨hw, h3⟩),
          fun h => h.elim (fun ⟨hw, h2⟩ => ⟨hw, Or.inl h2⟩) (fun ⟨hw, h3⟩ => ⟨hw, Or.inr h3⟩)⟩
      have hd23 : Disjoint (B.filter (fun w => deg F w = 2)) (B.filter (fun w => deg F w = 3)) :=
        Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
      have hLB_card : LB.card = 3 := by rw [hLB_eq, Finset.card_union_of_disjoint hd23, hk2B, hk3B]
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_union_of_disjoint hd, hLB_card, hk4B, hF.1 B hBF]
    have hsum_LB : (∑ A ∈ F.erase B, (LB.filter (· ∈ A)).card) = 5 := by
      have h1 : ∀ A ∈ F.erase B, (LB.filter (· ∈ A)).card = ∑ w ∈ LB, if w ∈ A then 1 else 0 :=
        fun A _ => card_filter_eq_sum_ite LB (· ∈ A)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hLB_eq : LB = B.filter (fun w => deg F w = 2) ∪ B.filter (fun w => deg F w = 3) := by
        ext w; simp only [LB, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hw, h⟩ => h.elim (fun h2 => Or.inl ⟨hw, h2⟩) (fun h3 => Or.inr ⟨hw, h3⟩),
          fun h => h.elim (fun ⟨hw, h2⟩ => ⟨hw, Or.inl h2⟩) (fun ⟨hw, h3⟩ => ⟨hw, Or.inr h3⟩)⟩
      have hd23 : Disjoint (B.filter (fun w => deg F w = 2)) (B.filter (fun w => deg F w = 3)) :=
        Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
      rw [hLB_eq, Finset.sum_union hd23]
      have hw_er : ∀ w ∈ B, (∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = deg F w - 1 := by
        intro w hwB
        rw [← card_filter_eq_sum_ite]
        have hfeq : (F.erase B).filter (w ∈ ·) = (F.filter (w ∈ ·)).erase B := by
          ext A; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBF, hwB⟩)]; rfl
      have hs2 : (∑ w ∈ B.filter (fun w => deg F w = 2), ∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 1 := by
        have hpt : ∀ w ∈ B.filter (fun w => deg F w = 2), (∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 1 := by
          intro w hw; rw [hw_er w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hpt, sum_const_nat_eq, hk2B]
      have hs3 : (∑ w ∈ B.filter (fun w => deg F w = 3), ∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 4 := by
        have hpt : ∀ w ∈ B.filter (fun w => deg F w = 3), (∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 2 := by
          intro w hw; rw [hw_er w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hpt, sum_const_nat_eq, hk3B]
      omega
    have hpt_mB : ∀ A ∈ F.erase B, 1 + (if 2 ≤ (interDeg4 F) B A then 1 else 0) ≤ (interDeg4 F) B A + (LB.filter (· ∈ A)).card := by
      intro A hA
      by_cases hm0 : (interDeg4 F) B A = 0
      · rw [hm0]
        obtain ⟨w, hwBA⟩ := hF.2.1 B hBF A (Finset.mem_erase.mp hA).2
        have hwB := (Finset.mem_inter.mp hwBA).1
        have hwA := (Finset.mem_inter.mp hwBA).2
        rw [← hB_eq_union] at hwB
        rcases Finset.mem_union.mp hwB with hwLB | hw4
        · have hpos : 1 ≤ (LB.filter (· ∈ A)).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwLB, hwA⟩⟩
          have h20 : ¬(2 ≤ 0) := by omega
          rw [ite_eq_right h20]; omega
        · exfalso
          have hpos : 1 ≤ (interDeg4 F) B A := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hBF, (Finset.mem_filter.mp hw4).1⟩,
              (Finset.mem_filter.mp hw4).2⟩, (Finset.mem_filter.mp hw4).1, hwA⟩⟩
          omega
      · split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := F.erase B) hpt_mB
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq,
      Finset.card_erase_of_mem hBF, h12, mul_one, hsum_mB, hsum_LB] at hs
    have hzero : (∑ A ∈ F.erase B, if 2 ≤ (interDeg4 F) B A then 1 else 0) = 0 := by omega
    intro A hA
    have hA0 := (Finset.sum_eq_zero_iff.mp hzero) A hA
    by_contra hgt; rw [ite_eq_left (by omega)] at hA0; omega
  -- Step 2: Restrict Q = 24 to (edgesK4Four F) x (edgesK4Four F)
  have hQ_F4 : 24 ≤ ∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) := by
    have houter : ∀ A ∈ F,
        (∑ B ∈ F.erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) ≤
          if A ∈ (edgesK4Four F) then ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) else 0 := by
      intro A hAF
      by_cases hAF4 : A ∈ (edgesK4Four F)
      · rw [ite_eq_left hAF4]
        have hinner : ∀ B ∈ F.erase A,
            (interDeg4 F) A B * ((interDeg4 F) A B - 1) ≤ if B ∈ (edgesK4Four F).erase A then (interDeg4 F) A B * ((interDeg4 F) A B - 1) else 0 := by
          intro B hB
          by_cases hBF4 : B ∈ (edgesK4Four F).erase A
          · rw [ite_eq_left hBF4]
          · rw [ite_eq_right hBF4]
            have hB_ne_A : B ≠ A := (Finset.mem_erase.mp hB).1
            have hBF : B ∈ F := (Finset.mem_erase.mp hB).2
            have hnot4 : B ∉ (edgesK4Four F) := fun h => hBF4 (Finset.mem_erase.mpr ⟨hB_ne_A, h⟩)
            have hBF2 : B ∈ (edgesK4Two F) := by
              rw [← hF_union] at hBF
              rcases Finset.mem_union.mp hBF with h2 | h4
              · exact h2
              · exact False.elim (hnot4 h4)
            have hA_er_B : A ∈ F.erase B := Finset.mem_erase.mpr ⟨hB_ne_A.symm, hAF⟩
            have hle1 : (interDeg4 F) A B ≤ 1 := by rw [hm_symm A B]; exact hm_F2_le1 B hBF2 A hA_er_B
            rcases (by omega : (interDeg4 F) A B = 0 ∨ (interDeg4 F) A B = 1) with hm0 | hm1
            · rw [hm0]
            · rw [hm1]
        have hs := Finset.sum_le_sum (s := F.erase A) hinner
        rw [← Finset.sum_filter] at hs
        have hfeq : (F.erase A).filter (· ∈ (edgesK4Four F).erase A) = (edgesK4Four F).erase A := by
          ext B; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨_, h⟩ => h, fun ⟨hne, h4⟩ => ⟨⟨hne, (Finset.mem_filter.mp h4).1⟩, hne, h4⟩⟩
        rwa [hfeq] at hs
      · rw [ite_eq_right hAF4]
        have hAF2 : A ∈ (edgesK4Two F) := by
          rw [← hF_union] at hAF
          rcases Finset.mem_union.mp hAF with h2 | h4
          · exact h2
          · exact False.elim (hAF4 h4)
        have h0 : ∀ B ∈ F.erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) = 0 := by
          intro B hB
          have hle1 := hm_F2_le1 A hAF2 B hB
          rcases (by omega : (interDeg4 F) A B = 0 ∨ (interDeg4 F) A B = 1) with hm0 | hm1
          · rw [hm0]
          · rw [hm1]
        rw [Finset.sum_congr rfl h0, sum_const_nat_eq, mul_zero]
    have hs := Finset.sum_le_sum (s := F) houter
    rw [← Finset.sum_filter] at hs
    have hfeq : F.filter (· ∈ (edgesK4Four F)) = (edgesK4Four F) := by
      ext A; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfeq] at hs
    omega
  -- Also upper bound sum over (edgesK4Four F) <= Q_E = 24
  have hQ_F4_le24 : (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) ≤ 24 := by
    have h1 : ∀ A ∈ (edgesK4Four F),
        (∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) ≤ ∑ B ∈ F.erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) := by
      intro A _
      refine Finset.sum_le_sum_of_subset fun B hB => ?_
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hB).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hB).2).1⟩
    have hs := (Finset.sum_le_sum (s := (edgesK4Four F)) h1).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ F))
    omega
  have hsum_d4 : (∑ x ∈ deg4Set F, (degInF4 F) x) = 24 := by
    have h1 : ∀ x ∈ deg4Set F, (degInF4 F) x = ∑ A ∈ (edgesK4Four F), if x ∈ A then 1 else 0 :=
      fun x _ => card_filter_eq_sum_ite (edgesK4Four F) (x ∈ ·)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ A ∈ (edgesK4Four F), (∑ x ∈ deg4Set F, if x ∈ A then 1 else 0) = 4 := by
      intro A hAF4
      rw [← card_filter_eq_sum_ite, deg4Set_filter_mem_eq (Finset.mem_filter.mp hAF4).1]
      exact (Finset.mem_filter.mp hAF4).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq]; omega
  have hsum_mF4_lb : 42 + (∑ x ∈ deg4Set F, if (degInF4 F) x ≠ 2 ∧ (degInF4 F) x ≠ 3 then 2 else 0) ≤
      ∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B := by
    have heq_m : ∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B = ∑ x ∈ deg4Set F, (degInF4 F) x * ((degInF4 F) x - 1) :=
      sum_inter_card_eq_sum_deg_mul_pred (deg4Set F) (edgesK4Four F)
    rw [heq_m]
    have hs := Finset.sum_le_sum (s := deg4Set F) (fun x _ => four_mul_add_gap_le_mul_pred_add_six ((degInF4 F) x))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d4,
      sum_const_nat_eq, hn4] at hs
    omega
  have hsum_mF4_ub : 2 * (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B) +
      (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, if (interDeg4 F) A B = 0 then 2 else 0) ≤ 84 := by
    have h1 : ∀ A ∈ (edgesK4Four F),
        2 * (∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B) + (∑ B ∈ (edgesK4Four F).erase A, if (interDeg4 F) A B = 0 then 2 else 0) ≤
          (∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) + 10 := by
      intro A hAF4
      have hpt : ∀ B ∈ (edgesK4Four F).erase A,
          2 * (interDeg4 F) A B + (if (interDeg4 F) A B = 0 then 2 else 0) ≤ (interDeg4 F) A B * ((interDeg4 F) A B - 1) + 2 := by
        intro B hB
        have hAF : A ∈ F := (Finset.mem_filter.mp hAF4).1
        have hBer : B ∈ F.erase A := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hB).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hB).2).1⟩
        exact two_mul_add_zero_pen_le_of_le_two (hm_le2 A hAF B hBer)
      have hs := Finset.sum_le_sum (s := (edgesK4Four F).erase A) hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const_nat_eq,
        Finset.card_erase_of_mem hAF4] at hs
      omega
    have htot := Finset.sum_le_sum (s := (edgesK4Four F)) h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const_nat_eq] at htot
    omega
  have hmF4_ge1 : ∀ A ∈ (edgesK4Four F), ∀ B ∈ (edgesK4Four F).erase A, 1 ≤ (interDeg4 F) A B := by
    have hz : (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, if (interDeg4 F) A B = 0 then 2 else 0) = 0 := by omega
    intro A hA B hB
    have hA0 := (Finset.sum_eq_zero_iff.mp hz) A hA
    have hB0 := (Finset.sum_eq_zero_iff.mp hA0) B hB
    by_contra hlt; rw [ite_eq_left (by omega)] at hB0; omega
  have hd4_23 : ∀ x ∈ deg4Set F, (degInF4 F) x = 2 ∨ (degInF4 F) x = 3 := by
    have hz : (∑ x ∈ deg4Set F, if (degInF4 F) x ≠ 2 ∧ (degInF4 F) x ≠ 3 then 2 else 0) = 0 := by omega
    intro x hx
    have hx0 := (Finset.sum_eq_zero_iff.mp hz) x hx
    by_cases h2 : (degInF4 F) x = 2
    · exact Or.inl h2
    · by_cases h3 : (degInF4 F) x = 3
      · exact Or.inr h3
      · rw [ite_eq_left ⟨h2, h3⟩] at hx0; omega
  have hX2_card : (x2Set F).card = 3 := by
    have hpt : ∀ x ∈ deg4Set F, (degInF4 F) x + (if (degInF4 F) x = 2 then 1 else 0) = 3 := by
      intro x hx; rcases hd4_23 x hx with h2 | h3
      · simp [h2]
      · simp [h3]
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, hsum_d4, ← card_filter_eq_sum_ite, sum_const_nat_eq, hn4] at hs
    change 24 + (x2Set F).card = 9 * 3 at hs; omega
  exact ⟨hF_union, hF24_disj, hm_F2_le1, hmF4_ge1, hX2_card, hV3_card, hall_d2⟩

theorem card_twelve_five_v19_n4_ne_nine {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≠ 9 := by
  intro hn4_raw
  have hn4 : (deg4Set F).card = 9 := hn4_raw
  have hext := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2
  have hf4d := card_twelve_five_v19_n4_nine_f4_degrees hF h12 hv19 hn4
  rcases hf4d with ⟨hF_union, hF24_disj, hm_F2_le1, hmF4_ge1, hX2_card, hV3_card, hall_d2⟩
  let c (x y : ℕ) := (F.filter (fun A => x ∈ A ∧ y ∈ A)).card
  have hm_symm : ∀ A B, (interDeg4 F) A B = (interDeg4 F) B A := by
    intro A B; unfold interDeg4
    refine congrArg Finset.card (Finset.filter_congr fun x _ => and_comm)
  -- Step 3: Pick x1 != x2 in (x2Set F), derive 4 + 6 <= 9 contradiction
  have hc_X2_eq1 : ∀ x ∈ (x2Set F), ∀ y ∈ (deg4Set F).erase x, c x y = 1 := by
    intro x hxX2
    have hxV4 : x ∈ deg4Set F := (Finset.mem_filter.mp hxX2).1
    have hd4x : (degInF4 F) x = 2 := (Finset.mem_filter.mp hxX2).2
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp hxV4).2
    have hd2x : ((edgesK4Two F).filter (x ∈ ·)).card = 2 := by
      have hsplit : (F.filter (x ∈ ·)) = (edgesK4Two F).filter (x ∈ ·) ∪ (edgesK4Four F).filter (x ∈ ·) := by
        ext A; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hAF, hxA⟩
          rw [← hF_union] at hAF
          rcases Finset.mem_union.mp hAF with h2 | h4
          · exact Or.inl ⟨h2, hxA⟩
          · exact Or.inr ⟨h4, hxA⟩
        · rintro (⟨h2, hxA⟩ | ⟨h4, hxA⟩)
          · exact ⟨(Finset.mem_filter.mp h2).1, hxA⟩
          · exact ⟨(Finset.mem_filter.mp h4).1, hxA⟩
      have hd : Disjoint ((edgesK4Two F).filter (x ∈ ·)) ((edgesK4Four F).filter (x ∈ ·)) :=
        Finset.disjoint_left.mpr fun A h2 h4 =>
          Finset.disjoint_left.mp hF24_disj (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h4).1
      have hc4 : (F.filter (x ∈ ·)).card = 4 := hx4
      rw [hsplit, Finset.card_union_of_disjoint hd] at hc4
      change ((edgesK4Four F).filter (x ∈ ·)).card = 2 at hd4x; omega
    have hsum_cx : (∑ y ∈ (deg4Set F).erase x, c x y) = 8 := by
      have h1 : ∀ y ∈ (deg4Set F).erase x, c x y = ∑ A ∈ F, if x ∈ A ∧ y ∈ A then 1 else 0 :=
        fun y _ => card_filter_eq_sum_ite F (fun A => x ∈ A ∧ y ∈ A)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ A ∈ F,
          (∑ y ∈ (deg4Set F).erase x, if x ∈ A ∧ y ∈ A then 1 else 0) =
            if x ∈ A then (edgeDeg4 F A).card - 1 else 0 := by
        intro A hA
        by_cases hxA : x ∈ A
        · rw [ite_eq_left hxA]
          have hs : ∀ y ∈ (deg4Set F).erase x, (if x ∈ A ∧ y ∈ A then 1 else 0) = if y ∈ A then 1 else 0 :=
            fun _ _ => by simp [hxA]
          rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
          have hfeq : ((deg4Set F).erase x).filter (· ∈ A) = (edgeDeg4 F A).erase x := by
            rw [← deg4Set_filter_mem_eq hA]
            ext y; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          have hxe4 : x ∈ edgeDeg4 F A := Finset.mem_filter.mpr ⟨hxA, hx4⟩
          rw [hfeq, Finset.card_erase_of_mem hxe4]
        · rw [ite_eq_right hxA]; simp [hxA]
      rw [Finset.sum_congr rfl h2]
      have hsplit_F : (∑ A ∈ (edgesK4Two F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) +
            (∑ A ∈ (edgesK4Four F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) =
          (∑ A ∈ F, if x ∈ A then (edgeDeg4 F A).card - 1 else 0) := by
        rw [← Finset.sum_union hF24_disj, hF_union]
      rw [← hsplit_F]
      have hsF2 : (∑ A ∈ (edgesK4Two F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = 2 := by
        have hp : ∀ A ∈ (edgesK4Two F), (if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = if x ∈ A then 1 else 0 := by
          intro A hA; rw [(Finset.mem_filter.mp hA).2]
        rw [Finset.sum_congr rfl hp, ← card_filter_eq_sum_ite, hd2x]
      have hsF4 : (∑ A ∈ (edgesK4Four F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = 6 := by
        have hp : ∀ A ∈ (edgesK4Four F), (if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = if x ∈ A then 3 else 0 := by
          intro A hA; rw [(Finset.mem_filter.mp hA).2]
        rw [Finset.sum_congr rfl hp, ← Finset.sum_filter, sum_const_nat_eq]; change ((edgesK4Four F).filter (x ∈ ·)).card = 2 at hd4x; rw [hd4x]
      omega
    have hpt : ∀ y ∈ (deg4Set F).erase x, 1 + (if 2 ≤ c x y then 1 else 0) ≤ c x y := by
      intro y hy
      have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
      obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 (Finset.mem_filter.mp hyV4).2
      have hge1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := (deg4Set F).erase x) hpt
    rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hxV4, hn4, mul_one, hsum_cx] at hs
    have hz : (∑ y ∈ (deg4Set F).erase x, if 2 ≤ c x y then 1 else 0) = 0 := by omega
    intro y hy
    have hy0 := (Finset.sum_eq_zero_iff.mp hz) y hy
    have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
    obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 (Finset.mem_filter.mp hyV4).2
    have hge1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
    by_cases h2 : 2 ≤ c x y
    · rw [ite_eq_left h2] at hy0; omega
    · omega
  have hd2_X2 : ∀ x ∈ (x2Set F), ((edgesK4Two F).filter (x ∈ ·)).card = 2 := by
    intro x hxX2
    have hxV4 : x ∈ deg4Set F := (Finset.mem_filter.mp hxX2).1
    have hd4x : (degInF4 F) x = 2 := (Finset.mem_filter.mp hxX2).2
    have hx4 : (F.filter (x ∈ ·)).card = 4 := (Finset.mem_filter.mp hxV4).2
    have hsplit : (F.filter (x ∈ ·)) = (edgesK4Two F).filter (x ∈ ·) ∪ (edgesK4Four F).filter (x ∈ ·) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hAF, hxA⟩; rw [← hF_union] at hAF
        exact (Finset.mem_union.mp hAF).elim (fun h2 => Or.inl ⟨h2, hxA⟩) (fun h4 => Or.inr ⟨h4, hxA⟩)
      · rintro (⟨h2, hxA⟩ | ⟨h4, hxA⟩)
        · exact ⟨(Finset.mem_filter.mp h2).1, hxA⟩
        · exact ⟨(Finset.mem_filter.mp h4).1, hxA⟩
    have hd : Disjoint ((edgesK4Two F).filter (x ∈ ·)) ((edgesK4Four F).filter (x ∈ ·)) :=
      Finset.disjoint_left.mpr fun A h2 h4 =>
        Finset.disjoint_left.mp hF24_disj (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h4).1
    rw [hsplit, Finset.card_union_of_disjoint hd] at hx4
    change ((edgesK4Four F).filter (x ∈ ·)).card = 2 at hd4x; omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (x2Set F).card)
  obtain ⟨x2, hx2_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((x2Set F).erase x1).card)
  have hx2_ne_x1 : x2 ≠ x1 := (Finset.mem_erase.mp hx2_er).1
  have hx2 : x2 ∈ (x2Set F) := (Finset.mem_erase.mp hx2_er).2
  have hx1V4 : x1 ∈ deg4Set F := (Finset.mem_filter.mp hx1).1
  have hx2V4 : x2 ∈ deg4Set F := (Finset.mem_filter.mp hx2).1
  -- Helper: any x in (x2Set F) has two (edgesK4Two F)-edges B_a != B_b, and EVERY C in (edgesK4Two F) \ {B_a, B_b} has (interDeg4 F) B_a C = 0 and (interDeg4 F) B_b C = 0
  have hX2_F2_pair : ∀ x ∈ (x2Set F), ∃ Ba ∈ (edgesK4Two F), ∃ Bb ∈ (edgesK4Two F), Ba ≠ Bb ∧
      (edgesK4Two F).filter (x ∈ ·) = {Ba, Bb} ∧
      (∀ C ∈ (edgesK4Two F), C ≠ Ba → C ≠ Bb → (interDeg4 F) Ba C = 0 ∧ (interDeg4 F) Bb C = 0) := by
    intro x hx
    have hxV4 : x ∈ deg4Set F := (Finset.mem_filter.mp hx).1
    have hc2 := hd2_X2 x hx
    obtain ⟨Ba, hBa⟩ := Finset.card_pos.mp (by omega : 0 < ((edgesK4Two F).filter (x ∈ ·)).card)
    obtain ⟨Bb, hBb_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hBa]; omega : 0 < (((edgesK4Two F).filter (x ∈ ·)).erase Ba).card)
    have hBb_ne : Bb ≠ Ba := (Finset.mem_erase.mp hBb_er).1
    have hBb : Bb ∈ (edgesK4Two F).filter (x ∈ ·) := (Finset.mem_erase.mp hBb_er).2
    have hsub_pair : ({Ba, Bb} : Finset (Finset ℕ)) ⊆ (edgesK4Two F).filter (x ∈ ·) := by
      intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl <;> assumption
    have heq_pair : ({Ba, Bb} : Finset (Finset ℕ)) = (edgesK4Two F).filter (x ∈ ·) :=
      Finset.eq_of_subset_of_card_le hsub_pair (by rw [Finset.card_pair hBb_ne.symm]; omega)
    have hBaF2 : Ba ∈ (edgesK4Two F) := (Finset.mem_filter.mp hBa).1
    have hBbF2 : Bb ∈ (edgesK4Two F) := (Finset.mem_filter.mp hBb).1
    have hxBa : x ∈ Ba := (Finset.mem_filter.mp hBa).2
    have hxBb : x ∈ Bb := (Finset.mem_filter.mp hBb).2
    have hm_ab : 1 ≤ (interDeg4 F) Ba Bb := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxV4, hxBa, hxBb⟩⟩
    have hm_ba : 1 ≤ (interDeg4 F) Bb Ba := by rw [hm_symm]; exact hm_ab
    have hk3_of_F2 : ∀ Y ∈ (edgesK4Two F), (Y.filter (fun v => deg F v = 3)).card = 2 := by
      intro Y hY
      have hb : (Y.filter (fun v => deg F v = 3)).card + (edgeDeg4 F Y).card = 4 := (hext hn4 Y (Finset.mem_filter.mp hY).1).2.2.2
      have hk4Y : (edgeDeg4 F Y).card = 2 := (Finset.mem_filter.mp hY).2; omega
    refine ⟨Ba, hBaF2, Bb, hBbF2, hBb_ne.symm, heq_pair.symm, fun C hCF2 hC_ne_a hC_ne_b => ⟨?_, ?_⟩⟩
    · by_contra hpos
      have hge1_bC : 1 ≤ ((deg4Set F).filter (fun x => x ∈ Ba ∧ x ∈ C)).card := by change 1 ≤ (interDeg4 F) Ba C; omega
      have heq_bC := f2_unique_v4_neighbor hF hall_d2 hV3_card
        (Finset.mem_filter.mp hBaF2).1
        (Finset.mem_erase.mpr ⟨hBb_ne, (Finset.mem_filter.mp hBbF2).1⟩)
        (Finset.mem_erase.mpr ⟨hC_ne_a, (Finset.mem_filter.mp hCF2).1⟩)
        (hk3_of_F2 Ba hBaF2) (hk3_of_F2 Bb hBbF2) (hk3_of_F2 C hCF2)
        hm_ab hge1_bC
      exact hC_ne_b heq_bC.symm
    · by_contra hpos
      have hge1_aC : 1 ≤ ((deg4Set F).filter (fun x => x ∈ Bb ∧ x ∈ C)).card := by change 1 ≤ (interDeg4 F) Bb C; omega
      have heq_aC := f2_unique_v4_neighbor hF hall_d2 hV3_card
        (Finset.mem_filter.mp hBbF2).1
        (Finset.mem_erase.mpr ⟨hBb_ne.symm, (Finset.mem_filter.mp hBaF2).1⟩)
        (Finset.mem_erase.mpr ⟨hC_ne_b, (Finset.mem_filter.mp hCF2).1⟩)
        (hk3_of_F2 Bb hBbF2) (hk3_of_F2 Ba hBaF2) (hk3_of_F2 C hCF2)
        hm_ba hge1_aC
      exact hC_ne_a heq_aC.symm
  obtain ⟨B1a, hB1aF2, B1b, hB1bF2, hB1_ne, hF2_x1, hB1_zero⟩ := hX2_F2_pair x1 hx1
  obtain ⟨B2a, hB2aF2, B2b, hB2bF2, hB2_ne, hF2_x2, hB2_zero⟩ := hX2_F2_pair x2 hx2
  -- Show {B1a, B1b} and {B2a, B2b} are disjoint!
  have hdisj_12 : Disjoint ({B1a, B1b} : Finset (Finset ℕ)) ({B2a, B2b} : Finset (Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rw [← hF2_x1] at hB1; rw [← hF2_x2] at hB2
    have hBF2 : B ∈ (edgesK4Two F) := (Finset.mem_filter.mp hB1).1
    have hBF : B ∈ F := (Finset.mem_filter.mp hBF2).1
    have hx1B : x1 ∈ B := (Finset.mem_filter.mp hB1).2
    have hx2B : x2 ∈ B := (Finset.mem_filter.mp hB2).2
    -- Pick the other edge B1' of x1 and B2' of x2 in (edgesK4Two F) \ {B}:
    have hpos1 : 0 < (((edgesK4Two F).filter (x1 ∈ ·)).erase B).card := by
      rw [Finset.card_erase_of_mem hB1, hd2_X2 x1 hx1]; omega
    have hpos2 : 0 < (((edgesK4Two F).filter (x2 ∈ ·)).erase B).card := by
      rw [Finset.card_erase_of_mem hB2, hd2_X2 x2 hx2]; omega
    obtain ⟨B1', hB1'⟩ := Finset.card_pos.mp hpos1
    obtain ⟨B2', hB2'⟩ := Finset.card_pos.mp hpos2
    have hB1'_ne : B1' ≠ B := (Finset.mem_erase.mp hB1').1
    have hB1'_F2 : B1' ∈ (edgesK4Two F) := (Finset.mem_filter.mp (Finset.mem_erase.mp hB1').2).1
    have hx1B1' : x1 ∈ B1' := (Finset.mem_filter.mp (Finset.mem_erase.mp hB1').2).2
    have hB2'_ne : B2' ≠ B := (Finset.mem_erase.mp hB2').1
    have hB2'_F2 : B2' ∈ (edgesK4Two F) := (Finset.mem_filter.mp (Finset.mem_erase.mp hB2').2).1
    have hx2B2' : x2 ∈ B2' := (Finset.mem_filter.mp (Finset.mem_erase.mp hB2').2).2
    have hk3_of_F2 : ∀ Y ∈ (edgesK4Two F), (Y.filter (fun v => deg F v = 3)).card = 2 := by
      intro Y hY; have hb : (Y.filter (fun v => deg F v = 3)).card + (edgeDeg4 F Y).card = 4 := (hext hn4 Y (Finset.mem_filter.mp hY).1).2.2.2
      have hk4Y : (edgeDeg4 F Y).card = 2 := (Finset.mem_filter.mp hY).2; omega
    have heq12 := f2_unique_v4_neighbor hF hall_d2 hV3_card hBF
      (Finset.mem_erase.mpr ⟨hB1'_ne, (Finset.mem_filter.mp hB1'_F2).1⟩)
      (Finset.mem_erase.mpr ⟨hB2'_ne, (Finset.mem_filter.mp hB2'_F2).1⟩)
      (hk3_of_F2 B hBF2) (hk3_of_F2 B1' hB1'_F2) (hk3_of_F2 B2' hB2'_F2)
      (Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1V4, hx1B, hx1B1'⟩⟩)
      (Finset.card_pos.mpr ⟨x2, Finset.mem_filter.mpr ⟨hx2V4, hx2B, hx2B2'⟩⟩)
    subst heq12
    have hpair_sub : ({x1, x2} : Finset ℕ) ⊆ (deg4Set F).filter (fun x => x ∈ B ∧ x ∈ B1') := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx1V4, hx1B, hx1B1'⟩
      · exact Finset.mem_filter.mpr ⟨hx2V4, hx2B, hx2B2'⟩
    have hm_ge2 : 2 ≤ (interDeg4 F) B B1' := by
      have hc2 : ({x1, x2} : Finset ℕ).card = 2 := Finset.card_pair hx2_ne_x1.symm
      exact hc2 ▸ Finset.card_le_card hpair_sub
    have hm_le1 := hm_F2_le1 B hBF2 B1' (Finset.mem_erase.mpr ⟨hB1'_ne, (Finset.mem_filter.mp hB1'_F2).1⟩)
    omega
  -- Pick E in F with x1 in E and x2 in E; show E in (edgesK4Four F) and its V2-partner BE is in (edgesK4Two F)
  obtain ⟨E, hEF, hx1E, hx2E⟩ :=
    deg_four_pair_cooccur hF h12 (Finset.mem_filter.mp hx1V4).2 (Finset.mem_filter.mp hx2V4).2
  have hEF4 : E ∈ (edgesK4Four F) := by
    rw [← hF_union] at hEF
    rcases Finset.mem_union.mp hEF with hEF2 | hEF4
    · exfalso
      have h1 : E ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by
        rw [← hF2_x1]; exact Finset.mem_filter.mpr ⟨hEF2, hx1E⟩
      have h2 : E ∈ ({B2a, B2b} : Finset (Finset ℕ)) := by
        rw [← hF2_x2]; exact Finset.mem_filter.mpr ⟨hEF2, hx2E⟩
      exact Finset.disjoint_left.mp hdisj_12 h1 h2
    · exact hEF4
  obtain ⟨uE, huEE, hdeg_uE⟩ := hall_d2 E (Finset.mem_filter.mp hEF4).1
  obtain ⟨BE, hBE_er, huEBE⟩ := exists_second_edge_of_deg2 (Finset.mem_filter.mp hEF4).1 huEE hdeg_uE
  have hBEF : BE ∈ F := (Finset.mem_erase.mp hBE_er).2
  have hdsE := erdosLovasz_five_deg2_dual_star_singleton_fibers hF
    (Finset.mem_filter.mp hEF4).1 hBE_er huEE huEBE hdeg_uE
  dsimp only at hdsE
  have hm_EBE_0 : (interDeg4 F) E BE = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)
    have hz4 : deg F z = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hz_ne_uE : z ≠ uE := by intro h; subst h; change deg F z = 2 at hdeg_uE; omega
    exact Finset.disjoint_left.mp hdsE.1
      (Finset.mem_erase.mpr ⟨hz_ne_uE, (Finset.mem_filter.mp hz).2.1⟩)
      (Finset.mem_filter.mp hz).2.2
  have hBEF2 : BE ∈ (edgesK4Two F) := by
    rw [← hF_union] at hBEF
    rcases Finset.mem_union.mp hBEF with h2 | h4
    · exact h2
    · exfalso
      have h1 := hmF4_ge1 E hEF4 BE (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hBE_er).1, h4⟩)
      omega
  have hx1_not_BE : x1 ∉ BE := by
    intro hx1BE
    have hpos : 1 ≤ (interDeg4 F) E BE := Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1V4, hx1E, hx1BE⟩⟩
    omega
  have hx2_not_BE : x2 ∉ BE := by
    intro hx2BE
    have hpos : 1 ≤ (interDeg4 F) E BE := Finset.card_pos.mpr ⟨x2, Finset.mem_filter.mpr ⟨hx2V4, hx2E, hx2BE⟩⟩
    omega
  -- Construct 6 forbidden vertices in deg4Set F outside edgeDeg4 F E:
  let N1 := (edgeDeg4 F B1a).erase x1 ∪ (edgeDeg4 F B1b).erase x1
  let N2 := (edgeDeg4 F B2a).erase x2 ∪ (edgeDeg4 F B2b).erase x2
  let N3 := edgeDeg4 F BE
  have hx1_B1a : x1 ∈ edgeDeg4 F B1a := by
    have hm : B1a ∈ (edgesK4Two F).filter (x1 ∈ ·) := by rw [hF2_x1]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx1V4).2⟩
  have hx1_B1b : x1 ∈ edgeDeg4 F B1b := by
    have hm : B1b ∈ (edgesK4Two F).filter (x1 ∈ ·) := by rw [hF2_x1]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx1V4).2⟩
  have hx2_B2a : x2 ∈ edgeDeg4 F B2a := by
    have hm : B2a ∈ (edgesK4Two F).filter (x2 ∈ ·) := by rw [hF2_x2]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx2V4).2⟩
  have hx2_B2b : x2 ∈ edgeDeg4 F B2b := by
    have hm : B2b ∈ (edgesK4Two F).filter (x2 ∈ ·) := by rw [hF2_x2]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx2V4).2⟩
  have hN1_card : N1.card = 2 := by
    have hd : Disjoint ((edgeDeg4 F B1a).erase x1) ((edgeDeg4 F B1b).erase x1) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hne : z ≠ x1 := (Finset.mem_erase.mp hza).1
      have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B1a, (Finset.mem_filter.mp hB1aF2).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1⟩,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).2⟩
      have hsub2 : ({x1, z} : Finset ℕ) ⊆ (deg4Set F).filter (fun w => w ∈ B1a ∧ w ∈ B1b) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx1V4, (Finset.mem_filter.mp hx1_B1a).1, (Finset.mem_filter.mp hx1_B1b).1⟩
        · exact Finset.mem_filter.mpr ⟨hzV4, (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1,
            (Finset.mem_filter.mp (Finset.mem_erase.mp hzb).2).1⟩
      have hge2 : 2 ≤ (interDeg4 F) B1a B1b :=
        (Finset.card_pair hne.symm) ▸ Finset.card_le_card hsub2
      have hle1 := hm_F2_le1 B1a hB1aF2 B1b
        (Finset.mem_erase.mpr ⟨hB1_ne.symm, (Finset.mem_filter.mp hB1bF2).1⟩)
      omega
    dsimp only [N1]
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx1_B1a,
      Finset.card_erase_of_mem hx1_B1b, (Finset.mem_filter.mp hB1aF2).2,
      (Finset.mem_filter.mp hB1bF2).2]
  have hN2_card : N2.card = 2 := by
    have hd : Disjoint ((edgeDeg4 F B2a).erase x2) ((edgeDeg4 F B2b).erase x2) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hne : z ≠ x2 := (Finset.mem_erase.mp hza).1
      have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B2a, (Finset.mem_filter.mp hB2aF2).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1⟩,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).2⟩
      have hsub2 : ({x2, z} : Finset ℕ) ⊆ (deg4Set F).filter (fun w => w ∈ B2a ∧ w ∈ B2b) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx2V4, (Finset.mem_filter.mp hx2_B2a).1, (Finset.mem_filter.mp hx2_B2b).1⟩
        · exact Finset.mem_filter.mpr ⟨hzV4, (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1,
            (Finset.mem_filter.mp (Finset.mem_erase.mp hzb).2).1⟩
      have hge2 : 2 ≤ (interDeg4 F) B2a B2b :=
        (Finset.card_pair hne.symm) ▸ Finset.card_le_card hsub2
      have hle1 := hm_F2_le1 B2a hB2aF2 B2b
        (Finset.mem_erase.mpr ⟨hB2_ne.symm, (Finset.mem_filter.mp hB2bF2).1⟩)
      omega
    dsimp only [N2]
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx2_B2a,
      Finset.card_erase_of_mem hx2_B2b, (Finset.mem_filter.mp hB2aF2).2,
      (Finset.mem_filter.mp hB2bF2).2]
  have hN3_card : N3.card = 2 := (Finset.mem_filter.mp hBEF2).2
  have hm0_disj : ∀ Y1 ∈ F, ∀ Y2 ∈ F, (interDeg4 F) Y1 Y2 = 0 → Disjoint (edgeDeg4 F Y1) (edgeDeg4 F Y2) := by
    intro Y1 hY1 Y2 _ hm0
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨Y1, hY1, (Finset.mem_filter.mp hz1).1⟩, (Finset.mem_filter.mp hz1).2⟩
    have hpos : 1 ≤ (interDeg4 F) Y1 Y2 := Finset.card_pos.mpr
      ⟨z, Finset.mem_filter.mpr ⟨hzV4, (Finset.mem_filter.mp hz1).1, (Finset.mem_filter.mp hz2).1⟩⟩
    omega
  have hB2a_ne_1 : B2a ≠ B1a ∧ B2a ≠ B1b :=
    ⟨fun h => by
        have hm1 : B2a ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by rw [h]; exact Finset.mem_insert_self _ _
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_self _ _),
     fun h => by
        have hm1 : B2a ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by
          rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_self _ _)⟩
  have hB2b_ne_1 : B2b ≠ B1a ∧ B2b ≠ B1b :=
    ⟨fun h => by
        have hm1 : B2b ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by rw [h]; exact Finset.mem_insert_self _ _
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
     fun h => by
        have hm1 : B2b ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by
          rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hBE_ne_1 : BE ≠ B1a ∧ BE ≠ B1b :=
    ⟨fun h => hx1_not_BE (h ▸ (Finset.mem_filter.mp hx1_B1a).1),
     fun h => hx1_not_BE (h ▸ (Finset.mem_filter.mp hx1_B1b).1)⟩
  have hBE_ne_2 : BE ≠ B2a ∧ BE ≠ B2b :=
    ⟨fun h => hx2_not_BE (h ▸ (Finset.mem_filter.mp hx2_B2a).1),
     fun h => hx2_not_BE (h ▸ (Finset.mem_filter.mp hx2_B2b).1)⟩
  have hd_N1_N2 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with h1a | h1b <;> rcases Finset.mem_union.mp hz2 with h2a | h2b
    · exact Finset.disjoint_left.mp (hm0_disj B1a (Finset.mem_filter.mp hB1aF2).1 B2a
        (Finset.mem_filter.mp hB2aF2).1 (hB1_zero B2a hB2aF2 hB2a_ne_1.1 hB2a_ne_1.2).1)
        (Finset.erase_subset _ _ h1a) (Finset.erase_subset _ _ h2a)
    · exact Finset.disjoint_left.mp (hm0_disj B1a (Finset.mem_filter.mp hB1aF2).1 B2b
        (Finset.mem_filter.mp hB2bF2).1 (hB1_zero B2b hB2bF2 hB2b_ne_1.1 hB2b_ne_1.2).1)
        (Finset.erase_subset _ _ h1a) (Finset.erase_subset _ _ h2b)
    · exact Finset.disjoint_left.mp (hm0_disj B1b (Finset.mem_filter.mp hB1bF2).1 B2a
        (Finset.mem_filter.mp hB2aF2).1 (hB1_zero B2a hB2aF2 hB2a_ne_1.1 hB2a_ne_1.2).2)
        (Finset.erase_subset _ _ h1b) (Finset.erase_subset _ _ h2a)
    · exact Finset.disjoint_left.mp (hm0_disj B1b (Finset.mem_filter.mp hB1bF2).1 B2b
        (Finset.mem_filter.mp hB2bF2).1 (hB1_zero B2b hB2bF2 hB2b_ne_1.1 hB2b_ne_1.2).2)
        (Finset.erase_subset _ _ h1b) (Finset.erase_subset _ _ h2b)
  have hd_N12_N3 : Disjoint (N1 ∪ N2) N3 := by
    rw [Finset.disjoint_left]
    intro z hz12 hz3
    rcases Finset.mem_union.mp hz12 with hz1 | hz2
    · rcases Finset.mem_union.mp hz1 with h1a | h1b
      · exact Finset.disjoint_left.mp (hm0_disj B1a (Finset.mem_filter.mp hB1aF2).1 BE hBEF
          (hB1_zero BE hBEF2 hBE_ne_1.1 hBE_ne_1.2).1) (Finset.erase_subset _ _ h1a) hz3
      · exact Finset.disjoint_left.mp (hm0_disj B1b (Finset.mem_filter.mp hB1bF2).1 BE hBEF
          (hB1_zero BE hBEF2 hBE_ne_1.1 hBE_ne_1.2).2) (Finset.erase_subset _ _ h1b) hz3
    · rcases Finset.mem_union.mp hz2 with h2a | h2b
      · exact Finset.disjoint_left.mp (hm0_disj B2a (Finset.mem_filter.mp hB2aF2).1 BE hBEF
          (hB2_zero BE hBEF2 hBE_ne_2.1 hBE_ne_2.2).1) (Finset.erase_subset _ _ h2a) hz3
      · exact Finset.disjoint_left.mp (hm0_disj B2b (Finset.mem_filter.mp hB2bF2).1 BE hBEF
          (hB2_zero BE hBEF2 hBE_ne_2.1 hBE_ne_2.2).2) (Finset.erase_subset _ _ h2b) hz3
  have hd_E_N123 : Disjoint (edgeDeg4 F E) ((N1 ∪ N2) ∪ N3) := by
    rw [Finset.disjoint_left]
    intro z hzE hzN
    rcases Finset.mem_union.mp hzN with hz12 | hz3
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · have hzx1 : z ≠ x1 ∧ ∃ B ∈ (edgesK4Two F), z ∈ edgeDeg4 F B ∧ x1 ∈ B := by
          rcases Finset.mem_union.mp hz1 with h1a | h1b
          · exact ⟨(Finset.mem_erase.mp h1a).1, B1a, hB1aF2, (Finset.mem_erase.mp h1a).2,
              (Finset.mem_filter.mp hx1_B1a).1⟩
          · exact ⟨(Finset.mem_erase.mp h1b).1, B1b, hB1bF2, (Finset.mem_erase.mp h1b).2,
              (Finset.mem_filter.mp hx1_B1b).1⟩
        rcases hzx1 with ⟨hne, B, hBF2, hzB, hx1B⟩
        have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨E, (Finset.mem_filter.mp hEF4).1, (Finset.mem_filter.mp hzE).1⟩,
            (Finset.mem_filter.mp hzE).2⟩
        have hc1 := hc_X2_eq1 x1 hx1 z (Finset.mem_erase.mpr ⟨hne, hzV4⟩)
        have hEB_ne : E ≠ B := fun h =>
          Finset.disjoint_left.mp hF24_disj hBF2 (h ▸ hEF4)
        have hsub2 : ({E, B} : Finset (Finset ℕ)) ⊆ F.filter (fun A => x1 ∈ A ∧ z ∈ A) := by
          intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hEF4).1, hx1E, (Finset.mem_filter.mp hzE).1⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBF2).1, hx1B, (Finset.mem_filter.mp hzB).1⟩
        have hge2 : 2 ≤ c x1 z := (Finset.card_pair hEB_ne) ▸ Finset.card_le_card hsub2
        omega
      · have hzx2 : z ≠ x2 ∧ ∃ B ∈ (edgesK4Two F), z ∈ edgeDeg4 F B ∧ x2 ∈ B := by
          rcases Finset.mem_union.mp hz2 with h2a | h2b
          · exact ⟨(Finset.mem_erase.mp h2a).1, B2a, hB2aF2, (Finset.mem_erase.mp h2a).2,
              (Finset.mem_filter.mp hx2_B2a).1⟩
          · exact ⟨(Finset.mem_erase.mp h2b).1, B2b, hB2bF2, (Finset.mem_erase.mp h2b).2,
              (Finset.mem_filter.mp hx2_B2b).1⟩
        rcases hzx2 with ⟨hne, B, hBF2, hzB, hx2B⟩
        have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨E, (Finset.mem_filter.mp hEF4).1, (Finset.mem_filter.mp hzE).1⟩,
            (Finset.mem_filter.mp hzE).2⟩
        have hc1 := hc_X2_eq1 x2 hx2 z (Finset.mem_erase.mpr ⟨hne, hzV4⟩)
        have hEB_ne : E ≠ B := fun h =>
          Finset.disjoint_left.mp hF24_disj hBF2 (h ▸ hEF4)
        have hsub2 : ({E, B} : Finset (Finset ℕ)) ⊆ F.filter (fun A => x2 ∈ A ∧ z ∈ A) := by
          intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hEF4).1, hx2E, (Finset.mem_filter.mp hzE).1⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBF2).1, hx2B, (Finset.mem_filter.mp hzB).1⟩
        have hge2 : 2 ≤ c x2 z := (Finset.card_pair hEB_ne) ▸ Finset.card_le_card hsub2
        omega
    · exact Finset.disjoint_left.mp
        (hm0_disj E (Finset.mem_filter.mp hEF4).1 BE hBEF hm_EBE_0) hzE hz3
  have hsub_V4 : edgeDeg4 F E ∪ ((N1 ∪ N2) ∪ N3) ⊆ deg4Set F := by
    have he4_sub : ∀ Y ∈ F, edgeDeg4 F Y ⊆ deg4Set F := by
      intro Y hY z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Y, hY, (Finset.mem_filter.mp hz).1⟩,
        (Finset.mem_filter.mp hz).2⟩
    refine Finset.union_subset (he4_sub E (Finset.mem_filter.mp hEF4).1) (Finset.union_subset (Finset.union_subset ?_ ?_) (he4_sub BE hBEF))
    · exact Finset.union_subset ((Finset.erase_subset _ _).trans (he4_sub B1a (Finset.mem_filter.mp hB1aF2).1))
        ((Finset.erase_subset _ _).trans (he4_sub B1b (Finset.mem_filter.mp hB1bF2).1))
    · exact Finset.union_subset ((Finset.erase_subset _ _).trans (he4_sub B2a (Finset.mem_filter.mp hB2aF2).1))
        ((Finset.erase_subset _ _).trans (he4_sub B2b (Finset.mem_filter.mp hB2bF2).1))
  have hcard_10 : (edgeDeg4 F E ∪ ((N1 ∪ N2) ∪ N3)).card = 10 := by
    rw [Finset.card_union_of_disjoint hd_E_N123, Finset.card_union_of_disjoint hd_N12_N3,
      Finset.card_union_of_disjoint hd_N1_N2, (Finset.mem_filter.mp hEF4).2,
      hN1_card, hN2_card, hN3_card]
  have hle_9 := Finset.card_le_card hsub_V4
  omega

/-- Tightened vertex-degree bounds at `|V(F)| = 19` after computer-free elimination of both
`n4 = 5` and `n4 = 9`: `6 ≤ n4 ≤ 8`, `3 ≤ n2 ≤ 5`, and `6 ≤ n3 ≤ 10`. -/
theorem card_twelve_five_v19_tightened_n4_le_eight {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    6 ≤ n4 ∧ n4 ≤ 8 ∧ 3 ≤ n2 ∧ n2 ≤ 5 ∧ 6 ≤ n3 ∧ n3 ≤ 10 ∧
      n2 + 3 = n4 ∧ n3 + 2 * n4 = 22 := by
  intro V n2 n3 n4
  have hprev := card_twelve_five_v19_tightened_n4_ge_six hF h12 hv19
  have hne9 := card_twelve_five_v19_n4_ne_nine hF h12 hv19
  dsimp only [V, n2, n3, n4] at hprev hne9 ⊢
  omega

#print axioms erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton

/-- Tightened computer-free degree-4 bounds for `|V(F)| = 19`: `6 ≤ n4Count F ∧ n4Count F ≤ 8`,
eliminating `n4 = 4` (universal `5 ≤ n4`), `n4 = 5` (`card_twelve_five_v19_n4_ne_five`),
and `n4 = 9` (`card_twelve_five_v19_n4_ne_nine`). -/
theorem card_twelve_five_v19_n4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (vertexSet F).card = 19) :
    6 ≤ n4Count F ∧ n4Count F ≤ 8 := by
  have h := card_twelve_five_v19_tightened_n4_le_eight hF h12 hv19
  exact ⟨h.1, h.2.1⟩

/-! ## Part (c): Propositional CNF + RUP / LRAT Kernel Verifier Soundness (`rupCheckSoundness`) -/

/-- A Boolean literal over `ℕ`-indexed propositional variables. -/
inductive Lit where
  | pos : ℕ → Lit
  | neg : ℕ → Lit
  deriving DecidableEq, Repr

/-- Complementary literal. -/
def Lit.negate : Lit → Lit
  | .pos v => .neg v
  | .neg v => .pos v

/-- Boolean variable assignment. -/
abbrev Assignment := ℕ → Bool

/-- Truth evaluation of a literal under `σ`. -/
def Lit.eval (σ : Assignment) : Lit → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

/-- Propositional clause (disjunction) and CNF formula (conjunction). -/
abbrev Clause := List Lit
abbrev Cnf := List Clause

/-- Truth evaluation of a clause under `σ` (`false` on empty clause `[]`). -/
def Clause.eval (σ : Assignment) (C : Clause) : Bool :=
  C.any (Lit.eval σ)

/-- Truth evaluation of a CNF formula under `σ`. -/
def Cnf.eval (σ : Assignment) (F : Cnf) : Bool :=
  F.all (Clause.eval σ)

private lemma Lit.eval_negate (σ : Assignment) (l : Lit) :
    Lit.eval σ l.negate = !(Lit.eval σ l) := by
  cases l <;> simp [Lit.negate, Lit.eval]

private lemma Lit.eval_negate_eq_false_of_eq_true {σ : Assignment} {l : Lit}
    (h : Lit.eval σ l = true) : Lit.eval σ l.negate = false := by
  rw [Lit.eval_negate, h]
  rfl

private lemma Lit.eval_eq_true_of_negate_eq_false {σ : Assignment} {l : Lit}
    (h : Lit.eval σ l.negate = false) : Lit.eval σ l = true := by
  rw [Lit.eval_negate] at h
  cases hx : Lit.eval σ l <;> simp_all

/-- Semantic invariant stating that every literal in `ls` evaluates to `false` under `σ`. -/
def AllFalsified (σ : Assignment) (ls : List Lit) : Prop :=
  ∀ l ∈ ls, Lit.eval σ l = false

private lemma allFalsified_of_clause_eval_false {σ : Assignment} :
    ∀ {C : Clause}, Clause.eval σ C = false → AllFalsified σ C
  | [], _, _, hl => nomatch hl
  | a :: rest, h, l, hl => by
    simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hl with rfl | hrest
    · exact h.1
    · exact allFalsified_of_clause_eval_false h.2 l hrest

/-- Syntactic tautology check on a clause (`l` and `l.negate` both present). -/
def isTautology : Clause → Bool
  | [] => false
  | l :: rest => decide (l.negate ∈ rest) || isTautology rest

private lemma not_allFalsified_of_isTautology {σ : Assignment} :
    ∀ {C : Clause}, isTautology C = true → AllFalsified σ C → False
  | [], h, _ => by simp [isTautology] at h
  | l :: rest, h, hall => by
    simp only [isTautology, Bool.or_eq_true, decide_eq_true_eq] at h
    have hl : Lit.eval σ l = false := hall l (by simp)
    have hrest : AllFalsified σ rest := fun x hx => hall x (by simp [hx])
    rcases h with hneg | htaut
    · have hneg_f : Lit.eval σ l.negate = false := hrest l.negate hneg
      have hl_t : Lit.eval σ l = true := Lit.eval_eq_true_of_negate_eq_false hneg_f
      rw [hl] at hl_t
      contradiction
    · exact not_allFalsified_of_isTautology htaut hrest

/-- Outcome of scanning a hint clause under a partial set of falsified literals. -/
inductive UnitScanResult where
  | satisfied : UnitScanResult
  | conflict : UnitScanResult
  | unit (u : Lit) : UnitScanResult
  | nonUnit : UnitScanResult
  deriving DecidableEq, Repr

/-- Single-pass hint clause scanner mirroring the Python LRAT kernel verifier. -/
def scanClause (falsified : List Lit) : Clause → Option Lit → UnitScanResult
  | [], none => .conflict
  | [], some u => .unit u
  | l :: rest, acc =>
    if decide (l.negate ∈ falsified) then
      .satisfied
    else if decide (l ∈ falsified) then
      scanClause falsified rest acc
    else
      match acc with
      | none => scanClause falsified rest (some l)
      | some _ => .nonUnit

private def ClauseOrAccTrue (σ : Assignment) (rest : Clause) : Option Lit → Prop
  | none => Clause.eval σ rest = true
  | some u => Clause.eval σ rest = true ∨ Lit.eval σ u = true

private lemma scanClause_conflict_false {σ : Assignment} {falsified : List Lit}
    (hall : AllFalsified σ falsified) :
    ∀ {rest : Clause} {acc : Option Lit},
      ClauseOrAccTrue σ rest acc →
      scanClause falsified rest acc = .conflict → False
  | [], none, hinv, _ => by
    simp [ClauseOrAccTrue, Clause.eval] at hinv
  | [], some _, _, hscan => by
    simp [scanClause] at hscan
  | l :: rest, acc, hinv, hscan => by
    unfold scanClause at hscan
    by_cases hsat : l.negate ∈ falsified
    · simp [hsat] at hscan
    · simp only [hsat, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
      by_cases hfls : l ∈ falsified
      · simp only [hfls, decide_true, ↓reduceIte] at hscan
        have hl_f : Lit.eval σ l = false := hall l hfls
        have hinv' : ClauseOrAccTrue σ rest acc := by
          cases acc with
          | none =>
            simpa [ClauseOrAccTrue, Clause.eval, hl_f] using hinv
          | some w =>
            simpa [ClauseOrAccTrue, Clause.eval, hl_f] using hinv
        exact scanClause_conflict_false hall hinv' hscan
      · simp only [hfls, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
        cases acc with
        | none =>
          have hinv' : ClauseOrAccTrue σ rest (some l) := by
            simp only [ClauseOrAccTrue, Clause.eval, List.any_cons, Bool.or_eq_true] at hinv ⊢
            exact hinv.symm
          exact scanClause_conflict_false hall hinv' hscan
        | some _ =>
          simp at hscan

private lemma scanClause_unit_true {σ : Assignment} {falsified : List Lit} {u : Lit}
    (hall : AllFalsified σ falsified) :
    ∀ {rest : Clause} {acc : Option Lit},
      ClauseOrAccTrue σ rest acc →
      scanClause falsified rest acc = .unit u → Lit.eval σ u = true
  | [], none, _, hscan => by
    simp [scanClause] at hscan
  | [], some w, hinv, hscan => by
    simp only [scanClause, UnitScanResult.unit.injEq] at hscan
    subst hscan
    simpa [ClauseOrAccTrue, Clause.eval] using hinv
  | l :: rest, acc, hinv, hscan => by
    unfold scanClause at hscan
    by_cases hsat : l.negate ∈ falsified
    · simp [hsat] at hscan
    · simp only [hsat, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
      by_cases hfls : l ∈ falsified
      · simp only [hfls, decide_true, ↓reduceIte] at hscan
        have hl_f : Lit.eval σ l = false := hall l hfls
        have hinv' : ClauseOrAccTrue σ rest acc := by
          cases acc with
          | none =>
            simpa [ClauseOrAccTrue, Clause.eval, hl_f] using hinv
          | some w =>
            simpa [ClauseOrAccTrue, Clause.eval, hl_f] using hinv
        exact scanClause_unit_true hall hinv' hscan
      · simp only [hfls, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
        cases acc with
        | none =>
          have hinv' : ClauseOrAccTrue σ rest (some l) := by
            simp only [ClauseOrAccTrue, Clause.eval, List.any_cons, Bool.or_eq_true] at hinv ⊢
            exact hinv.symm
          exact scanClause_unit_true hall hinv' hscan
        | some _ =>
          simp at hscan

/-- Indexed active clause database for LRAT / RUP checking. -/
abbrev ClauseDb := List (ℕ × Clause)

/-- Every active clause in `db` evaluates to `true` under `σ`. -/
def DbSat (σ : Assignment) (db : ClauseDb) : Prop :=
  ∀ p ∈ db, Clause.eval σ p.2 = true

/-- Lookup a clause by its positive integer LRAT identifier. -/
def lookupClause : ClauseDb → ℕ → Option Clause
  | [], _ => none
  | (i, C) :: rest, cid => if i = cid then some C else lookupClause rest cid

private lemma clause_eval_of_lookupClause {σ : Assignment} :
    ∀ {db : ClauseDb} {cid : ℕ} {D : Clause},
      DbSat σ db → lookupClause db cid = some D → Clause.eval σ D = true
  | [], _, _, _, h => by simp [lookupClause] at h
  | (i, C) :: rest, cid, D, hdb, hlook => by
    unfold lookupClause at hlook
    split_ifs at hlook with heq
    · simp only [Option.some.injEq] at hlook
      subst hlook
      exact hdb (i, C) (by simp)
    · exact clause_eval_of_lookupClause (fun p hp => hdb p (by simp [hp])) hlook

/-- Hint-guided RUP / LRAT unit-propagation verifier. -/
def propagateHints (db : ClauseDb) : List ℕ → List Lit → Bool
  | [], _ => false
  | hid :: rest, falsified =>
    match lookupClause db hid with
    | none => false
    | some D =>
      match scanClause falsified D none with
      | .conflict => true
      | .satisfied => propagateHints db rest falsified
      | .unit u => propagateHints db rest (u.negate :: falsified)
      | .nonUnit => false

private lemma not_allFalsified_of_propagateHints {σ : Assignment} {db : ClauseDb}
    (hdb : DbSat σ db) :
    ∀ {hints : List ℕ} {falsified : List Lit},
      propagateHints db hints falsified = true → AllFalsified σ falsified → False
  | [], _, hprop, _ => by simp [propagateHints] at hprop
  | hid :: rest, falsified, hprop, hall => by
    unfold propagateHints at hprop
    cases hlook : lookupClause db hid with
    | none => simp [hlook] at hprop
    | some D =>
      simp only [hlook] at hprop
      have hD : Clause.eval σ D = true := clause_eval_of_lookupClause hdb hlook
      have hinv0 : ClauseOrAccTrue σ D none := hD
      cases hscan : scanClause falsified D none with
      | conflict =>
        exact scanClause_conflict_false hall hinv0 hscan
      | satisfied =>
        simp only [hscan] at hprop
        exact not_allFalsified_of_propagateHints hdb hprop hall
      | unit u =>
        simp only [hscan] at hprop
        have hu : Lit.eval σ u = true := scanClause_unit_true hall hinv0 hscan
        have hu_neg : Lit.eval σ u.negate = false := Lit.eval_negate_eq_false_of_eq_true hu
        have hall' : AllFalsified σ (u.negate :: falsified) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hu_neg
          · exact hall x hx'
        exact not_allFalsified_of_propagateHints hdb hprop hall'
      | nonUnit =>
        simp [hscan] at hprop

private lemma clause_eval_true_of_rupStep {σ : Assignment} {db : ClauseDb} {C : Clause}
    {hints : List ℕ} (hdb : DbSat σ db)
    (hstep : (isTautology C || propagateHints db hints C) = true) :
    Clause.eval σ C = true := by
  cases hC : Clause.eval σ C with
  | true => rfl
  | false =>
    exfalso
    have hall : AllFalsified σ C := allFalsified_of_clause_eval_false hC
    simp only [Bool.or_eq_true] at hstep
    rcases hstep with htaut | hprop
    · exact not_allFalsified_of_isTautology htaut hall
    · exact not_allFalsified_of_propagateHints hdb hprop hall

/-- An LRAT / pure-RUP proof step (clause addition with unit-propagation hint IDs, or deletion). -/
inductive LratStep where
  | add (cid : ℕ) (clause : Clause) (hints : List ℕ)
  | del (cids : List ℕ)
  deriving DecidableEq, Repr

/-- Delete active clauses whose IDs appear in `cids`. -/
def deleteClauseIds (db : ClauseDb) (cids : List ℕ) : ClauseDb :=
  db.filter (fun p => decide (p.1 ∉ cids))

private lemma dbSat_deleteClauseIds {σ : Assignment} {db : ClauseDb} {cids : List ℕ}
    (hdb : DbSat σ db) : DbSat σ (deleteClauseIds db cids) := by
  intro p hp
  exact hdb p (List.mem_of_mem_filter hp)

/-- Execute an LRAT / RUP certificate step-by-step and return `true` iff all steps are valid
and at least one derived lemma is the empty clause `[]`. -/
def runLratSteps : ClauseDb → Bool → List LratStep → Bool
  | _, derivedEmpty, [] => derivedEmpty
  | db, derivedEmpty, (.del cids) :: rest =>
    runLratSteps (deleteClauseIds db cids) derivedEmpty rest
  | db, derivedEmpty, (.add cid C hints) :: rest =>
    if isTautology C || propagateHints db hints C then
      runLratSteps ((cid, C) :: db) (derivedEmpty || C.isEmpty) rest
    else
      false

private lemma runLratSteps_unsat {σ : Assignment} :
    ∀ {steps : List LratStep} {db : ClauseDb} {derivedEmpty : Bool},
      DbSat σ db →
      (derivedEmpty = true → False) →
      runLratSteps db derivedEmpty steps = true → False
  | [], _, derivedEmpty, _, hemp, hrun => by
    simp only [runLratSteps] at hrun
    exact hemp hrun
  | (.del cids) :: rest, db, derivedEmpty, hdb, hemp, hrun => by
    simp only [runLratSteps] at hrun
    exact runLratSteps_unsat (dbSat_deleteClauseIds hdb) hemp hrun
  | (.add cid C hints) :: rest, db, derivedEmpty, hdb, hemp, hrun => by
    unfold runLratSteps at hrun
    by_cases hok : (isTautology C || propagateHints db hints C) = true
    · simp only [hok, ↓reduceIte] at hrun
      have hC : Clause.eval σ C = true := clause_eval_true_of_rupStep hdb hok
      have hdb' : DbSat σ ((cid, C) :: db) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hC
        · exact hdb p hp'
      have hemp' : (derivedEmpty || C.isEmpty) = true → False := by
        intro hor
        simp only [Bool.or_eq_true] at hor
        rcases hor with hd | hnil
        · exact hemp hd
        · cases C with
          | nil => simp [Clause.eval] at hC
          | cons _ _ => simp at hnil
      exact runLratSteps_unsat hdb' hemp' hrun
    · simp [hok] at hrun

/-- Number initial CNF clauses consecutively starting at `idx`. -/
def initClauseDb : ℕ → Cnf → ClauseDb
  | _, [] => []
  | idx, C :: rest => (idx, C) :: initClauseDb (idx + 1) rest

private lemma dbSat_initClauseDb {σ : Assignment} :
    ∀ {F : Cnf} {idx : ℕ}, Cnf.eval σ F = true → DbSat σ (initClauseDb idx F)
  | [], _, _ => fun _ hp => nomatch hp
  | C :: rest, idx, hF => by
    simp only [Cnf.eval, List.all_cons, Bool.and_eq_true] at hF
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hF.1
    · exact dbSat_initClauseDb hF.2 p hp'

/-- Executable RUP / LRAT kernel certificate checker over a CNF formula. -/
def checkRupLratUnsat (F : Cnf) (cert : List LratStep) : Bool :=
  runLratSteps (initClauseDb 1 F) false cert

/-- **RUP / LRAT Kernel Soundness Theorem (`rupCheckSoundness`)**:
if a valid RUP/LRAT chain over a CNF `F` derives the empty clause (`checkRupLratUnsat F cert = true`),
then no Boolean variable assignment satisfies `F`. -/
theorem rupCheckSoundness (F : Cnf) (cert : List LratStep)
    (hcert : checkRupLratUnsat F cert = true) :
    ¬ ∃ σ : Assignment, Cnf.eval σ F = true := by
  rintro ⟨σ, hF⟩
  exact runLratSteps_unsat (dbSat_initClauseDb hF) (fun h => Bool.noConfusion h) hcert

/-- Concrete kernel non-vacuity check: verified RUP/LRAT refutation of
`(x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ ¬x2)` by `rfl`. -/
theorem rupCheck_nonvacuity_example :
    checkRupLratUnsat
      [[.pos 1, .pos 2], [.neg 1, .pos 2], [.pos 1, .neg 2], [.neg 1, .neg 2]]
      [.add 5 [.pos 2] [1, 2], .del [1, 2], .add 6 [] [5, 3, 4]] = true := rfl

/-! ## Part (b) & Bridge: Zero-Candidate / UNSAT Reductions and `(17, 9, 0, 8)` 1,113-Orbit Closure -/

/-- Residual `|V(F)| ∈ {18, 19}` envelope after computer-free Mantel (`|V| = 18`) and
`|V| = 19` (`n4 ∈ {5, 9}`) eliminations. -/
def IsV18OrV19Residual (F : Finset (Finset ℕ)) : Prop :=
  ((vertexSet F).card = 18 ∧ 6 ≤ n4Count F ∧ n4Count F ≤ 10) ∨
    ((vertexSet F).card = 19 ∧ 6 ≤ n4Count F ∧ n4Count F ≤ 8)

/-- Residual `|V(F)| = 17, n4 ∈ {10, 11}` zero-survivor V4 DFS regime. -/
def IsV17N4TenEleven (F : Finset (Finset ℕ)) : Prop :=
  (vertexSet F).card = 17 ∧ (n4Count F = 10 ∨ n4Count F = 11)

/-- Target `(17, 9, 0, 8)` bottleneck regime (`1,113` canonical V4 orbits). -/
def IsV17N4NineProfile (F : Finset (Finset ℕ)) : Prop :=
  (vertexSet F).card = 17 ∧ n4Count F = 9 ∧ n2Count F = 0 ∧ n3Count F = 8

/-- Unconditional Master Trichotomy for any hypothetical 12-edge Erdős–Lovász 5-family:
after eliminating `|V| ≥ 20`, `|V| ∈ {15, 16}`, `|V| = 18` (`n4 ∈ {11, 12}`), and
`|V| = 17` (`n4 ∈ {12, 13}`), `F` must lie in `IsV18OrV19Residual`, `IsV17N4TenEleven`,
or `IsV17N4NineProfile`. -/
theorem card_twelve_five_master_profile_trichotomy {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    IsV18OrV19Residual F ∨ IsV17N4TenEleven F ∨ IsV17N4NineProfile F := by
  have hv19 := card_twelve_five_vertex_le_nineteen hF h12
  have hne15 := card_twelve_five_v15_impossible hF h12
  have hne16 := card_twelve_five_v16_impossible hF h12
  have hv_cases : (vertexSet F).card = 17 ∨ (vertexSet F).card = 18 ∨ (vertexSet F).card = 19 := by
    change (F.biUnion id).card = 17 ∨ (F.biUnion id).card = 18 ∨ (F.biUnion id).card = 19
    omega
  rcases hv_cases with hv17 | hv18 | hv19_eq
  · have hb17 := card_twelve_five_v17_n4_bounds hF h12 hv17
    change 9 ≤ n4Count F ∧ n4Count F ≤ 11 at hb17
    rcases (by omega : n4Count F = 9 ∨ n4Count F = 10 ∨ n4Count F = 11) with hn9 | hn10 | hn11
    · have ⟨hn2, hn3⟩ := card_twelve_five_v17_n4_nine_profile hF h12 hv17 hn9
      exact Or.inr (Or.inr ⟨hv17, hn9, hn2, hn3⟩)
    · exact Or.inr (Or.inl ⟨hv17, Or.inl hn10⟩)
    · exact Or.inr (Or.inl ⟨hv17, Or.inr hn11⟩)
  · have hb18 := card_twelve_five_v18_n4_bounds hF h12 hv18
    exact Or.inl (Or.inl ⟨hv18, hb18.1, hb18.2⟩)
  · have hb19 := card_twelve_five_v19_n4_bounds hF h12 hv19_eq
    exact Or.inl (Or.inr ⟨hv19_eq, hb19.1, hb19.2⟩)

/-- Finite canonical orbit-to-CNF reduction witness for a hypergraph profile predicate `P`. -/
structure ProfileCnfReduction (P : Finset (Finset ℕ) → Prop) where
  orbitCnfs : List Cnf
  complete :
    ∀ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F → F.card = 12 → P F →
      ∃ cnf ∈ orbitCnfs, ∃ σ : Assignment, Cnf.eval σ cnf = true

/-- Part (b.1): Zero-candidate reduction elimination (`orbitCnfs = []`, e.g. `|V| = 17, n4 ∈ {10, 11}`). -/
theorem zero_candidate_reduction_eliminates {P : Finset (Finset ℕ) → Prop}
    (R : ProfileCnfReduction P) (hzero : R.orbitCnfs = []) :
    ∀ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F → F.card = 12 → ¬ P F := by
  intro F hF h12 hP
  obtain ⟨cnf, hmem, _⟩ := R.complete F hF h12 hP
  rw [hzero] at hmem
  cases hmem

/-- Part (b.2): RUP/LRAT-certified UNSAT reduction elimination (`|V| ∈ {18, 19}` or general CNF suites). -/
theorem lrat_certified_reduction_eliminates {P : Finset (Finset ℕ) → Prop}
    (R : ProfileCnfReduction P)
    (hunsat : ∀ cnf ∈ R.orbitCnfs, ∃ cert : List LratStep, checkRupLratUnsat cnf cert = true) :
    ∀ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F → F.card = 12 → ¬ P F := by
  intro F hF h12 hP
  obtain ⟨cnf, hmem, σ, hsat⟩ := R.complete F hF h12 hP
  obtain ⟨cert, hcert⟩ := hunsat cnf hmem
  exact rupCheckSoundness cnf cert hcert ⟨σ, hsat⟩

/-- Certified 1,113-orbit RUP/LRAT closure bundle for the `(17, 9, 0, 8)` bottleneck profile. -/
structure V17N4Nine1113LratCertificate where
  orbitPairs : List (Cnf × List LratStep)
  orbit_count_eq : orbitPairs.length = 1113
  all_lrat_verified : orbitPairs.all (fun p => checkRupLratUnsat p.1 p.2) = true
  encoding_complete :
    ∀ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F → F.card = 12 →
      IsV17N4NineProfile F →
      ∃ p ∈ orbitPairs, ∃ σ : Assignment, Cnf.eval σ p.1 = true

/-- Elimination of the `(17, 9, 0, 8)` profile from its 1,113 verified RUP/LRAT certificates. -/
theorem card_twelve_five_v17_n4_nine_impossible_of_1113_lrat
    (cert1113 : V17N4Nine1113LratCertificate) :
    ∀ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F → F.card = 12 →
      ¬ IsV17N4NineProfile F := by
  intro F hF h12 hprof
  obtain ⟨p, hp, σ, hsat⟩ := cert1113.encoding_complete F hF h12 hprof
  have hcert : checkRupLratUnsat p.1 p.2 = true :=
    List.all_eq_true.mp cert1113.all_lrat_verified p hp
  exact rupCheckSoundness p.1 p.2 hcert ⟨σ, hsat⟩

/-- **Main Profile-Closure Bridge Theorem (`erdos21_f5_eq_13_conditional_on_1113_lrat`)**:
combining
  (a) the unconditional Mathlib4 proofs of `f(1)=1, f(2)=3, f(3)=6, f(4)=9`, `12 ≤ f(5) ≤ 13`,
      `|V| ≥ 20` impossibility, `|V| ∈ {15, 16}` impossibility, `|V| = 18 → 6 ≤ n4 ≤ 10`,
      and `|V| = 17 → 9 ≤ n4 ≤ 11`,
  (b) the UNSAT / zero-candidate closures of `|V| ∈ {18, 19}` and `|V| = 17, n4 ∈ {10, 11}`, and
  (c) the 1,113-orbit RUP/LRAT kernel-verified closure of `(17, 9, 0, 8)` via `rupCheckSoundness`,
yields `f 5 = 13` and the full `FormalConjectures/ErdosProblems/21.lean` `small_values` conjunction. -/
theorem erdos21_f5_eq_13_conditional_on_1113_lrat
    (R_v18_v19 : ProfileCnfReduction IsV18OrV19Residual)
    (h_v18_v19_unsat :
      ∀ cnf ∈ R_v18_v19.orbitCnfs, ∃ cert : List LratStep, checkRupLratUnsat cnf cert = true)
    (R_v17_10_11 : ProfileCnfReduction IsV17N4TenEleven)
    (h_v17_10_11_zero : R_v17_10_11.orbitCnfs = [])
    (cert1113 : V17N4Nine1113LratCertificate) :
    f 5 = 13 ∧ (f 1 = 1 ∧ f 2 = 3 ∧ f 3 = 6 ∧ f 4 = 9 ∧ f 5 = 13) := by
  have hno12 : ∀ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F → F.card ≠ 12 := by
    intro F hF h12
    rcases card_twelve_five_master_profile_trichotomy hF h12 with hv1819 | hv17_1011 | hv17_9
    · exact lrat_certified_reduction_eliminates R_v18_v19 h_v18_v19_unsat F hF h12 hv1819
    · exact zero_candidate_reduction_eliminates R_v17_10_11 h_v17_10_11_zero F hF h12 hv17_1011
    · exact card_twelve_five_v17_n4_nine_impossible_of_1113_lrat cert1113 F hF h12 hv17_9
  have hf5_ge_13 : 13 ≤ f 5 := by
    have hmem : F₅.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 5 F ∧ F.card = m} :=
      ⟨F₅, F₅_isErdosLovaszFamily, rfl⟩
    refine le_csInf ⟨F₅.card, hmem⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    have hge12 : 12 ≤ F.card := card_ge_twelve_of_isErdosLovaszFamily_five hF
    have hne12 : F.card ≠ 12 := hno12 F hF
    omega
  have hf5_eq : f 5 = 13 := le_antisymm f_five_le hf5_ge_13
  exact ⟨hf5_eq, f_one, f_two, f_three, f_four, hf5_eq⟩

#print axioms f_one
#print axioms f_two
#print axioms f_three
#print axioms f_four
#print axioms card_twelve_five_v_ge_20_impossible
#print axioms card_twelve_five_v15_impossible
#print axioms card_twelve_five_v16_impossible
#print axioms card_twelve_five_v17_n4_bounds
#print axioms card_twelve_five_n4_ge_five
#print axioms card_twelve_five_mantel_slope_four_bound
#print axioms card_twelve_five_v18_n4_bounds
#print axioms card_twelve_five_v19_n4_ne_five
#print axioms card_twelve_five_v19_n4_ne_nine
#print axioms card_twelve_five_v19_tightened_n4_le_eight
#print axioms card_twelve_five_v19_n4_bounds
#print axioms card_twelve_five_master_profile_trichotomy
#print axioms zero_candidate_reduction_eliminates
#print axioms lrat_certified_reduction_eliminates
#print axioms card_twelve_five_v17_n4_nine_impossible_of_1113_lrat
#print axioms rupCheckSoundness
#print axioms erdos21_f5_eq_13_conditional_on_1113_lrat

end Erdos21
