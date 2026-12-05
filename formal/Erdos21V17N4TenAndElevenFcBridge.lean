/-
Erdos Problem #21 (|F| = 12, k = 5) — FormalConjectures Bridge for |V| = 17, (1, 6, 10) & (2, 4, 11)
====================================================================================================

What this file proves (Mathlib4 / FormalConjectures-compatible Lean 4, zero sorry, zero decide):
1. Uses the exact `Erdos21.IsErdosLovaszFamily` definition from
   `FormalConjectures/ErdosProblems/21.lean` (`google-deepmind/formal-conjectures`):
   `IsErdosLovaszFamily n F ↔ (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧ ∀ S, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A`.
2. `card_twelve_five_v17_n4_ten_profile` & `card_twelve_five_v17_n4_eleven_profile`:
   Any 12-edge `IsErdosLovaszFamily 5 F` on `17` vertices with `n4 = 10` (resp. `n4 = 11`)
   must satisfy `n2 = 1, n3 = 6` (resp. `n2 = 2, n3 = 4`).
3. `erdosLovasz_five_triple_avoid_ge_three_fc` & `deg_four_pair_cooccur_from_fc`:
   In any 12-edge `IsErdosLovaszFamily 5 F`, every 3-vertex set avoids at least 3 edges, and
   every pair of degree-4 vertices co-occurs in at least one edge (the Dual `V4` Pairwise-Intersection Law).
4. `erdosLovasz_five_deg2_dual_star_singleton_fibers_fc`:
   Around any degree-2 vertex `u0` in edges `A0, B0`, the 4-sets `W = A0 \ {u0}` and `U = B0 \ {u0}`
   are disjoint, every remaining edge `C ∈ F \ {A0, B0}` meets both `W` and `U`, and every vertex
   `w ∈ W` (resp. `x ∈ U`) has at least 2 singleton-fiber edges `C ∩ W = {w}` (resp. `C ∩ U = {x}`).
5. `dead_col_pigeonhole_sound_fc` & `binary_branch_case_split_sound_fc`:
   Universal structural-induction soundness of binary `RefTree` branching and `.deadCol` / `.deadReq`
   pigeonhole refutation leaves.

What this file does NOT prove:
- It does not formalize inside Lean the completeness of the canonical `V3`-orbit enumeration
  (`36` orbits for `(17, 2, 4, 11)` and `1,840` orbits for `(17, 1, 6, 10)`), which is verified
  computationally in Python (`tools/erdos21_v17_n4_10_1840_orbits_cert.py`).
- The finite kernel `rfl` reductions on the `36` and `1,840` orbits live in Pure-Init Lean 4
  files (`Erdos21V17N4Eleven36OrbitsSoundness.lean` and `Erdos21V17N4Ten1840OrbitsPart01..10Soundness.lean`).
-/
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Erdos21

/-- Exact `FormalConjectures/ErdosProblems/21.lean` definition of an Erdős–Lovász family. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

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
    by_cases hG0 : G = ∅
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      intro A hA
      simp [hG0] at hA
    · obtain ⟨A, hA⟩ := Finset.ne_empty_iff_nonempty.mp hG0
      by_cases hG1 : (G.erase A) = ∅
      · obtain ⟨x, hxA⟩ := hNE A hA
        refine ⟨{x}, by simp, ?_⟩
        intro E hE
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA⟩⟩
        · exfalso
          have hmem : E ∈ G.erase A := Finset.mem_erase.mpr ⟨hEA, hE⟩
          simp [hG1] at hmem
      · obtain ⟨B, hB'⟩ := Finset.ne_empty_iff_nonempty.mp hG1
        have hBA : B ≠ A := (Finset.mem_erase.mp hB').1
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

private lemma exists_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hU : ∀ A ∈ F, A.card = n)
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hcard : n + 2 ≤ F.card) :
    ∃ v ∈ F.biUnion id, 3 ≤ deg F v := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := hFne
  by_contra hno
  push Not at hno
  have hsum_ge : F.card - 1 ≤ ∑ v ∈ A, (deg F v - 1) := by
    have h1 : ∑ v ∈ A, (deg F v - 1) =
        ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hvA => ?_
      rw [← card_filter_eq_sum_ite]
      have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
        ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
      rfl
    rw [h1, Finset.sum_comm]
    have h2 : ∑ _B ∈ F.erase A, 1 ≤ ∑ B ∈ F.erase A, ∑ v ∈ A, if v ∈ B then 1 else 0 := by
      refine Finset.sum_le_sum fun B hB => ?_
      rw [← card_filter_eq_sum_ite]
      obtain ⟨x, hx⟩ := hInt A hA B (Finset.mem_of_mem_erase hB)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr (Finset.mem_inter.mp hx)⟩
    simpa [Finset.card_erase_of_mem hA] using h2
  have hle : ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 1 := by
    refine Finset.sum_le_sum fun v hvA => ?_
    have hv : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have := hno v hv
    omega
  have hsum1 : ∑ _v ∈ A, 1 = n := by simp [hU A hA]
  omega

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

theorem card_twelve_five_deg_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    ∀ v ∈ F.biUnion id, 2 ≤ (F.filter (v ∈ ·)).card ∧ (F.filter (v ∈ ·)).card ≤ 4 := by
  intro v hv
  refine ⟨two_le_deg_of_isErdosLovaszFamily (by omega) hF hv, ?_⟩
  by_contra hgt
  have hav : (avoid F v).card ≤ 7 := by
    have := deg_add_avoid_card F v
    dsimp only [deg] at this
    omega
  obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
    (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
    (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
    hav
  exact not_hitsAll_of_isErdosLovaszFamily hF
    ((Finset.card_insert_le v C).trans (by omega))
    (hitsAll_insert_of_avoid hChit)

theorem card_twelve_five_vertex_count_eq {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    V.card = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 := by
  intro V n2 n3 n4
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    card_twelve_five_deg_bounds hF h12
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  let V4 := V.filter (fun v => deg F v = 4)
  let Vne4 := V.filter (fun v => ¬(deg F v = 4))
  have hV_split4 : V4.card + Vne4.card = V.card :=
    card_filter_add_card_filter_not V (fun v => deg F v = 4)
  have hV3_eq : Vne4.filter (fun v => deg F v = 3) = V3 := by
    ext v; simp only [Vne4, V3, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, _⟩, h3⟩; exact ⟨hv, h3⟩
    · rintro ⟨hv, h3⟩; exact ⟨⟨hv, by omega⟩, h3⟩
  have hV2_eq : Vne4.filter (fun v => ¬(deg F v = 3)) = V2 := by
    ext v; simp only [Vne4, V2, Finset.mem_filter]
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
  change V.card = V2.card + V3.card + V4.card ∧ 2 * V2.card + 3 * V3.card + 4 * V4.card = 60
  omega

theorem card_twelve_five_v17_n4_ten_profile {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv17 : (F.biUnion id).card = 17)
    (hn4 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 10) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
      ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 6 := by
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [hv17, hn4] at hvc
  omega

theorem card_twelve_five_v17_n4_eleven_profile {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv17 : (F.biUnion id).card = 17)
    (hn4 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 11) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 2 ∧
      ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 4 := by
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [hv17, hn4] at hvc
  omega

theorem erdosLovasz_five_triple_avoid_ge_three_fc {F : Finset (Finset ℕ)}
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

theorem deg_four_pair_cooccur_from_fc {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {u v : ℕ} (hu : (F.filter (u ∈ ·)).card = 4) (hv : (F.filter (v ∈ ·)).card = 4) :
    ∃ A ∈ F, u ∈ A ∧ v ∈ A := by
  by_contra hno
  let Fu := F.filter (u ∈ ·)
  let Fv := F.filter (v ∈ ·)
  have hdisj : Disjoint Fu Fv := by
    rw [Finset.disjoint_left]
    intro A hAu hAv
    exact hno ⟨A, (Finset.mem_filter.mp hAu).1,
      (Finset.mem_filter.mp hAu).2, (Finset.mem_filter.mp hAv).2⟩
  have hunion_card : (Fu ∪ Fv).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hu, hv]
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

theorem erdosLovasz_five_deg2_dual_star_singleton_fibers_fc {F : Finset (Finset ℕ)}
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
    have h3 := erdosLovasz_five_triple_avoid_ge_three_fc hF hTw_card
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
    have h3 := erdosLovasz_five_triple_avoid_ge_three_fc hF hTx_card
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

theorem dead_col_pigeonhole_sound_fc
    (S cand : Finset ℕ) (p : ℕ → Bool) (rc : ℕ)
    (hSub : S ⊆ cand)
    (hQuota : rc ≤ (S.filter (fun x => p x = true)).card)
    (hStarved : (cand.filter (fun x => p x = true)).card < rc) :
    False := by
  have hsub_f : S.filter (fun x => p x = true) ⊆ cand.filter (fun x => p x = true) := by
    intro x hx
    have hmx := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hSub hmx.1, hmx.2⟩
  have hle := Finset.card_le_card hsub_f
  omega

theorem binary_branch_case_split_sound_fc
    (inS : Bool)
    (hIfPicked : inS = true → False)
    (hIfSkipped : inS = false → False) :
    False := by
  cases inS with
  | true => exact hIfPicked rfl
  | false => exact hIfSkipped rfl

#print axioms card_twelve_five_v17_n4_ten_profile
#print axioms card_twelve_five_v17_n4_eleven_profile
#print axioms erdosLovasz_five_triple_avoid_ge_three_fc
#print axioms deg_four_pair_cooccur_from_fc
#print axioms erdosLovasz_five_deg2_dual_star_singleton_fibers_fc
#print axioms dead_col_pigeonhole_sound_fc
#print axioms binary_branch_case_split_sound_fc

end Erdos21
