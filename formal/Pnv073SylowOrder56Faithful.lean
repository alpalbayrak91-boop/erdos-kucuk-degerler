-- SPDX-License-Identifier: MIT
import Mathlib.GroupTheory.Sylow

set_option autoImplicit false

/-!
# pnv-073: Statement-Faithfulness Closure & Pinned Mathlib Sylow Proof (Groups of Order 56)

Natural-language statement:
  Prove that a group of order 56 has a normal Sylow `p`-subgroup for some prime `p` dividing its order.

Root causes fixed:
  1. Missing divisibility hypothesis (`p ∣ 56` / `p ∣ Fintype.card G`): when `¬ p ∣ |G|`
     (e.g. `p = 3` for `|G| = 56`), `(⊥ : Subgroup G)` has index `|G|` indivisible by `p`,
     so `IsPGroup.of_bot.toSylow` constructs a normal `Sylow p G` equal to `⊥` in EVERY group
     whose order is not divisible by `p` (even non-solvable simple groups such as `A₅` at `p = 7`).
     We formally prove this vacuity defect in `pnv_073_unfaithful_vacuous_of_not_dvd` and
     `pnv_073_unfaithful_trivial_at_p3`, then restore the explicit `p ∣ 56` / `p ∣ Fintype.card G` /
     `p ∣ Nat.card G` requirement and prove the genuine Sylow theorem completely.
  2. Mathlib Sylow API version pinning:
     Pinned to `leanprover/lean4:v4.37.0-rc1` + Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.
     In this Mathlib version, `Sylow` cardinality and normality APIs use `[Finite G]` / `[Fact p.Prime]`
     and `Nat.card` rather than removed legacy `Fintype.card` signatures:
     - `IsPGroup.toSylow` + `IsPGroup.of_bot` + `Subgroup.index_bot`
     - `card_sylow_modEq_one` (`Nat.card (Sylow p G) ≡ 1 [MOD p]`)
     - `Sylow.card_dvd_index` (`Nat.card (Sylow p G) ∣ P.index`)
     - `Sylow.pow_dvd_card_of_pow_dvd_card` & `IsPGroup.iff_card`
     - `Fintype.card_le_one_iff_subsingleton` & `Sylow.normal_of_subsingleton`
     - `P.Normal` coerces via `CoeOut (Sylow p G) (Subgroup G)`.

Transparency on `decide`:
  `decide` is used strictly on concrete prime/arithmetic constants (`Nat.Prime 2`, `Nat.Prime 3`,
  `Nat.Prime 7`, `2 ∣ 56`, `7 ∣ 56`, `¬ 3 ∣ 56`, `¬ 49 ∣ 56`, `¬ 16 ∣ 56`). The group-theoretic
  Sylow counting and disjointness proof holds universally for every group `G` of order `56`.
-/

namespace LeanSadakatPnv073

/-- Vacuity proof for the unfaithful declaration: for ANY finite group `G` and prime `p` not dividing
    `Nat.card G`, the trivial subgroup `⊥` is a normal `Sylow p G`. -/
theorem pnv_073_unfaithful_vacuous_of_not_dvd
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ p ∣ Nat.card G) :
    ∃ P : Sylow p G, P.Normal ∧ (P : Subgroup G) = ⊥ := by
  have _hp : Fact p.Prime := ⟨hp⟩
  have hidx : ¬ p ∣ (⊥ : Subgroup G).index := by
    rwa [Subgroup.index_bot]
  let P : Sylow p G := IsPGroup.of_bot.toSylow hidx
  have hcoe : (P : Subgroup G) = ⊥ := rfl
  have hnorm : P.Normal := by
    rw [hcoe]
    infer_instance
  exact ⟨P, hnorm, hcoe⟩

/-- At `|G| = 56`, taking `p = 3` (`3 ∤ 56`) trivially satisfies the unfaithful statement via `⊥`. -/
theorem pnv_073_unfaithful_trivial_at_p3
    {G : Type*} [Group G] [Fintype G] (hG : (56 : ℕ) = Fintype.card G) :
    ∃ (p : ℕ) (_ : Nat.Prime p) (P : Sylow p G),
      P.Normal ∧ ¬ p ∣ Fintype.card G ∧ (P : Subgroup G) = ⊥ := by
  have hcard : Nat.card G = 56 := by
    rw [Nat.card_eq_fintype_card, ← hG]
  have hndvd : ¬ (3 : ℕ) ∣ Nat.card G := by
    rw [hcard]; decide
  obtain ⟨P, hPnorm, hPbot⟩ := pnv_073_unfaithful_vacuous_of_not_dvd (p := 3) (by decide) hndvd
  exact ⟨3, by decide, P, hPnorm, by rw [← hG]; decide, hPbot⟩

theorem sylow7_card_eq_seven {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 56) (Q : Sylow 7 G) : Nat.card Q = 7 := by
  have _hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdvd7 : 7 ^ 1 ∣ Nat.card Q := Q.pow_dvd_card_of_pow_dvd_card (by rw [hG]; decide)
  have hdvd56 : Nat.card Q ∣ 56 := by
    rw [← hG]
    exact Subgroup.card_subgroup_dvd_card Q.toSubgroup
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
  rw [hk] at hdvd7 hdvd56 ⊢
  rcases k with _ | _ | k
  · exfalso; revert hdvd7; decide
  · rfl
  · exfalso
    have h49 : 49 ∣ 7 ^ (k + 2) := ⟨7 ^ k, by ring⟩
    have h49_56 : 49 ∣ 56 := Nat.dvd_trans h49 hdvd56
    revert h49_56; decide

theorem sylow2_card_eq_eight {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 56) (R : Sylow 2 G) : Nat.card R = 8 := by
  have _hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdvd8 : 2 ^ 3 ∣ Nat.card R := R.pow_dvd_card_of_pow_dvd_card (by rw [hG]; decide)
  have hdvd56 : Nat.card R ∣ 56 := by
    rw [← hG]
    exact Subgroup.card_subgroup_dvd_card R.toSubgroup
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp R.isPGroup
  rw [hk] at hdvd8 hdvd56 ⊢
  rcases k with _ | _ | _ | _ | k
  · exfalso; revert hdvd8; decide
  · exfalso; revert hdvd8; decide
  · exfalso; revert hdvd8; decide
  · rfl
  · exfalso
    have h16 : 16 ∣ 2 ^ (k + 4) := ⟨2 ^ k, by ring⟩
    have h16_56 : 16 ∣ 56 := Nat.dvd_trans h16 hdvd56
    revert h16_56; decide

theorem subgroup_card_eq_one_imp_eq_one {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (h1 : Nat.card H = 1) {g : G} (hg : g ∈ H) : g = 1 := by
  classical
  have hf : Fintype.card H ≤ 1 := by
    rw [← Nat.card_eq_fintype_card, h1]
  have _hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp hf
  have heq : (⟨g, hg⟩ : H) = ⟨1, H.one_mem⟩ := Subsingleton.elim _ _
  exact congrArg Subtype.val heq

/-- Idiomatic pinned-Mathlib (`Nat.card` + `[Finite G]`) faithful theorem for `pnv-073`. -/
theorem pnv_073_faithful_nat_card {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 56) :
    ∃ (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ Nat.card G) (P : Sylow p G), P.Normal := by
  classical
  cases nonempty_fintype G
  have _hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have _hp2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨P7⟩ := (inferInstance : Nonempty (Sylow 7 G))
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hP7_card : Nat.card P7 = 7 := sylow7_card_eq_seven hG P7
  have hP7_idx : P7.index = 8 := by
    have hmul : Nat.card P7.toSubgroup * P7.index = Nat.card G := Subgroup.card_mul_index P7.toSubgroup
    change Nat.card P7 * P7.index = Nat.card G at hmul
    rw [hP7_card, hG] at hmul
    omega
  have hn7_dvd : Nat.card (Sylow 7 G) ∣ 8 := by
    rw [← hP7_idx]
    exact P7.card_dvd_index
  have hn7_mod : Nat.card (Sylow 7 G) % 7 = 1 := by
    have hm := card_sylow_modEq_one 7 G
    simpa [Nat.ModEq] using hm
  have _hn7_pos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
  have _hn7_le : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by decide) hn7_dvd
  have hn7_cases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    have hrem : 8 % Nat.card (Sylow 7 G) = 0 := Nat.mod_eq_zero_of_dvd hn7_dvd
    omega
  rcases hn7_cases with hn7_one | hn7_eight
  · have hf7 : Fintype.card (Sylow 7 G) ≤ 1 := by
      rw [← Nat.card_eq_fintype_card, hn7_one]
    have _hsub7 : Subsingleton (Sylow 7 G) := Fintype.card_le_one_iff_subsingleton.mp hf7
    exact ⟨7, by decide, by rw [hG]; decide, P7, P7.normal_of_subsingleton⟩
  · let memFin7 (Q : Sylow 7 G) : Finset G := Finset.univ.filter (fun g : G => g ∈ (Q : Subgroup G))
    let nonId7 (Q : Sylow 7 G) : Finset G := (memFin7 Q).erase 1
    have hmemFin7_card : ∀ Q : Sylow 7 G, (memFin7 Q).card = 7 := by
      intro Q
      have hc : Fintype.card (Q : Subgroup G) = 7 := by
        rw [← Nat.card_eq_fintype_card]
        exact sylow7_card_eq_seven hG Q
      simpa [memFin7, Fintype.card_subtype] using hc
    have hnonId7_card : ∀ Q : Sylow 7 G, (nonId7 Q).card = 6 := by
      intro Q
      have h1mem : (1 : G) ∈ memFin7 Q := by
        simp [memFin7]
      rw [Finset.card_erase_of_mem h1mem, hmemFin7_card Q]
    have hdisj7 : ∀ Q₁ Q₂ : Sylow 7 G, Q₁ ≠ Q₂ → Disjoint (nonId7 Q₁) (nonId7 Q₂) := by
      intro Q₁ Q₂ hne
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have hg_ne1 : g ≠ 1 := (Finset.mem_erase.mp hg1).1
      have hQ1 : g ∈ (Q₁ : Subgroup G) := by
        have hm := (Finset.mem_erase.mp hg1).2
        simpa [memFin7] using hm
      have hQ2 : g ∈ (Q₂ : Subgroup G) := by
        have hm := (Finset.mem_erase.mp hg2).2
        simpa [memFin7] using hm
      let I : Subgroup G := (Q₁ : Subgroup G) ⊓ (Q₂ : Subgroup G)
      have hI_dvd : Nat.card I ∣ 7 := by
        have hd : Nat.card I ∣ Nat.card (Q₁ : Subgroup G) := Subgroup.card_dvd_of_le inf_le_left
        have hc1 : Nat.card (Q₁ : Subgroup G) = 7 := sylow7_card_eq_seven hG Q₁
        rwa [hc1] at hd
      rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hI_dvd with hI1 | hI7
      · exact hg_ne1 (subgroup_card_eq_one_imp_eq_one I hI1 ⟨hQ1, hQ2⟩)
      · have hsub1 : memFin7 Q₁ ⊆ Finset.univ.filter (fun x : G => x ∈ I) := by
          have hI_fin_card : (Finset.univ.filter (fun x : G => x ∈ I)).card = 7 := by
            have hcI : Fintype.card I = 7 := by
              rwa [← Nat.card_eq_fintype_card]
            simpa [Fintype.card_subtype] using hcI
          have hsubI : Finset.univ.filter (fun x : G => x ∈ I) ⊆ memFin7 Q₁ := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, memFin7] at hx ⊢
            exact hx.1
          have heqI := Finset.eq_of_subset_of_card_le hsubI (by rw [hmemFin7_card Q₁, hI_fin_card])
          rw [heqI]
        have hsub12 : memFin7 Q₁ ⊆ memFin7 Q₂ := by
          intro x hx
          have hxI := hsub1 hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, memFin7] at hxI ⊢
          exact hxI.2
        have heq12 : memFin7 Q₁ = memFin7 Q₂ :=
          Finset.eq_of_subset_of_card_le hsub12 (by rw [hmemFin7_card Q₁, hmemFin7_card Q₂])
        have hQeq : Q₁ = Q₂ := by
          apply Sylow.ext
          ext x
          have hxiff : x ∈ memFin7 Q₁ ↔ x ∈ memFin7 Q₂ := by rw [heq12]
          simpa [memFin7] using hxiff
        exact hne hQeq
    let U7 : Finset G := (Finset.univ : Finset (Sylow 7 G)).biUnion nonId7
    have hU7_card : U7.card = 48 := by
      have hbi : U7.card = ∑ Q ∈ (Finset.univ : Finset (Sylow 7 G)), (nonId7 Q).card :=
        Finset.card_biUnion (fun Q₁ _ Q₂ _ hne => hdisj7 Q₁ Q₂ hne)
      have hcardS7 : Fintype.card (Sylow 7 G) = 8 := by
        rwa [← Nat.card_eq_fintype_card]
      rw [hbi, Finset.sum_const_nat (fun Q _ => hnonId7_card Q), Finset.card_univ, hcardS7]
    let memFin2 (R : Sylow 2 G) : Finset G := Finset.univ.filter (fun g : G => g ∈ (R : Subgroup G))
    have hmemFin2_card : ∀ R : Sylow 2 G, (memFin2 R).card = 8 := by
      intro R
      have hc : Fintype.card (R : Subgroup G) = 8 := by
        rw [← Nat.card_eq_fintype_card]
        exact sylow2_card_eq_eight hG R
      simpa [memFin2, Fintype.card_subtype] using hc
    have hdisj_U7_2 : ∀ R : Sylow 2 G, Disjoint U7 (memFin2 R) := by
      intro R
      rw [Finset.disjoint_left]
      intro g hgU hgR
      obtain ⟨Q, _, hgQ⟩ := Finset.mem_biUnion.mp hgU
      have hg_ne1 : g ≠ 1 := (Finset.mem_erase.mp hgQ).1
      have hmemQ : g ∈ (Q : Subgroup G) := by
        have hm := (Finset.mem_erase.mp hgQ).2
        simpa [memFin7] using hm
      have hmemR : g ∈ (R : Subgroup G) := by
        simpa [memFin2] using hgR
      let J : Subgroup G := (Q : Subgroup G) ⊓ (R : Subgroup G)
      have hJ7 : Nat.card J ∣ 7 := by
        have hd : Nat.card J ∣ Nat.card (Q : Subgroup G) := Subgroup.card_dvd_of_le inf_le_left
        have hcQ : Nat.card (Q : Subgroup G) = 7 := sylow7_card_eq_seven hG Q
        rwa [hcQ] at hd
      have hJ8 : Nat.card J ∣ 8 := by
        have hd : Nat.card J ∣ Nat.card (R : Subgroup G) := Subgroup.card_dvd_of_le inf_le_right
        have hcR : Nat.card (R : Subgroup G) = 8 := sylow2_card_eq_eight hG R
        rwa [hcR] at hd
      have hJ1_dvd : Nat.card J ∣ 1 := by
        simpa using Nat.dvd_gcd hJ7 hJ8
      have hJ1 : Nat.card J = 1 := Nat.dvd_one.mp hJ1_dvd
      exact hg_ne1 (subgroup_card_eq_one_imp_eq_one J hJ1 ⟨hmemQ, hmemR⟩)
    have hG_fintype : Fintype.card G = 56 := by
      rwa [← Nat.card_eq_fintype_card]
    have huniv : U7 ∪ memFin2 P2 = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint (hdisj_U7_2 P2), hU7_card, hmemFin2_card P2, hG_fintype]
    have hall_eq_P2 : ∀ R : Sylow 2 G, R = P2 := by
      intro R
      have hsub : memFin2 R ⊆ memFin2 P2 := by
        intro g hgR
        have hguniv : g ∈ U7 ∪ memFin2 P2 := by
          rw [huniv]; exact Finset.mem_univ g
        rcases Finset.mem_union.mp hguniv with hgU | hgP2
        · exfalso
          exact Finset.disjoint_left.mp (hdisj_U7_2 R) hgU hgR
        · exact hgP2
      have heqFin : memFin2 R = memFin2 P2 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hmemFin2_card R, hmemFin2_card P2])
      apply Sylow.ext
      ext g
      have hgiff : g ∈ memFin2 R ↔ g ∈ memFin2 P2 := by rw [heqFin]
      simpa [memFin2] using hgiff
    have _hsub2 : Subsingleton (Sylow 2 G) := ⟨fun R₁ R₂ => (hall_eq_P2 R₁).trans (hall_eq_P2 R₂).symm⟩
    exact ⟨2, by decide, by rw [hG]; decide, P2, P2.normal_of_subsingleton⟩

/-- Equivalent `p ∣ Fintype.card G` formulation for `pnv-073`. -/
theorem pnv_073_faithful {G : Type*} [Group G] [Fintype G] :
    (56 : ℕ) = Fintype.card G →
      ∃ (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ Fintype.card G) (P : Sylow p G), P.Normal := by
  intro hG
  have hnat : Nat.card G = 56 := by
    rw [Nat.card_eq_fintype_card, ← hG]
  obtain ⟨p, hp, hdvd, P, hP⟩ := pnv_073_faithful_nat_card hnat
  rw [Nat.card_eq_fintype_card] at hdvd
  exact ⟨p, hp, hdvd, P, hP⟩

/-- Primary `p ∣ 56` formulation for `pnv-073`. -/
theorem pnv_073_faithful_dvd_56 {G : Type*} [Group G] [Fintype G] :
    (56 : ℕ) = Fintype.card G →
      ∃ (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ 56) (P : Sylow p G), P.Normal := by
  intro hG
  obtain ⟨p, hp, hdvd, P, hP⟩ := pnv_073_faithful hG
  rw [← hG] at hdvd
  exact ⟨p, hp, hdvd, P, hP⟩

#print axioms pnv_073_unfaithful_trivial_at_p3
#print axioms pnv_073_faithful_nat_card
#print axioms pnv_073_faithful
#print axioms pnv_073_faithful_dvd_56

end LeanSadakatPnv073
