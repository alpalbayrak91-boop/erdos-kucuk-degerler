-- SPDX-License-Identifier: MIT
-- STRAT-7B00CE4F78 / IS-BLG-4A30EC22: Pure-Init Lean 4 Formalization of:
-- 1) Constructive AG(2,3) [4,2,3]_3 Base Code & Universal Disjoint-Alphabet Lift
--    M_TA(4, q, 2) >= 9 * (q / 3) + (q % 3) = q + 6 * (q / 3) (OEIS A281899) for all q >= 1.
-- 2) Length-4 2-TA Intersection-Equivalence Transitivity & Multi-Component Strict d_min = 3 Law.
-- 3) Non-Constant Equidistant Coordinate Multiplicity <= 3 & Exact Budget Optimality Closure.
-- Zero sorry, zero decide, zero native_decide, zero custom axioms, zero meta-commands.

namespace TaCodeAg23LiftAndEquivalence

def agree4 (u v : Nat → Nat) : Nat :=
  (if u 0 = v 0 then 1 else 0) +
  (if u 1 = v 1 then 1 else 0) +
  (if u 2 = v 2 then 1 else 0) +
  (if u 3 = v 3 then 1 else 0)

theorem coord_comm (a b : Nat) :
    (if a = b then 1 else 0) = (if b = a then 1 else 0) := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun hba => h hba.symm
    simp [h, h']

theorem coord_triangle_overlap (a b c : Nat) :
    (if a = c then 1 else 0) + (if b = c then 1 else 0) ≤ 1 + (if a = b then 1 else 0) := by
  by_cases hac : a = c <;> by_cases hbc : b = c
  · have _hab : a = b := hac.trans hbc.symm
    simp only [hac, hbc, ↓reduceIte]; omega
  · simp only [hac, hbc, ↓reduceIte]; omega
  · simp only [hac, hbc, ↓reduceIte]; omega
  · simp only [hac, hbc, ↓reduceIte]; omega

theorem coord_descendant_sum_eq (a b c : Nat) (h : c = a ∨ c = b) :
    (if a = c then 1 else 0) + (if b = c then 1 else 0) = 1 + (if a = b then 1 else 0) := by
  rcases h with hca | hcb
  · rw [hca, coord_comm b a]
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> omega
  · rw [hcb]
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> omega

theorem coord_le_on_disjoint_partner (a b z c : Nat) (h : c = a ∨ c = b) (hne : z ≠ b) :
    (if z = c then 1 else 0) ≤ (if z = a then 1 else 0) := by
  rcases h with hca | hcb
  · rw [hca]; exact Nat.le_refl _
  · rw [hcb]; simp only [hne, ↓reduceIte]; omega

theorem agree4_self (u : Nat → Nat) : agree4 u u = 4 := by
  unfold agree4
  simp

theorem agree4_comm (u v : Nat → Nat) : agree4 u v = agree4 v u := by
  unfold agree4
  rw [coord_comm (u 0) (v 0), coord_comm (u 1) (v 1),
      coord_comm (u 2) (v 2), coord_comm (u 3) (v 3)]

theorem agree4_triangle_overlap (u v y : Nat → Nat) :
    agree4 u y + agree4 v y ≤ 4 + agree4 u v := by
  have c0 := coord_triangle_overlap (u 0) (v 0) (y 0)
  have c1 := coord_triangle_overlap (u 1) (v 1) (y 1)
  have c2 := coord_triangle_overlap (u 2) (v 2) (y 2)
  have c3 := coord_triangle_overlap (u 3) (v 3) (y 3)
  unfold agree4
  omega

theorem agree4_descendant_sum_eq (u v y : Nat → Nat)
    (hdesc : ∀ p, p < 4 → y p = u p ∨ y p = v p) :
    agree4 u y + agree4 v y = 4 + agree4 u v := by
  have c0 := coord_descendant_sum_eq (u 0) (v 0) (y 0) (hdesc 0 (by omega))
  have c1 := coord_descendant_sum_eq (u 1) (v 1) (y 1) (hdesc 1 (by omega))
  have c2 := coord_descendant_sum_eq (u 2) (v 2) (y 2) (hdesc 2 (by omega))
  have c3 := coord_descendant_sum_eq (u 3) (v 3) (y 3) (hdesc 3 (by omega))
  unfold agree4
  omega

theorem agree4_zero_of_disjoint (u v : Nat → Nat)
    (hdisj : ∀ p, p < 4 → u p ≠ v p) :
    agree4 u v = 0 := by
  have h0 := hdisj 0 (by omega)
  have h1 := hdisj 1 (by omega)
  have h2 := hdisj 2 (by omega)
  have h3 := hdisj 3 (by omega)
  unfold agree4
  simp [h0, h1, h2, h3]

theorem agree4_le_agree_on_disjoint_partner (u v z y : Nat → Nat)
    (hdesc : ∀ p, p < 4 → y p = u p ∨ y p = v p)
    (hdisj : ∀ p, p < 4 → z p ≠ v p) :
    agree4 z y ≤ agree4 z u := by
  have c0 := coord_le_on_disjoint_partner (u 0) (v 0) (z 0) (y 0) (hdesc 0 (by omega)) (hdisj 0 (by omega))
  have c1 := coord_le_on_disjoint_partner (u 1) (v 1) (z 1) (y 1) (hdesc 1 (by omega)) (hdisj 1 (by omega))
  have c2 := coord_le_on_disjoint_partner (u 2) (v 2) (z 2) (y 2) (hdesc 2 (by omega)) (hdisj 2 (by omega))
  have c3 := coord_le_on_disjoint_partner (u 3) (v 3) (z 3) (y 3) (hdesc 3 (by omega)) (hdisj 3 (by omega))
  unfold agree4
  omega

-- ============================================================================
-- SECTION 1: Constructive AG(2,3) [4,2,3]_3 Base Code (9 words over {0,1,2}^4)
-- ============================================================================

def ag23Word (idx p : Nat) : Nat :=
  let x := idx / 3
  let y := idx % 3
  if p = 0 then x
  else if p = 1 then y
  else if p = 2 then (x + y) % 3
  else if p = 3 then (2 * x + y) % 3
  else 0

theorem ag23_alphabet_bound (idx p : Nat) (hidx : idx < 9) :
    ag23Word idx p < 3 := by
  by_cases hp0 : p = 0
  · subst hp0; simp [ag23Word]; omega
  · by_cases hp1 : p = 1
    · subst hp1; simp [ag23Word]; omega
    · by_cases hp2 : p = 2
      · subst hp2; simp [ag23Word]; omega
      · by_cases hp3 : p = 3
        · subst hp3; simp [ag23Word]; omega
        · simp [ag23Word, hp0, hp1, hp2, hp3]

theorem ag23_pairwise_agree_eq_one (i j : Nat) (hi : i < 9) (hj : j < 9) (hne : i ≠ j) :
    agree4 (ag23Word i) (ag23Word j) = 1 := by
  have hi9 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  have hj9 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hi9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;>
    rfl

theorem ag23_mds_unique_on_two_coords
    (i j p1 p2 : Nat) (hi : i < 9) (hj : j < 9)
    (hp1 : p1 < 4) (hp2 : p2 < 4) (hp12 : p1 ≠ p2)
    (heq1 : ag23Word i p1 = ag23Word j p1)
    (heq2 : ag23Word i p2 = ag23Word j p2) :
    i = j := by
  by_cases hij : i = j
  · exact hij
  · exfalso
    have h1 := ag23_pairwise_agree_eq_one i j hi hj hij
    unfold agree4 at h1
    have hp1c : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
    have hp2c : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
    rcases hp1c with rfl | rfl | rfl | rfl <;>
      rcases hp2c with rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hp12)
    all_goals
      simp only [heq1, heq2, ↓reduceIte] at h1
      try (split at h1 <;> try (split at h1) <;> omega)
      try omega

-- ============================================================================
-- SECTION 2: Universal Disjoint-Alphabet Lift M_TA(4, q, 2) >= OEIS A281899(q)
-- ============================================================================

def ag23LiftedSize (q : Nat) : Nat := 9 * (q / 3) + (q % 3)

def ag23LiftedCode (q idx p : Nat) : Nat :=
  if idx < 9 * (q / 3) then
    3 * (idx / 9) + ag23Word (idx % 9) p
  else
    3 * (q / 3) + (idx - 9 * (q / 3))

theorem ag23LiftedSize_eq_oeis_a281899 (q : Nat) :
    ag23LiftedSize q = q + 6 * (q / 3) := by
  unfold ag23LiftedSize
  omega

theorem ag23Lifted_alphabet_valid (q idx p : Nat) (hidx : idx < ag23LiftedSize q) :
    ag23LiftedCode q idx p < q := by
  unfold ag23LiftedSize at hidx
  unfold ag23LiftedCode
  split
  · next hlt =>
    have hrem : idx % 9 < 9 := Nat.mod_lt idx (by omega)
    have hw : ag23Word (idx % 9) p < 3 := ag23_alphabet_bound (idx % 9) p hrem
    omega
  · next hge =>
    omega

theorem ag23Lifted_same_block_agree (q i j : Nat)
    (hi : i < 9 * (q / 3)) (hj : j < 9 * (q / 3))
    (hblk : i / 9 = j / 9) (hne : i ≠ j) :
    agree4 (ag23LiftedCode q i) (ag23LiftedCode q j) = 1 := by
  have hrem_ne : i % 9 ≠ j % 9 := by omega
  have hri : i % 9 < 9 := Nat.mod_lt i (by omega)
  have hrj : j % 9 < 9 := Nat.mod_lt j (by omega)
  have hbase := ag23_pairwise_agree_eq_one (i % 9) (j % 9) hri hrj hrem_ne
  have hpt : ∀ p, (ag23LiftedCode q i p = ag23LiftedCode q j p) ↔
      (ag23Word (i % 9) p = ag23Word (j % 9) p) := by
    intro p
    unfold ag23LiftedCode
    simp only [hi, hj, ↓reduceIte, hblk]
    omega
  unfold agree4 at hbase ⊢
  simp only [hpt 0, hpt 1, hpt 2, hpt 3]
  exact hbase

theorem ag23Lifted_diff_group_disjoint (q i j p : Nat)
    (_hi : i < ag23LiftedSize q) (_hj : j < ag23LiftedSize q) (hne : i ≠ j)
    (hdiff : ¬ (i < 9 * (q / 3) ∧ j < 9 * (q / 3) ∧ i / 9 = j / 9)) :
    ag23LiftedCode q i p ≠ ag23LiftedCode q j p := by
  unfold ag23LiftedCode
  by_cases hi_blk : i < 9 * (q / 3) <;> by_cases hj_blk : j < 9 * (q / 3)
  · have hblk_ne : i / 9 ≠ j / 9 := fun hb => hdiff ⟨hi_blk, hj_blk, hb⟩
    have hwi : ag23Word (i % 9) p < 3 := ag23_alphabet_bound (i % 9) p (Nat.mod_lt i (by omega))
    have hwj : ag23Word (j % 9) p < 3 := ag23_alphabet_bound (j % 9) p (Nat.mod_lt j (by omega))
    simp only [hi_blk, hj_blk, ↓reduceIte]
    omega
  · have hwi : ag23Word (i % 9) p < 3 := ag23_alphabet_bound (i % 9) p (Nat.mod_lt i (by omega))
    simp only [hi_blk, hj_blk, ↓reduceIte]
    omega
  · have hwj : ag23Word (j % 9) p < 3 := ag23_alphabet_bound (j % 9) p (Nat.mod_lt j (by omega))
    simp only [hi_blk, hj_blk, ↓reduceIte]
    omega
  · simp only [hi_blk, hj_blk, ↓reduceIte]
    omega

theorem ag23Lifted_is_2_traceable_universal
    (q i j z : Nat)
    (hi : i < ag23LiftedSize q) (hj : j < ag23LiftedSize q) (hz : z < ag23LiftedSize q)
    (hzi : z ≠ i) (hzj : z ≠ j)
    (y : Nat → Nat)
    (hdesc : ∀ p, p < 4 → y p = ag23LiftedCode q i p ∨ y p = ag23LiftedCode q j p) :
    agree4 (ag23LiftedCode q z) y < agree4 (ag23LiftedCode q i) y ∨
    agree4 (ag23LiftedCode q z) y < agree4 (ag23LiftedCode q j) y := by
  by_cases hij : i = j
  · subst hij
    have hy : ∀ p, p < 4 → y p = ag23LiftedCode q i p := by
      intro p hp
      rcases hdesc p hp with h | h <;> exact h
    have hai : agree4 (ag23LiftedCode q i) y = 4 := by
      have h0 := hy 0 (by omega); have h1 := hy 1 (by omega)
      have h2 := hy 2 (by omega); have h3 := hy 3 (by omega)
      unfold agree4; simp [h0, h1, h2, h3]
    by_cases hsame_zi : i < 9 * (q / 3) ∧ z < 9 * (q / 3) ∧ i / 9 = z / 9
    · have haz : agree4 (ag23LiftedCode q z) y = agree4 (ag23LiftedCode q z) (ag23LiftedCode q i) := by
        have h0 := hy 0 (by omega); have h1 := hy 1 (by omega)
        have h2 := hy 2 (by omega); have h3 := hy 3 (by omega)
        unfold agree4; simp [h0, h1, h2, h3]
      have h1 := ag23Lifted_same_block_agree q z i hsame_zi.2.1 hsame_zi.1 hsame_zi.2.2.symm hzi
      left; omega
    · have hdisj : ∀ p, p < 4 → ag23LiftedCode q z p ≠ y p := by
        intro p hp
        rw [hy p hp]
        exact ag23Lifted_diff_group_disjoint q z i p hz hi hzi
          (fun h => hsame_zi ⟨h.2.1, h.1, h.2.2.symm⟩)
      have haz := agree4_zero_of_disjoint (ag23LiftedCode q z) y hdisj
      left; omega
  · by_cases hsame_ij : i < 9 * (q / 3) ∧ j < 9 * (q / 3) ∧ i / 9 = j / 9
    · have hag_ij := ag23Lifted_same_block_agree q i j hsame_ij.1 hsame_ij.2.1 hsame_ij.2.2 hij
      have hsum := agree4_descendant_sum_eq (ag23LiftedCode q i) (ag23LiftedCode q j) y hdesc
      by_cases hsame_zi : z < 9 * (q / 3) ∧ z / 9 = i / 9
      · have hag_iz := ag23Lifted_same_block_agree q i z hsame_ij.1 hsame_zi.1 hsame_zi.2.symm hzi.symm
        have hag_jz := ag23Lifted_same_block_agree q j z hsame_ij.2.1 hsame_zi.1
          (hsame_ij.2.2.symm.trans hsame_zi.2.symm) hzj.symm
        have htri_i := agree4_triangle_overlap (ag23LiftedCode q i) (ag23LiftedCode q z) y
        have htri_j := agree4_triangle_overlap (ag23LiftedCode q j) (ag23LiftedCode q z) y
        omega
      · have hdisj_zi : ∀ p, p < 4 → ag23LiftedCode q z p ≠ ag23LiftedCode q i p :=
          fun p _ => ag23Lifted_diff_group_disjoint q z i p hz hi hzi
            (fun h => hsame_zi ⟨h.1, h.2.2⟩)
        have hdisj_zj : ∀ p, p < 4 → ag23LiftedCode q z p ≠ ag23LiftedCode q j p :=
          fun p _ => ag23Lifted_diff_group_disjoint q z j p hz hj hzj
            (fun h => hsame_zi ⟨h.1, h.2.2.trans hsame_ij.2.2.symm⟩)
        have hdisj_zy : ∀ p, p < 4 → ag23LiftedCode q z p ≠ y p := by
          intro p hp
          rcases hdesc p hp with h | h <;> rw [h]
          · exact hdisj_zi p hp
          · exact hdisj_zj p hp
        have haz := agree4_zero_of_disjoint (ag23LiftedCode q z) y hdisj_zy
        omega
    · have hdisj_ij : ∀ p, p < 4 → ag23LiftedCode q i p ≠ ag23LiftedCode q j p :=
        fun p _ => ag23Lifted_diff_group_disjoint q i j p hi hj hij hsame_ij
      have hag_ij := agree4_zero_of_disjoint (ag23LiftedCode q i) (ag23LiftedCode q j) hdisj_ij
      have hsum := agree4_descendant_sum_eq (ag23LiftedCode q i) (ag23LiftedCode q j) y hdesc
      by_cases hsame_zi : z < 9 * (q / 3) ∧ i < 9 * (q / 3) ∧ z / 9 = i / 9
      · have hnot_zj : ¬ (z < 9 * (q / 3) ∧ j < 9 * (q / 3) ∧ z / 9 = j / 9) :=
          fun h => hsame_ij ⟨hsame_zi.2.1, h.2.1, hsame_zi.2.2.symm.trans h.2.2⟩
        have hdisj_zj : ∀ p, p < 4 → ag23LiftedCode q z p ≠ ag23LiftedCode q j p :=
          fun p _ => ag23Lifted_diff_group_disjoint q z j p hz hj hzj hnot_zj
        have hle := agree4_le_agree_on_disjoint_partner
          (ag23LiftedCode q i) (ag23LiftedCode q j) (ag23LiftedCode q z) y hdesc hdisj_zj
        have hag_zi := ag23Lifted_same_block_agree q z i hsame_zi.1 hsame_zi.2.1 hsame_zi.2.2 hzi
        omega
      · by_cases hsame_zj : z < 9 * (q / 3) ∧ j < 9 * (q / 3) ∧ z / 9 = j / 9
        · have hdisj_zi : ∀ p, p < 4 → ag23LiftedCode q z p ≠ ag23LiftedCode q i p :=
            fun p _ => ag23Lifted_diff_group_disjoint q z i p hz hi hzi hsame_zi
          have hdesc_swap : ∀ p, p < 4 → y p = ag23LiftedCode q j p ∨ y p = ag23LiftedCode q i p := by
            intro p hp; exact (hdesc p hp).symm
          have hle := agree4_le_agree_on_disjoint_partner
            (ag23LiftedCode q j) (ag23LiftedCode q i) (ag23LiftedCode q z) y hdesc_swap hdisj_zi
          have hag_zj := ag23Lifted_same_block_agree q z j hsame_zj.1 hsame_zj.2.1 hsame_zj.2.2 hzj
          omega
        · have hdisj_zi : ∀ p, p < 4 → ag23LiftedCode q z p ≠ ag23LiftedCode q i p :=
            fun p _ => ag23Lifted_diff_group_disjoint q z i p hz hi hzi hsame_zi
          have hdisj_zj : ∀ p, p < 4 → ag23LiftedCode q z p ≠ ag23LiftedCode q j p :=
            fun p _ => ag23Lifted_diff_group_disjoint q z j p hz hj hzj hsame_zj
          have hdisj_zy : ∀ p, p < 4 → ag23LiftedCode q z p ≠ y p := by
            intro p hp
            rcases hdesc p hp with h | h <;> rw [h]
            · exact hdisj_zi p hp
            · exact hdisj_zj p hp
          have haz := agree4_zero_of_disjoint (ag23LiftedCode q z) y hdisj_zy
          omega

-- ============================================================================
-- SECTION 3: Intersection Transitivity & Multi-Component Strict d_min = 3 Law
-- ============================================================================

theorem len4_2ta_disjoint_pair_forbids_cross_bridge
    (a b z : Nat → Nat)
    (hab : ∀ p, p < 4 → a p ≠ b p)
    (p1 p2 : Nat) (hp1 : p1 < 4) (hp2 : p2 < 4)
    (hza : z p1 = a p1) (hzb : z p2 = b p2) :
    ∃ y : Nat → Nat,
      (∀ p, p < 4 → y p = a p ∨ y p = b p) ∧
      agree4 a y = 2 ∧ agree4 b y = 2 ∧ 2 ≤ agree4 z y := by
  have hp12 : p1 ≠ p2 := by
    intro heq; subst heq; exact hab p1 hp1 (hza.symm.trans hzb)
  let q1 : Nat := if 0 ≠ p1 ∧ 0 ≠ p2 then 0 else if 1 ≠ p1 ∧ 1 ≠ p2 then 1 else 2
  let y : Nat → Nat := fun p => if p = p1 ∨ p = q1 then a p else b p
  refine ⟨y, ?_, ?_⟩
  · intro p _
    dsimp [y]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h0 := hab 0 (by omega); have h1 := hab 1 (by omega)
    have h2 := hab 2 (by omega); have h3 := hab 3 (by omega)
    have h0' : b 0 ≠ a 0 := fun h => h0 h.symm
    have h1' : b 1 ≠ a 1 := fun h => h1 h.symm
    have h2' : b 2 ≠ a 2 := fun h => h2 h.symm
    have h3' : b 3 ≠ a 3 := fun h => h3 h.symm
    unfold agree4
    dsimp [y, q1]
    have hp1c : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
    have hp2c : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
    rcases hp1c with rfl | rfl | rfl | rfl <;>
      rcases hp2c with rfl | rfl | rfl | rfl <;>
      (try omega) <;>
      (simp [h0, h1, h2, h3, h0', h1', h2', h3', hza, hzb]; try (split <;> try split <;> omega); try omega)

theorem len4_2ta_intersection_transitive
    (a b z : Nat → Nat)
    (h2ta : ∀ y : Nat → Nat,
      (∀ p, p < 4 → y p = a p ∨ y p = b p) →
      agree4 z y < agree4 a y ∨ agree4 z y < agree4 b y)
    (p1 p2 : Nat) (hp1 : p1 < 4) (hp2 : p2 < 4)
    (hza : z p1 = a p1) (hzb : z p2 = b p2) :
    a 0 = b 0 ∨ a 1 = b 1 ∨ a 2 = b 2 ∨ a 3 = b 3 := by
  by_cases h0 : a 0 = b 0
  · exact Or.inl h0
  · by_cases h1 : a 1 = b 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : a 2 = b 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : a 3 = b 3
        · exact Or.inr (Or.inr (Or.inr h3))
        · exfalso
          have hab : ∀ p, p < 4 → a p ≠ b p := by
            intro p hp
            have hpc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
            rcases hpc with rfl | rfl | rfl | rfl <;> assumption
          obtain ⟨y, hdesc, ha2, hb2, hz2⟩ :=
            len4_2ta_disjoint_pair_forbids_cross_bridge a b z hab p1 p2 hp1 hp2 hza hzb
          have hviol := h2ta y hdesc
          omega

theorem len4_2ta_multicomponent_forbids_agree_ge_two
    (u v c2 : Nat → Nat)
    (hdisj : ∀ p, p < 4 → u p ≠ c2 p)
    (p1 p2 : Nat) (hp1 : p1 < 4) (hp2 : p2 < 4) (hp12 : p1 ≠ p2)
    (huv1 : v p1 = u p1) (huv2 : v p2 = u p2) :
    ∃ y : Nat → Nat,
      (∀ p, p < 4 → y p = u p ∨ y p = c2 p) ∧
      agree4 u y = 2 ∧ agree4 c2 y = 2 ∧ 2 ≤ agree4 v y := by
  let y : Nat → Nat := fun p => if p = p1 ∨ p = p2 then u p else c2 p
  refine ⟨y, ?_, ?_⟩
  · intro p _
    dsimp [y]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h0 := hdisj 0 (by omega); have h1 := hdisj 1 (by omega)
    have h2 := hdisj 2 (by omega); have h3 := hdisj 3 (by omega)
    have h0' : c2 0 ≠ u 0 := fun h => h0 h.symm
    have h1' : c2 1 ≠ u 1 := fun h => h1 h.symm
    have h2' : c2 2 ≠ u 2 := fun h => h2 h.symm
    have h3' : c2 3 ≠ u 3 := fun h => h3 h.symm
    unfold agree4
    dsimp [y]
    have hp1c : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
    have hp2c : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
    rcases hp1c with rfl | rfl | rfl | rfl <;>
      rcases hp2c with rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hp12) <;>
      (simp [h0, h1, h2, h3, h0', h1', h2', h3', huv1, huv2]; try (split <;> try split <;> omega); try omega)

theorem exists_hit_coord123 (w z : Nat → Nat)
    (hne0 : w 0 ≠ z 0) (hag : 1 ≤ agree4 w z) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 3 ∧ w p = z p := by
  unfold agree4 at hag
  simp only [hne0, ↓reduceIte] at hag
  by_cases h1 : w 1 = z 1
  · exact ⟨1, by omega, by omega, h1⟩
  · by_cases h2 : w 2 = z 2
    · exact ⟨2, by omega, by omega, h2⟩
    · by_cases h3 : w 3 = z 3
      · exact ⟨3, by omega, by omega, h3⟩
      · simp [h1, h2, h3] at hag

theorem agree4_ge_two_of_coord0_and_pos (u v : Nat → Nat) (p : Nat)
    (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (h0 : u 0 = v 0) (hp : u p = v p) :
    2 ≤ agree4 u v := by
  unfold agree4
  have hpc : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hpc with rfl | rfl | rfl
  · simp only [h0, hp, ↓reduceIte]; omega
  · simp only [h0, hp, ↓reduceIte]; omega
  · simp only [h0, hp, ↓reduceIte]; omega

theorem equidistant_nonconstant_coord0_mult_le_three
    (w1 w2 w3 w4 z : Nat → Nat)
    (hx1 : w1 0 = w2 0) (hx2 : w2 0 = w3 0) (hx3 : w3 0 = w4 0)
    (hz0 : w1 0 ≠ z 0)
    (h12 : agree4 w1 w2 = 1) (h13 : agree4 w1 w3 = 1) (h14 : agree4 w1 w4 = 1)
    (h23 : agree4 w2 w3 = 1) (h24 : agree4 w2 w4 = 1) (h34 : agree4 w3 w4 = 1)
    (hz1 : 1 ≤ agree4 w1 z) (hz2 : 1 ≤ agree4 w2 z)
    (hz3 : 1 ≤ agree4 w3 z) (hz4 : 1 ≤ agree4 w4 z) :
    False := by
  have h20 : w2 0 ≠ z 0 := by rw [← hx1]; exact hz0
  have h30 : w3 0 ≠ z 0 := by rw [← hx2, ← hx1]; exact hz0
  have h40 : w4 0 ≠ z 0 := by rw [← hx3, ← hx2, ← hx1]; exact hz0
  have h13_0 : w1 0 = w3 0 := hx1.trans hx2
  have h14_0 : w1 0 = w4 0 := h13_0.trans hx3
  have h24_0 : w2 0 = w4 0 := hx2.trans hx3
  obtain ⟨p1, hp1a, hp1b, he1⟩ := exists_hit_coord123 w1 z hz0 hz1
  obtain ⟨p2, hp2a, hp2b, he2⟩ := exists_hit_coord123 w2 z h20 hz2
  obtain ⟨p3, hp3a, hp3b, he3⟩ := exists_hit_coord123 w3 z h30 hz3
  obtain ⟨p4, hp4a, hp4b, he4⟩ := exists_hit_coord123 w4 z h40 hz4
  have hpig : p1 = p2 ∨ p1 = p3 ∨ p1 = p4 ∨ p2 = p3 ∨ p2 = p4 ∨ p3 = p4 := by omega
  rcases hpig with rfl | rfl | rfl | rfl | rfl | rfl
  · have := agree4_ge_two_of_coord0_and_pos w1 w2 p1 hp1a hp1b hx1 (he1.trans he2.symm); omega
  · have := agree4_ge_two_of_coord0_and_pos w1 w3 p1 hp1a hp1b h13_0 (he1.trans he3.symm); omega
  · have := agree4_ge_two_of_coord0_and_pos w1 w4 p1 hp1a hp1b h14_0 (he1.trans he4.symm); omega
  · have := agree4_ge_two_of_coord0_and_pos w2 w3 p2 hp2a hp2b hx2 (he2.trans he3.symm); omega
  · have := agree4_ge_two_of_coord0_and_pos w2 w4 p2 hp2a hp2b h24_0 (he2.trans he4.symm); omega
  · have := agree4_ge_two_of_coord0_and_pos w3 w4 p3 hp3a hp3b hx3 (he3.trans he4.symm); omega

theorem mta_4_q_2_exact_budget_closure
    (q a Srem Krem : Nat) (_hq : 1 ≤ q) (ha : 3 * a ≤ q)
    (hS : Srem ≤ 4 * (q - 3 * a))
    (hK_lt : a < q / 3 → 11 * Krem ≤ 6 * Srem)
    (hK_eq : a = q / 3 → 4 * Krem ≤ Srem + 1) :
    9 * a + Krem ≤ ag23LiftedSize q := by
  unfold ag23LiftedSize
  by_cases heq : a = q / 3
  · have h1 := hK_eq heq
    omega
  · have hlt : a < q / 3 := by omega
    have h2 := hK_lt hlt
    omega

end TaCodeAg23LiftAndEquivalence
