-- SPDX-License-Identifier: MIT
/-
  FoxSchildkrautGapAndTreeSlidingSoundness.lean

  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
  ORCID: 0009-0008-9737-4477

  WHAT THIS FILE PROVES (100% Universal Pure-Init Lean 4.36.0, zero sorry, zero decide):
  1. Universal Fox-Schildkraut r-Gap Span Sandwich & Offset Monotonicity Theorems
     (`r_gap_span_lower`, `r_gap_span_upper`, `r_gap_span_sandwich`,
     `nearly_consec_span_sandwich`, `r_gap_offset_lower`):
     For every gap bound `r`, step count `m : Nat`, and integer sequence
     `a : Nat -> Nat` satisfying `IsRGap r a m` (`a i + 1 <= a (i + 1)` and
     `a (i + 1) <= a i + r` for all `i < m`), we have
       a 0 + m <= a m   and   a m <= a 0 + r * m.
     In particular, for nearly consecutive sequences (`r = 2`, Fox-Schildkraut
     arXiv:2608.20533), `a 0 + m <= a m <= a 0 + 2 * m`.
  2. Universal 2-CNF Mixed-Ramsey Encoding Soundness (`nearly_consec_two_cnf_hit`):
     For every nearly consecutive sequence `IsRGap 2 a m` and every integer `v`
     inside `[a 0, a m - 1]` (`a 0 <= v` and `v + 1 <= a m`), there exists an index
     `i <= m` such that `a i = v` or `a i = v + 1` (no two consecutive integers
     can both be omitted).
  3. Universal Translation Invariance & Parity-Block Decoupling Theorems
     (`hasKAP_preshift_iff`, `even_diff_ap_same_parity`,
     `same_parity_six_block_avoids_seven_ap`):
     Shifting a subset by `c` preserves `k`-AP containment bijectively; every
     arithmetic progression of even common difference `2 * q` stays inside a single
     parity residue class (`(a + j * (2 * q)) % 2 = a % 2`); and no 7-term
     arithmetic progression with step `d >= 2` fits inside a 6-element same-parity
     run `[b, b + 10]`.
  4. Universal Independent-Set Token-Sliding (`TS(G, k)`) Twin-Leaf Disconnection
     and Pendant-P2 Ear Parking Theorems (`twin_leaf_pair_valid`,
     `twin_leaf_pair_ts2_isolated`, `twin_leaf_fourth_vertex_disconnected`,
     `pendant_p2_ear_slide_to_leaf`):
     - On every symmetric graph with two distinct degree-1 leaves `l1, l2` sharing
       support vertex `u` and any fourth vertex `z` outside `{u, l1, l2}`, `{l1, l2}`
       has degree 0 in `TS(G, 2)` while `{l1, z}` is a distinct valid 2-independent
       set, proving `TS(G, 2)` is disconnected for all `n >= 4`.
     - On every symmetric graph with a pendant edge `x - l` (`N(l) = {x}`), every
       independent set `I` containing `x` excludes `l` and slides cleanly to
       `(I \ {x}) u {l}` in one token-sliding move.

  WHAT THIS FILE DOES NOT PROVE:
  - It does NOT prove Fox-Schildkraut's probabilistic Lovasz Local Lemma asymptotic
    bound `g(k; r) = Omega_r(r^k / k^2)`.
  - It does NOT prove inside Lean the exact finite values `L_2(2..6) = [1,4,9,18,36]`,
    `S_2(2..6) = [0,5,14,28,56]`, `L_2(7) >= 179`, `S_2(7) >= 297`, `L_3(2..4) = [1,8,25]`,
    or the finite tree censuses `E_TS(1..16)`, `M_diam(1..13)`, `D_nf(1..13)`, which
    are certified by the deterministic Python/SAT verifier and unit test suite.
-/

set_option warningAsError true

namespace AlpLab.Konu12.FoxSchildkrautAndTreeSliding

/-! ## Part 1: Universal Fox-Schildkraut r-Gap Span Sandwich & 2-CNF Soundness -/

def IsRGap (r : Nat) (a : Nat → Nat) (m : Nat) : Prop :=
  ∀ i, i < m → a i + 1 ≤ a (i + 1) ∧ a (i + 1) ≤ a i + r

theorem r_gap_span_lower (r : Nat) (a : Nat → Nat) :
    ∀ m, IsRGap r a m → a 0 + m ≤ a m
  | 0, _ => Nat.le_refl (a 0)
  | m + 1, h => by
      have ih : a 0 + m ≤ a m := r_gap_span_lower r a m (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hstep : a m + 1 ≤ a (m + 1) := (h m (Nat.lt_succ_self m)).1
      have h1 : a 0 + m + 1 ≤ a m + 1 := Nat.add_le_add_right ih 1
      have h2 : a 0 + (m + 1) = a 0 + m + 1 := (Nat.add_assoc (a 0) m 1).symm
      exact h2 ▸ Nat.le_trans h1 hstep

theorem r_gap_span_upper (r : Nat) (a : Nat → Nat) :
    ∀ m, IsRGap r a m → a m ≤ a 0 + r * m
  | 0, _ => by
      rw [Nat.mul_zero, Nat.add_zero]
      exact Nat.le_refl (a 0)
  | m + 1, h => by
      have ih : a m ≤ a 0 + r * m := r_gap_span_upper r a m (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hstep : a (m + 1) ≤ a m + r := (h m (Nat.lt_succ_self m)).2
      have h1 : a m + r ≤ a 0 + r * m + r := Nat.add_le_add_right ih r
      have h2 : a 0 + r * (m + 1) = a 0 + r * m + r := by
        rw [Nat.mul_succ, Nat.add_assoc]
      exact h2 ▸ Nat.le_trans hstep h1

theorem r_gap_span_sandwich (r : Nat) (a : Nat → Nat) (m : Nat)
    (h : IsRGap r a m) : a 0 + m ≤ a m ∧ a m ≤ a 0 + r * m :=
  ⟨r_gap_span_lower r a m h, r_gap_span_upper r a m h⟩

theorem nearly_consec_span_sandwich (a : Nat → Nat) (m : Nat)
    (h : IsRGap 2 a m) : a 0 + m ≤ a m ∧ a m ≤ a 0 + 2 * m :=
  r_gap_span_sandwich 2 a m h

theorem r_gap_offset_lower (r : Nat) (a : Nat → Nat) (m : Nat)
    (h : IsRGap r a m) : ∀ i j, i ≤ j → j ≤ m → a i + (j - i) ≤ a j := by
  intro i j hij hjm
  let b : Nat → Nat := fun t => a (i + t)
  have hb : IsRGap r b (j - i) := by
    intro t ht
    dsimp [b]
    have hlt : i + t < m := by
      have hlt_j : i + t < j := by
        have hsub : i + (j - i) = j := Nat.add_sub_of_le hij
        have h1 : i + t < i + (j - i) := Nat.add_lt_add_left ht i
        exact hsub ▸ h1
      exact Nat.lt_of_lt_of_le hlt_j hjm
    have hstep := h (i + t) hlt
    rw [← Nat.add_assoc i t 1]
    exact hstep
  have hlow : b 0 + (j - i) ≤ b (j - i) := r_gap_span_lower r b (j - i) hb
  change a (i + 0) + (j - i) ≤ a (i + (j - i)) at hlow
  rw [Nat.add_zero, Nat.add_sub_of_le hij] at hlow
  exact hlow

theorem nearly_consec_two_cnf_hit (a : Nat → Nat) :
    ∀ m v, IsRGap 2 a m → a 0 ≤ v → v + 1 ≤ a m →
      ∃ i, i ≤ m ∧ (a i = v ∨ a i = v + 1)
  | 0, v, _, ha0, hv1 => by
      exfalso
      have h1 : a 0 + 1 ≤ v + 1 := Nat.add_le_add_right ha0 1
      have h2 : a 0 + 1 ≤ a 0 := Nat.le_trans h1 hv1
      exact Nat.not_succ_le_self (a 0) h2
  | m + 1, v, h, ha0, hv1 => by
      have hm : IsRGap 2 a m := fun i hi => h i (Nat.lt_succ_of_lt hi)
      if hle : v + 1 ≤ a m then
        rcases nearly_consec_two_cnf_hit a m v hm ha0 hle with ⟨i, him, hhit⟩
        exact ⟨i, Nat.le_succ_of_le him, hhit⟩
      else
        have hgt : a m < v + 1 := Nat.gt_of_not_le hle
        have ham_le_v : a m ≤ v := Nat.le_of_lt_succ hgt
        have hstep2 : a (m + 1) ≤ a m + 2 := (h m (Nat.lt_succ_self m)).2
        have hv1_le : v + 1 ≤ a m + 2 := Nat.le_trans hv1 hstep2
        if heq : a m = v then
          exact ⟨m, Nat.le_succ m, Or.inl heq⟩
        else
          have hlt : a m < v := Nat.lt_of_le_of_ne ham_le_v heq
          have ham1_le_v : a m + 1 ≤ v := hlt
          have hv_le_am1 : v ≤ a m + 1 := Nat.le_of_succ_le_succ hv1_le
          have hv_eq : v = a m + 1 := Nat.le_antisymm hv_le_am1 ham1_le_v
          have ham2_le : a m + 2 ≤ a (m + 1) := by
            rw [hv_eq] at hv1
            exact hv1
          have ham1_eq : a (m + 1) = a m + 2 := Nat.le_antisymm hstep2 ham2_le
          have htarget : a (m + 1) = v + 1 := by
            rw [ham1_eq, hv_eq]
          exact ⟨m + 1, Nat.le_refl (m + 1), Or.inr htarget⟩

/-! ## Part 2: Translation Invariance & Parity-Block Decoupling at k = 7 -/

def HasKAP (S : Nat → Prop) (k a d : Nat) : Prop :=
  1 ≤ d ∧ ∀ j, j < k → S (a + j * d)

def PreShift (S : Nat → Prop) (c : Nat) : Nat → Prop :=
  fun x => S (c + x)

theorem hasKAP_preshift_iff (S : Nat → Prop) (c k a d : Nat) :
    HasKAP (PreShift S c) k a d ↔ HasKAP S k (c + a) d := by
  constructor
  · intro ⟨hd, hj⟩
    refine ⟨hd, fun j hjk => ?_⟩
    have hmem : S (c + (a + j * d)) := hj j hjk
    rw [← Nat.add_assoc c a (j * d)] at hmem
    exact hmem
  · intro ⟨hd, hj⟩
    refine ⟨hd, fun j hjk => ?_⟩
    have hmem : S (c + a + j * d) := hj j hjk
    rw [Nat.add_assoc c a (j * d)] at hmem
    exact hmem

theorem even_diff_ap_same_parity (a q j : Nat) :
    (a + j * (2 * q)) % 2 = a % 2 := by
  have hmul : j * (2 * q) = 2 * (j * q) := by
    rw [← Nat.mul_assoc, Nat.mul_comm j 2, Nat.mul_assoc]
  rw [hmul, Nat.add_mul_mod_self_left]

theorem same_parity_six_block_avoids_seven_ap (b a d : Nat)
    (hba : b ≤ a) (hd : 2 ≤ d) : ¬ (a + 6 * d ≤ b + 10) := by
  intro hfit
  have h12 : 12 ≤ 6 * d := Nat.mul_le_mul_left 6 hd
  have hlow : b + 12 ≤ a + 6 * d := Nat.add_le_add hba h12
  have hcontra : b + 12 ≤ b + 10 := Nat.le_trans hlow hfit
  have h12_le_10 : 12 ≤ 10 := Nat.le_of_add_le_add_left hcontra
  exact Nat.not_succ_le_self 10 (Nat.le_trans (Nat.le_succ 11) h12_le_10)

/-! ## Part 3: Universal Token-Sliding Twin-Leaf Obstruction & Pendant-P2 Ear Parking -/

def IsIndep2 (adj : Nat → Nat → Prop) (x y : Nat) : Prop :=
  x ≠ y ∧ ¬ adj x y ∧ ¬ adj y x

def TSStep2 (adj : Nat → Nat → Prop) (x y x' y' : Nat) : Prop :=
  (y' = y ∧ adj x x' ∧ IsIndep2 adj x' y) ∨
  (x' = x ∧ adj y y' ∧ IsIndep2 adj x y')

theorem twin_leaf_pair_valid (adj : Nat → Nat → Prop) (u l1 l2 : Nat)
    (hne12 : l1 ≠ l2) (hne1u : l1 ≠ u) (hne2u : l2 ≠ u)
    (hl1 : ∀ w, adj l1 w ↔ w = u) (hl2 : ∀ w, adj l2 w ↔ w = u) :
    IsIndep2 adj l1 l2 :=
  ⟨hne12, fun h => hne2u ((hl1 l2).mp h), fun h => hne1u ((hl2 l1).mp h)⟩

theorem twin_leaf_pair_ts2_isolated (adj : Nat → Nat → Prop) (u l1 l2 : Nat)
    (hl1 : ∀ w, adj l1 w ↔ w = u) (hl2 : ∀ w, adj l2 w ↔ w = u) :
    ∀ x' y', ¬ TSStep2 adj l1 l2 x' y' := by
  intro x' y' hstep
  cases hstep with
  | inl hleft =>
      rcases hleft with ⟨_, hadj1, ⟨_, _, hnot2x⟩⟩
      have hx : x' = u := (hl1 x').mp hadj1
      rw [hx] at hnot2x
      exact hnot2x ((hl2 u).mpr rfl)
  | inr hright =>
      rcases hright with ⟨_, hadj2, ⟨_, hnot1y, _⟩⟩
      have hy : y' = u := (hl2 y').mp hadj2
      rw [hy] at hnot1y
      exact hnot1y ((hl1 u).mpr rfl)

theorem twin_leaf_fourth_vertex_disconnected (adj : Nat → Nat → Prop)
    (hsym : ∀ a b, adj a b → adj b a)
    (u l1 l2 z : Nat)
    (hne12 : l1 ≠ l2) (hne1u : l1 ≠ u) (hne2u : l2 ≠ u)
    (hzu : z ≠ u) (hzl1 : z ≠ l1) (hzl2 : z ≠ l2)
    (hl1 : ∀ w, adj l1 w ↔ w = u) (hl2 : ∀ w, adj l2 w ↔ w = u) :
    IsIndep2 adj l1 l2 ∧
    IsIndep2 adj l1 z ∧
    z ≠ l2 ∧
    (∀ x' y', ¬ TSStep2 adj l1 l2 x' y') := by
  refine ⟨twin_leaf_pair_valid adj u l1 l2 hne12 hne1u hne2u hl1 hl2, ?_, hzl2, ?_⟩
  · refine ⟨fun h => hzl1 h.symm, ?_, ?_⟩
    · intro h1z
      exact hzu ((hl1 z).mp h1z)
    · intro hz1
      exact hzu ((hl1 z).mp (hsym z l1 hz1))
  · exact twin_leaf_pair_ts2_isolated adj u l1 l2 hl1 hl2

def IsIndepSet (adj : Nat → Nat → Prop) (I : Nat → Prop) : Prop :=
  ∀ a b, I a → I b → a ≠ b → ¬ adj a b

def SlideToken (I : Nat → Prop) (src dst : Nat) : Nat → Prop :=
  fun v => (v ≠ src ∧ I v) ∨ v = dst

theorem pendant_p2_ear_slide_to_leaf (adj : Nat → Nat → Prop)
    (hsym : ∀ a b, adj a b → adj b a)
    (x l : Nat) (hxl : x ≠ l)
    (hl_nbr : ∀ v, adj l v ↔ v = x)
    (I : Nat → Prop) (hI : IsIndepSet adj I) (hxI : I x) :
    ¬ I l ∧ IsIndepSet adj (SlideToken I x l) := by
  have hnotIl : ¬ I l := by
    intro hlI
    exact hI l x hlI hxI hxl.symm ((hl_nbr x).mpr rfl)
  refine ⟨hnotIl, ?_⟩
  intro a b ha hb hab hadjab
  cases ha with
  | inl ha_keep =>
      cases hb with
      | inl hb_keep =>
          exact hI a b ha_keep.2 hb_keep.2 hab hadjab
      | inr hb_eq =>
          rw [hb_eq] at hadjab
          have hax : a = x := (hl_nbr a).mp (hsym a l hadjab)
          exact ha_keep.1 hax
  | inr ha_eq =>
      cases hb with
      | inl hb_keep =>
          rw [ha_eq] at hadjab
          have hbx : b = x := (hl_nbr b).mp hadjab
          exact hb_keep.1 hbx
      | inr hb_eq =>
          exact hab (ha_eq.trans hb_eq.symm)

#print axioms r_gap_span_lower
#print axioms r_gap_span_upper
#print axioms r_gap_span_sandwich
#print axioms nearly_consec_span_sandwich
#print axioms r_gap_offset_lower
#print axioms nearly_consec_two_cnf_hit
#print axioms hasKAP_preshift_iff
#print axioms even_diff_ap_same_parity
#print axioms same_parity_six_block_avoids_seven_ap
#print axioms twin_leaf_pair_valid
#print axioms twin_leaf_pair_ts2_isolated
#print axioms twin_leaf_fourth_vertex_disconnected
#print axioms pendant_p2_ear_slide_to_leaf

end AlpLab.Konu12.FoxSchildkrautAndTreeSliding
