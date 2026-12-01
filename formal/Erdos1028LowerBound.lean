import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter

namespace Erdos1028

def imbalance (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y|

noncomputable def H (n : ℕ) : ℕ :=
  sInf {m | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}

private def pairSum (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y

private def sym (f : ℕ → ℕ → ℤ) (u v : ℕ) : ℤ :=
  if u < v then f u v else f v u

private def deg (f : ℕ → ℕ → ℤ) (X : Finset ℕ) (u : ℕ) : ℤ :=
  ∑ v ∈ X.erase u, sym f u v

private theorem sym_comm (f : ℕ → ℕ → ℤ) {u v : ℕ} (h : u ≠ v) :
    sym f u v = sym f v u := by
  unfold sym
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · omega

private theorem pairSum_insert (f : ℕ → ℕ → ℤ) {X : Finset ℕ} {u : ℕ} (hu : u ∉ X) :
    pairSum f (insert u X) = pairSum f X + ∑ v ∈ X, sym f u v := by
  unfold pairSum
  rw [Finset.sum_insert hu]
  have hu_filt : (insert u X).filter (fun y => u < y) = X.filter (fun y => u < y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, hlt⟩
      · omega
      · exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨Or.inr hy, hlt⟩
  rw [hu_filt]
  have hinner : ∀ x ∈ X,
      ∑ y ∈ (insert u X).filter (fun y => x < y), f x y =
        (∑ y ∈ X.filter (fun y => x < y), f x y) + (if x < u then f x u else 0) := by
    intro x hx
    by_cases hxu : x < u
    · have hfilt : (insert u X).filter (fun y => x < y) = insert u (X.filter (fun y => x < y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hlt⟩
        · rintro (rfl | ⟨hy, hlt⟩)
          · exact ⟨Or.inl rfl, hxu⟩
          · exact ⟨Or.inr hy, hlt⟩
      have hu' : u ∉ X.filter (fun y => x < y) := fun h => hu (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.sum_insert hu']
      simp [hxu, add_comm]
    · have hfilt : (insert u X).filter (fun y => x < y) = X.filter (fun y => x < y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact False.elim (hxu hlt)
          · exact ⟨hy, hlt⟩
        · rintro ⟨hy, hlt⟩
          exact ⟨Or.inr hy, hlt⟩
      rw [hfilt]
      simp [hxu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hsym_split : ∑ v ∈ X, sym f u v =
      (∑ y ∈ X.filter (fun y => u < y), f u y) + ∑ x ∈ X, (if x < u then f x u else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not X (fun y => u < y) (fun v => sym f u v)]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hlt : u < y := (Finset.mem_filter.mp hy).2
      simp [sym, hlt]
    · rw [← Finset.sum_filter]
      have hset : X.filter (fun y => ¬ u < y) = X.filter (fun y => y < u) := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hy, hnot⟩
          have hne : y ≠ u := fun h => hu (h ▸ hy)
          exact ⟨hy, by omega⟩
        · rintro ⟨hy, hlt⟩
          exact ⟨hy, by omega⟩
      rw [hset]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hlt : y < u := (Finset.mem_filter.mp hy).2
      have hnot : ¬ u < y := by omega
      simp [sym, hnot]
  linarith

private theorem pairSum_erase (f : ℕ → ℕ → ℤ) {X : Finset ℕ} {u : ℕ} (hu : u ∈ X) :
    pairSum f X = pairSum f (X.erase u) + deg f X u := by
  have h := pairSum_insert f (X := X.erase u) (u := u) (Finset.notMem_erase u X)
  rw [Finset.insert_erase hu] at h
  exact h

private theorem pairSum_erase_two (f : ℕ → ℕ → ℤ) {X : Finset ℕ} {u w : ℕ}
    (hu : u ∈ X) (hw : w ∈ X) (huw : u ≠ w) :
    pairSum f ((X.erase u).erase w) = pairSum f X - deg f X u - deg f X w + sym f u w := by
  have h1 : pairSum f X = pairSum f (X.erase u) + deg f X u := pairSum_erase f hu
  have hw' : w ∈ X.erase u := Finset.mem_erase.mpr ⟨huw.symm, hw⟩
  have h2 : pairSum f (X.erase u) = pairSum f ((X.erase u).erase w) + deg f (X.erase u) w :=
    pairSum_erase f hw'
  have hu' : u ∈ X.erase w := Finset.mem_erase.mpr ⟨huw, hu⟩
  have hdegw : deg f X w = sym f w u + deg f (X.erase u) w := by
    unfold deg
    rw [← Finset.add_sum_erase _ _ hu', Finset.erase_right_comm]
  have hsym : sym f w u = sym f u w := sym_comm f huw.symm
  linarith

private theorem sum_deg_eq_two_mul_pairSum (f : ℕ → ℕ → ℤ) (X : Finset ℕ) :
    ∑ u ∈ X, deg f X u = 2 * pairSum f X := by
  induction X using Finset.induction_on with
  | empty =>
    simp [deg, pairSum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pairSum_insert f ha]
    have hda : deg f (insert a s) a = ∑ v ∈ s, sym f a v := by
      unfold deg
      rw [Finset.erase_insert ha]
    have hds : ∀ u ∈ s, deg f (insert a s) u = sym f a u + deg f s u := by
      intro u hu
      unfold deg
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have her : (insert a s).erase u = insert a (s.erase u) := Finset.erase_insert_of_ne hua.symm
      have ha' : a ∉ s.erase u := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.sum_insert ha', sym_comm f hua]
    rw [hda, Finset.sum_congr rfl hds, Finset.sum_add_distrib, ih]
    linarith

private theorem H_set_nonempty (n : ℕ) :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}.Nonempty := by
  refine ⟨n * n, fun _ _ => 1, fun _ _ => Or.inl rfl, fun X hX => ?_⟩
  unfold imbalance
  have hcard : X.card ≤ n := by
    have hle := Finset.card_le_card hX
    simpa using hle
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), (1 : ℤ) := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    omega
  rw [abs_of_nonneg hnonneg]
  calc ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), (1 : ℤ)
      ≤ ∑ _x ∈ X, (X.card : ℤ) := by
        apply Finset.sum_le_sum
        intro x _
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le X (fun y => x < y)
    _ = (X.card : ℤ) * (X.card : ℤ) := by
        simp [Finset.sum_const]
    _ ≤ (n : ℤ) * (n : ℤ) := by
        have hc : (X.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast hcard
        nlinarith
    _ = ((n * n : ℕ) : ℤ) := by push_cast; rfl

private theorem four_mul_ge_of_ge_six {n m : ℕ} (hn : 6 ≤ n)
    (f : ℕ → ℕ → ℤ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hbound : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)) :
    n ≤ 4 * m := by
  let R : Finset ℕ := Finset.Icc 2 n
  let P : Finset ℕ := R.filter (fun y => f 1 y = 1)
  let Q : Finset ℕ := R.filter (fun y => f 1 y = -1)
  have h1_not_R : 1 ∉ R := by simp [R]
  have h1_not_P : 1 ∉ P := fun h => h1_not_R (Finset.mem_filter.mp h).1
  have h1_not_Q : 1 ∉ Q := fun h => h1_not_R (Finset.mem_filter.mp h).1
  have hR_sub : R ⊆ Finset.Icc 1 n := by
    intro y hy
    simp only [R, Finset.mem_Icc] at hy ⊢
    omega
  have hP_sub : P ⊆ Finset.Icc 1 n := (Finset.filter_subset _ _).trans hR_sub
  have hQ_sub : Q ⊆ Finset.Icc 1 n := (Finset.filter_subset _ _).trans hR_sub
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hP1_sub : insert 1 P ⊆ Finset.Icc 1 n := Finset.insert_subset_iff.mpr ⟨h1_mem, hP_sub⟩
  have hQ1_sub : insert 1 Q ⊆ Finset.Icc 1 n := Finset.insert_subset_iff.mpr ⟨h1_mem, hQ_sub⟩
  have hQ_eq : Q = R.filter (fun y => ¬ f 1 y = 1) := by
    ext y
    simp only [Q, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hneg⟩; exact ⟨hy, by omega⟩
    · rintro ⟨hy, hne⟩
      rcases hf 1 y with h1 | hm1
      · exact False.elim (hne h1)
      · exact ⟨hy, hm1⟩
  have hPQ_card : P.card + Q.card = n - 1 := by
    rw [hQ_eq, Finset.card_filter_add_card_filter_not]
    simp only [R, Nat.card_Icc]
    omega
  have hsumP : ∑ y ∈ P, sym f 1 y = (P.card : ℤ) := by
    have hterm : ∀ y ∈ P, sym f 1 y = 1 := by
      intro y hy
      have hyR : y ∈ R := (Finset.mem_filter.mp hy).1
      have hyf : f 1 y = 1 := (Finset.mem_filter.mp hy).2
      have hlt : 1 < y := by simp only [R, Finset.mem_Icc] at hyR; omega
      simp [sym, hlt, hyf]
    rw [Finset.sum_congr rfl hterm]
    simp
  have hsumQ : ∑ y ∈ Q, sym f 1 y = -(Q.card : ℤ) := by
    have hterm : ∀ y ∈ Q, sym f 1 y = -1 := by
      intro y hy
      have hyR : y ∈ R := (Finset.mem_filter.mp hy).1
      have hyf : f 1 y = -1 := (Finset.mem_filter.mp hy).2
      have hlt : 1 < y := by simp only [R, Finset.mem_Icc] at hyR; omega
      simp [sym, hlt, hyf]
    rw [Finset.sum_congr rfl hterm]
    simp
  have hP_ins : pairSum f (insert 1 P) = pairSum f P + (P.card : ℤ) := by
    rw [pairSum_insert f h1_not_P, hsumP]
  have hQ_ins : pairSum f (insert 1 Q) = pairSum f Q - (Q.card : ℤ) := by
    rw [pairSum_insert f h1_not_Q, hsumQ]
    ring
  have hP_abs : |pairSum f P| ≤ (m : ℤ) := hbound P hP_sub
  have hP1_abs : |pairSum f (insert 1 P)| ≤ (m : ℤ) := hbound (insert 1 P) hP1_sub
  have hQ_abs : |pairSum f Q| ≤ (m : ℤ) := hbound Q hQ_sub
  have hQ1_abs : |pairSum f (insert 1 Q)| ≤ (m : ℤ) := hbound (insert 1 Q) hQ1_sub
  have hP_lo : -(m : ℤ) ≤ pairSum f P ∧ pairSum f P ≤ (m : ℤ) := abs_le.mp hP_abs
  have hP1_lo : -(m : ℤ) ≤ pairSum f (insert 1 P) ∧ pairSum f (insert 1 P) ≤ (m : ℤ) := abs_le.mp hP1_abs
  have hQ_lo : -(m : ℤ) ≤ pairSum f Q ∧ pairSum f Q ≤ (m : ℤ) := abs_le.mp hQ_abs
  have hQ1_lo : -(m : ℤ) ≤ pairSum f (insert 1 Q) ∧ pairSum f (insert 1 Q) ≤ (m : ℤ) := abs_le.mp hQ1_abs
  have hP_le : P.card ≤ 2 * m := by omega
  have hQ_le : Q.card ≤ 2 * m := by omega
  by_contra hlt
  have hn_eq : n = 4 * m + 1 := by omega
  have hm_ge : 2 ≤ m := by omega
  have hP_card : P.card = 2 * m := by omega
  have hpairP : pairSum f P = -(m : ℤ) := by linarith
  have hpairP1 : pairSum f (insert 1 P) = (m : ℤ) := by linarith
  have hdeg_le : ∀ u ∈ P, deg f P u ≤ -1 := by
    intro u hu
    have her_sub : P.erase u ⊆ Finset.Icc 1 n := (Finset.erase_subset u P).trans hP_sub
    have her_abs : |pairSum f (P.erase u)| ≤ (m : ℤ) := hbound (P.erase u) her_sub
    have her_lo : -(m : ℤ) ≤ pairSum f (P.erase u) := (abs_le.mp her_abs).1
    have her_eq : pairSum f P = pairSum f (P.erase u) + deg f P u := pairSum_erase f hu
    have hdeg_nonpos : deg f P u ≤ 0 := by linarith
    let Pp := (P.erase u).filter (fun w => sym f u w = 1)
    let Pn := (P.erase u).filter (fun w => ¬ sym f u w = 1)
    have hPpn_card : Pp.card + Pn.card = 2 * m - 1 := by
      have h1 : Pp.card + Pn.card = (P.erase u).card :=
        Finset.card_filter_add_card_filter_not (s := P.erase u) (p := fun w => sym f u w = 1)
      have h2 : (P.erase u).card = 2 * m - 1 := by rw [Finset.card_erase_of_mem hu, hP_card]
      omega
    have hdeg_diff : deg f P u = (Pp.card : ℤ) - (Pn.card : ℤ) := by
      unfold deg
      rw [← Finset.sum_filter_add_sum_filter_not (P.erase u) (fun w => sym f u w = 1) (fun w => sym f u w)]
      have hpos_sum : ∑ w ∈ Pp, sym f u w = (Pp.card : ℤ) := by
        have hterm : ∀ w ∈ Pp, sym f u w = 1 := fun w hw => (Finset.mem_filter.mp hw).2
        rw [Finset.sum_congr rfl hterm]
        simp
      have hneg_sum : ∑ w ∈ Pn, sym f u w = -(Pn.card : ℤ) := by
        have hterm : ∀ w ∈ Pn, sym f u w = -1 := by
          intro w hw
          have hne : sym f u w ≠ 1 := (Finset.mem_filter.mp hw).2
          unfold sym at hne ⊢
          split_ifs at hne ⊢ with hlt'
          · rcases hf u w with h1 | hm1
            · exact False.elim (hne h1)
            · exact hm1
          · rcases hf w u with h1 | hm1
            · exact False.elim (hne h1)
            · exact hm1
        rw [Finset.sum_congr rfl hterm]
        simp
      change (∑ w ∈ Pp, sym f u w) + (∑ w ∈ Pn, sym f u w) = (Pp.card : ℤ) - (Pn.card : ℤ)
      rw [hpos_sum, hneg_sum]
      ring
    omega
  have hsum_deg : ∑ u ∈ P, deg f P u = ∑ _u ∈ P, (-1 : ℤ) := by
    rw [sum_deg_eq_two_mul_pairSum, hpairP]
    simp [hP_card]
  have hdeg_eq : ∀ u ∈ P, deg f P u = -1 := by
    exact (Finset.sum_eq_sum_iff_of_le hdeg_le).mp hsum_deg
  have hP_nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hP_nonempty
  let Ppos := (P.erase u).filter (fun w => sym f u w = 1)
  let Pneg := (P.erase u).filter (fun w => ¬ sym f u w = 1)
  have hPpos_card_sum : Ppos.card + Pneg.card = 2 * m - 1 := by
    have h1 : Ppos.card + Pneg.card = (P.erase u).card :=
      Finset.card_filter_add_card_filter_not (s := P.erase u) (p := fun w => sym f u w = 1)
    have h2 : (P.erase u).card = 2 * m - 1 := by rw [Finset.card_erase_of_mem hu, hP_card]
    omega
  have hdeg_u_diff : deg f P u = (Ppos.card : ℤ) - (Pneg.card : ℤ) := by
    unfold deg
    rw [← Finset.sum_filter_add_sum_filter_not (P.erase u) (fun w => sym f u w = 1) (fun w => sym f u w)]
    have hpos_sum : ∑ w ∈ Ppos, sym f u w = (Ppos.card : ℤ) := by
      have hterm : ∀ w ∈ Ppos, sym f u w = 1 := fun w hw => (Finset.mem_filter.mp hw).2
      rw [Finset.sum_congr rfl hterm]
      simp
    have hneg_sum : ∑ w ∈ Pneg, sym f u w = -(Pneg.card : ℤ) := by
      have hterm : ∀ w ∈ Pneg, sym f u w = -1 := by
        intro w hw
        have hne : sym f u w ≠ 1 := (Finset.mem_filter.mp hw).2
        unfold sym at hne ⊢
        split_ifs at hne ⊢ with hlt'
        · rcases hf u w with h1 | hm1
          · exact False.elim (hne h1)
          · exact hm1
        · rcases hf w u with h1 | hm1
          · exact False.elim (hne h1)
          · exact hm1
      rw [Finset.sum_congr rfl hterm]
      simp
    change (∑ w ∈ Ppos, sym f u w) + (∑ w ∈ Pneg, sym f u w) = (Ppos.card : ℤ) - (Pneg.card : ℤ)
    rw [hpos_sum, hneg_sum]
    ring
  have hdeg_u_eq : deg f P u = -1 := hdeg_eq u hu
  have hPpos_pos : 0 < Ppos.card := by omega
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hPpos_pos
  have hw_er : w ∈ P.erase u := (Finset.mem_filter.mp hw_mem).1
  have hsym_uw : sym f u w = 1 := (Finset.mem_filter.mp hw_mem).2
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
  have hw : w ∈ P := (Finset.mem_erase.mp hw_er).2
  let T : Finset ℕ := insert 1 P
  have hdeg_T : ∀ z ∈ P, deg f T z = 0 := by
    intro z hz
    unfold deg
    have hz1 : z ≠ 1 := fun h => h1_not_P (h ▸ hz)
    have her : T.erase z = insert 1 (P.erase z) := Finset.erase_insert_of_ne hz1.symm
    have h1' : 1 ∉ P.erase z := fun h => h1_not_P (Finset.mem_of_mem_erase h)
    rw [her, Finset.sum_insert h1', sym_comm f hz1]
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    have hzf : f 1 z = 1 := (Finset.mem_filter.mp hz).2
    have hlt1z : 1 < z := by simp only [R, Finset.mem_Icc] at hzR; omega
    have hsym1z : sym f 1 z = 1 := by simp [sym, hlt1z, hzf]
    have hdegPz : ∑ v ∈ P.erase z, sym f z v = -1 := hdeg_eq z hz
    linarith
  have huT : u ∈ T := Finset.mem_insert_of_mem hu
  have hwT : w ∈ T := Finset.mem_insert_of_mem hw
  have hpair_T2 : pairSum f ((T.erase u).erase w) = (m : ℤ) + 1 := by
    have h2 := pairSum_erase_two f huT hwT hwu.symm
    rw [hpairP1, hdeg_T u hu, hdeg_T w hw, hsym_uw] at h2
    linarith
  have hT2_sub : (T.erase u).erase w ⊆ Finset.Icc 1 n :=
    ((Finset.erase_subset w _).trans (Finset.erase_subset u _)).trans hP1_sub
  have hT2_abs : |pairSum f ((T.erase u).erase w)| ≤ (m : ℤ) := hbound _ hT2_sub
  rw [hpair_T2] at hT2_abs
  have hle := (abs_le.mp hT2_abs).2
  omega

theorem erdos_1028.variants.lower_bound :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨6, fun n hn => ?_⟩
  have h4 : n ≤ 4 * H n := by
    have hmem : H n ∈ {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
        ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)} := Nat.sInf_mem (H_set_nonempty n)
    obtain ⟨f, hf, hbound⟩ := hmem
    exact four_mul_ge_of_ge_six hn f hf hbound
  have h4R : (n : ℝ) ≤ 4 * (H n : ℝ) := by exact_mod_cast h4
  linarith

end Erdos1028
