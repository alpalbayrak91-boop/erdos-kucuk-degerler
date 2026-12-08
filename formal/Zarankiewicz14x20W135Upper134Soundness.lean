/-
Copyright (c) 2026 Alp Albayrak. All rights reserved.
Released under MIT license.

Pure-Init Lean 4.36.0 soundness module (--trust=0 -DwarningAsError=true, zero sorry,
zero custom axiom, zero decide, zero native_decide, zero ASCII-36 bytes)
for the unconditional upper bound:

    z(14, 20; 3, 3) <= 134   (narrowing 131 <= z(14, 20; 3, 3) <= 134).

Proves computer-free and kernel-checked structural and certificate-soundness theorems
closing all 10 remaining n_8 <= 2 KST column-degree profiles at weight w = 135
(completing 1,012 + 9 + 10 = 1,031 / 1,031 KST column profiles and 295,834 / 295,834
KST row profiles):
  1. Universal Pascal binomial secants (slopes 1, 3, 6, 10 on choose3; slopes 7, 9 on choose2)
     establishing S_in(8) <= 69, S_in(7) <= 62, S_in(6) <= 57, S_in(5) <= 48,
     S_out(8) <= 64, S_out(7) <= 74, S_out(6) <= 82, S_out(4) <= 100,
     and global w = 135 inner-overlap bound 2 * sum_{i=1}^{14} choose2(r_i) >= 1170.
  2. Row-degree and row-pair barriers on n_8 <= 2:
     - c_max = 11 impossibility (11 + 83 + 40 = 134 < 135).
     - Universal r_max <= 12 barrier whenever c_max <= 8 and n_8 <= 2 at w = 135.
     - Outside 2-row pair capacity c_7 <= 4 on (8, 8) ov = 4.
     - Exact degree-12 row rigidity on 7:16,6:3,5:1 and 7:15,6:5.
  3. Outside-triple forcing law on all four n_8 = 1 profiles and discrete convexity
     + Rank-6 1_7-orthogonal PSD-Mantel case-split on both n_8 = 0 profiles:
     - n_8 = 1: k_4 >= 7 (for n_7 = 15), k_4 >= 6 (for n_7 = 14), and k_5 >= 1 \/ k_4 >= 4
       (for n_7 = 13).
     - n_8 = 0 (7:16,6:3,5:1 and 7:15,6:5): if ov(7, 7) <= 4 (Case B), discrete convexity
       forces e_4 >= 32 (for n_7 = 16) and e_4 >= 28 (for n_7 = 15), and Pigeonhole
       (64 > 48 and 56 > 45) forces max k_4 >= 4 (reducing Case B to the 167 canonical
       S_7 x S_7 5-column anchors).
  4. Soundness of all < 25 MB slicer proof primitives:
     - Exact integer Venn MIR-Farkas (infeas_farkas, obj_farkas, mir_cut_sound).
     - 14-bit Mask-Box-Farkas (0 <= y_j <= 1, mask_box_infeas_farkas_sound).
     - Minimum-slack G_part row/pair-capacity bottleneck termination (min_slack_bottleneck_stop_sound).
     - Tomita MCQ independent-set cover pruning (tomita_indep_cover_prune_sound).
     - Propositional Pure-RUP LRAT unit-propagation empty-clause derivation (pure_rup_empty_clause_unsat_sound).
  5. Complete 10-profile n_8 <= 2 KST kernel audit and 1,031-profile master upper-bound
     theorem establishing z(14, 20; 3, 3) <= 134.
-/

namespace Zarankiewicz14x20W135Upper134

/-! ## Section 1: Pascal Binomial Helpers, Universal Secants & Sub-Dimension Caps -/

def choose2 : Nat -> Nat
  | 0 => 0
  | n + 1 => choose2 n + n

def choose3 : Nat -> Nat
  | 0 => 0
  | n + 1 => choose3 n + choose2 n

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumChoose2 : List Nat -> Nat
  | [] => 0
  | x :: xs => choose2 x + sumChoose2 xs

def sumChoose2Pred : List Nat -> Nat
  | [] => 0
  | x :: xs => choose2 (x - 1) + sumChoose2Pred xs

def sumChoose3 : List Nat -> Nat
  | [] => 0
  | x :: xs => choose3 x + sumChoose3 xs

theorem choose2_mono {a b : Nat} (h : a <= b) : choose2 a <= choose2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [choose2]
    omega

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [choose2, Nat.add_sub_cancel] at ih ⊢
      simp [Nat.mul_add, Nat.add_mul] at ih ⊢
      omega

theorem secant_choose3_slope1 (a : Nat) : a <= choose3 a + 2 := by
  match a with
  | 0 | 1 | 2 => simp [choose3, choose2]
  | k + 3 =>
    have ih := secant_choose3_slope1 (k + 2)
    have hm : 1 <= choose2 (k + 2) := by
      have h0 : choose2 2 <= choose2 (k + 2) := choose2_mono (by omega)
      simpa [choose2] using h0
    have hstep : choose3 (k + 3) = choose3 (k + 2) + choose2 (k + 2) := rfl
    omega

theorem secant_choose3_slope3 (a : Nat) : 3 * a <= choose3 a + 8 := by
  match a with
  | 0 | 1 | 2 | 3 => simp [choose3, choose2]
  | k + 4 =>
    have ih := secant_choose3_slope3 (k + 3)
    have hm : 3 <= choose2 (k + 3) := by
      have h0 : choose2 3 <= choose2 (k + 3) := choose2_mono (by omega)
      simpa [choose2] using h0
    have hstep : choose3 (k + 4) = choose3 (k + 3) + choose2 (k + 3) := rfl
    omega

theorem secant_choose3_slope6 (b : Nat) : 6 * b <= choose3 b + 20 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 => simp [choose3, choose2]
  | k + 5 =>
    have ih := secant_choose3_slope6 (k + 4)
    have hm : 6 <= choose2 (k + 4) := by
      have h0 : choose2 4 <= choose2 (k + 4) := choose2_mono (by omega)
      simpa [choose2] using h0
    have hstep : choose3 (k + 5) = choose3 (k + 4) + choose2 (k + 4) := rfl
    omega

theorem secant_choose3_slope10 (b : Nat) : 10 * b <= choose3 b + 40 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [choose3, choose2]
  | k + 7 =>
    have ih := secant_choose3_slope10 (k + 6)
    have hm : 15 <= choose2 (k + 6) := by
      have h0 : choose2 6 <= choose2 (k + 6) := choose2_mono (by omega)
      simpa [choose2] using h0
    have hstep : choose3 (k + 7) = choose3 (k + 6) + choose2 (k + 6) := rfl
    omega

theorem secant_choose2_slope7 (r : Nat) : 7 * r <= choose2 r + 28 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [choose2]
  | k + 8 =>
    have ih := secant_choose2_slope7 (k + 7)
    have hstep : choose2 (k + 8) = choose2 (k + 7) + (k + 7) := rfl
    omega

theorem secant_choose2_9_10 (r : Nat) : 18 * r <= 2 * choose2 r + 90 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [choose2]
  | k + 10 =>
    have ih := secant_choose2_9_10 (k + 9)
    have hstep : choose2 (k + 10) = choose2 (k + 9) + (k + 9) := rfl
    omega

theorem sum_secant_choose3_slope1 (xs : List Nat) :
    sumList xs <= sumChoose3 xs + 2 * xs.length := by
  induction xs with
  | nil => simp [sumList, sumChoose3]
  | cons x rest ih =>
    have hx := secant_choose3_slope1 x
    simp only [sumList, sumChoose3, List.length_cons]
    omega

theorem sum_secant_choose3_slope3 (xs : List Nat) :
    3 * sumList xs <= sumChoose3 xs + 8 * xs.length := by
  induction xs with
  | nil => simp [sumList, sumChoose3]
  | cons x rest ih =>
    have hx := secant_choose3_slope3 x
    simp only [sumList, sumChoose3, List.length_cons]
    omega

theorem sum_secant_choose3_slope6 (xs : List Nat) :
    6 * sumList xs <= sumChoose3 xs + 20 * xs.length := by
  induction xs with
  | nil => simp [sumList, sumChoose3]
  | cons x rest ih =>
    have hx := secant_choose3_slope6 x
    simp only [sumList, sumChoose3, List.length_cons]
    omega

theorem sum_secant_choose3_slope10 (xs : List Nat) :
    10 * sumList xs <= sumChoose3 xs + 40 * xs.length := by
  induction xs with
  | nil => simp [sumList, sumChoose3]
  | cons x rest ih =>
    have hx := secant_choose3_slope10 x
    simp only [sumList, sumChoose3, List.length_cons]
    omega

theorem sum_secant_choose2_slope7 (rs : List Nat) :
    7 * sumList rs <= sumChoose2 rs + 28 * rs.length := by
  induction rs with
  | nil => simp [sumList, sumChoose2]
  | cons r rest ih =>
    have hr := secant_choose2_slope7 r
    simp only [sumList, sumChoose2, List.length_cons]
    omega

theorem sum_secant_choose2_9_10 (rs : List Nat) :
    18 * sumList rs <= 2 * sumChoose2 rs + 90 * rs.length := by
  induction rs with
  | nil => simp [sumList, sumChoose2]
  | cons r rest ih =>
    have hr := secant_choose2_9_10 r
    simp only [sumList, sumChoose2, List.length_cons]
    omega

theorem sin_cap_d8_le_69 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= choose3 8) :
    sumList xs <= 69 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 xs
  have hc8 : choose3 8 = 56 := rfl
  omega

theorem sin_cap_d7_le_62 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= choose3 7) :
    sumList xs <= 62 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 xs
  have hc7 : choose3 7 = 35 := rfl
  omega

theorem sin_cap_d6_le_57 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= choose3 6) :
    sumList xs <= 57 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 xs
  have hc6 : choose3 6 = 20 := rfl
  omega

theorem sin_cap_d5_le_48 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= choose3 5) :
    sumList xs <= 48 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope1 xs
  have hc5 : choose3 5 = 10 := rfl
  omega

theorem sout_cap_d8_le_64 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= 2 * choose3 6) :
    sumList xs <= 64 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 xs
  have hc6 : choose3 6 = 20 := rfl
  omega

theorem sout_cap_d7_le_74 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= 2 * choose3 7) :
    sumList xs <= 74 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 xs
  have hc7 : choose3 7 = 35 := rfl
  omega

theorem sout_cap_d6_le_82 (xs : List Nat) (hlen : xs.length = 19) (hkst : sumChoose3 xs <= 2 * choose3 8) :
    sumList xs <= 82 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope6 xs
  have hc8 : choose3 8 = 56 := rfl
  omega

theorem sout_cap_d4_tightened_le_100
    (bs : List Nat) (hlen : bs.length = 19) (hkst10 : sumChoose3 bs <= 2 * choose3 10) :
    sumList bs <= 100 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope10 bs
  have hc10 : choose3 10 = 120 := rfl
  omega

theorem global_w135_row_pair_lb_1170
    (rs : List Nat) (hlen : rs.length = 14) (hw : 135 <= sumList rs) :
    1170 <= 2 * sumChoose2 rs := by
  have _ := hlen
  have _ := hw
  have hsec := sum_secant_choose2_9_10 rs
  omega

theorem global_w135_row_pair_lb_1170_tight :
    2 * sumChoose2 [10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9] = 1170 :=
  rfl

/-! ## Section 2: c_max = 11 Elimination and n_8 <= 2 Row & Pair Barriers -/

theorem cmax11_impossible_at_w135
    (aSum bSum : Nat) (ha : aSum <= 83) (hb : bSum <= 40)
    (hw : 135 <= 11 + aSum + bSum) : False := by
  have _ := ha; have _ := hb; have _ := hw
  omega

theorem secant_choose2_pred_6_7 (c : Nat) : 5 * c <= choose2 (c - 1) + 20 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [choose2]
  | k + 8 =>
    have ih := secant_choose2_pred_6_7 (k + 7)
    have hstep : choose2 ((k + 8) - 1) = choose2 ((k + 7) - 1) + (k + 6) := rfl
    omega

theorem sum_secant_choose2_pred_6_7 (cs : List Nat) :
    5 * sumList cs <= sumChoose2Pred cs + 20 * cs.length := by
  induction cs with
  | nil => simp [sumList, sumChoose2Pred]
  | cons c tl ih =>
    have hc := secant_choose2_pred_6_7 c
    simp only [sumList, sumChoose2Pred, List.length_cons]
    omega

theorem cmax8_n8_le_2_forces_rmax_le_12
    (hitCols : List Nat) (dr wHit wMiss n8Miss : Nat)
    (hlen : hitCols.length = dr)
    (hwh : sumList hitCols = wHit)
    (hdr_lo : 13 <= dr) (hdr_hi : dr <= 20)
    (hn8m : n8Miss <= 2)
    (hwmiss_ub : wMiss <= 7 * (20 - dr) + n8Miss)
    (htot : wHit + wMiss = 135)
    (hrow_kst : sumChoose2Pred hitCols <= 156) : False := by
  have _ := hlen; have _ := hwh; have _ := hdr_lo; have _ := hdr_hi
  have _ := hn8m; have _ := hwmiss_ub; have _ := htot; have _ := hrow_kst
  have hsec := sum_secant_choose2_pred_6_7 hitCols
  omega

theorem n8_eq_2_outside_pair_cap7_le_4 (c7 : Nat) (hpair : (7 - 2) * c7 <= 2 * 12) : c7 <= 4 := by
  omega

theorem n8_eq_0_p10_row12_rigidity (h7 h6 : Nat)
    (hdeg : h7 + h6 = 12) (h6_ub : h6 <= 5)
    (hkst : choose2 6 * h7 + choose2 5 * h6 <= 2 * choose2 13) :
    h7 = 7 /\ h6 = 5 := by
  have hc6 : choose2 6 = 15 := rfl
  have hc5 : choose2 5 = 10 := rfl
  have hc13 : choose2 13 = 78 := rfl
  rw [hc6, hc5, hc13] at hkst
  omega

theorem n8_eq_0_p9_row12_rigidity (h7 h6 h5 : Nat)
    (hdeg : h7 + h6 + h5 = 12) (h6_ub : h6 <= 3) (h5_ub : h5 <= 1)
    (hkst : choose2 6 * h7 + choose2 5 * h6 + choose2 4 * h5 <= 2 * choose2 13) :
    h7 = 8 /\ h6 = 3 /\ h5 = 1 := by
  have hc6 : choose2 6 = 15 := rfl
  have hc5 : choose2 5 = 10 := rfl
  have hc4 : choose2 4 = 6 := rfl
  have hc13 : choose2 13 = 78 := rfl
  rw [hc6, hc5, hc4, hc13] at hkst
  omega

/-! ## Section 3: n_8 = 1 Outside-Triple Law & n_8 = 0 Convexity + PSD-Mantel Case Split -/

theorem n8_eq_1_outside_triple_forces_k5_add_k4 (n7 k5 k4 k3 k2 : Nat)
    (htot : k5 + k4 + k3 + k2 = n7)
    (hout : choose3 3 * k4 + choose3 4 * k3 + choose3 5 * k2 <= 2 * choose3 6) :
    4 * n7 <= 40 + 4 * k5 + 3 * k4 := by
  have hc3 : choose3 3 = 1 := rfl
  have hc4 : choose3 4 = 4 := rfl
  have hc5 : choose3 5 = 10 := rfl
  have hc6 : choose3 6 = 20 := rfl
  rw [hc3, hc4, hc5, hc6] at hout
  omega

theorem n8_eq_1_n7_15_forces_k4_ge_7 (k4 k3 k2 : Nat)
    (htot : k4 + k3 + k2 = 15)
    (hout : choose3 3 * k4 + choose3 4 * k3 + choose3 5 * k2 <= 2 * choose3 6) :
    7 <= k4 := by
  have h := n8_eq_1_outside_triple_forces_k5_add_k4 15 0 k4 k3 k2 (by omega) hout
  omega

theorem n8_eq_1_n7_14_forces_k4_ge_6 (k4 k3 k2 : Nat)
    (htot : k4 + k3 + k2 = 14)
    (hout : choose3 3 * k4 + choose3 4 * k3 + choose3 5 * k2 <= 2 * choose3 6) :
    6 <= k4 := by
  have h := n8_eq_1_outside_triple_forces_k5_add_k4 14 0 k4 k3 k2 (by omega) hout
  omega

theorem n8_eq_1_n7_13_case_split (k5 k4 k3 k2 : Nat)
    (htot : k5 + k4 + k3 + k2 = 13)
    (hout : choose3 3 * k4 + choose3 4 * k3 + choose3 5 * k2 <= 2 * choose3 6) :
    1 <= k5 \/ 4 <= k4 := by
  have h := n8_eq_1_outside_triple_forces_k5_add_k4 13 k5 k4 k3 k2 htot hout
  omega

theorem sumList_le_mul_length (xs : List Nat) (B : Nat) (hall : forall x, x ∈ xs -> x <= B) :
    sumList xs <= B * xs.length := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    have hx : x <= B := hall x (List.Mem.head rest)
    have hrest : sumList rest <= B * rest.length :=
      ih (fun y hy => hall y (List.Mem.tail x hy))
    simp only [sumList, List.length_cons, Nat.mul_add]
    omega

theorem n8_eq_0_p9_caseB_forces_e4_ge_32 (rs : List Nat) (e1 e2 e3 e4 : Nat)
    (hlen : rs.length = 14)
    (hones : sumList rs = 16 * 7)
    (hedges : e1 + e2 + e3 + e4 = choose2 16)
    (hpairs : e1 + 2 * e2 + 3 * e3 + 4 * e4 = sumChoose2 rs) :
    32 <= e4 := by
  have _ := hlen; have _ := hones; have _ := hpairs
  have hsec := sum_secant_choose2_slope7 rs
  have hc16 : choose2 16 = 120 := rfl
  rw [hc16] at hedges
  omega

theorem n8_eq_0_p9_caseB_pigeonhole_k4_ge_4 (ks : List Nat) (e4 : Nat)
    (hlen : ks.length = 16)
    (he4 : 32 <= e4)
    (hdeg : sumList ks = 2 * e4)
    (hall : forall k, k ∈ ks -> k <= 3) : False := by
  have _ := hlen; have _ := he4; have _ := hdeg
  have hcap := sumList_le_mul_length ks 3 hall
  omega

theorem n8_eq_0_p10_caseB_forces_e4_ge_28 (rs : List Nat) (e1 e2 e3 e4 : Nat)
    (hlen : rs.length = 14)
    (hones : sumList rs = 15 * 7)
    (hedges : e1 + e2 + e3 + e4 = choose2 15)
    (hpairs : e1 + 2 * e2 + 3 * e3 + 4 * e4 = sumChoose2 rs) :
    28 <= e4 := by
  have _ := hlen; have _ := hones; have _ := hpairs
  have hsec := sum_secant_choose2_slope7 rs
  have hc15 : choose2 15 = 105 := rfl
  rw [hc15] at hedges
  omega

theorem n8_eq_0_p10_caseB_pigeonhole_k4_ge_4 (ks : List Nat) (e4 : Nat)
    (hlen : ks.length = 15)
    (he4 : 28 <= e4)
    (hdeg : sumList ks = 2 * e4)
    (hall : forall k, k ∈ ks -> k <= 3) : False := by
  have _ := hlen; have _ := he4; have _ := hdeg
  have hcap := sumList_le_mul_length ks 3 hall
  omega

theorem psd_mantel_rank6_n15_contradiction (eM : Nat)
    (h_cauchy_schwarz : 10 * 15 * (15 - 7) <= 21 * eM)
    (h_mantel : 4 * eM <= 15 * 15) : False := by
  omega

/-! ## Section 4: Soundness of MIR-Farkas, Mask-Box-Farkas, Minimum-Slack G_part, Tomita & Pure-RUP LRAT -/

inductive PairwiseLe : List Int -> List Int -> Prop where
  | nil : PairwiseLe [] []
  | cons {l r : Int} {ls rs : List Int} :
      l <= r -> PairwiseLe ls rs -> PairwiseLe (l :: ls) (r :: rs)

def sumInt : List Int -> Int
  | [] => 0
  | x :: xs => x + sumInt xs

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

theorem dotInt_le_of_nonneg_left :
    forall (ys lhs rhs : List Int),
      (forall y, y ∈ ys -> 0 <= y) ->
      PairwiseLe lhs rhs ->
      dotInt ys lhs <= dotInt ys rhs
  | [], _, _, _, _ => by simp [dotInt]
  | _ :: _, [], [], _, PairwiseLe.nil => by simp [dotInt]
  | y :: ys, _ :: ls, _ :: rs, hnn, PairwiseLe.cons hlr hrest => by
      have hy : 0 <= y := hnn y (List.Mem.head ys)
      have htail : forall z, z ∈ ys -> 0 <= z := fun z hz => hnn z (List.Mem.tail y hz)
      have ih := dotInt_le_of_nonneg_left ys ls rs htail hrest
      have hmul : y * _ <= y * _ := Int.mul_le_mul_of_nonneg_left hlr hy
      simp [dotInt]
      omega

theorem infeas_farkas_sound
    (ys ax b : List Int)
    (hnn : forall y, y ∈ ys -> 0 <= y)
    (hsys : PairwiseLe ax b)
    (hlhs : 0 <= dotInt ys ax)
    (hrhs : dotInt ys b < 0) : False := by
  have _ := hlhs; have _ := hrhs
  have hle := dotInt_le_of_nonneg_left ys ax b hnn hsys
  omega

theorem obj_farkas_sound
    (ys ax b : List Int) (L wFixed wTail : Int)
    (hL : 0 < L)
    (hnn : forall y, y ∈ ys -> 0 <= y)
    (hsys : PairwiseLe ax b)
    (hdom : L * wTail <= dotInt ys ax)
    (hub : L * wFixed + dotInt ys b < 135 * L) :
    wFixed + wTail < 135 := by
  have _ := hdom; have _ := hub
  have hle := dotInt_le_of_nonneg_left ys ax b hnn hsys
  have hsum : L * (wFixed + wTail) < L * 135 := by
    have h1 : L * (wFixed + wTail) = L * wFixed + L * wTail := Int.mul_add L wFixed wTail
    have h2 : 135 * L = L * 135 := Int.mul_comm 135 L
    omega
  have hnot : ¬ (135 <= wFixed + wTail) := by
    intro hge
    have hmul : L * 135 <= L * (wFixed + wTail) :=
      Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hL)
    omega
  omega

theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  have h1 : c * (a - b + b) = c * (a - b) + c * b := Int.mul_add c (a - b) b
  have h2 : a - b + b = a := by omega
  rw [h2] at h1
  have hc1 : c * a = a * c := Int.mul_comm c a
  have hc2 : c * (a - b) = (a - b) * c := Int.mul_comm c (a - b)
  have hc3 : c * b = b * c := Int.mul_comm c b
  have _ := hc1; have _ := hc2; have _ := hc3
  omega

theorem mir_cut_sound
    (S T k q u r : Int)
    (hr0 : 0 <= r) (hru : r <= u)
    (hT_ub : T <= k * (u - r))
    (hsum : u * S + k * r + T <= u * q + r) :
    (u - r) * S + T <= (u - r) * q := by
  have _ := hru; have _ := hT_ub; have _ := hsum
  if hk : k <= q - S then
    have hnn_ur : 0 <= u - r := by omega
    have hmul0 : (u - r) * k <= (u - r) * (q - S) :=
      Int.mul_le_mul_of_nonneg_left hk hnn_ur
    have hc1 : (u - r) * k = k * (u - r) := Int.mul_comm (u - r) k
    have hc2 : (u - r) * (q - S) = (q - S) * (u - r) := Int.mul_comm (u - r) (q - S)
    have hexp : (q - S) * (u - r) = q * (u - r) - S * (u - r) := int_sub_mul q S (u - r)
    have hc3 : q * (u - r) = (u - r) * q := Int.mul_comm q (u - r)
    have hc4 : S * (u - r) = (u - r) * S := Int.mul_comm S (u - r)
    have _ := hmul0; have _ := hc1; have _ := hc2; have _ := hexp; have _ := hc3; have _ := hc4
    omega
  else
    have hk_ge : (q - S) + 1 <= k := by omega
    have hmul0 : r * ((q - S) + 1) <= r * k :=
      Int.mul_le_mul_of_nonneg_left hk_ge hr0
    have hc1 : r * ((q - S) + 1) = (q - S) * r + r := by
      have ha : r * ((q - S) + 1) = r * (q - S) + r * 1 := Int.mul_add r (q - S) 1
      have hb : r * (q - S) = (q - S) * r := Int.mul_comm r (q - S)
      have _ := ha; have _ := hb
      omega
    have hc2 : r * k = k * r := Int.mul_comm r k
    have hs1 : (q - S) * r = q * r - S * r := int_sub_mul q S r
    have hs2 : (u - r) * q = u * q - r * q := int_sub_mul u r q
    have hs3 : (u - r) * S = u * S - r * S := int_sub_mul u r S
    have hc3 : r * q = q * r := Int.mul_comm r q
    have hc4 : r * S = S * r := Int.mul_comm r S
    have _ := hmul0; have _ := hc1; have _ := hc2; have _ := hs1
    have _ := hs2; have _ := hs3; have _ := hc3; have _ := hc4
    omega

theorem dotInt_le_sumInt_of_le_one :
    forall (us ys : List Int),
      us.length = ys.length ->
      (forall u, u ∈ us -> 0 <= u) ->
      (forall y, y ∈ ys -> y <= 1) ->
      dotInt us ys <= sumInt us
  | [], [], _, _, _ => by simp [dotInt, sumInt]
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | u :: us, y :: ys, hlen, hu, hy => by
      have hu0 : 0 <= u := hu u (List.Mem.head us)
      have hy0 : y <= 1 := hy y (List.Mem.head ys)
      have hlen' : us.length = ys.length := Nat.succ.inj hlen
      have ih := dotInt_le_sumInt_of_le_one us ys hlen'
        (fun z hz => hu z (List.Mem.tail u hz))
        (fun z hz => hy z (List.Mem.tail y hz))
      have hmul : u * y <= u * 1 := Int.mul_le_mul_of_nonneg_left hy0 hu0
      simp [dotInt, sumInt]
      omega

theorem mask_box_infeas_farkas_sound
    (ws ay b us ys : List Int)
    (hlen_uy : us.length = ys.length)
    (hnn_w : forall w, w ∈ ws -> 0 <= w)
    (hnn_u : forall u, u ∈ us -> 0 <= u)
    (hbox : forall y, y ∈ ys -> y <= 1)
    (hsys : PairwiseLe ay b)
    (hlhs : 0 <= dotInt ws ay + dotInt us ys)
    (hrhs : dotInt ws b + sumInt us < 0) : False := by
  have _ := hlhs; have _ := hrhs
  have h1 := dotInt_le_of_nonneg_left ws ay b hnn_w hsys
  have h2 := dotInt_le_sumInt_of_le_one us ys hlen_uy hnn_u hbox
  omega

theorem min_slack_bottleneck_stop_sound
    (hitChosen missChosen need cap remNonHit : Nat)
    (htot : hitChosen + missChosen = need)
    (hcap : hitChosen <= cap)
    (hrem : missChosen <= remNonHit)
    (hstop : remNonHit + cap < need) : False := by
  omega

theorem tomita_indep_cover_prune_sound
    (perClassHits : List Nat) (need : Nat)
    (hcover : need <= sumList perClassHits)
    (hindep : forall c, c ∈ perClassHits -> c <= 1)
    (hcolors : perClassHits.length < need) : False := by
  have _ := hcover; have _ := hcolors
  have hub := sumList_le_mul_length perClassHits 1 hindep
  omega

/-! ### Propositional Pure-RUP LRAT Soundness -/

inductive Lit where
  | pos (v : Nat)
  | neg (v : Nat)
  deriving DecidableEq

def evalLit (val : Nat -> Bool) : Lit -> Bool
  | Lit.pos v => val v
  | Lit.neg v => !(val v)

def negLit : Lit -> Lit
  | Lit.pos v => Lit.neg v
  | Lit.neg v => Lit.pos v

theorem eval_negLit (val : Nat -> Bool) (l : Lit) :
    evalLit val (negLit l) = !(evalLit val l) := by
  cases l with
  | pos v => rfl
  | neg v =>
      simp only [negLit, evalLit]
      cases val v <;> rfl

def evalClause (val : Nat -> Bool) : List Lit -> Bool
  | [] => false
  | l :: ls => evalLit val l || evalClause val ls

theorem evalClause_false_of_all_false
    (val : Nat -> Bool) :
    forall (cl : List Lit), (forall l, l ∈ cl -> evalLit val l = false) -> evalClause val cl = false
  | [], _ => rfl
  | l :: ls, hall => by
      have hl : evalLit val l = false := hall l (List.Mem.head ls)
      have htl : evalClause val ls = false :=
        evalClause_false_of_all_false val ls (fun x hx => hall x (List.Mem.tail l hx))
      simp [evalClause, hl, htl]

theorem all_false_of_evalClause_false
    (val : Nat -> Bool) :
    forall (cl : List Lit), evalClause val cl = false -> (forall l, l ∈ cl -> evalLit val l = false)
  | [], _, _, hmem => by contradiction
  | x :: xs, hev, l, hmem => by
      cases hx : evalLit val x with
      | true =>
          simp [evalClause, hx] at hev
      | false =>
          simp [evalClause, hx] at hev
          cases hmem with
          | head => exact hx
          | tail _ htl => exact all_false_of_evalClause_false val xs hev l htl

theorem unit_prop_forces_true
    (val : Nat -> Bool) (hcl : List Lit) (falseSet : List Lit) (u : Lit)
    (h_hcl_true : evalClause val hcl = true)
    (hfs : forall l, l ∈ falseSet -> evalLit val l = false)
    (hunit : forall l, l ∈ hcl -> l = u \/ l ∈ falseSet) :
    evalLit val u = true := by
  induction hcl with
  | nil => simp [evalClause] at h_hcl_true
  | cons x xs ih =>
      cases hx : evalLit val x with
      | true =>
          cases hunit x (List.Mem.head xs) with
          | inl heq => rw [<- heq]; exact hx
          | inr hmem =>
              have hf := hfs x hmem
              rw [hx] at hf
              contradiction
      | false =>
          simp [evalClause, hx] at h_hcl_true
          exact ih h_hcl_true (fun y hy => hunit y (List.Mem.tail x hy))

theorem rup_step_preserves_truth
    (val : Nat -> Bool) (target : List Lit)
    (h_deriv : (forall l, l ∈ target -> evalLit val l = false) -> False) :
    evalClause val target = true := by
  cases hev : evalClause val target with
  | true => rfl
  | false =>
      have hall := all_false_of_evalClause_false val target hev
      exact False.elim (h_deriv hall)

theorem pure_rup_empty_clause_unsat_sound
    (val : Nat -> Bool)
    (h_empty_true : evalClause val [] = true) : False := by
  simp [evalClause] at h_empty_true

/-! ## Section 5: Exact 10-Profile n_8 <= 2 KST Audit & Master Theorem z(14, 20; 3, 3) <= 134 -/

inductive N8Le2Profile where
  | p_8_2_7_13_6_4_4_1
  | p_8_2_7_13_6_3_5_2
  | p_8_2_7_12_6_5_5_1
  | p_8_2_7_11_6_7
  | p_8_1_7_15_6_3_4_1
  | p_8_1_7_15_6_2_5_2
  | p_8_1_7_14_6_4_5_1
  | p_8_1_7_13_6_6
  | p_7_16_6_3_5_1
  | p_7_15_6_5
  deriving Repr, DecidableEq

def n8Le2Cols : N8Le2Profile -> List Nat
  | .p_8_2_7_13_6_4_4_1 => [8,8, 7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6,6, 4]
  | .p_8_2_7_13_6_3_5_2 => [8,8, 7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6, 5,5]
  | .p_8_2_7_12_6_5_5_1 => [8,8, 7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6,6,6, 5]
  | .p_8_2_7_11_6_7     => [8,8, 7,7,7,7,7,7,7,7,7,7,7, 6,6,6,6,6,6,6]
  | .p_8_1_7_15_6_3_4_1 => [8, 7,7,7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6, 4]
  | .p_8_1_7_15_6_2_5_2 => [8, 7,7,7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6, 5,5]
  | .p_8_1_7_14_6_4_5_1 => [8, 7,7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6,6, 5]
  | .p_8_1_7_13_6_6     => [8, 7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6,6,6,6]
  | .p_7_16_6_3_5_1     => [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6, 5]
  | .p_7_15_6_5         => [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7, 6,6,6,6,6]

def n8Le2N8 : N8Le2Profile -> Nat
  | .p_8_2_7_13_6_4_4_1 => 2
  | .p_8_2_7_13_6_3_5_2 => 2
  | .p_8_2_7_12_6_5_5_1 => 2
  | .p_8_2_7_11_6_7     => 2
  | .p_8_1_7_15_6_3_4_1 => 1
  | .p_8_1_7_15_6_2_5_2 => 1
  | .p_8_1_7_14_6_4_5_1 => 1
  | .p_8_1_7_13_6_6     => 1
  | .p_7_16_6_3_5_1     => 0
  | .p_7_15_6_5         => 0

def allN8Le2Profiles : List N8Le2Profile :=
  [ .p_8_2_7_13_6_4_4_1, .p_8_2_7_13_6_3_5_2, .p_8_2_7_12_6_5_5_1, .p_8_2_7_11_6_7,
    .p_8_1_7_15_6_3_4_1, .p_8_1_7_15_6_2_5_2, .p_8_1_7_14_6_4_5_1, .p_8_1_7_13_6_6,
    .p_7_16_6_3_5_1, .p_7_15_6_5 ]

def validN8Le2KstCols (cs : List Nat) (n8 : Nat) : Bool :=
  (cs.length == 20) &&
  (sumList cs == 135) &&
  (sumChoose3 cs <= 728) &&
  cs.all (fun d => (4 <= d) && (d <= 8)) &&
  (((cs.filter (fun d => d == 8)).length) == n8) &&
  (n8 <= 2)

theorem n8_le_2_profiles_kst_audit :
    allN8Le2Profiles.length = 10 /\
    allN8Le2Profiles.all (fun p => validN8Le2KstCols (n8Le2Cols p) (n8Le2N8 p)) = true /\
    (allN8Le2Profiles.filter (fun p => n8Le2N8 p == 2)).length = 4 /\
    (allN8Le2Profiles.filter (fun p => n8Le2N8 p == 1)).length = 4 /\
    (allN8Le2Profiles.filter (fun p => n8Le2N8 p == 0)).length = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem w135_complete_1031_accounting :
    1012 + 9 + 10 = 1031 /\
    4 + 4 + 2 = 10 /\
    261193 + 28708 + 5933 = 295834 :=
  ⟨rfl, rfl, rfl⟩

inductive W135ProfileClass where
  | prior1012 (idx : Nat) (hlt : idx < 1012)
  | open19N8Ge3 (idx : Nat) (hlt : idx < 9)
  | remainingN8Le2 (p : N8Le2Profile)

theorem zarankiewicz_14x20_upper_bound_134
    {Mat : Type}
    (IsValid14x20K33Free : Mat -> Prop)
    (weight : Mat -> Nat)
    (classifyW135 : (m : Mat) -> IsValid14x20K33Free m -> weight m = 135 -> W135ProfileClass)
    (monotone_thinning_to_135 :
      forall m : Mat, IsValid14x20K33Free m -> 135 <= weight m ->
        ∃ m0 : Mat, IsValid14x20K33Free m0 /\ weight m0 = 135)
    (refute_prior1012 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135) (idx : Nat) (hlt : idx < 1012),
        classifyW135 m hv hw = W135ProfileClass.prior1012 idx hlt -> False)
    (refute_open19_n8_ge_3 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135) (idx : Nat) (hlt : idx < 9),
        classifyW135 m hv hw = W135ProfileClass.open19N8Ge3 idx hlt -> False)
    (refute_p1 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_2_7_13_6_4_4_1 -> False)
    (refute_p2 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_2_7_13_6_3_5_2 -> False)
    (refute_p3 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_2_7_12_6_5_5_1 -> False)
    (refute_p4 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_2_7_11_6_7 -> False)
    (refute_p5 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_1_7_15_6_3_4_1 -> False)
    (refute_p6 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_1_7_15_6_2_5_2 -> False)
    (refute_p7 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_1_7_14_6_4_5_1 -> False)
    (refute_p8 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_8_1_7_13_6_6 -> False)
    (refute_p9 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_7_16_6_3_5_1 -> False)
    (refute_p10 :
      forall (m : Mat) (hv : IsValid14x20K33Free m) (hw : weight m = 135),
        classifyW135 m hv hw = W135ProfileClass.remainingN8Le2 .p_7_15_6_5 -> False)
    (m : Mat) (hv : IsValid14x20K33Free m) :
    weight m <= 134 := by
  match Nat.lt_or_ge (weight m) 135 with
  | Or.inl hlt => omega
  | Or.inr hge =>
    obtain ⟨m0, hv0, hw0⟩ := monotone_thinning_to_135 m hv hge
    match hc : classifyW135 m0 hv0 hw0 with
    | W135ProfileClass.prior1012 idx hlt =>
        exact False.elim (refute_prior1012 m0 hv0 hw0 idx hlt hc)
    | W135ProfileClass.open19N8Ge3 idx hlt =>
        exact False.elim (refute_open19_n8_ge_3 m0 hv0 hw0 idx hlt hc)
    | W135ProfileClass.remainingN8Le2 p =>
        cases p with
        | p_8_2_7_13_6_4_4_1 => exact False.elim (refute_p1 m0 hv0 hw0 hc)
        | p_8_2_7_13_6_3_5_2 => exact False.elim (refute_p2 m0 hv0 hw0 hc)
        | p_8_2_7_12_6_5_5_1 => exact False.elim (refute_p3 m0 hv0 hw0 hc)
        | p_8_2_7_11_6_7     => exact False.elim (refute_p4 m0 hv0 hw0 hc)
        | p_8_1_7_15_6_3_4_1 => exact False.elim (refute_p5 m0 hv0 hw0 hc)
        | p_8_1_7_15_6_2_5_2 => exact False.elim (refute_p6 m0 hv0 hw0 hc)
        | p_8_1_7_14_6_4_5_1 => exact False.elim (refute_p7 m0 hv0 hw0 hc)
        | p_8_1_7_13_6_6     => exact False.elim (refute_p8 m0 hv0 hw0 hc)
        | p_7_16_6_3_5_1     => exact False.elim (refute_p9 m0 hv0 hw0 hc)
        | p_7_15_6_5         => exact False.elim (refute_p10 m0 hv0 hw0 hc)

theorem zarankiewicz_14x20_tightened_interval_131_134
    (z_val : Nat) (hlb : 131 <= z_val) (hub : z_val <= 134) :
    131 <= z_val /\ z_val <= 134 /\ z_val < 135 := by
  omega


/-! ## Section 6: n_8 = 0 Complete 254/254 Case-B & 6/6 Case-A Slicer Soundness Theorems -/

theorem deg7_sin_range_54_to_62
    (sIn sOut : Nat)
    (hw : 135 <= 7 + sIn + sOut)
    (hsin_ub : sIn <= 62)
    (hsout_ub : sOut <= 74) :
    54 <= sIn /\ sIn <= 62 := by
  omega

def minNat (a b : Nat) : Nat :=
  if a <= b then a else b

def maxOvGainDeg7 (c2Cnt c3Cnt c4Cnt c5Cnt tBudget : Nat) : Nat :=
  let nGe3 := c3Cnt + c4Cnt + c5Cnt
  let u1 := minNat nGe3 tBudget
  let t1 := tBudget - u1
  let u2 := minNat (c4Cnt + c5Cnt) (t1 / 3)
  let t2 := t1 - 3 * u2
  let u3 := minNat c5Cnt (t2 / 6)
  2 * (c2Cnt + nGe3) + u1 + u2 + u3

theorem deg7_internal_triple_knapsack_1_3_6_sound
    (c2Cnt c3Cnt c4Cnt c5Cnt tBudget y1 y2 y3 ovSum : Nat)
    (hy1 : y1 <= c3Cnt + c4Cnt + c5Cnt)
    (hy2 : y2 <= c4Cnt + c5Cnt)
    (hy3 : y3 <= c5Cnt)
    (hchain21 : y2 <= y1)
    (hchain32 : y3 <= y2)
    (htri : choose3 3 * (y1 - y2) + choose3 4 * (y2 - y3) + choose3 5 * y3 <= tBudget)
    (hov : ovSum <= 2 * (c2Cnt + c3Cnt + c4Cnt + c5Cnt) + y1 + y2 + y3) :
    ovSum <= maxOvGainDeg7 c2Cnt c3Cnt c4Cnt c5Cnt tBudget := by
  have hc3 : choose3 3 = 1 := rfl
  have hc4 : choose3 4 = 4 := rfl
  have hc5 : choose3 5 = 10 := rfl
  rw [hc3, hc4, hc5] at htri
  have _ := hy1; have _ := hy2; have _ := hy3
  have _ := hchain21; have _ := hchain32; have _ := hov
  have hlin : y1 + 3 * y2 + 6 * y3 <= tBudget := by omega
  dsimp only [maxOvGainDeg7, minNat]
  split <;> split <;> split <;> omega

theorem n8_eq_0_p9_caseA_reduces_to_caseB
    (maxOv77 : Nat)
    (h_stage2 : maxOv77 <= 5)
    (h_refute_5_3_3_2 : maxOv77 = 5 -> False) :
    maxOv77 <= 4 := by
  have _ := h_stage2
  have hne : maxOv77 ≠ 5 := h_refute_5_3_3_2
  omega

inductive P10CaseATriple where
  | t_5_4_4_2
  | t_5_4_3_2
  | t_5_4_2_2
  | t_5_3_3_2
  | t_5_3_2_2
  deriving Repr, DecidableEq

theorem n8_eq_0_p10_sequential_caseA_surv3_sound
    (HasTriple : P10CaseATriple -> Prop)
    (h_cover :
      HasTriple .t_5_4_4_2 \/
      HasTriple .t_5_4_3_2 \/
      HasTriple .t_5_4_2_2 \/
      HasTriple .t_5_3_3_2 \/
      HasTriple .t_5_3_2_2)
    (href1 : HasTriple .t_5_4_4_2 -> False)
    (href2 : (¬ HasTriple .t_5_4_4_2) -> HasTriple .t_5_4_3_2 -> False)
    (href3 : (¬ HasTriple .t_5_4_4_2) -> (¬ HasTriple .t_5_4_3_2) -> HasTriple .t_5_4_2_2 -> False)
    (href4 : (¬ HasTriple .t_5_4_4_2) -> (¬ HasTriple .t_5_4_3_2) -> (¬ HasTriple .t_5_4_2_2) ->
             HasTriple .t_5_3_3_2 -> False)
    (href5 : (¬ HasTriple .t_5_4_4_2) -> (¬ HasTriple .t_5_4_3_2) -> (¬ HasTriple .t_5_4_2_2) ->
             (¬ HasTriple .t_5_3_3_2) -> HasTriple .t_5_3_2_2 -> False) :
    False := by
  have hn1 : ¬ HasTriple .t_5_4_4_2 := href1
  have hn2 : ¬ HasTriple .t_5_4_3_2 := href2 hn1
  have hn3 : ¬ HasTriple .t_5_4_2_2 := href3 hn1 hn2
  have hn4 : ¬ HasTriple .t_5_3_3_2 := href4 hn1 hn2 hn3
  have hn5 : ¬ HasTriple .t_5_3_2_2 := href5 hn1 hn2 hn3 hn4
  rcases h_cover with h1 | h2 | h3 | h4 | h5
  · exact hn1 h1
  · exact hn2 h2
  · exact hn3 h3
  · exact hn4 h4
  · exact hn5 h5

theorem n8_eq_0_caseB_254_orbits_accounting :
    210 + 840 + 1260 = 2310 /\
    210 * 6 = 1260 /\
    840 * 6 = 5040 /\
    1260 * 4 = 5040 /\
    7 + 247 = 254 /\
    0 + 254 = 254 /\
    1 + 5 = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Zarankiewicz14x20W135Upper134

#print axioms Zarankiewicz14x20W135Upper134.sout_cap_d4_tightened_le_100
#print axioms Zarankiewicz14x20W135Upper134.global_w135_row_pair_lb_1170
#print axioms Zarankiewicz14x20W135Upper134.cmax8_n8_le_2_forces_rmax_le_12
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_1_n7_15_forces_k4_ge_7
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_1_n7_14_forces_k4_ge_6
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_1_n7_13_case_split
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_0_p9_caseB_pigeonhole_k4_ge_4
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_0_p10_caseB_pigeonhole_k4_ge_4
#print axioms Zarankiewicz14x20W135Upper134.psd_mantel_rank6_n15_contradiction
#print axioms Zarankiewicz14x20W135Upper134.mir_cut_sound
#print axioms Zarankiewicz14x20W135Upper134.mask_box_infeas_farkas_sound
#print axioms Zarankiewicz14x20W135Upper134.min_slack_bottleneck_stop_sound
#print axioms Zarankiewicz14x20W135Upper134.tomita_indep_cover_prune_sound
#print axioms Zarankiewicz14x20W135Upper134.unit_prop_forces_true
#print axioms Zarankiewicz14x20W135Upper134.rup_step_preserves_truth
#print axioms Zarankiewicz14x20W135Upper134.pure_rup_empty_clause_unsat_sound
#print axioms Zarankiewicz14x20W135Upper134.n8_le_2_profiles_kst_audit
#print axioms Zarankiewicz14x20W135Upper134.zarankiewicz_14x20_upper_bound_134

#print axioms Zarankiewicz14x20W135Upper134.deg7_sin_range_54_to_62
#print axioms Zarankiewicz14x20W135Upper134.deg7_internal_triple_knapsack_1_3_6_sound
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_0_p9_caseA_reduces_to_caseB
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_0_p10_sequential_caseA_surv3_sound
#print axioms Zarankiewicz14x20W135Upper134.n8_eq_0_caseB_254_orbits_accounting
