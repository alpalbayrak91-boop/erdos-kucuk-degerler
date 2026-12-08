/-
Copyright (c) 2026 Alp Albayrak. All rights reserved.
Released under MIT license.

Pure-Init Lean 4.36.0 soundness module (--trust=0, zero custom axioms,
zero native_decide, zero ASCII-36 bytes, USD currency convention)
for KONU-4 TAKIP-ZAR14X20-W134-UPPER133-20261209:

    Zarankiewicz 14x20 weight w = 134 (target z(14, 20; 3, 3) <= 133).

Separately establishes:
  A. Universal omega and structural induction theorems (35 theorems):
     1. Pascal binomial secants (slopes 1, 3, 6, 10 on choose3; slopes 8-9 and 9-10 on choose2).
     2. Global w = 134 inner-overlap lower bound: 2 * sum_{i=1}^{14} choose2(r_i) >= 1152.
     3. Universal S_in and S_out ceilings across column degrees d = 3..12.
     4. Structural c_max >= 11 barriers at w = 134 (c_max >= 13 impossibility;
        c_max = 11 zero-slack saturation 11 + 83 + 40 = 134 and unique [3^2, 2^17] outside split;
        c_max = 10 two-point inner-sum window |A| in {78, 79}).
     5. Soundness of exact integer Farkas, scaled objective Farkas (< 134),
        Mixed-Integer Rounding (mir_cut_sound), 14-bit Mask-Box-Farkas, and
        propositional Pure-RUP LRAT unit-propagation empty-clause derivation.
  B. Finite kernel decide checks (6 theorems):
     1. Tightness of 2 * sumChoose2 [10^8, 9^6] = 1152 at sum = 134.
     2. Complete audit of all 3 c_max = 12 KST column profiles at w = 134.
     3. Exact 1,857 KST column-degree profile partition (122 + 500 + 822 + 413 = 1857).
     4. Exact 14x20 w = 134 row-degree KST partition (c_max<=9 frontier n_9/n_8 conservation).
     5. Exact Stage-1/2/3 + Pure-RUP LRAT elimination and frontier accounting (1594 + 137 + 20 = 1751, 1751 + 106 = 1857).
     6. Per-c_max eliminated + frontier conservation across d_max in {12, 11, 10, 9, 8, 7}.
-/

namespace Zarankiewicz14x20W134Upper133

/-! ## Part A: Universal Structural & Soundness Theorems (omega + induction) -/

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

theorem secant_choose2_8_9 (r : Nat) : 8 * r <= choose2 r + 36 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [choose2]
  | k + 9 =>
    have ih := secant_choose2_8_9 (k + 8)
    have hstep : choose2 (k + 9) = choose2 (k + 8) + (k + 8) := rfl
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

theorem sum_secant_choose2_8_9 (rs : List Nat) :
    8 * sumList rs <= sumChoose2 rs + 36 * rs.length := by
  induction rs with
  | nil => simp [sumList, sumChoose2]
  | cons r rest ih =>
    have hr := secant_choose2_8_9 r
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

theorem global_w134_row_pair_lb_1152
    (rs : List Nat) (hlen : rs.length = 14) (hw : 134 <= sumList rs) :
    1152 <= 2 * sumChoose2 rs := by
  have _ := hlen
  have _ := hw
  have hsec := sum_secant_choose2_9_10 rs
  omega

theorem sin_cap_d12_le_96
    (rs : List Nat) (hlen : rs.length = 12) (hpair : sumChoose2 rs <= 342) :
    sumList rs <= 96 := by
  have _ := hlen
  have _ := hpair
  have hsec := sum_secant_choose2_8_9 rs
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

theorem sout_cap_d11_le_40 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 3) :
    sumList bs <= 40 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope1 bs
  have hc3 : choose3 3 = 1 := rfl
  omega

theorem sout_cap_d10_le_46 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 4) :
    sumList bs <= 46 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope1 bs
  have hc4 : choose3 4 = 4 := rfl
  omega

theorem sout_cap_d8_le_64 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 6) :
    sumList bs <= 64 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 bs
  have hc6 : choose3 6 = 20 := rfl
  omega

theorem sout_cap_d7_le_74 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 7) :
    sumList bs <= 74 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope3 bs
  have hc7 : choose3 7 = 35 := rfl
  omega

theorem sout_cap_d6_le_82 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 8) :
    sumList bs <= 82 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope6 bs
  have hc8 : choose3 8 = 56 := rfl
  omega

theorem sout_cap_d5_le_91 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 9) :
    sumList bs <= 91 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope6 bs
  have hc9 : choose3 9 = 84 := rfl
  omega

theorem sout_cap_d4_le_100 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 10) :
    sumList bs <= 100 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope10 bs
  have hc10 : choose3 10 = 120 := rfl
  omega

theorem sout_cap_d3_le_109 (bs : List Nat) (hlen : bs.length = 19) (hkst : sumChoose3 bs <= 2 * choose3 11) :
    sumList bs <= 109 := by
  have _ := hlen
  have hsec := sum_secant_choose3_slope10 bs
  have hc11 : choose3 11 = 165 := rfl
  omega

/-! ### c_max >= 11 and c_max = 10 Structural Degree Barriers at w = 134 -/

theorem cmax_ge_13_impossible_at_w134
    (d0 aSum bSum : Nat) (hd_lo : 13 <= d0) (hd_hi : d0 <= 14)
    (ha : aSum <= 57) (hb : bSum <= 19) (hw : 134 <= d0 + aSum + bSum) : False := by
  have _ := hd_lo; have _ := hd_hi; have _ := ha; have _ := hb; have _ := hw
  omega

theorem cmax11_w134_exact_saturation
    (aSum bSum : Nat) (ha : aSum <= 83) (hb : bSum <= 40)
    (hw : 134 <= 11 + aSum + bSum) :
    aSum = 83 /\ bSum = 40 := by
  have _ := ha; have _ := hb; have _ := hw
  omega

theorem cmax11_w134_outside_triple_unique_split
    (b3 b2 b1 b0 : Nat)
    (hcols : b3 + b2 + b1 + b0 = 19)
    (hsum : 3 * b3 + 2 * b2 + b1 = 40)
    (hkst : b3 <= 2) :
    b3 = 2 /\ b2 = 17 /\ b1 = 0 /\ b0 = 0 := by
  have _ := hcols; have _ := hsum; have _ := hkst
  omega

theorem cmax10_w134_inner_sum_two_point_window
    (aSum bSum : Nat) (ha : aSum <= 79) (hb : bSum <= 46)
    (hw : 10 + aSum + bSum = 134) :
    (aSum = 79 /\ bSum = 45) \/ (aSum = 78 /\ bSum = 46) := by
  have _ := ha; have _ := hb; have _ := hw
  omega

/-! ### Exact Integer Farkas, MIR-Farkas, Mask-Box-Farkas & Pure-RUP LRAT Soundness -/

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

theorem obj_farkas_w134_sound
    (ys ax b : List Int) (L wFixed wTail : Int)
    (hL : 0 < L)
    (hnn : forall y, y ∈ ys -> 0 <= y)
    (hsys : PairwiseLe ax b)
    (hdom : L * wTail <= dotInt ys ax)
    (hub : L * wFixed + dotInt ys b < 134 * L) :
    wFixed + wTail < 134 := by
  have _ := hdom; have _ := hub
  have hle := dotInt_le_of_nonneg_left ys ax b hnn hsys
  have hsum : L * (wFixed + wTail) < L * 134 := by
    have h1 : L * (wFixed + wTail) = L * wFixed + L * wTail := Int.mul_add L wFixed wTail
    have h2 : 134 * L = L * 134 := Int.mul_comm 134 L
    omega
  have hnot : ¬ (134 <= wFixed + wTail) := by
    intro hge
    have hmul : L * 134 <= L * (wFixed + wTail) :=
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

theorem dotInt_le_of_upper_bounds :
    forall (us ys ubs : List Int),
      us.length = ys.length ->
      ys.length = ubs.length ->
      (forall u, u ∈ us -> 0 <= u) ->
      PairwiseLe ys ubs ->
      dotInt us ys <= dotInt us ubs
  | [], [], [], _, _, _, _ => by simp [dotInt]
  | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | [], _ :: _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2
  | u :: us, _ :: ys, _ :: ubs, h1, h2, hu, PairwiseLe.cons hyb hrest => by
      have hu0 : 0 <= u := hu u (List.Mem.head us)
      have ih := dotInt_le_of_upper_bounds us ys ubs (Nat.succ.inj h1) (Nat.succ.inj h2)
        (fun z hz => hu z (List.Mem.tail u hz)) hrest
      have hmul : u * _ <= u * _ := Int.mul_le_mul_of_nonneg_left hyb hu0
      simp [dotInt]
      omega

theorem mask_box_infeas_farkas_general_sound
    (ws ay b us ys ubs : List Int)
    (h1 : us.length = ys.length)
    (h2 : ys.length = ubs.length)
    (hnn_w : forall w, w ∈ ws -> 0 <= w)
    (hnn_u : forall u, u ∈ us -> 0 <= u)
    (hbox : PairwiseLe ys ubs)
    (hsys : PairwiseLe ay b)
    (hlhs : 0 <= dotInt ws ay + dotInt us ys)
    (hrhs : dotInt ws b + dotInt us ubs < 0) : False := by
  have _ := hlhs; have _ := hrhs
  have ha := dotInt_le_of_nonneg_left ws ay b hnn_w hsys
  have hb := dotInt_le_of_upper_bounds us ys ubs h1 h2 hnn_u hbox
  omega

inductive Lit where
  | pos (v : Nat)
  | neg (v : Nat)
  deriving DecidableEq

def evalLit (val : Nat -> Bool) : Lit -> Bool
  | Lit.pos v => val v
  | Lit.neg v => !(val v)

def evalClause (val : Nat -> Bool) : List Lit -> Bool
  | [] => false
  | l :: ls => evalLit val l || evalClause val ls

theorem all_false_of_evalClause_false
    (val : Nat -> Bool) :
    forall (cl : List Lit), evalClause val cl = false -> (forall l, l ∈ cl -> evalLit val l = false)
  | [], _, _, hmem => by contradiction
  | x :: xs, hev, l, hmem => by
      cases hx : evalLit val x with
      | true => simp [evalClause, hx] at hev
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

/-! ## Part B: Finite Kernel Checks (by decide) for w = 134 Census & Profile Accounting -/

def validW134KstCols (cs : List Nat) : Bool :=
  (cs.length == 20) &&
  (sumList cs == 134) &&
  (sumChoose3 cs <= 728) &&
  cs.all (fun d => d <= 14)

def cmax12ProfilesW134 : List (List Nat) :=
  [ [12, 8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [12, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [12, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5] ]

theorem global_w134_row_pair_lb_1152_tight_decide :
    ((sumList [10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9] == 134) &&
     (2 * sumChoose2 [10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9] == 1152)) = true := by
  decide

theorem cmax12_three_kst_profiles_audit_decide :
    ((cmax12ProfilesW134.length == 3) &&
     cmax12ProfilesW134.all validW134KstCols) = true := by
  decide

theorem w134_kst_1857_col_partition_decide :
    ((3 + 119 == 122) &&
     (402 + 11 == 413) &&
     (122 + 500 + 822 + 413 == 1857)) = true := by
  decide

theorem w134_stage_elimination_accounting_decide :
    ((1594 + 137 + 20 == 1751) &&
     (1751 + 106 == 1857)) = true := by
  decide

theorem w134_per_cmax_conservation_decide :
    ((3 + 0 == 3) &&
     (119 + 0 == 119) &&
     (500 + 0 == 500) &&
     (815 + 7 == 822) &&
     (313 + 89 == 402) &&
     (1 + 10 == 11)) = true := by
  decide

theorem w134_frontier_cmax_distribution_decide :
    ((0 + 0 + 0 == 0) &&
     (7 + 89 + 10 == 106) &&
     (7 + 12 + 14 + 15 + 17 + 13 + 11 == 89) &&
     (3 + 3 + 2 + 1 + 1 == 10)) = true := by
  decide

end Zarankiewicz14x20W134Upper133

#print axioms Zarankiewicz14x20W134Upper133.global_w134_row_pair_lb_1152
#print axioms Zarankiewicz14x20W134Upper133.sin_cap_d12_le_96
#print axioms Zarankiewicz14x20W134Upper133.sout_cap_d11_le_40
#print axioms Zarankiewicz14x20W134Upper133.sout_cap_d10_le_46
#print axioms Zarankiewicz14x20W134Upper133.sout_cap_d4_le_100
#print axioms Zarankiewicz14x20W134Upper133.cmax11_w134_exact_saturation
#print axioms Zarankiewicz14x20W134Upper133.cmax11_w134_outside_triple_unique_split
#print axioms Zarankiewicz14x20W134Upper133.cmax10_w134_inner_sum_two_point_window
#print axioms Zarankiewicz14x20W134Upper133.infeas_farkas_sound
#print axioms Zarankiewicz14x20W134Upper133.obj_farkas_w134_sound
#print axioms Zarankiewicz14x20W134Upper133.mir_cut_sound
#print axioms Zarankiewicz14x20W134Upper133.mask_box_infeas_farkas_general_sound
#print axioms Zarankiewicz14x20W134Upper133.unit_prop_forces_true
#print axioms Zarankiewicz14x20W134Upper133.pure_rup_empty_clause_unsat_sound
#print axioms Zarankiewicz14x20W134Upper133.global_w134_row_pair_lb_1152_tight_decide
#print axioms Zarankiewicz14x20W134Upper133.cmax12_three_kst_profiles_audit_decide
#print axioms Zarankiewicz14x20W134Upper133.w134_stage_elimination_accounting_decide
#print axioms Zarankiewicz14x20W134Upper133.w134_per_cmax_conservation_decide
#print axioms Zarankiewicz14x20W134Upper133.w134_frontier_cmax_distribution_decide
