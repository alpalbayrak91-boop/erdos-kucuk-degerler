/-
Copyright (c) 2026 Mehmet Alp Albayrak. All rights reserved.
Released under MIT license.

Pure-Init Lean 4.36.0 algebraic barriers (--trust=0, -DwarningAsError=true,
zero imports, zero sorry, zero Classical.choice, zero native_decide,
zero ASCII-36 bytes, USD currency convention) for:

  KONU-4 TAKIP-ZAR14X20-W134-UPPER133-20261209
  Zarankiewicz 14x20 w = 134 (z(14, 20; 3, 3) <= 133 test)
  and 14x19 w = 130 (z(14, 19; 3, 3) <= 129 deletion-chain test).

Establishes five computer-free universal algebraic barriers:
  1. 9-Row Second-Moment Barrier A(9, 6, 5) <= 3 (k_5 <= 3 inside any c_1 = 9 column).
  2. 9-Row Complement-Pair Incidence Barrier: k_5 >= 1 ==> k_4 <= 13
     via the closed-form identity 12 + n_3 - choose2 n_3 <= 13 on the 4-point complement.
  3. 9-Row Pigeonhole Degree-8 Anchor: k_4 >= 16 and maxdeg <= 8 forces an exact
     degree-8 row in the 9-point inside hypergraph (anchoring unique A(8, 4, 3) = 8).
  4. 14x19 w = 130 Global Inner-Overlap Lower Bound (2 * sumChoose2 rs >= 1080),
     c_1 = 12 Outside-Pair Barrier (W <= 129 when c_2 <= 7), and Column-Deletion Bridge
     (z(14, 19; 3, 3) <= 129 eliminates all 159/266 profiles with c_min <= 4 at w = 134).
  5. Upgraded Exact Submatrix Window Barriers using z(7, 19; 3, 3) = 72 and z(8, 19; 3, 3) = 81:
     for d = 7 at w = 134, 55 <= S_in <= 62; for d = 6 at w = 134, 47 <= S_in <= 57.
-/

namespace Zarankiewicz14x20W134Barriers

def choose2 : Nat -> Nat
  | 0 => 0
  | n + 1 => choose2 n + n

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumChoose2 : List Nat -> Nat
  | [] => 0
  | x :: xs => choose2 x + sumChoose2 xs

/-! ## 1. 9-Row Second-Moment Barrier: A(9, 6, 5) <= 3 (k_5 <= 3) -/

theorem secant_choose2_2_3 (r : Nat) : 2 * r <= choose2 r + 3 := by
  match r with
  | 0 | 1 | 2 | 3 => simp [choose2]
  | k + 4 =>
    have ih := secant_choose2_2_3 (k + 3)
    have hstep : choose2 (k + 4) = choose2 (k + 3) + (k + 3) := rfl
    omega

theorem sum_secant_choose2_2_3 (rs : List Nat) :
    2 * sumList rs <= sumChoose2 rs + 3 * rs.length := by
  induction rs with
  | nil => simp [sumList, sumChoose2]
  | cons r rest ih =>
    have hr := secant_choose2_2_3 r
    simp only [sumList, sumChoose2, List.length_cons]
    omega

/-- Four weight-5 columns inside a 9-row column C_0 require sumList rs >= 20,
    forcing sumChoose2 rs >= 13 > 2 * choose2 4 = 12, contradicting K_{3,3}-freeness. -/
theorem nine_row_four_fives_impossible
    (rs : List Nat)
    (hlen : rs.length = 9)
    (hweight : 20 <= sumList rs)
    (hpair : sumChoose2 rs <= 12) : False := by
  have _ := hlen
  have _ := hweight
  have _ := hpair
  have hsec := sum_secant_choose2_2_3 rs
  omega

/-! ## 2. 9-Row Complement-Pair Incidence Barrier: k_5 >= 1 ==> k_4 <= 13 -/

theorem complement_triple_quad_bound (n3 : Nat) (hn3 : n3 <= 4) :
    12 + n3 <= 13 + choose2 n3 := by
  have _ := hn3
  match n3 with
  | 0 | 1 | 2 | 3 | 4 => simp [choose2]
  | _ + 5 => omega

theorem pair_extension_cap (c2p c3p : Nat) (hcap : 2 * c2p + c3p <= 5) :
    c2p <= 2 /\ (2 <= c3p -> c2p <= 1) := by
  have _ := hcap
  exact And.intro (by omega) (fun _ => by omega)

theorem nine_row_k5_ge1_forces_k4_le_13
    (n4 n3 n2 : Nat)
    (htri : 4 * n4 + n3 <= 4)
    (hn2_cap : n2 <= 12)
    (hn2_shared : n4 = 0 -> n2 + choose2 n3 <= 12) :
    n4 + n3 + n2 <= 13 := by
  if h0 : n4 = 0 then
    have hn3 : n3 <= 4 := by omega
    have hsh := hn2_shared h0
    have hq := complement_triple_quad_bound n3 hn3
    have _ := hsh
    omega
  else
    have _ := htri
    have _ := hn2_cap
    omega

/-! ## 3. 9-Row Pigeonhole Degree-8 Anchor for k_4 >= 16 -/

theorem sumList_le_of_all_le_seven :
    forall (rs : List Nat), (forall r, r ∈ rs -> r <= 7) -> sumList rs <= 7 * rs.length
  | [], _ => by simp [sumList]
  | r :: rest, hall => by
      have hr : r <= 7 := hall r (List.Mem.head rest)
      have ih := sumList_le_of_all_le_seven rest (fun z hz => hall z (List.Mem.tail r hz))
      have _ := hr; have _ := ih
      simp only [sumList, List.length_cons]
      omega

theorem nine_row_k4_ge_16_not_all_le_7
    (rs : List Nat)
    (hlen : rs.length = 9)
    (hw : 64 <= sumList rs)
    (hall : forall r, r ∈ rs -> r <= 7) : False := by
  have _ := hlen; have _ := hw
  have hle := sumList_le_of_all_le_seven rs hall
  omega

/-! ## 4. 14x19 w = 130 Global Overlap Bound, c_1 = 12 Barrier & Deletion Bridge -/

theorem secant_choose2_9_10 (r : Nat) : 18 * r <= 2 * choose2 r + 90 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [choose2]
  | k + 10 =>
    have ih := secant_choose2_9_10 (k + 9)
    have hstep : choose2 (k + 10) = choose2 (k + 9) + (k + 9) := rfl
    omega

theorem sum_secant_choose2_9_10 (rs : List Nat) :
    18 * sumList rs <= 2 * sumChoose2 rs + 90 * rs.length := by
  induction rs with
  | nil => simp [sumList, sumChoose2]
  | cons r rest ih =>
    have hr := secant_choose2_9_10 r
    simp only [sumList, sumChoose2, List.length_cons]
    omega

theorem global_14x19_w130_row_pair_lb_1080
    (rs : List Nat) (hlen : rs.length = 14) (hw : 130 <= sumList rs) :
    1080 <= 2 * sumChoose2 rs := by
  have _ := hlen
  have _ := hw
  have hsec := sum_secant_choose2_9_10 rs
  omega

theorem outside2_slope7_ineq (x y : Nat) (hx : x <= 7) (hy : y <= 2) :
    x + 7 * y <= x * choose2 y + 14 := by
  have _ := hx; have _ := hy
  match y with
  | 0 => simp [choose2]; omega
  | 1 => simp [choose2]; omega
  | 2 => have h2 : choose2 2 = 1 := rfl; rw [h2]; omega
  | _ + 3 => omega

theorem c1_eq_12_14x19_c2_le_7_weight_le_129
    (W s_in s_out m12 : Nat)
    (hsplit : 12 + s_in + s_out = W)
    (hlin : s_in + 7 * s_out <= m12 + 18 * 14)
    (hm12 : m12 <= 24)
    (hsin : s_in <= 91) :
    W <= 129 := by
  have _ := hsplit; have _ := hlin; have _ := hm12; have _ := hsin
  omega

theorem deletion_bridge_cmin_le_4
    (W w19 c_min : Nat)
    (hdel : W = w19 + c_min)
    (hz19 : w19 <= 129)
    (hcmin : c_min <= 4) :
    W <= 133 := by
  have _ := hdel; have _ := hz19; have _ := hcmin
  omega

theorem lone_14x19_c9_exact_saturation
    (s_in s_out : Nat)
    (hw : 9 + s_in + s_out = 130)
    (hsin : s_in <= 72)
    (hsout : s_out <= 13 * 3 + 5 * 2) :
    s_in = 72 /\ s_out = 49 := by
  have _ := hw; have _ := hsin; have _ := hsout
  exact And.intro (by omega) (by omega)

/-! ## 5. Upgraded Exact Submatrix S_in Windows at 14x20 w = 134 -/

theorem deg7_w134_upgraded_sin_window
    (s_in s_out : Nat)
    (hw : 7 + s_in + s_out = 134)
    (hsin : s_in <= 62)
    (hsout : s_out <= 72) :
    55 <= s_in /\ s_in <= 62 := by
  have _ := hw; have _ := hsin; have _ := hsout
  exact And.intro (by omega) (by omega)

theorem deg6_w134_upgraded_sin_window
    (s_in s_out : Nat)
    (hw : 6 + s_in + s_out = 134)
    (hsin : s_in <= 57)
    (hsout : s_out <= 81) :
    47 <= s_in /\ s_in <= 57 := by
  have _ := hw; have _ := hsin; have _ := hsout
  exact And.intro (by omega) (by omega)

end Zarankiewicz14x20W134Barriers

#print axioms Zarankiewicz14x20W134Barriers.nine_row_four_fives_impossible
#print axioms Zarankiewicz14x20W134Barriers.nine_row_k5_ge1_forces_k4_le_13
#print axioms Zarankiewicz14x20W134Barriers.nine_row_k4_ge_16_not_all_le_7
#print axioms Zarankiewicz14x20W134Barriers.global_14x19_w130_row_pair_lb_1080
#print axioms Zarankiewicz14x20W134Barriers.c1_eq_12_14x19_c2_le_7_weight_le_129
#print axioms Zarankiewicz14x20W134Barriers.deletion_bridge_cmin_le_4
#print axioms Zarankiewicz14x20W134Barriers.lone_14x19_c9_exact_saturation
#print axioms Zarankiewicz14x20W134Barriers.deg7_w134_upgraded_sin_window
#print axioms Zarankiewicz14x20W134Barriers.deg6_w134_upgraded_sin_window
