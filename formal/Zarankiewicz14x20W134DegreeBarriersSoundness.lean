/-
Pure-Init Lean 4.36.0 Soundness & Degree/Farkas/Row-Pair Barriers for
Zarankiewicz 14x20 w = 134 (K_{3,3}-free, toward z(14, 20; 3, 3) <= 133).

Zero external imports (Pure-Init), zero sorry, zero decide, zero native_decide,
zero ASCII-36 characters, compiled with --trust=0 -DwarningAsError=true.
-/

namespace Zarankiewicz14x20W134

def c2 (n : Nat) : Nat := n * (n - 1) / 2
def c3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def lenNat : List Nat → Nat
  | [] => 0
  | _ :: xs => 1 + lenNat xs

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def sumTwoC2 : List Nat → Nat
  | [] => 0
  | x :: xs => 2 * c2 x + sumTwoC2 xs

def sumC3 : List Nat → Nat
  | [] => 0
  | x :: xs => c3 x + sumC3 xs

def sumC2Pred : List Nat → Nat
  | [] => 0
  | x :: xs => c2 (x - 1) + sumC2Pred xs

def AllLe (ub : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ ub ∧ AllLe ub xs

/-! ### 1. Exact KST Capacities and Census Partition at w = 134 -/

theorem kst_col_cap_14 : 2 * c3 14 = 728 := by rfl
theorem kst_row_cap_20 : 2 * c3 20 = 2280 := by rfl
theorem row_pair_cap_14 : 2 * c2 13 = 156 := by rfl
theorem pair_common_cap_14 : 2 * (14 - 2) = 24 := by rfl
theorem kst_w134_slice_partition : 3 + 119 + 500 + 822 + 402 + 11 = 1857 := by rfl

/-! ### 2. Global Row-Pair Lower Bound GLOBAL_SIN_LB = 1152 at w = 134 -/

theorem row_c2_secant_9_10 (r : Nat) (hr : r ≤ 20) : 18 * r ≤ 2 * c2 r + 90 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => simp [c2]
  | _ + 21 => omega

theorem sum_row_c2_secant : ∀ (rs : List Nat), AllLe 20 rs →
    18 * sumNat rs ≤ sumTwoC2 rs + 90 * lenNat rs
  | [], _ => by simp [sumNat, sumTwoC2, lenNat]
  | r :: rs, h => by
    simp only [AllLe] at h
    have hr : 18 * r ≤ 2 * c2 r + 90 := row_c2_secant_9_10 r h.1
    have hrs : 18 * sumNat rs ≤ sumTwoC2 rs + 90 * lenNat rs := sum_row_c2_secant rs h.2
    simp only [sumNat, sumTwoC2, lenNat]
    omega

theorem global_sin_lb_14x20_w134 (rs : List Nat)
    (hlen : lenNat rs = 14) (hsum : sumNat rs = 134) (hle : AllLe 20 rs) :
    1152 ≤ sumTwoC2 rs := by
  have hsec := sum_row_c2_secant rs hle
  omega

/-! ### 3. Computer-Free c_max <= 12 KST Barrier at w = 134 -/

theorem col_c3_secant_6_7 (w : Nat) (hw : w ≤ 14) : 15 * w ≤ c3 w + 70 := by
  match w with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => simp [c3]
  | _ + 15 => omega

theorem sum_col_c3_secant : ∀ (cs : List Nat), AllLe 14 cs →
    15 * sumNat cs ≤ sumC3 cs + 70 * lenNat cs
  | [], _ => by simp [sumNat, sumC3, lenNat]
  | c :: cs, h => by
    simp only [AllLe] at h
    have hc : 15 * c ≤ c3 c + 70 := col_c3_secant_6_7 c h.1
    have hcs : 15 * sumNat cs ≤ sumC3 cs + 70 * lenNat cs := sum_col_c3_secant cs h.2
    simp only [sumNat, sumC3, lenNat]
    omega

theorem no_cmax_ge_13_w134 (c1 : Nat) (tail : List Nat)
    (hc1 : 13 ≤ c1) (hc1_le : c1 ≤ 14)
    (hlen : lenNat tail = 19) (hsum : c1 + sumNat tail = 134) (hle : AllLe 14 tail) :
    728 < c3 c1 + sumC3 tail := by
  have htail := sum_col_c3_secant tail hle
  have hcases : c1 = 13 ∨ c1 = 14 := by omega
  rcases hcases with rfl | rfl <;> (simp only [c3]; omega)

/-! ### 4. Sub-Dimensional S_IN and S_OUT Computer-Free Barriers -/

theorem pascal_secant_slope1 (b : Nat) (hb : b ≤ 4) : b ≤ 2 + c3 b := by
  match b with
  | 0 | 1 | 2 | 3 | 4 => simp [c3]
  | _ + 5 => omega

theorem pascal_secant_slope3 (a : Nat) (ha : a ≤ 9) : 3 * a ≤ c3 a + 8 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [c3]
  | _ + 10 => omega

theorem pascal_secant_slope10 (a : Nat) (ha : a ≤ 12) : 10 * a ≤ c3 a + 40 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [c3]
  | _ + 13 => omega

theorem z4x19_k33_le_46 (sum_b sum_c3_b : Nat)
    (hlin : sum_b ≤ 19 * 2 + sum_c3_b) (hkst : sum_c3_b ≤ 2 * c3 4) : sum_b ≤ 46 := by
  simp only [c3] at hkst
  omega

theorem z3x19_k33_le_40 (sum_b sum_c3_b : Nat)
    (hlin : sum_b ≤ 19 * 2 + sum_c3_b) (hkst : sum_c3_b ≤ 2 * c3 3) : sum_b ≤ 40 := by
  simp only [c3] at hkst
  omega

theorem z10x19_k33_le_100 (sum_b sum_c3_b : Nat)
    (hlin : 10 * sum_b ≤ sum_c3_b + 19 * 40) (hkst : sum_c3_b ≤ 2 * c3 10) : sum_b ≤ 100 := by
  simp only [c3] at hkst
  omega

theorem z12x19_k32_le_98 (sum_a sum_c3_a : Nat)
    (hlin : 10 * sum_a ≤ sum_c3_a + 19 * 40) (hkst : sum_c3_a ≤ c3 12) : sum_a ≤ 98 := by
  simp only [c3] at hkst
  omega

theorem z8x19_k32_le_69 (sum_a sum_c3_a : Nat)
    (hlin : 3 * sum_a ≤ sum_c3_a + 19 * 8) (hkst : sum_c3_a ≤ c3 8) : sum_a ≤ 69 := by
  simp only [c3] at hkst
  omega

theorem z9x19_no_col_ge_6_sum_ge_76 (a1 sum_rem sum_c3_rem : Nat)
    (ha1 : 6 ≤ a1) (ha1_le : a1 ≤ 9)
    (hsum : 76 ≤ a1 + sum_rem)
    (hlin : 3 * sum_rem ≤ sum_c3_rem + 18 * 8)
    (hkst : c3 a1 + sum_c3_rem ≤ 84) : False := by
  have hcases : a1 = 6 ∨ a1 = 7 ∨ a1 = 8 ∨ a1 = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> (simp only [c3] at hkst; omega)

theorem z9x19_no_sum_ge_76 (n5 n4 n3 n2 n1 n0 x : Nat)
    (hcols : n5 + n4 + n3 + n2 + n1 + n0 = 19)
    (hsum : 76 ≤ 5 * n5 + 4 * n4 + 3 * n3 + 2 * n2 + n1)
    (hkst : 10 * n5 + 4 * n4 + n3 ≤ 84)
    (hx : x ≤ 1)
    (h0 : n5 = 0 → 6 * n4 ≤ 36 * 3)
    (h1 : n5 = 1 → 6 * n4 ≤ 10 * 2 + 26 * 3)
    (h2 : n5 = 2 → 6 * n4 ≤ 2 * (20 - 2 * x) + 3 * (16 + x)) : False := by
  have hcases : n5 = 0 ∨ n5 = 1 ∨ n5 = 2 ∨ 3 ≤ n5 := by omega
  rcases hcases with rfl | rfl | rfl | _
  · have := h0 rfl; omega
  · have := h1 rfl; omega
  · have := h2 rfl; omega
  · omega

theorem z7x19_no_n4_17_with_c_ge_3
    (a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (ha_sum : a1 + a2 + a3 + a4 + a5 + a6 + a7 = 68)
    (hb_sum : 3 ≤ b1 + b2 + b3 + b4 + b5 + b6 + b7)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1)
    (hb5 : b5 ≤ 1) (hb6 : b6 ≤ 1) (hb7 : b7 ≤ 1)
    (hr1 : 3 * a1 + b1 ≤ 30) (hr2 : 3 * a2 + b2 ≤ 30)
    (hr3 : 3 * a3 + b3 ≤ 30) (hr4 : 3 * a4 + b4 ≤ 30)
    (hr5 : 3 * a5 + b5 ≤ 30) (hr6 : 3 * a6 + b6 ≤ 30)
    (hr7 : 3 * a7 + b7 ≤ 30) : False := by
  omega

/-! ### 5. Row-Degree Barriers at w = 134 under c_max <= 9 and c_max <= 8 -/

theorem col_c2pred_secant_6_7 (c : Nat) (hc : c ≤ 14) : 5 * c ≤ c2 (c - 1) + 20 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => simp [c2]
  | _ + 15 => omega

theorem sum_col_c2pred_secant : ∀ (cs : List Nat), AllLe 14 cs →
    5 * sumNat cs ≤ sumC2Pred cs + 20 * lenNat cs
  | [], _ => by simp [sumNat, sumC2Pred, lenNat]
  | c :: cs, h => by
    simp only [AllLe] at h
    have hc : 5 * c ≤ c2 (c - 1) + 20 := col_c2pred_secant_6_7 c h.1
    have hcs : 5 * sumNat cs ≤ sumC2Pred cs + 20 * lenNat cs := sum_col_c2pred_secant cs h.2
    simp only [sumNat, sumC2Pred, lenNat]
    omega

theorem sum_le_9_mul_len : ∀ (cs : List Nat), AllLe 9 cs → sumNat cs ≤ 9 * lenNat cs
  | [], _ => by simp [sumNat, lenNat]
  | c :: cs, h => by
    simp only [AllLe] at h
    have ih := sum_le_9_mul_len cs h.2
    simp only [sumNat, lenNat]
    omega

theorem sum_le_8_mul_len : ∀ (cs : List Nat), AllLe 8 cs → sumNat cs ≤ 8 * lenNat cs
  | [], _ => by simp [sumNat, lenNat]
  | c :: cs, h => by
    simp only [AllLe] at h
    have ih := sum_le_8_mul_len cs h.2
    simp only [sumNat, lenNat]
    omega

theorem row_max_le_15_under_cmax9_w134 (hitCols missCols : List Nat)
    (hcols : lenNat hitCols + lenNat missCols = 20)
    (hw : sumNat hitCols + sumNat missCols = 134)
    (hhit14 : AllLe 14 hitCols)
    (hmiss9 : AllLe 9 missCols)
    (hpair : sumC2Pred hitCols ≤ 156) :
    lenNat hitCols ≤ 15 := by
  have hsec := sum_col_c2pred_secant hitCols hhit14
  have hmiss := sum_le_9_mul_len missCols hmiss9
  omega

theorem row_max_le_14_under_cmax8_w134 (hitCols missCols : List Nat)
    (hcols : lenNat hitCols + lenNat missCols = 20)
    (hw : sumNat hitCols + sumNat missCols = 134)
    (hhit14 : AllLe 14 hitCols)
    (hmiss8 : AllLe 8 missCols)
    (hpair : sumC2Pred hitCols ≤ 156) :
    lenNat hitCols ≤ 14 := by
  have hsec := sum_col_c2pred_secant hitCols hhit14
  have hmiss := sum_le_8_mul_len missCols hmiss8
  omega

/-! ### 6. Exact Integer MIR, Venn-Farkas, and Mask-Box-Farkas Soundness -/

theorem mir_top9_pair_mod2_w134_sound (x4 x3 cap : Nat)
    (hlin : 2 * x4 + x3 ≤ 2 * cap + 1) : x4 ≤ cap := by
  omega

theorem mir_row_sc1_mod3_w134_sound (x3 x4 x5 x6 x7 x8 x9 q : Nat)
    (hlin : x3 + 3 * x4 + 6 * x5 + 10 * x6 + 15 * x7 + 21 * x8 + 28 * x9 ≤ 3 * q + 1) :
    2 * x4 + 4 * x5 + 6 * x6 + 10 * x7 + 14 * x8 + 18 * x9 ≤ 2 * q := by
  omega

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

theorem dotInt_nonneg : ∀ (xs ys : List Int),
    (∀ x ∈ xs, 0 ≤ x) → (∀ y ∈ ys, 0 ≤ y) → 0 ≤ dotInt xs ys
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | x :: xs, y :: ys, hxs, hys => by
    simp only [dotInt]
    have hx : 0 ≤ x := hxs x (List.Mem.head _)
    have hy : 0 ≤ y := hys y (List.Mem.head _)
    have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
    have hrest : 0 ≤ dotInt xs ys :=
      dotInt_nonneg xs ys (fun a ha => hxs a (List.Mem.tail _ ha))
        (fun b hb => hys b (List.Mem.tail _ hb))
    omega

theorem infeas_farkas_sound (xs lhs : List Int) (rhs : Int)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hlhs : ∀ v ∈ lhs, 0 ≤ v)
    (hupper : dotInt xs lhs ≤ rhs)
    (hneg : rhs < 0) : False := by
  have hge : 0 ≤ dotInt xs lhs := dotInt_nonneg xs lhs hxs hlhs
  omega

theorem obj_farkas_w134_sound (xs slack : List Int)
    (scale scaledFixed scaledTail rhs : Int)
    (hscale : 0 < scale)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hslack : ∀ v ∈ slack, 0 ≤ v)
    (hupper : scaledFixed + scaledTail + dotInt xs slack ≤ rhs)
    (hbound : rhs < 134 * scale)
    (hw_scaled : scaledFixed + scaledTail = 134 * scale) : False := by
  have _ := hscale
  have hge : 0 ≤ dotInt xs slack := dotInt_nonneg xs slack hxs hslack
  omega

theorem mask_box_infeas_farkas_sound (xs u_weights lhs ub_slack : List Int)
    (con_rhs box_ub_sum : Int)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hu : ∀ u ∈ u_weights, 0 ≤ u)
    (hlhs : ∀ v ∈ lhs, 0 ≤ v)
    (hslack : ∀ s ∈ ub_slack, 0 ≤ s)
    (hcon : dotInt xs lhs + dotInt u_weights ub_slack ≤ con_rhs + box_ub_sum)
    (hneg : con_rhs + box_ub_sum < 0) : False := by
  have h1 : 0 ≤ dotInt xs lhs := dotInt_nonneg xs lhs hxs hlhs
  have h2 : 0 ≤ dotInt u_weights ub_slack := dotInt_nonneg u_weights ub_slack hu hslack
  omega

end Zarankiewicz14x20W134

#print axioms Zarankiewicz14x20W134.global_sin_lb_14x20_w134
#print axioms Zarankiewicz14x20W134.no_cmax_ge_13_w134
#print axioms Zarankiewicz14x20W134.z9x19_no_sum_ge_76
#print axioms Zarankiewicz14x20W134.z7x19_no_n4_17_with_c_ge_3
#print axioms Zarankiewicz14x20W134.row_max_le_15_under_cmax9_w134
#print axioms Zarankiewicz14x20W134.row_max_le_14_under_cmax8_w134
#print axioms Zarankiewicz14x20W134.mir_top9_pair_mod2_w134_sound
#print axioms Zarankiewicz14x20W134.infeas_farkas_sound
#print axioms Zarankiewicz14x20W134.obj_farkas_w134_sound
#print axioms Zarankiewicz14x20W134.mask_box_infeas_farkas_sound
