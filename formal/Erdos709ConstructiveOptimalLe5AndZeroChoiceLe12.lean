-- KONU-1-BULUT-OS & Erdos Problem 709: Zero-Choice Constructive Repair (n <= 12),
-- Unconditional Optimal Multipliers for n = 1..5 (Works n 2, IsOptimal n 2),
-- Closed-Form Degree-6 Bezout-CRT Lower Bound (All n >= 6, not Works n 2, 3*M - 19),
-- and OEIS A001971 Exact Single-End Capacity Threshold.
-- Toolchain: Lean 4.36.0 Pure-Init (--trust=0 -DautoImplicit=false -DwarningAsError=true)
-- Axiom Discipline: ZERO Classical.choice, ZERO sorryAx, ZERO native_decide (only constructive propext / Quot.sound).
-- Kernel RFL Note: Zero RGS tables in T11 (pure structural degree-1 peeling + K_{2,2} routing);
-- bounded |V|<=10 Case A/B tables (T03/T04), A001971 v<=10 table (T19), and degree-6 polynomial
-- coefficient identity (T16) use rfl.

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Erdos709ZeroChoice

private theorem my_if_pos {c : Prop} [hdec : Decidable c] (hc : c) {α : Type} {t e : α} :
    (if c then t else e) = t :=
  match hdec with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hnc => False.elim (hnc hc)

private theorem my_if_neg {c : Prop} [hdec : Decidable c] (hnc : ¬ c) {α : Type} {t e : α} :
    (if c then t else e) = e :=
  match hdec with
  | Decidable.isTrue hc => False.elim (hnc hc)
  | Decidable.isFalse _ => rfl


-- ============================================================================
-- Section 0: Constructive Nat & List Helpers (Zero Classical.choice)
-- ============================================================================

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  apply nat_le_of_add_le_add_right (c := c)
  have h1 : (a + 1) + c = (a + c) + 1 := by
    rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc]
  rw [h1]
  exact h

private theorem nat_eq_of_double_eq {a b : Nat} (h : 2 * a = 2 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h

private theorem nat_eq_of_triple_eq {a b : Nat} (h : 3 * a = 3 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 2) h

private theorem nat_lt_of_not_le : ∀ {a b : Nat}, ¬ (a ≤ b) → b + 1 ≤ a
  | 0, b, h => False.elim (h (Nat.zero_le b))
  | a + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le a)
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_lt_of_not_le (fun hle => h (Nat.succ_le_succ hle)))

private theorem list_all_true {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => nomatch hx
  | y :: ys, h, x, hx => by
    dsimp [List.all] at h
    cases hpy : p y with
    | false => rw [hpy] at h; nomatch h
    | true =>
      rw [hpy, Bool.true_and] at h
      match List.mem_cons.mp hx with
      | Or.inl rfl => exact hpy
      | Or.inr hm => exact list_all_true p h x hm

private theorem nat_le_of_double_le_double_plus_one {a b : Nat} (h : 2 * a ≤ 2 * b + 1) : a ≤ b := by
  if hle : a ≤ b then
    exact hle
  else
    have hgt : b + 1 ≤ a := nat_lt_of_not_le hle
    have hmul : 2 * (b + 1) ≤ 2 * a := Nat.mul_le_mul_left 2 hgt
    have h2 : 2 * b + 2 ≤ 2 * b + 1 := by
      rw [Nat.mul_add] at hmul
      exact Nat.le_trans hmul h
    exact False.elim (Nat.not_succ_le_self (2 * b + 1) h2)

private theorem absurd_le_lt {a b S : Nat} (ha : a ≤ S) (hb : S < b) (heq : a = b) : False := by
  rw [heq] at ha
  exact Nat.lt_irrefl b (Nat.lt_of_le_of_lt ha hb)

/-- Pure-Init binary list relation matching `List.Forall₂` without external imports. -/
inductive Pairwise2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairwise2 R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
      R x y → Pairwise2 R xs ys → Pairwise2 R (x :: xs) (y :: ys)

theorem Pairwise2.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Pairwise2 R xs ys → xs.length = ys.length
  | [], [], Pairwise2.nil => rfl
  | _ :: _, _ :: _, Pairwise2.cons _ h => congrArg Nat.succ h.length_eq

-- ============================================================================
-- Section 1: Zero-Choice Repair of All 9 Theorems from
--            formal/Erdos709RankShiftLe12Soundness.lean
-- ============================================================================

inductive AllDistinct {α : Type} : List α → Prop where
  | nil : AllDistinct []
  | cons {x : α} {xs : List α} :
      (∀ y ∈ xs, y ≠ x) → AllDistinct xs → AllDistinct (x :: xs)

def eraseOne {α : Type} [DecidableEq α] (v : α) : List α → List α
  | [] => []
  | y :: ys => if v = y then ys else y :: eraseOne v ys

theorem eraseOne_length_succ {α : Type} [DecidableEq α] (v : α) :
    ∀ (ys : List α), v ∈ ys → (eraseOne v ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h =>
    if hvy : v = y then by
      dsimp [eraseOne]; rw [my_if_pos hvy]
    else
      match List.mem_cons.mp h with
      | Or.inl hvy' => False.elim (hvy hvy')
      | Or.inr hmem => by
        dsimp [eraseOne]; rw [my_if_neg hvy, List.length_cons]
        exact congrArg Nat.succ (eraseOne_length_succ v ys hmem)

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {u v : α} (hne : u ≠ v) :
    ∀ (ys : List α), u ∈ ys → u ∈ eraseOne v ys
  | [], h => nomatch h
  | y :: ys, h =>
    if hvy : v = y then
      match List.mem_cons.mp h with
      | Or.inl huy => False.elim (hne (huy.trans hvy.symm))
      | Or.inr hmem => by dsimp [eraseOne]; rw [my_if_pos hvy]; exact hmem
    else
      match List.mem_cons.mp h with
      | Or.inl huy => by
        dsimp [eraseOne]; rw [my_if_neg hvy]
        exact List.mem_cons.mpr (Or.inl huy)
      | Or.inr hmem => by
        dsimp [eraseOne]; rw [my_if_neg hvy]
        exact List.mem_cons.mpr (Or.inr (mem_eraseOne_of_ne hne ys hmem))

/-- T01 (Repaired, 0 Classical.choice): Constructive pigeonhole subset bound. -/
theorem allDistinct_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), AllDistinct xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, AllDistinct.cons hnot hdist, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons.mpr (Or.inl rfl))
    have hsub' : ∀ z ∈ xs, z ∈ eraseOne x ys := fun z hz =>
      mem_eraseOne_of_ne (hnot z hz) ys (hsub z (List.mem_cons.mpr (Or.inr hz)))
    have ih : xs.length ≤ (eraseOne x ys).length :=
      allDistinct_subset_length_le xs (eraseOne x ys) hdist hsub'
    have hlen : (eraseOne x ys).length + 1 = ys.length := eraseOne_length_succ x ys hx
    rw [List.length_cons, ← hlen]
    exact Nat.succ_le_succ ih

/-- T02 (0 Classical.choice): Disjoint append preserves AllDistinct. -/
theorem allDistinct_append_of_disjoint {α : Type} :
    ∀ (xs ys : List α),
      AllDistinct xs → AllDistinct ys → (∀ x ∈ xs, x ∉ ys) → AllDistinct (xs ++ ys)
  | [], ys, _, hys, _ => hys
  | x :: xs, ys, AllDistinct.cons hnot hdist, hys, hdisj =>
    AllDistinct.cons
      (fun z hz hzx => by
        match List.mem_append.mp hz with
        | Or.inl hz1 => exact hnot z hz1 hzx
        | Or.inr hz2 =>
          have hnot_in : z ∉ ys := hzx ▸ hdisj x (List.mem_cons.mpr (Or.inl rfl))
          exact hnot_in hz2)
      (allDistinct_append_of_disjoint xs ys hdist hys (fun z hz =>
        hdisj z (List.mem_cons.mpr (Or.inr hz))))

private theorem allDistinct_of_append_right {α : Type} :
    ∀ (xs ys : List α), AllDistinct (xs ++ ys) → AllDistinct ys
  | [], _, h => h
  | _ :: xs, ys, AllDistinct.cons _ hd => allDistinct_of_append_right xs ys hd

private def checkCaseABound : Bool :=
  (List.range 11).all fun a =>
    (List.range 11).all fun b =>
      if a + b ≤ 10 then decide (a * (b - 1) ≤ 10 ∨ b * (10 - (a + b)) ≤ 10) else true

private theorem checkCaseABound_true : checkCaseABound = true := rfl

private theorem mem_range_of_le_10 {x : Nat} (hx : x ≤ 10) : x ∈ List.range 11 :=
  List.mem_range.mpr (Nat.lt_succ_of_le hx)

/-- T03 (Repaired, 0 Classical.choice): Rank-Shift Case A bound for |V| <= 10. -/
theorem rank_shift_arith_caseA (a b c B : Nat)
    (hsum : a + b + c ≤ 10) (h1 : B ≤ a * (b - 1)) (h2 : B ≤ b * c) :
    B ≤ 10 := by
  have hab10 : a + b ≤ 10 := Nat.le_trans (Nat.le_add_right (a + b) c) hsum
  have ha10 : a ≤ 10 := Nat.le_trans (Nat.le_add_right a b) hab10
  have hb10 : b ≤ 10 := Nat.le_trans (Nat.le_add_left b a) hab10
  have hc_ub : c ≤ 10 - (a + b) := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hsum)
  have h2' : B ≤ b * (10 - (a + b)) := Nat.le_trans h2 (Nat.mul_le_mul_left b hc_ub)
  have h1a := list_all_true _ checkCaseABound_true a (mem_range_of_le_10 ha10)
  have h1b := list_all_true _ h1a b (mem_range_of_le_10 hb10)
  rw [my_if_pos hab10] at h1b
  match of_decide_eq_true h1b with
  | Or.inl hA => exact Nat.le_trans h1 hA
  | Or.inr hB => exact Nat.le_trans h2' hB

private def checkCaseBBound : Bool :=
  (List.range 11).all fun b =>
    if 1 ≤ b then decide (b * (10 - b) ≤ 21 + (b - 1)) else true

private theorem checkCaseBBound_true : checkCaseBBound = true := rfl

/-- T04 (Repaired, 0 Classical.choice): Rank-Shift Case B bound for |V| <= 10. -/
theorem rank_shift_arith_caseB (a b c B : Nat)
    (hb1 : 1 ≤ b) (hsum : a + b + c ≤ 10)
    (hineq : 2 * B + (b - 1) ≤ b * (a + c)) :
    B ≤ 10 := by
  have hb10 : b ≤ 10 := Nat.le_trans (Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right (a + b) c)) hsum
  have hac_add : (a + c) + b ≤ 10 := by
    have hperm : (a + c) + b = a + b + c := by
      rw [Nat.add_assoc, Nat.add_comm c b, ← Nat.add_assoc]
    rw [hperm]; exact hsum
  have hac : a + c ≤ 10 - b := Nat.le_sub_of_add_le hac_add
  have hmul : b * (a + c) ≤ b * (10 - b) := Nat.mul_le_mul_left b hac
  have hcheck := list_all_true _ checkCaseBBound_true b (mem_range_of_le_10 hb10)
  rw [my_if_pos hb1] at hcheck
  have h2B_plus : 2 * B + (b - 1) ≤ 21 + (b - 1) :=
    Nat.le_trans (Nat.le_trans hineq hmul) (of_decide_eq_true hcheck)
  have h2B : 2 * B ≤ 21 := nat_le_of_add_le_add_right h2B_plus
  exact nat_le_of_double_le_double_plus_one h2B

/-- T05 (Repaired, 0 Classical.choice): Corner-straddle strict bounds. -/
theorem corner_straddle_strict_lt (start mMax xStar y yMax zMax : Nat)
    (hy_lo : start + mMax + 1 ≤ y) (hy_lt : y < yMax)
    (hb2_le : zMax - y ≤ mMax) (hw_le : 2 * yMax - xStar ≤ zMax)
    (hx_le : xStar ≤ yMax) (hz_ge : y ≤ zMax) :
    start + 1 ≤ 2 * y - zMax ∧ 2 * y - zMax < xStar := by
  have hz_eq : (zMax - y) + y = zMax := Nat.sub_add_cancel hz_ge
  have hz_ub : zMax ≤ mMax + y := by
    rw [← hz_eq]; exact Nat.add_le_add_right hb2_le y
  have h_lhs : (start + 1) + zMax ≤ (start + 1) + (mMax + y) :=
    Nat.add_le_add_left hz_ub (start + 1)
  have h_mid : (start + 1) + (mMax + y) = (start + mMax + 1) + y := by
    rw [← Nat.add_assoc, Nat.add_assoc start 1 mMax, Nat.add_comm 1 mMax, ← Nat.add_assoc]
  have h_rhs : (start + mMax + 1) + y ≤ y + y := Nat.add_le_add_right hy_lo y
  have h_all : (start + 1) + zMax ≤ 2 * y := by
    rw [h_mid] at h_lhs
    rw [Nat.two_mul y]
    exact Nat.le_trans h_lhs h_rhs
  constructor
  · exact Nat.le_sub_of_add_le h_all
  · have hx_le2 : xStar ≤ 2 * yMax := by
      rw [Nat.two_mul]; exact Nat.le_trans hx_le (Nat.le_add_right yMax yMax)
    have h_ymax2 : 2 * yMax ≤ zMax + xStar := by
      have hsub := Nat.add_le_add_right hw_le xStar
      rw [Nat.sub_add_cancel hx_le2] at hsub
      exact hsub
    have h_2y_lt : 2 * y < 2 * yMax := by
      rw [Nat.two_mul y, Nat.two_mul yMax]
      exact Nat.add_lt_add hy_lt hy_lt
    have h_lt_sum : 2 * y < xStar + zMax := by
      rw [Nat.add_comm xStar zMax]
      exact Nat.lt_of_lt_of_le h_2y_lt h_ymax2
    have hz_le_2y : zMax ≤ 2 * y :=
      Nat.le_trans (Nat.le_add_left zMax (start + 1)) h_all
    rw [← Nat.sub_add_cancel hz_le_2y] at h_lt_sum
    exact nat_lt_of_add_lt_add_right h_lt_sum

/-- T06 (Repaired, 0 Classical.choice): Corner-straddle injectivity. -/
theorem corner_straddle_inj (zMax y1 y2 : Nat)
    (h1 : zMax ≤ 2 * y1) (h2 : zMax ≤ 2 * y2)
    (heq : 2 * y1 - zMax = 2 * y2 - zMax) : y1 = y2 := by
  have hadd : (2 * y1 - zMax) + zMax = (2 * y2 - zMax) + zMax := congrArg (· + zMax) heq
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at hadd
  exact nat_eq_of_double_eq hadd

/-- T07 (Repaired, 0 Classical.choice): Forced 3-AP spine indices on (3, 5, 3). -/
theorem n12_partition_353_forced_indices (jA jB jC jD : Nat)
    (_hA_lo : 1 ≤ jA) (hAB : jA < jB) (hB_hi : jB ≤ 3)
    (hC_lo : 1 ≤ jC) (hCD : jC < jD) (_hD_hi : jD ≤ 3)
    (hAD : jA = jD) :
    jC = 1 ∧ jA = 2 ∧ jD = 2 ∧ jB = 3 := by
  have h_jD_ge2 : 2 ≤ jD := Nat.le_trans (Nat.succ_le_succ hC_lo) hCD
  have h_jA_ge2 : 2 ≤ jA := hAD.symm ▸ h_jD_ge2
  have h_jB_ge3 : 3 ≤ jB := Nat.le_trans (Nat.succ_le_succ h_jA_ge2) hAB
  have hjB : jB = 3 := Nat.le_antisymm hB_hi h_jB_ge3
  have hAB' : jA < 3 := by rw [← hjB]; exact hAB
  have hjA : jA = 2 := Nat.le_antisymm (Nat.le_of_succ_le_succ hAB') h_jA_ge2
  have hjD : jD = 2 := hAD.symm.trans hjA
  have hCD' : jC < 2 := by rw [← hjD]; exact hCD
  have hjC : jC = 1 := Nat.le_antisymm (Nat.le_of_succ_le_succ hCD') hC_lo
  exact ⟨hjC, hjA, hjD, hjB⟩

/-- T08 (Repaired, 0 Classical.choice): Symmetric V2 gaps on (3, 5, 3). -/
theorem n12_partition_353_symmetric_gaps (d1 d2 d3 d4 : Nat)
    (h_min_match : d1 + d2 = d3 + d4)
    (h_sum_match : 6 * d1 + 9 * d2 = 9 * d3 + 6 * d4) :
    d2 = d3 ∧ d1 = d4 := by
  have h6 : 6 * d1 + 6 * d2 = 6 * d3 + 6 * d4 := by
    have hm : 6 * (d1 + d2) = 6 * (d3 + d4) := congrArg (6 * ·) h_min_match
    rw [Nat.mul_add, Nat.mul_add] at hm; exact hm
  have h_lhs : 6 * d1 + 9 * d2 = (6 * d1 + 6 * d2) + 3 * d2 := by
    have h9 : 9 * d2 = 6 * d2 + 3 * d2 := Nat.add_mul 6 3 d2
    rw [h9, Nat.add_assoc]
  have h_rhs : 9 * d3 + 6 * d4 = (6 * d3 + 6 * d4) + 3 * d3 := by
    have h9 : 9 * d3 = 6 * d3 + 3 * d3 := Nat.add_mul 6 3 d3
    rw [h9, Nat.add_assoc, Nat.add_comm (3 * d3) (6 * d4), ← Nat.add_assoc]
  rw [h_lhs, h_rhs, h6] at h_sum_match
  have hd23 : d2 = d3 := nat_eq_of_triple_eq (Nat.add_left_cancel h_sum_match)
  have hd14 : d1 = d4 := by
    rw [hd23, Nat.add_comm d3 d4] at h_min_match
    exact Nat.add_right_cancel h_min_match
  exact ⟨hd23, hd14⟩

/-- T09 (Repaired, 0 Classical.choice): Row-monotonicity j1 <= j2 contradiction on (3, 5, 3). -/
theorem n12_partition_353_j1_le_j2_contradiction (d1 d2 g : Nat)
    (_hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (h_dist_05 : 2 * d1 + g ≠ d1 + d2 + g)
    (h_dist_06 : 2 * d1 + g ≠ d1 + 2 * d2 + g)
    (h_match_j2_ge_3 :
      d1 + 2 * d2 + g = d1 + g ∨
      d1 + 2 * d2 + g = g ∨
      d1 + 2 * d2 + g = 3 * d1 + g ∨
      d1 + 2 * d2 + g = 2 * d1 + g) :
    False := by
  match h_match_j2_ge_3 with
  | Or.inl h1 =>
    have hc : d1 + 2 * d2 = d1 + 0 := by
      rw [Nat.add_zero]; exact Nat.add_right_cancel h1
    have h2d2 : 2 * d2 = 0 := Nat.add_left_cancel hc
    have hge : 2 ≤ 2 * d2 := Nat.mul_le_mul_left 2 hd2
    rw [h2d2] at hge; exact nomatch hge
  | Or.inr (Or.inl h2) =>
    have hc : d1 + 2 * d2 = 0 := by
      have h2' : d1 + 2 * d2 + g = 0 + g := by rw [Nat.zero_add]; exact h2
      exact Nat.add_right_cancel h2'
    have hge : 2 ≤ d1 + 2 * d2 :=
      Nat.le_trans (Nat.mul_le_mul_left 2 hd2) (Nat.le_add_left (2 * d2) d1)
    rw [hc] at hge; exact nomatch hge
  | Or.inr (Or.inr (Or.inl h3)) =>
    have hc : d1 + 2 * d2 = 3 * d1 := Nat.add_right_cancel h3
    have h3d1 : 3 * d1 = d1 + 2 * d1 := by
      change (1 + 2) * d1 = d1 + 2 * d1; rw [Nat.add_mul, Nat.one_mul]
    rw [h3d1] at hc
    have hdeq : d2 = d1 := nat_eq_of_double_eq (Nat.add_left_cancel hc)
    apply h_dist_05
    rw [hdeq, ← Nat.two_mul d1]
  | Or.inr (Or.inr (Or.inr h4)) =>
    exact h_dist_06 h4.symm

-- ============================================================================
-- Section 2: Unconditional Constructive Proof of Works(1..5, 2) and
--            IsOptimal(1, 1) & IsOptimal(2..5, 2) (Zero Classical.choice)
-- ============================================================================

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => if x ≤ listMax xs then listMax xs else x

theorem le_listMax {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listMax xs
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp [listMax]
    match List.mem_cons.mp h with
    | Or.inl rfl =>
      if hle : x ≤ listMax ys then
        rw [my_if_pos hle]; exact hle
      else
        rw [my_if_neg hle]; exact Nat.le_refl x
    | Or.inr hmem =>
      have ih := le_listMax hmem
      if hle : y ≤ listMax ys then
        rw [my_if_pos hle]; exact ih
      else
        rw [my_if_neg hle]
        exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ 1) (nat_lt_of_not_le hle))

private theorem listMax_le_of_forall : ∀ {xs : List Nat} {B : Nat}, (∀ x ∈ xs, x ≤ B) → listMax xs ≤ B
  | [], _, _ => Nat.zero_le _
  | x :: xs, B, h => by
    dsimp [listMax]
    if hle : x ≤ listMax xs then
      rw [my_if_pos hle]
      exact listMax_le_of_forall (fun z hz => h z (List.mem_cons.mpr (Or.inr hz)))
    else
      rw [my_if_neg hle]
      exact h x (List.mem_cons.mpr (Or.inl rfl))

def Erdos709_HasMatching (A : List Nat) (start k : Nat) : Prop :=
  ∃ choices : List Nat,
    choices.length = A.length ∧
    AllDistinct choices ∧
    Pairwise2 (fun m a => a ∣ m ∧ start + 1 ≤ m ∧ m ≤ start + k * listMax A) choices A

def Erdos709_Works (n k : Nat) : Prop :=
  ∀ A : List Nat,
    A.length = n →
    AllDistinct A →
    (∀ a ∈ A, 2 ≤ a) →
    ∀ start : Nat, Erdos709_HasMatching A start k

def Erdos709_IsOptimal (n k : Nat) : Prop :=
  Erdos709_Works n k ∧ ∀ j : Nat, j < k → ¬ Erdos709_Works n j

def straddleLeft (start M a : Nat) : Nat := ((start + M) / a) * a
def straddleRight (start M a : Nat) : Nat := straddleLeft start M a + a

/-- T10 (0 Classical.choice): Midpoint-straddling pair specification across start + M. -/
theorem midpoint_straddle_pair_spec (start M a : Nat) (ha : 1 ≤ a) (haM : a ≤ M) :
    (a ∣ straddleLeft start M a) ∧
    (a ∣ straddleRight start M a) ∧
    (start + 1 ≤ straddleLeft start M a) ∧
    (straddleLeft start M a ≤ start + M) ∧
    (start + M < straddleRight start M a) ∧
    (straddleRight start M a ≤ start + 2 * M) ∧
    (straddleRight start M a - straddleLeft start M a = a) := by
  let q := (start + M) / a
  let r := (start + M) % a
  have hdiv : a * q + r = start + M := Nat.div_add_mod (start + M) a
  have hr : r < a := Nat.mod_lt (start + M) ha
  have hleft_eq : straddleLeft start M a = a * q := Nat.mul_comm q a
  have hdvdL : a ∣ straddleLeft start M a := ⟨q, hleft_eq⟩
  have hdvdR : a ∣ straddleRight start M a :=
    ⟨q + 1, by dsimp [straddleRight]; rw [hleft_eq, Nat.mul_add, Nat.mul_one]⟩
  have hloL : start + 1 ≤ straddleLeft start M a := by
    have hra : r + 1 ≤ M := Nat.le_trans hr haM
    have hsum : (start + 1) + r ≤ straddleLeft start M a + r := by
      rw [hleft_eq, hdiv]
      have h1 : (start + 1) + r = start + (r + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 r]
      rw [h1]; exact Nat.add_le_add_left hra start
    exact nat_le_of_add_le_add_right hsum
  have hhiL : straddleLeft start M a ≤ start + M := by
    rw [hleft_eq, ← hdiv]; exact Nat.le_add_right (a * q) r
  have hloR : start + M < straddleRight start M a := by
    dsimp [straddleRight]; rw [hleft_eq, ← hdiv]; exact Nat.add_lt_add_left hr (a * q)
  have hhiR : straddleRight start M a ≤ start + 2 * M := by
    dsimp [straddleRight]
    have h2 : (start + M) + M = start + 2 * M := by rw [Nat.add_assoc, ← Nat.two_mul]
    rw [← h2]; exact Nat.add_le_add hhiL haM
  have hdiff : straddleRight start M a - straddleLeft start M a = a := by
    dsimp [straddleRight]; rw [Nat.add_comm]; exact Nat.add_sub_cancel a (straddleLeft start M a)
  exact ⟨hdvdL, hdvdR, hloL, hhiL, hloR, hhiR, hdiff⟩

def eraseIdx {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseIdx xs i

def insertIdx {α : Type} : Nat → α → List α → List α
  | 0, v, xs => v :: xs
  | _ + 1, v, [] => [v]
  | i + 1, v, x :: xs => x :: insertIdx i v xs

def getAt {α : Type} (default : α) : List α → Nat → α
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getAt default xs i

private theorem getAt_mem {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat), i < xs.length → getAt d xs i ∈ xs
  | [], _, h => nomatch h
  | _ :: _, 0, _ => List.mem_cons.mpr (Or.inl rfl)
  | _ :: xs, i + 1, h =>
    List.mem_cons.mpr (Or.inr (getAt_mem d xs i (Nat.lt_of_succ_lt_succ h)))

private theorem eraseIdx_subset {α : Type} :
    ∀ (xs : List α) (i : Nat) (z : α), z ∈ eraseIdx xs i → z ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => List.mem_cons.mpr (Or.inr h)
  | _ :: xs, i + 1, z, h => by
    match List.mem_cons.mp h with
    | Or.inl rfl => exact List.mem_cons.mpr (Or.inl rfl)
    | Or.inr hm => exact List.mem_cons.mpr (Or.inr (eraseIdx_subset xs i z hm))

private theorem eraseIdx_length :
    ∀ {α : Type} (xs : List α) (i : Nat), i < xs.length → (eraseIdx xs i).length + 1 = xs.length
  | _, [], _, h => nomatch h
  | _, _ :: _, 0, _ => rfl
  | _, _ :: xs, i + 1, h =>
    congrArg Nat.succ (eraseIdx_length xs i (Nat.lt_of_succ_lt_succ h))

private theorem eraseIdx_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat), (eraseIdx xs i).map f = eraseIdx (xs.map f) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => congrArg (f _ :: ·) (eraseIdx_map f xs i)

private theorem getAt_map {α β : Type} (da : α) (db : β) (f : α → β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → getAt db (xs.map f) i = f (getAt da xs i)
  | [], _, h => nomatch h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => getAt_map da db f xs i (Nat.lt_of_succ_lt_succ h)

private theorem allDistinct_eraseIdx {α : Type} :
    ∀ (xs : List α) (i : Nat), AllDistinct xs → AllDistinct (eraseIdx xs i)
  | [], _, _ => AllDistinct.nil
  | _ :: _, 0, AllDistinct.cons _ hd => hd
  | _ :: xs, i + 1, AllDistinct.cons hnot hd =>
    AllDistinct.cons
      (fun z hz => hnot z (eraseIdx_subset xs i z hz))
      (allDistinct_eraseIdx xs i hd)

private theorem insertIdx_length {α : Type} :
    ∀ (i : Nat) (v : α) (xs : List α), (insertIdx i v xs).length = xs.length + 1
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, v, _ :: xs => congrArg Nat.succ (insertIdx_length i v xs)

private theorem insertIdx_mem_iff {α : Type} :
    ∀ (i : Nat) (v : α) (xs : List α) (z : α), z ∈ insertIdx i v xs → z = v ∨ z ∈ xs
  | 0, _, _, _, h => List.mem_cons.mp h
  | _ + 1, _, [], _, h => Or.inl (List.mem_singleton.mp h)
  | i + 1, v, _ :: xs, z, h => by
    match List.mem_cons.mp h with
    | Or.inl rfl => exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
    | Or.inr hm =>
      match insertIdx_mem_iff i v xs z hm with
      | Or.inl hv => exact Or.inl hv
      | Or.inr hxs => exact Or.inr (List.mem_cons.mpr (Or.inr hxs))

private theorem allDistinct_insertIdx {α : Type} :
    ∀ (i : Nat) (v : α) (xs : List α),
      AllDistinct xs → (∀ z ∈ xs, z ≠ v) → AllDistinct (insertIdx i v xs)
  | 0, _, _, hd, hnot => AllDistinct.cons hnot hd
  | _ + 1, _, [], _, _ => AllDistinct.cons (fun _ h => nomatch h) AllDistinct.nil
  | i + 1, v, x :: xs, AllDistinct.cons hx hd, hnot =>
    AllDistinct.cons
      (fun z hz hzx => by
        match insertIdx_mem_iff i v xs z hz with
        | Or.inl rfl => exact (hnot x (List.mem_cons.mpr (Or.inl rfl)) hzx.symm)
        | Or.inr hxs => exact hx z hxs hzx)
      (allDistinct_insertIdx i v xs hd (fun z hz => hnot z (List.mem_cons.mpr (Or.inr hz))))

private theorem pairwise2_insertIdx {α β : Type} {R : α → β → Prop} (d : β) :
    ∀ (ys : List β) (i : Nat) (cs : List α) (c : α),
      i < ys.length →
      R c (getAt d ys i) →
      Pairwise2 R cs (eraseIdx ys i) →
      Pairwise2 R (insertIdx i c cs) ys
  | [], _, _, _, h, _, _ => nomatch h
  | _ :: _, 0, _, _, _, hrc, hf => Pairwise2.cons hrc hf
  | _ :: _, _ + 1, [], _, _, _, hf => nomatch hf
  | _ :: ys, i + 1, _ :: cs, c, h, hrc, Pairwise2.cons hhead htail =>
    Pairwise2.cons hhead (pairwise2_insertIdx d ys i cs c (Nat.lt_of_succ_lt_succ h) hrc htail)

private theorem allDistinct_map_of_inj {α β : Type} {f : α → β} :
    ∀ {xs : List α}, AllDistinct xs → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → AllDistinct (xs.map f)
  | [], _, _ => AllDistinct.nil
  | x :: xs, AllDistinct.cons hnot hdist, hinj =>
    AllDistinct.cons
      (fun y hy hyfx => by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact hnot z hz (hinj z (List.mem_cons.mpr (Or.inr hz)) x (List.mem_cons.mpr (Or.inl rfl)) hyfx))
      (allDistinct_map_of_inj hdist (fun a ha b hb =>
        hinj a (List.mem_cons.mpr (Or.inr ha)) b (List.mem_cons.mpr (Or.inr hb))))

private def EdgeEndpoint (c : Nat) (e : Nat × Nat) : Prop := c = e.1 ∨ c = e.2

private theorem edgeMatch_mem_bounds :
    ∀ {cs : List Nat} {es : List (Nat × Nat)},
      Pairwise2 EdgeEndpoint cs es →
      (∀ c ∈ cs, ∃ e ∈ es, c = e.1 ∨ c = e.2)
  | [], [], Pairwise2.nil => fun _ hc => nomatch hc
  | _ :: _, e :: _, Pairwise2.cons hce hrest => fun z hz => by
    match List.mem_cons.mp hz with
    | Or.inl rfl => exact ⟨e, List.mem_cons.mpr (Or.inl rfl), hce⟩
    | Or.inr hmem =>
      rcases edgeMatch_mem_bounds hrest z hmem with ⟨e', he', hze'⟩
      exact ⟨e', List.mem_cons.mpr (Or.inr he'), hze'⟩

private theorem eraseOne_comm {α : Type} [DecidableEq α] (u v : α) :
    ∀ (xs : List α), eraseOne u (eraseOne v xs) = eraseOne v (eraseOne u xs)
  | [] => rfl
  | y :: ys => by
    dsimp [eraseOne]
    if hvy : v = y then
      if huy : u = y then
        rw [my_if_pos hvy, my_if_pos huy, huy, hvy]
      else
        rw [my_if_pos hvy, my_if_neg huy]; dsimp [eraseOne]; rw [my_if_pos hvy]
    else
      if huy : u = y then
        rw [my_if_neg hvy, my_if_pos huy]; dsimp [eraseOne]; rw [my_if_pos huy]
      else
        rw [my_if_neg hvy, my_if_neg huy]; dsimp [eraseOne]
        rw [my_if_neg huy, my_if_neg hvy, eraseOne_comm u v ys]

private theorem mem_eraseOne_of_mem_eraseIdx :
    ∀ (xs : List Nat) (i : Nat),
      i < xs.length →
      getAt 0 xs i ∈ eraseIdx xs i →
      getAt 0 xs i ∈ eraseOne (getAt 0 xs i) xs
  | [], _, h, _ => nomatch h
  | _ :: _, 0, _, hmem => by
    dsimp [getAt, eraseIdx, eraseOne] at hmem ⊢
    rw [my_if_pos rfl]; exact hmem
  | x :: xs, i + 1, hlt, hmem => by
    dsimp [getAt, eraseIdx] at hmem ⊢
    dsimp [eraseOne]
    if hgx : getAt 0 xs i = x then
      rw [my_if_pos hgx]
      exact getAt_mem 0 xs i (Nat.lt_of_succ_lt_succ hlt)
    else
      rw [my_if_neg hgx]
      match List.mem_cons.mp hmem with
      | Or.inl h1 => exact False.elim (hgx h1)
      | Or.inr h2 =>
        exact List.mem_cons.mpr (Or.inr (mem_eraseOne_of_mem_eraseIdx xs i (Nat.lt_of_succ_lt_succ hlt) h2))

private theorem mem_idx_of_mem :
    ∀ (xs : List Nat) (v : Nat), v ∈ xs → ∃ i, i < xs.length ∧ getAt 0 xs i = v
  | [], _, h => nomatch h
  | _ :: xs, v, h => by
    match List.mem_cons.mp h with
    | Or.inl rfl => exact ⟨0, Nat.zero_lt_succ xs.length, rfl⟩
    | Or.inr hm =>
      rcases mem_idx_of_mem xs v hm with ⟨i, hi, hget⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩

private theorem two_vals_of_all_repeated_le5 (xs : List Nat)
    (hlen : xs.length ≤ 5)
    (hrep : ∀ i, i < xs.length → getAt 0 xs i ∈ eraseIdx xs i) :
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a = b ∨ a = c ∨ b = c := by
  intro a ha b hb c hc
  if hab : a = b then
    exact Or.inl hab
  else if hac : a = c then
    exact Or.inr (Or.inl hac)
  else if hbc : b = c then
    exact Or.inr (Or.inr hbc)
  else
    have ha2 : a ∈ eraseOne a xs := by
      rcases mem_idx_of_mem xs a ha with ⟨i, hi, hgi⟩
      have hm := mem_eraseOne_of_mem_eraseIdx xs i hi (hrep i hi)
      rwa [hgi] at hm
    have hb2 : b ∈ eraseOne b xs := by
      rcases mem_idx_of_mem xs b hb with ⟨i, hi, hgi⟩
      have hm := mem_eraseOne_of_mem_eraseIdx xs i hi (hrep i hi)
      rwa [hgi] at hm
    have hc2 : c ∈ eraseOne c xs := by
      rcases mem_idx_of_mem xs c hc with ⟨i, hi, hgi⟩
      have hm := mem_eraseOne_of_mem_eraseIdx xs i hi (hrep i hi)
      rwa [hgi] at hm
    let xs1 := eraseOne a xs
    let xs2 := eraseOne a xs1
    have hl1 : xs1.length + 1 = xs.length := eraseOne_length_succ a xs ha
    have hl2 : xs2.length + 1 = xs1.length := eraseOne_length_succ a xs1 ha2
    have hb_in_xs1 : b ∈ xs1 := mem_eraseOne_of_ne (Ne.symm hab) xs hb
    have hb_in_xs2 : b ∈ xs2 := mem_eraseOne_of_ne (Ne.symm hab) xs1 hb_in_xs1
    have hb2_xs1 : b ∈ eraseOne b xs1 := by
      dsimp [xs1]; rw [eraseOne_comm b a xs]; exact mem_eraseOne_of_ne (Ne.symm hab) (eraseOne b xs) hb2
    have hb2_xs2 : b ∈ eraseOne b xs2 := by
      dsimp [xs2]; rw [eraseOne_comm b a xs1]; exact mem_eraseOne_of_ne (Ne.symm hab) (eraseOne b xs1) hb2_xs1
    let xs3 := eraseOne b xs2
    let xs4 := eraseOne b xs3
    have hl3 : xs3.length + 1 = xs2.length := eraseOne_length_succ b xs2 hb_in_xs2
    have hl4 : xs4.length + 1 = xs3.length := eraseOne_length_succ b xs3 hb2_xs2
    have hc_in_xs1 : c ∈ xs1 := mem_eraseOne_of_ne (Ne.symm hac) xs hc
    have hc_in_xs2 : c ∈ xs2 := mem_eraseOne_of_ne (Ne.symm hac) xs1 hc_in_xs1
    have hc_in_xs3 : c ∈ xs3 := mem_eraseOne_of_ne (Ne.symm hbc) xs2 hc_in_xs2
    have hc_in_xs4 : c ∈ xs4 := mem_eraseOne_of_ne (Ne.symm hbc) xs3 hc_in_xs3
    have hc2_xs1 : c ∈ eraseOne c xs1 := by
      dsimp [xs1]; rw [eraseOne_comm c a xs]; exact mem_eraseOne_of_ne (Ne.symm hac) _ hc2
    have hc2_xs2 : c ∈ eraseOne c xs2 := by
      dsimp [xs2]; rw [eraseOne_comm c a xs1]; exact mem_eraseOne_of_ne (Ne.symm hac) _ hc2_xs1
    have hc2_xs3 : c ∈ eraseOne c xs3 := by
      dsimp [xs3]; rw [eraseOne_comm c b xs2]; exact mem_eraseOne_of_ne (Ne.symm hbc) _ hc2_xs2
    have hc2_xs4 : c ∈ eraseOne c xs4 := by
      dsimp [xs4]; rw [eraseOne_comm c b xs3]; exact mem_eraseOne_of_ne (Ne.symm hbc) _ hc2_xs3
    let xs5 := eraseOne c xs4
    let xs6 := eraseOne c xs5
    have hl5 : xs5.length + 1 = xs4.length := eraseOne_length_succ c xs4 hc_in_xs4
    have hl6 : xs6.length + 1 = xs5.length := eraseOne_length_succ c xs5 hc2_xs4
    have h6 : xs6.length + 6 = xs.length := by
      rw [← hl1, ← hl2, ← hl3, ← hl4, ← hl5, ← hl6]
    have hge6 : 6 ≤ xs.length := by rw [← h6]; exact Nat.le_add_left 6 xs6.length
    exact False.elim (Nat.not_succ_le_self 5 (Nat.le_trans hge6 hlen))

private theorem exists_false_of_all_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = false → ∃ q ∈ xs, p q = false
  | [], h => nomatch h
  | x :: xs, h => by
    dsimp [List.all] at h
    cases hpx : p x with
    | false => exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hpx⟩
    | true =>
      rw [hpx, Bool.true_and] at h
      rcases exists_false_of_all_false p xs h with ⟨q, hq, hpq⟩
      exact ⟨q, List.mem_cons.mpr (Or.inr hq), hpq⟩

private def findUniqueProjAux (proj : Nat × Nat → Nat) (allEs : List (Nat × Nat)) :
    List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | e :: rest, idx =>
    if (eraseIdx allEs idx).all (fun q => decide (proj q ≠ proj e)) then some idx
    else findUniqueProjAux proj allEs rest (idx + 1)

private theorem findUniqueProjAux_some (proj : Nat × Nat → Nat) (allEs : List (Nat × Nat)) :
    ∀ (rem : List (Nat × Nat)) (idx k : Nat),
      idx + rem.length = allEs.length →
      (∀ j < rem.length, getAt (0, 0) rem j = getAt (0, 0) allEs (idx + j)) →
      findUniqueProjAux proj allEs rem idx = some k →
      k < allEs.length ∧ ∀ q ∈ eraseIdx allEs k, proj q ≠ proj (getAt (0, 0) allEs k)
  | [], _, _, _, _, h => nomatch h
  | e :: rem, idx, k, hsum, halign, h => by
    dsimp [findUniqueProjAux] at h
    if hcond : ((eraseIdx allEs idx).all fun q => decide (proj q ≠ proj e)) = true then
      rw [my_if_pos hcond] at h
      injection h with h_eq
      subst h_eq
      have hk_lt : idx < allEs.length := by
        rw [← hsum, List.length_cons]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ rem.length)
      have he_eq : e = getAt (0, 0) allEs idx := by
        have h0 := halign 0 (Nat.zero_lt_succ rem.length)
        rw [Nat.add_zero] at h0; exact h0
      refine ⟨hk_lt, fun q hq => ?_⟩
      have hall := list_all_true _ hcond q hq
      rw [← he_eq]; exact of_decide_eq_true hall
    else
      rw [my_if_neg hcond] at h
      have hsum' : (idx + 1) + rem.length = allEs.length := by
        rw [List.length_cons] at hsum
        rw [Nat.add_assoc idx 1 rem.length, Nat.add_comm 1 rem.length, ← Nat.add_assoc]
        exact hsum
      have halign' : ∀ j < rem.length, getAt (0, 0) rem j = getAt (0, 0) allEs ((idx + 1) + j) := by
        intro j hj
        have h1 := halign (j + 1) (Nat.succ_lt_succ hj)
        dsimp [getAt] at h1
        rw [Nat.add_assoc idx 1 j, Nat.add_comm 1 j, ← Nat.add_assoc]; exact h1
      exact findUniqueProjAux_some proj allEs rem (idx + 1) k hsum' halign' h

private theorem findUniqueProjAux_none (proj : Nat × Nat → Nat) (allEs : List (Nat × Nat)) :
    ∀ (rem : List (Nat × Nat)) (idx : Nat),
      idx + rem.length = allEs.length →
      (∀ j < rem.length, getAt (0, 0) rem j = getAt (0, 0) allEs (idx + j)) →
      findUniqueProjAux proj allEs rem idx = none →
      ∀ j < rem.length, proj (getAt (0, 0) allEs (idx + j)) ∈ (eraseIdx allEs (idx + j)).map proj
  | [], _, _, _, _, _, hj => nomatch hj
  | e :: rem, idx, hsum, halign, h, j, hj => by
    dsimp [findUniqueProjAux] at h
    if hcond : ((eraseIdx allEs idx).all fun q => decide (proj q ≠ proj e)) = true then
      rw [my_if_pos hcond] at h; nomatch h
    else
      rw [my_if_neg hcond] at h
      have hcf : ((eraseIdx allEs idx).all fun q => decide (proj q ≠ proj e)) = false :=
        Bool.eq_false_iff.mpr hcond
      match j with
      | 0 =>
        rw [Nat.add_zero]
        have he_eq : e = getAt (0, 0) allEs idx := by
          have h0 := halign 0 (Nat.zero_lt_succ rem.length)
          rw [Nat.add_zero] at h0; exact h0
        rcases exists_false_of_all_false (fun q : Nat × Nat => decide (proj q ≠ proj e)) (eraseIdx allEs idx) hcf with
          ⟨q, hq, hqf⟩
        have hne : ¬ (proj q ≠ proj e) := of_decide_eq_false hqf
        have hqe : proj q = proj e := if h1 : proj q = proj e then h1 else False.elim (hne h1)
        rw [← he_eq, ← hqe]
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      | j' + 1 =>
        have hsum' : (idx + 1) + rem.length = allEs.length := by
          rw [List.length_cons] at hsum
          rw [Nat.add_assoc idx 1 rem.length, Nat.add_comm 1 rem.length, ← Nat.add_assoc]
          exact hsum
        have halign' : ∀ m < rem.length, getAt (0, 0) rem m = getAt (0, 0) allEs ((idx + 1) + m) := by
          intro m hm
          have h1 := halign (m + 1) (Nat.succ_lt_succ hm)
          dsimp [getAt] at h1
          rw [Nat.add_assoc idx 1 m, Nat.add_comm 1 m, ← Nat.add_assoc]; exact h1
        have ih := findUniqueProjAux_none proj allEs rem (idx + 1) hsum' halign' h j' (Nat.lt_of_succ_lt_succ hj)
        have hidx : (idx + 1) + j' = idx + (j' + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 j']
        rwa [hidx] at ih

private def pickK22 (u0 v0 : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = u0 then
    if e.2 = v0 then e.1 else e.2
  else
    if e.2 = v0 then e.2 else e.1

private theorem pickK22_endpoint (u0 v0 : Nat) (e : Nat × Nat) :
    pickK22 u0 v0 e = e.1 ∨ pickK22 u0 v0 e = e.2 := by
  dsimp [pickK22]
  if h1 : e.1 = u0 then
    if h2 : e.2 = v0 then
      rw [my_if_pos h1, my_if_pos h2]; exact Or.inl rfl
    else
      rw [my_if_pos h1, my_if_neg h2]; exact Or.inr rfl
  else
    if h2 : e.2 = v0 then
      rw [my_if_neg h1, my_if_pos h2]; exact Or.inr rfl
    else
      rw [my_if_neg h1, my_if_neg h2]; exact Or.inl rfl

private theorem pickK22_inj (S u0 u1 v0 v1 : Nat) (es : List (Nat × Nat))
    (hS : ∀ p ∈ es, p.1 ≤ S ∧ S < p.2)
    (hu1_dom : ∀ p ∈ es, p.1 = u0 ∨ p.1 = u1)
    (hv1_dom : ∀ p ∈ es, p.2 = v0 ∨ p.2 = v1) :
    ∀ p ∈ es, ∀ q ∈ es, pickK22 u0 v0 p = pickK22 u0 v0 q → p = q := by
  intro p hp q hq heq
  have hpS := hS p hp
  have hqS := hS q hq
  have hp1_u1 : p.1 ≠ u0 → p.1 = u1 := fun hne =>
    match hu1_dom p hp with | Or.inl h => False.elim (hne h) | Or.inr h => h
  have hq1_u1 : q.1 ≠ u0 → q.1 = u1 := fun hne =>
    match hu1_dom q hq with | Or.inl h => False.elim (hne h) | Or.inr h => h
  have hp2_v1 : p.2 ≠ v0 → p.2 = v1 := fun hne =>
    match hv1_dom p hp with | Or.inl h => False.elim (hne h) | Or.inr h => h
  have hq2_v1 : q.2 ≠ v0 → q.2 = v1 := fun hne =>
    match hv1_dom q hq with | Or.inl h => False.elim (hne h) | Or.inr h => h
  dsimp [pickK22] at heq
  if hp1 : p.1 = u0 then
    if hp2 : p.2 = v0 then
      rw [my_if_pos hp1, my_if_pos hp2] at heq
      if hq1 : q.1 = u0 then
        if hq2 : q.2 = v0 then
          exact Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)
        else
          rw [my_if_pos hq1, my_if_neg hq2] at heq
          exact False.elim (absurd_le_lt hpS.1 hqS.2 heq)
      else
        if hq2 : q.2 = v0 then
          rw [my_if_neg hq1, my_if_pos hq2] at heq
          exact False.elim (absurd_le_lt hpS.1 hqS.2 heq)
        else
          rw [my_if_neg hq1, my_if_neg hq2] at heq
          exact False.elim (hq1 (heq.symm.trans hp1))
    else
      rw [my_if_pos hp1, my_if_neg hp2] at heq
      if hq1 : q.1 = u0 then
        if hq2 : q.2 = v0 then
          rw [my_if_pos hq1, my_if_pos hq2] at heq
          exact False.elim (absurd_le_lt hqS.1 hpS.2 heq.symm)
        else
          rw [my_if_pos hq1, my_if_neg hq2] at heq
          exact Prod.ext (hp1.trans hq1.symm) heq
      else
        if hq2 : q.2 = v0 then
          rw [my_if_neg hq1, my_if_pos hq2] at heq
          exact False.elim (hp2 (heq.trans hq2))
        else
          rw [my_if_neg hq1, my_if_neg hq2] at heq
          exact False.elim (absurd_le_lt hqS.1 hpS.2 heq.symm)
  else
    if hp2 : p.2 = v0 then
      rw [my_if_neg hp1, my_if_pos hp2] at heq
      if hq1 : q.1 = u0 then
        if hq2 : q.2 = v0 then
          rw [my_if_pos hq1, my_if_pos hq2] at heq
          exact False.elim (absurd_le_lt hqS.1 hpS.2 heq.symm)
        else
          rw [my_if_pos hq1, my_if_neg hq2] at heq
          exact False.elim (hq2 (heq.symm.trans hp2))
      else
        if hq2 : q.2 = v0 then
          exact Prod.ext ((hp1_u1 hp1).trans (hq1_u1 hq1).symm) (hp2.trans hq2.symm)
        else
          rw [my_if_neg hq1, my_if_neg hq2] at heq
          exact False.elim (absurd_le_lt hqS.1 hpS.2 heq.symm)
    else
      rw [my_if_neg hp1, my_if_neg hp2] at heq
      if hq1 : q.1 = u0 then
        if hq2 : q.2 = v0 then
          rw [my_if_pos hq1, my_if_pos hq2] at heq
          exact False.elim (hp1 (heq.trans hq1))
        else
          rw [my_if_pos hq1, my_if_neg hq2] at heq
          exact False.elim (absurd_le_lt hpS.1 hqS.2 heq)
      else
        if hq2 : q.2 = v0 then
          rw [my_if_neg hq1, my_if_pos hq2] at heq
          exact False.elim (absurd_le_lt hpS.1 hqS.2 heq)
        else
          rw [my_if_neg hq1, my_if_neg hq2] at heq
          exact Prod.ext heq ((hp2_v1 hp2).trans (hq2_v1 hq2).symm)

private theorem exists_second_or_all_eq :
    ∀ (xs : List Nat) (u0 : Nat),
      (∀ x ∈ xs, x = u0) ∨ (∃ u1 ∈ xs, u1 ≠ u0)
  | [], _ => Or.inl (fun _ h => nomatch h)
  | x :: xs, u0 =>
    if hx : x = u0 then
      match exists_second_or_all_eq xs u0 with
      | Or.inl hall => Or.inl (fun z hz => by
          match List.mem_cons.mp hz with
          | Or.inl rfl => exact hx
          | Or.inr hm => exact hall z hm)
      | Or.inr ⟨u1, hu1, hne⟩ => Or.inr ⟨u1, List.mem_cons.mpr (Or.inr hu1), hne⟩
    else
      Or.inr ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩

private theorem orient_bipartite_peel (S : Nat) :
    ∀ (fuel : Nat) (es : List (Nat × Nat)),
      es.length ≤ fuel →
      fuel ≤ 5 →
      AllDistinct es →
      (∀ p ∈ es, p.1 ≤ S ∧ S < p.2) →
      ∃ cs : List Nat,
        cs.length = es.length ∧
        AllDistinct cs ∧
        Pairwise2 EdgeEndpoint cs es
  | 0, es, hle, _, _, _ => by
    cases es with
    | nil => exact ⟨[], rfl, AllDistinct.nil, Pairwise2.nil⟩
    | cons _ _ => exact nomatch hle
  | _ + 1, [], _, _, _, _ =>
    ⟨[], rfl, AllDistinct.nil, Pairwise2.nil⟩
  | fuel + 1, e0 :: rest, hle_fuel, hfuel5, hdist, hS => by
    let es := e0 :: rest
    have hsum0 : 0 + es.length = es.length := Nat.zero_add es.length
    have halign0 : ∀ j < es.length, getAt (0, 0) es j = getAt (0, 0) es (0 + j) := fun j _ => by
      rw [Nat.zero_add]
    match hL : findUniqueProjAux Prod.fst es es 0 with
    | some k =>
      have ⟨hk_lt, hk_uniq⟩ := findUniqueProjAux_some Prod.fst es es 0 k hsum0 halign0 hL
      have hl : (eraseIdx es k).length + 1 = es.length := eraseIdx_length es k hk_lt
      have hes'_len : (eraseIdx es k).length ≤ fuel := by
        have hsucc : (eraseIdx es k).length + 1 ≤ fuel + 1 := by rw [hl]; exact hle_fuel
        exact Nat.le_of_succ_le_succ hsucc
      have hes'_dist : AllDistinct (eraseIdx es k) := allDistinct_eraseIdx es k hdist
      have hes'_S : ∀ p ∈ eraseIdx es k, p.1 ≤ S ∧ S < p.2 :=
        fun p hp => hS p (eraseIdx_subset es k p hp)
      rcases orient_bipartite_peel S fuel (eraseIdx es k) hes'_len (Nat.le_of_succ_le hfuel5) hes'_dist hes'_S with
        ⟨cs', hcs'_len, hcs'_dist, hcs'_for⟩
      have hek_mem : getAt (0, 0) es k ∈ es := getAt_mem (0, 0) es k hk_lt
      have hek_S : (getAt (0, 0) es k).1 ≤ S := (hS _ hek_mem).1
      have hnot_in : ∀ z ∈ cs', z ≠ (getAt (0, 0) es k).1 := by
        intro z hz heq
        rcases edgeMatch_mem_bounds hcs'_for z hz with ⟨q, hq, hzq⟩
        match hzq with
        | Or.inl hzq1 => exact hk_uniq q hq (hzq1.symm.trans heq)
        | Or.inr hzq2 => exact absurd_le_lt hek_S (hes'_S q hq).2 (heq.symm.trans hzq2)
      refine ⟨insertIdx k (getAt (0, 0) es k).1 cs', ?_,
        allDistinct_insertIdx k (getAt (0, 0) es k).1 cs' hcs'_dist hnot_in,
        pairwise2_insertIdx (0, 0) es k cs' (getAt (0, 0) es k).1 hk_lt (Or.inl rfl) hcs'_for⟩
      rw [insertIdx_length, hcs'_len, hl]
    | none =>
      match hR : findUniqueProjAux Prod.snd es es 0 with
      | some k =>
        have ⟨hk_lt, hk_uniq⟩ := findUniqueProjAux_some Prod.snd es es 0 k hsum0 halign0 hR
        have hl : (eraseIdx es k).length + 1 = es.length := eraseIdx_length es k hk_lt
        have hes'_len : (eraseIdx es k).length ≤ fuel := by
          have hsucc : (eraseIdx es k).length + 1 ≤ fuel + 1 := by rw [hl]; exact hle_fuel
          exact Nat.le_of_succ_le_succ hsucc
        have hes'_dist : AllDistinct (eraseIdx es k) := allDistinct_eraseIdx es k hdist
        have hes'_S : ∀ p ∈ eraseIdx es k, p.1 ≤ S ∧ S < p.2 :=
          fun p hp => hS p (eraseIdx_subset es k p hp)
        rcases orient_bipartite_peel S fuel (eraseIdx es k) hes'_len (Nat.le_of_succ_le hfuel5) hes'_dist hes'_S with
          ⟨cs', hcs'_len, hcs'_dist, hcs'_for⟩
        have hek_mem : getAt (0, 0) es k ∈ es := getAt_mem (0, 0) es k hk_lt
        have hek_S : S < (getAt (0, 0) es k).2 := (hS _ hek_mem).2
        have hnot_in : ∀ z ∈ cs', z ≠ (getAt (0, 0) es k).2 := by
          intro z hz heq
          rcases edgeMatch_mem_bounds hcs'_for z hz with ⟨q, hq, hzq⟩
          match hzq with
          | Or.inl hzq1 => exact absurd_le_lt (hes'_S q hq).1 hek_S (hzq1.symm.trans heq)
          | Or.inr hzq2 => exact hk_uniq q hq (hzq2.symm.trans heq)
        refine ⟨insertIdx k (getAt (0, 0) es k).2 cs', ?_,
          allDistinct_insertIdx k (getAt (0, 0) es k).2 cs' hcs'_dist hnot_in,
          pairwise2_insertIdx (0, 0) es k cs' (getAt (0, 0) es k).2 hk_lt (Or.inr rfl) hcs'_for⟩
        rw [insertIdx_length, hcs'_len, hl]
      | none =>
        have hes_le5 : es.length ≤ 5 := Nat.le_trans hle_fuel hfuel5
        let L := es.map Prod.fst
        let R := es.map Prod.snd
        have hL_rep : ∀ i, i < L.length → getAt 0 L i ∈ eraseIdx L i := by
          intro i hi
          have hi_es : i < es.length := by rw [← List.length_map]; exact hi
          have hn := findUniqueProjAux_none Prod.fst es es 0 hsum0 halign0 hL i hi_es
          rw [Nat.zero_add] at hn
          dsimp [L]
          rw [getAt_map (0, 0) 0 Prod.fst es i hi_es, ← eraseIdx_map Prod.fst es i]
          exact hn
        have hR_rep : ∀ i, i < R.length → getAt 0 R i ∈ eraseIdx R i := by
          intro i hi
          have hi_es : i < es.length := by rw [← List.length_map]; exact hi
          have hn := findUniqueProjAux_none Prod.snd es es 0 hsum0 halign0 hR i hi_es
          rw [Nat.zero_add] at hn
          dsimp [R]
          rw [getAt_map (0, 0) 0 Prod.snd es i hi_es, ← eraseIdx_map Prod.snd es i]
          exact hn
        have hL_2 : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a = b ∨ a = c ∨ b = c :=
          two_vals_of_all_repeated_le5 L (by dsimp [L]; rw [List.length_map]; exact hes_le5) hL_rep
        have hR_2 : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a = b ∨ a = c ∨ b = c :=
          two_vals_of_all_repeated_le5 R (by dsimp [R]; rw [List.length_map]; exact hes_le5) hR_rep
        let u0 := e0.1
        let v0 := e0.2
        have hu0_mem : u0 ∈ L := List.mem_map.mpr ⟨e0, List.mem_cons.mpr (Or.inl rfl), rfl⟩
        have hv0_mem : v0 ∈ R := List.mem_map.mpr ⟨e0, List.mem_cons.mpr (Or.inl rfl), rfl⟩
        have hL_pair : ∃ u1, ∀ p ∈ es, p.1 = u0 ∨ p.1 = u1 := by
          match exists_second_or_all_eq L u0 with
          | Or.inl hall =>
            exact ⟨u0, fun p hp => Or.inl (hall p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
          | Or.inr ⟨u1, hu1, hne⟩ =>
            refine ⟨u1, fun p hp => ?_⟩
            have hpL : p.1 ∈ L := List.mem_map.mpr ⟨p, hp, rfl⟩
            match hL_2 u0 hu0_mem u1 hu1 p.1 hpL with
            | Or.inl h01 => exact False.elim (hne h01.symm)
            | Or.inr (Or.inl h0p) => exact Or.inl h0p.symm
            | Or.inr (Or.inr h1p) => exact Or.inr h1p.symm
        have hR_pair : ∃ v1, ∀ p ∈ es, p.2 = v0 ∨ p.2 = v1 := by
          match exists_second_or_all_eq R v0 with
          | Or.inl hall =>
            exact ⟨v0, fun p hp => Or.inl (hall p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
          | Or.inr ⟨v1, hv1, hne⟩ =>
            refine ⟨v1, fun p hp => ?_⟩
            have hpR : p.2 ∈ R := List.mem_map.mpr ⟨p, hp, rfl⟩
            match hR_2 v0 hv0_mem v1 hv1 p.2 hpR with
            | Or.inl h01 => exact False.elim (hne h01.symm)
            | Or.inr (Or.inl h0p) => exact Or.inl h0p.symm
            | Or.inr (Or.inr h1p) => exact Or.inr h1p.symm
        rcases hL_pair with ⟨u1, hu1_dom⟩
        rcases hR_pair with ⟨v1, hv1_dom⟩
        let f := pickK22 u0 v0
        have hf_inj : ∀ p ∈ es, ∀ q ∈ es, f p = f q → p = q :=
          pickK22_inj S u0 u1 v0 v1 es hS hu1_dom hv1_dom
        have hfor : ∀ (xs : List (Nat × Nat)), Pairwise2 EdgeEndpoint (xs.map f) xs := by
          intro xs
          induction xs with
          | nil => exact Pairwise2.nil
          | cons p _ ih => exact Pairwise2.cons (pickK22_endpoint u0 v0 p) ih
        exact ⟨es.map f, (by rw [List.length_map]), allDistinct_map_of_inj hdist hf_inj, hfor es⟩

/-- T11 (0 Classical.choice): Any <= 5 distinct bipartite edges across S admit a distinct orientation
    via direct structural degree-1 peeling and explicit 4-cycle K_{2,2} routing (zero RGS tables). -/
theorem orient_bipartite_le5_exists (S : Nat) (es : List (Nat × Nat))
    (hlen : es.length ≤ 5)
    (hdist : AllDistinct es)
    (hS : ∀ p ∈ es, p.1 ≤ S ∧ S < p.2) :
    ∃ cs : List Nat,
      cs.length = es.length ∧
      AllDistinct cs ∧
      Pairwise2 (fun c e => c = e.1 ∨ c = e.2) cs es :=
  orient_bipartite_peel S 5 es hlen (Nat.le_refl 5) hdist hS

/-- T12 (0 Classical.choice): Unconditional constructive proof of Erdos709_Works n 2 for all n <= 5. -/
theorem erdos709_works_le_5_2 (n : Nat) (hn : n ≤ 5) : Erdos709_Works n 2 := by
  intro A hlen hdist hge2 start
  let M := listMax A
  let mkEdge : Nat → Nat × Nat := fun a => (straddleLeft start M a, straddleRight start M a)
  let es := A.map mkEdge
  have hes_len : es.length ≤ 5 := by dsimp [es]; rw [List.length_map, hlen]; exact hn
  have hmk_inj : ∀ a ∈ A, ∀ b ∈ A, mkEdge a = mkEdge b → a = b := by
    intro a ha b hb heq
    have ha1 : 1 ≤ a := Nat.le_trans (Nat.le_succ 1) (hge2 a ha)
    have hb1 : 1 ≤ b := Nat.le_trans (Nat.le_succ 1) (hge2 b hb)
    have hsa := (midpoint_straddle_pair_spec start M a ha1 (le_listMax ha)).2.2.2.2.2.2
    have hsb := (midpoint_straddle_pair_spec start M b hb1 (le_listMax hb)).2.2.2.2.2.2
    have h1 : straddleLeft start M a = straddleLeft start M b := congrArg Prod.fst heq
    have h2 : straddleRight start M a = straddleRight start M b := congrArg Prod.snd heq
    rw [← hsa, ← hsb, h1, h2]
  have hes_dist : AllDistinct es := allDistinct_map_of_inj hdist hmk_inj
  have hes_S : ∀ p ∈ es, p.1 ≤ start + M ∧ start + M < p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    have hs := midpoint_straddle_pair_spec start M a (Nat.le_trans (Nat.le_succ 1) (hge2 a ha)) (le_listMax ha)
    exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩
  rcases orient_bipartite_le5_exists (start + M) es hes_len hes_dist hes_S with ⟨cs, hcs_len, hcs_dist, hcs_for2⟩
  refine ⟨cs, by rw [hcs_len]; rw [List.length_map], hcs_dist, ?_⟩
  have hunpack :
      ∀ (cds : List Nat) (as : List Nat),
        (∀ a ∈ as, 1 ≤ a ∧ a ≤ M) →
        Pairwise2 (fun c e => c = e.1 ∨ c = e.2) cds (as.map mkEdge) →
        Pairwise2 (fun m a => a ∣ m ∧ start + 1 ≤ m ∧ m ≤ start + 2 * M) cds as := by
    intro cds as
    induction as generalizing cds with
    | nil =>
      intro _ hfor
      cases hfor with
      | nil => exact Pairwise2.nil
    | cons a as' ih =>
      intro hbounds hfor
      cases hfor with
      | @cons c _ cds' _ hca hrest =>
        have ha_b := hbounds a (List.mem_cons.mpr (Or.inl rfl))
        have hs := midpoint_straddle_pair_spec start M a ha_b.1 ha_b.2
        have hhead : a ∣ c ∧ start + 1 ≤ c ∧ c ≤ start + 2 * M := by
          match hca with
          | Or.inl hc1 =>
            rw [hc1]; dsimp [mkEdge]
            exact ⟨hs.1, hs.2.2.1,
              Nat.le_trans hs.2.2.2.1 (Nat.add_le_add_left (by rw [Nat.two_mul]; exact Nat.le_add_right M M) start)⟩
          | Or.inr hc2 =>
            rw [hc2]; dsimp [mkEdge]
            exact ⟨hs.2.1,
              Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right start M)) hs.2.2.2.2.1,
              hs.2.2.2.2.2.1⟩
        exact Pairwise2.cons hhead (ih cds' (fun z hz => hbounds z (List.mem_cons.mpr (Or.inr hz))) hrest)
  exact hunpack cs A (fun a ha => ⟨Nat.le_trans (Nat.le_succ 1) (hge2 a ha), le_listMax ha⟩) hcs_for2

/-- T13 (0 Classical.choice): Singleton case Works 1 1 and IsOptimal 1 1. -/
theorem erdos709_works_1_1 : Erdos709_Works 1 1 := by
  intro A hlen _ hge2 start
  match A, hlen with
  | [a], _ =>
    have ha1 : 1 ≤ a := Nat.le_trans (Nat.le_succ 1) (hge2 a (List.mem_cons.mpr (Or.inl rfl)))
    have hmax : listMax [a] = a := by
      change (if a ≤ listMax [] then listMax [] else a) = a
      have hnot : ¬ (a ≤ listMax []) := fun h0 => Nat.not_succ_le_zero 0 (Nat.le_trans ha1 h0)
      rw [my_if_neg hnot]
    have hs := midpoint_straddle_pair_spec start a a ha1 (Nat.le_refl a)
    refine ⟨[straddleLeft start a a], rfl, AllDistinct.cons (fun _ h => nomatch h) AllDistinct.nil, ?_⟩
    refine Pairwise2.cons ⟨hs.1, hs.2.2.1, ?_⟩ Pairwise2.nil
    rw [hmax, Nat.one_mul]; exact hs.2.2.2.1

private theorem allDistinct_range : ∀ (m : Nat), AllDistinct (List.range m)
  | 0 => AllDistinct.nil
  | m + 1 => by
    rw [List.range_succ]
    exact allDistinct_append_of_disjoint (List.range m) [m] (allDistinct_range m)
      (AllDistinct.cons (fun _ h => nomatch h) AllDistinct.nil)
      (fun x hx hmem => Nat.ne_of_lt (List.mem_range.mp hx) (List.mem_singleton.mp hmem))

theorem not_erdos709_works_pos_0 (n : Nat) (hn : 1 ≤ n) : ¬ Erdos709_Works n 0 := by
  intro hw
  let A := (List.range n).map (· + 2)
  have hlen : A.length = n := by dsimp [A]; rw [List.length_map, List.length_range]
  have hdist : AllDistinct A :=
    allDistinct_map_of_inj (allDistinct_range n) (fun _ _ _ _ h => Nat.add_right_cancel h)
  have hge2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha; rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact Nat.le_add_left 2 i
  rcases hw A hlen hdist hge2 0 with ⟨_, _, _, hfor⟩
  cases hA : A with
  | nil =>
    rw [hA] at hlen
    dsimp at hlen
    rw [← hlen] at hn
    exact nomatch hn
  | cons _ _ =>
    rw [hA] at hfor
    cases hfor with
    | cons hhead _ =>
      have hlo := hhead.2.1
      have hhi := hhead.2.2
      rw [Nat.zero_mul, Nat.add_zero] at hhi
      exact Nat.not_succ_le_zero 0 (Nat.le_trans hlo hhi)

theorem erdos709_isOptimal_1_1 : Erdos709_IsOptimal 1 1 :=
  ⟨erdos709_works_1_1, fun j hj => by
    match j, hj with
    | 0, _ => exact not_erdos709_works_pos_0 1 (Nat.le_refl 1)⟩

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem dvd_listProd {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ∣ listProd xs
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp [listProd]
    match List.mem_cons.mp h with
    | Or.inl rfl => exact ⟨listProd ys, rfl⟩
    | Or.inr hmem =>
      rcases dvd_listProd hmem with ⟨k, hk⟩
      exact ⟨y * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]⟩

private theorem unique_multiple_at_center (a q k n x0 : Nat)
    (hn : 2 ≤ n) (ha : n ≤ a) (hx0 : x0 = a * q)
    (hlo : x0 - (n - 1) ≤ a * k) (hhi : a * k ≤ x0 + (n - 1)) :
    a * k = x0 := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
  have h_n_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  if hk_lt : k < q then
    have hmul : a * (k + 1) ≤ x0 := by rw [hx0]; exact Nat.mul_le_mul_left a hk_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have h1 : a * k + n ≤ x0 := Nat.le_trans (Nat.add_le_add_left ha (a * k)) hmul
    have hx_ge : n - 1 ≤ x0 :=
      Nat.le_trans (Nat.le_add_right (n - 1) 1)
        (by rw [h_n_eq]; exact Nat.le_trans (Nat.le_add_left n (a * k)) h1)
    have h2 : x0 ≤ a * k + (n - 1) := by
      have hadd := Nat.add_le_add_right hlo (n - 1)
      rw [Nat.sub_add_cancel hx_ge] at hadd; exact hadd
    have h3 : a * k + n ≤ a * k + (n - 1) := Nat.le_trans h1 h2
    have h4 : (n - 1) + 1 ≤ n - 1 := by rw [h_n_eq]; exact Nat.le_of_add_le_add_left h3
    exact False.elim (Nat.not_succ_le_self (n - 1) h4)
  else if hq_lt : q < k then
    have hmul : a * (q + 1) ≤ a * k := Nat.mul_le_mul_left a hq_lt
    rw [Nat.mul_add, Nat.mul_one, ← hx0] at hmul
    have h1 : x0 + n ≤ x0 + (n - 1) :=
      Nat.le_trans (Nat.add_le_add_left ha x0) (Nat.le_trans hmul hhi)
    have h2 : (n - 1) + 1 ≤ n - 1 := by rw [h_n_eq]; exact Nat.le_of_add_le_add_left h1
    exact False.elim (Nat.not_succ_le_self (n - 1) h2)
  else
    have hkq : k = q := Nat.le_antisymm (Nat.not_lt.mp hq_lt) (Nat.not_lt.mp hk_lt)
    rw [hkq, hx0]

/-- T14 (0 Classical.choice): Universal k=1 lower bound ¬ Erdos709_Works n 1 for all n >= 2. -/
theorem not_erdos709_works_ge_2_1 (n : Nat) (hn : 2 ≤ n) : ¬ Erdos709_Works n 1 := by
  intro hw
  let A := (List.range n).map (· + n)
  have hlen : A.length = n := by dsimp [A]; rw [List.length_map, List.length_range]
  have hdist : AllDistinct A :=
    allDistinct_map_of_inj (allDistinct_range n) (fun _ _ _ _ h => Nat.add_right_cancel h)
  have hge2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha; rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact Nat.le_trans hn (Nat.le_add_left n i)
  have hmax_le : listMax A ≤ 2 * n - 1 := by
    apply listMax_le_of_forall
    intro a ha; rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have hi_lt : i + 1 ≤ n := List.mem_range.mp hi
    have hsum : (i + n) + 1 ≤ 2 * n := by
      rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm n 1, ← Nat.add_assoc]
      exact Nat.add_le_add_right hi_lt n
    exact Nat.le_sub_of_add_le hsum
  have hn_mem : n ∈ A := by
    dsimp [A]; apply List.mem_map.mpr
    exact ⟨0, List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn), Nat.zero_add n⟩
  have hn1_mem : n + 1 ∈ A := by
    dsimp [A]; apply List.mem_map.mpr
    exact ⟨1, List.mem_range.mpr hn, Nat.add_comm 1 n⟩
  have hx0_ge_n : n ≤ listProd A := by
    rcases dvd_listProd hn_mem with ⟨q, hq⟩
    if hq0 : q = 0 then
      have hpos : 1 ≤ listProd A := by
        have hlp : ∀ {xs : List Nat}, (∀ z ∈ xs, 1 ≤ z) → 1 ≤ listProd xs := by
          intro xs h1
          induction xs with
          | nil => exact Nat.le_refl 1
          | cons z zs ih =>
            dsimp [listProd]
            rw [← Nat.mul_one 1]
            exact Nat.mul_le_mul (h1 z (List.mem_cons.mpr (Or.inl rfl)))
              (ih (fun w hw => h1 w (List.mem_cons.mpr (Or.inr hw))))
        exact hlp (fun a ha => Nat.le_trans (Nat.le_succ 1) (hge2 a ha))
      rw [hq, hq0, Nat.mul_zero] at hpos
      exact nomatch hpos
    else
      rw [hq]
      exact Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hq0)
  let start := listProd A - n
  have hstart_p1 : start + 1 = listProd A - (n - 1) := by
    dsimp [start]
    have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
    have h_eq : (listProd A - n + 1) + (n - 1) = listProd A := by
      rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn1, Nat.sub_add_cancel hx0_ge_n]
    have hx_ge1 : n - 1 ≤ listProd A := Nat.le_trans (Nat.sub_le n 1) hx0_ge_n
    have h_rhs : (listProd A - (n - 1)) + (n - 1) = listProd A := Nat.sub_add_cancel hx_ge1
    exact Nat.add_right_cancel (h_eq.trans h_rhs.symm)
  have hstart_hi : start + 1 * listMax A ≤ listProd A + (n - 1) := by
    rw [Nat.one_mul]
    have h1 : start + listMax A ≤ start + (2 * n - 1) := Nat.add_le_add_left hmax_le start
    have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
    have h2n : 2 * n - 1 = n + (n - 1) := by
      have h_add : (n + (n - 1)) + 1 = 2 * n := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hn1, Nat.two_mul]
      have h2n_ge1 : 1 ≤ 2 * n := Nat.le_trans hn1 (by rw [Nat.two_mul]; exact Nat.le_add_right n n)
      have h_lhs : (2 * n - 1) + 1 = 2 * n := Nat.sub_add_cancel h2n_ge1
      exact Nat.add_right_cancel (h_lhs.trans h_add.symm)
    have h2 : start + (2 * n - 1) = listProd A + (n - 1) := by
      dsimp [start]; rw [h2n, ← Nat.add_assoc, Nat.sub_add_cancel hx0_ge_n]
    rw [← h2]; exact h1
  have hrange2 : ∀ (m : Nat), List.range (m + 2) = 0 :: 1 :: (List.range m).map (· + 2) := by
    intro m
    induction m with
    | zero => rfl
    | succ _ ih =>
      rw [List.range_succ, ih, List.range_succ, List.map_append]
      rfl
  rcases hw A hlen hdist hge2 start with ⟨cs, _, hcs_dist, hfor⟩
  cases h_n0 : n with
  | zero => rw [h_n0] at hn; exact nomatch hn
  | succ n1 =>
    cases h_n1 : n1 with
    | zero => rw [h_n0, h_n1] at hn; exact nomatch hn
    | succ m =>
      have h_nm : n = m + 2 := by rw [h_n0, h_n1]
      have hA_head : ∃ restA, A = n :: (n + 1) :: restA := by
        have hA_def : A = (List.range (m + 2)).map (· + n) := by dsimp [A]; rw [h_nm]
        rw [hA_def, hrange2 m]
        dsimp [List.map]
        rw [Nat.zero_add, Nat.add_comm 1 n]
        exact ⟨_, rfl⟩
      rcases hA_head with ⟨restA, hA_eq⟩
      have hfor2 : Pairwise2 (fun m a => a ∣ m ∧ start + 1 ≤ m ∧ m ≤ start + 1 * listMax A) cs (n :: (n + 1) :: restA) :=
        hA_eq ▸ hfor
      cases hfor2 with
      | @cons c0 _ _ _ h0 hfor1 =>
        cases hfor1 with
        | @cons c1 _ _ _ h1 _ =>
          cases hcs_dist with
          | cons hc0_not _ =>
            rcases h0 with ⟨⟨k0, hk0⟩, hlo0, hhi0⟩
            rcases h1 with ⟨⟨k1, hk1⟩, hlo1, hhi1⟩
            rcases dvd_listProd hn_mem with ⟨q0, hq0⟩
            rcases dvd_listProd hn1_mem with ⟨q1, hq1⟩
            rw [hstart_p1] at hlo0 hlo1
            have hhi0' : n * k0 ≤ listProd A + (n - 1) := hk0 ▸ Nat.le_trans hhi0 hstart_hi
            have hhi1' : (n + 1) * k1 ≤ listProd A + (n - 1) := hk1 ▸ Nat.le_trans hhi1 hstart_hi
            have hc0_eq : c0 = listProd A :=
              hk0.trans (unique_multiple_at_center n q0 k0 n (listProd A) hn (Nat.le_refl n) hq0 (hk0 ▸ hlo0) hhi0')
            have hc1_eq : c1 = listProd A :=
              hk1.trans (unique_multiple_at_center (n + 1) q1 k1 n (listProd A) hn (Nat.le_succ n) hq1 (hk1 ▸ hlo1) hhi1')
            exact hc0_not c1 (List.mem_cons.mpr (Or.inl rfl)) (hc1_eq.trans hc0_eq.symm)

/-- T15 (0 Classical.choice): Unconditional optimality IsOptimal n 2 for all n in {2, 3, 4, 5}. -/
theorem erdos709_isOptimal_2_to_5 (n : Nat) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Erdos709_IsOptimal n 2 := by
  refine ⟨erdos709_works_le_5_2 n hn5, fun j hj => ?_⟩
  match j with
  | 0 => exact not_erdos709_works_pos_0 n (Nat.le_trans (Nat.le_succ 1) hn2)
  | 1 => exact not_erdos709_works_ge_2_1 n hn2
  | k + 2 => exact False.elim (Nat.not_succ_le_zero k (nat_le_of_add_le_add_right (c := 2) hj))

-- ============================================================================
-- Section 3: Closed-Form Degree-6 Polynomial Bezout-CRT Identity (M = 90k + 19)
--            and Unconditional ¬ Erdos709_Works n 2 for ALL n >= 6
-- ============================================================================

def polyEval (k : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + k * polyEval k cs

def polyAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (a : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => (a * c) :: polyScale a cs

def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | c :: cs, ys => polyAdd (polyScale c ys) (0 :: polyMul cs ys)

private theorem polyEval_add (k : Nat) :
    ∀ (xs ys : List Nat), polyEval k (polyAdd xs ys) = polyEval k xs + polyEval k ys
  | [], [] => rfl
  | [], _ :: _ => by change _ = 0 + _; rw [Nat.zero_add]; rfl
  | _ :: _, [] => by change _ = _ + 0; rw [Nat.add_zero]; rfl
  | x :: xs, y :: ys => by
    dsimp [polyAdd, polyEval]
    rw [polyEval_add k xs ys, Nat.mul_add]
    rw [Nat.add_assoc x y, ← Nat.add_assoc y (k * polyEval k xs), Nat.add_comm y (k * polyEval k xs),
        Nat.add_assoc, ← Nat.add_assoc x (k * polyEval k xs)]

private theorem polyEval_scale (k a : Nat) :
    ∀ (ys : List Nat), polyEval k (polyScale a ys) = a * polyEval k ys
  | [] => rfl
  | _ :: ys => by
    dsimp [polyScale, polyEval]
    rw [polyEval_scale k a ys, Nat.mul_add, ← Nat.mul_assoc k a, Nat.mul_comm k a, Nat.mul_assoc a k]

private theorem polyEval_mul (k : Nat) :
    ∀ (xs ys : List Nat), polyEval k (polyMul xs ys) = polyEval k xs * polyEval k ys
  | [], _ => by dsimp [polyMul, polyEval]; rw [Nat.zero_mul]
  | _ :: cs, ys => by
    dsimp [polyMul, polyEval]
    rw [polyEval_add, polyEval_scale, polyEval, Nat.zero_add, polyEval_mul k cs ys,
        Nat.add_mul, ← Nat.mul_assoc]

private def polyA : List Nat := [1253, 19710, 102870, 178200]
private def polyB : List Nat := [2591, 46212, 272970, 534600]
private def polyP1 : List Nat := polyMul [13, 90] (polyMul [16, 90] [17, 90])
private def polyQ2 : List Nat := polyScale 90 (polyMul [1, 6] (polyMul [1, 5] [19, 90]))

private theorem bezout_crt_poly_coeff_eq :
    polyAdd (polyMul polyA polyP1) [2] = polyMul polyB polyQ2 := rfl

def crtM (k : Nat) : Nat := 90 * k + 19
def crtA (k : Nat) : Nat := polyEval k polyA
def crtB (k : Nat) : Nat := polyEval k polyB
def crtX0 (k : Nat) : Nat := crtA k * ((90 * k + 13) * ((90 * k + 16) * (90 * k + 17)))

private theorem lin_eval (k c1 c0 : Nat) : polyEval k [c0, c1] = c1 * k + c0 := by
  change c0 + k * (c1 + k * 0) = c1 * k + c0
  rw [Nat.mul_zero, Nat.add_zero, Nat.add_comm, Nat.mul_comm]

/-- T16 (0 Classical.choice): Exact Degree-6 Polynomial Bezout-CRT Identity for all k : Nat. -/
theorem bezout_crt_90k19_identity (k : Nat) :
    crtX0 k + 2 = crtB k * (90 * ((6 * k + 1) * ((5 * k + 1) * (90 * k + 19)))) := by
  have heq := congrArg (polyEval k) bezout_crt_poly_coeff_eq
  rw [polyEval_add, polyEval_mul, polyEval_mul] at heq
  have hp2 : polyEval k [2] = 2 := rfl
  have hp1 : polyEval k polyP1 = (90 * k + 13) * ((90 * k + 16) * (90 * k + 17)) := by
    dsimp [polyP1]
    rw [polyEval_mul, polyEval_mul, lin_eval, lin_eval, lin_eval]
  have hq2 : polyEval k polyQ2 = 90 * ((6 * k + 1) * ((5 * k + 1) * (90 * k + 19))) := by
    dsimp [polyQ2]
    rw [polyEval_scale, polyEval_mul, polyEval_mul, lin_eval, lin_eval, lin_eval]
  rw [hp2, hp1, hq2] at heq
  exact heq

private theorem mul_in_window_two_constructive (a q m lo hi : Nat)
    (hq : 2 ≤ q)
    (hlo : a * (q - 2) < lo)
    (hhi : hi < a * (q + 1))
    (hmlo : lo ≤ a * m)
    (hmhi : a * m ≤ hi) :
    a * m = a * (q - 1) ∨ a * m = a * q := by
  have h_qm1 : m ≥ q - 1 := by
    if hlt : m < q - 1 then
      have hle : m + 1 ≤ q - 1 := hlt
      have hle2 : m ≤ q - 2 := by
        have hq2 : (q - 2) + 1 = q - 1 := by
          have h1 : (q - 2) + 2 = q := Nat.sub_add_cancel hq
          have hq1 : 1 ≤ q := Nat.le_trans (Nat.le_succ 1) hq
          have h2 : (q - 1) + 1 = q := Nat.sub_add_cancel hq1
          exact Nat.succ.inj (h1.trans h2.symm)
        rw [← hq2] at hle
        exact Nat.le_of_succ_le_succ hle
      have hmul : a * m ≤ a * (q - 2) := Nat.mul_le_mul_left a hle2
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hlo hmlo) hmul)
    else
      exact Nat.not_lt.mp hlt
  have h_le_q : m ≤ q := by
    if hgt : q < m then
      have hmul : a * (q + 1) ≤ a * m := Nat.mul_le_mul_left a hgt
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hmhi hhi) hmul)
    else
      exact Nat.not_lt.mp hgt
  if heq : m = q then
    exact Or.inr (congrArg (a * ·) heq)
  else
    have hlt_q : m < q := Nat.lt_of_le_of_ne h_le_q heq
    have hq1 : 1 ≤ q := Nat.le_trans (Nat.le_succ 1) hq
    have hle_qm1 : m ≤ q - 1 := by
      have hsucc : m + 1 ≤ (q - 1) + 1 := by rw [Nat.sub_add_cancel hq1]; exact hlt_q
      exact Nat.le_of_succ_le_succ hsucc
    exact Or.inl (congrArg (a * ·) (Nat.le_antisymm hle_qm1 h_qm1))

private theorem crtA_ge_2 (k : Nat) : 2 ≤ crtA k := by
  dsimp [crtA, polyA, polyEval]
  exact Nat.le_trans (Nat.le_add_left 2 1251) (Nat.le_add_right 1253 _)

private theorem crtB_ge_2 (k : Nat) : 2 ≤ crtB k := by
  dsimp [crtB, polyB, polyEval]
  exact Nat.le_trans (Nat.le_add_left 2 2589) (Nat.le_add_right 2591 _)

private theorem crtX0_ge_2M (k : Nat) : 2 * crtM k ≤ crtX0 k := by
  have hA2 : 2 ≤ crtA k := crtA_ge_2 k
  have h13 : 13 ≤ 90 * k + 13 := Nat.le_add_left 13 (90 * k)
  have h16 : 16 ≤ 90 * k + 16 := Nat.le_add_left 16 (90 * k)
  have h1 : 13 * (16 * (90 * k + 17)) ≤ (90 * k + 13) * ((90 * k + 16) * (90 * k + 17)) :=
    Nat.mul_le_mul h13 (Nat.mul_le_mul_right (90 * k + 17) h16)
  have h2 : 90 * k + 19 ≤ 13 * (16 * (90 * k + 17)) := by
    have h_step : 90 * k + 19 ≤ 2 * (90 * k + 17) := by
      rw [Nat.two_mul]
      have h17 : 19 ≤ 17 + 17 := Nat.le_add_left 19 15
      have hperm : (90 * k + 17) + (90 * k + 17) = 90 * k + (90 * k + (17 + 17)) := by
        rw [Nat.add_assoc, ← Nat.add_assoc 17 (90 * k) 17, Nat.add_comm 17 (90 * k), Nat.add_assoc]
      rw [hperm]
      exact Nat.add_le_add_left (Nat.le_trans h17 (Nat.le_add_left (17 + 17) (90 * k))) (90 * k)
    have h2_le : 2 * (90 * k + 17) ≤ 208 * (90 * k + 17) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left 2 206)
    have h208 : 208 * (90 * k + 17) = 13 * (16 * (90 * k + 17)) := by
      rw [← Nat.mul_assoc]
    rw [← h208]; exact Nat.le_trans h_step h2_le
  exact Nat.mul_le_mul hA2 (Nat.le_trans h2 h1)

private theorem div_x0_collapse_helper (M a q m x0 : Nat)
    (hM : 19 ≤ M) (hx0 : 2 * M ≤ x0)
    (ha_lo : M - 6 ≤ a) (_ha_hi : a ≤ M - 2)
    (hq : 2 ≤ q) (hprod : x0 = a * q)
    (hmlo : x0 - 2 * M + 13 ≤ a * m) (hmhi : a * m ≤ x0 + M - 7) :
    a * m = x0 - a ∨ a * m = x0 := by
  have hq2_eq : a * (q - 2) + 2 * a = x0 := by
    have hsub : (q - 2) + 2 = q := Nat.sub_add_cancel hq
    have hm2 : a * ((q - 2) + 2) = x0 := by rw [hsub]; exact hprod.symm
    rw [Nat.mul_add, Nat.mul_comm a 2] at hm2
    exact hm2
  have hM6 : M ≤ a + 6 := by
    have h := Nat.add_le_add_right ha_lo 6
    rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 6 13) hM)] at h; exact h
  have hlo : a * (q - 2) < x0 - 2 * M + 13 := by
    have h2M : 2 * M + 1 ≤ 2 * a + 13 := by
      have hm := Nat.mul_le_mul_left 2 hM6
      rw [Nat.mul_add] at hm
      exact Nat.succ_le_succ hm
    have hsum : (a * (q - 2) + 1) + 2 * M ≤ (x0 - 2 * M + 13) + 2 * M := by
      have hrhs : (x0 - 2 * M + 13) + 2 * M = x0 + 13 := by
        rw [Nat.add_assoc, Nat.add_comm 13 (2 * M), ← Nat.add_assoc, Nat.sub_add_cancel hx0]
      rw [hrhs, ← hq2_eq]
      have hlhs : (a * (q - 2) + 1) + 2 * M = a * (q - 2) + (2 * M + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 (2 * M)]
      rw [hlhs, Nat.add_assoc]
      exact Nat.add_le_add_left h2M (a * (q - 2))
    exact nat_le_of_add_le_add_right hsum
  have hhi : x0 + M - 7 < a * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one, ← hprod]
    have hM7 : 7 ≤ x0 + M := Nat.le_trans (Nat.le_trans (Nat.le_add_left 7 12) hM) (Nat.le_add_left M x0)
    have h_eq7 : (x0 + M - 7) + 7 = x0 + M := Nat.sub_add_cancel hM7
    have hsum : ((x0 + M - 7) + 1) + 6 ≤ (x0 + a) + 6 := by
      have hl : ((x0 + M - 7) + 1) + 6 = x0 + M := by rw [Nat.add_assoc]; exact h_eq7
      rw [hl, Nat.add_assoc]
      exact Nat.add_le_add_left hM6 x0
    exact nat_le_of_add_le_add_right hsum
  match mul_in_window_two_constructive a q m (x0 - 2 * M + 13) (x0 + M - 7) hq hlo hhi hmlo hmhi with
  | Or.inl h1 =>
    have hq1 : 1 ≤ q := Nat.le_trans (Nat.le_succ 1) hq
    have hqm1 : a * (q - 1) + a = x0 := by
      have hm1 : a * ((q - 1) + 1) = x0 := by rw [Nat.sub_add_cancel hq1]; exact hprod.symm
      rw [Nat.mul_add, Nat.mul_one] at hm1
      exact hm1
    have ha_le_x0 : a ≤ x0 := by rw [← hqm1]; exact Nat.le_add_left a _
    have hadd_eq : a * m + a = (x0 - a) + a := by
      rw [h1, hqm1, Nat.sub_add_cancel ha_le_x0]
    exact Or.inl (Nat.add_right_cancel hadd_eq)
  | Or.inr h2 => exact Or.inr (h2.trans hprod.symm)

private theorem div_x0p2_collapse_helper (M a q m x0 : Nat)
    (hM : 19 ≤ M) (hx0 : 2 * M ≤ x0)
    (ha_lo : M - 4 ≤ a) (_ha_hi : a ≤ M)
    (hq : 2 ≤ q) (hprod : x0 + 2 = a * q)
    (hmlo : x0 - 2 * M + 13 ≤ a * m) (hmhi : a * m ≤ x0 + M - 7) :
    a * m = x0 + 2 - a ∨ a * m = x0 + 2 := by
  have hq2_eq : a * (q - 2) + 2 * a = x0 + 2 := by
    have hsub : (q - 2) + 2 = q := Nat.sub_add_cancel hq
    have hm2 : a * ((q - 2) + 2) = x0 + 2 := by rw [hsub]; exact hprod.symm
    rw [Nat.mul_add, Nat.mul_comm a 2] at hm2
    exact hm2
  have hM4 : M ≤ a + 4 := by
    have h := Nat.add_le_add_right ha_lo 4
    rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 4 15) hM)] at h; exact h
  have hlo : a * (q - 2) < x0 - 2 * M + 13 := by
    have h2M : 2 * M + 1 ≤ 2 * a + 11 := by
      have hm := Nat.mul_le_mul_left 2 hM4
      rw [Nat.mul_add] at hm
      exact Nat.le_trans (Nat.succ_le_succ hm) (Nat.add_le_add_left (Nat.le_add_left 9 2) (2 * a))
    have hsum : (a * (q - 2) + 1) + 2 * M ≤ (x0 - 2 * M + 13) + 2 * M := by
      have hrhs : (x0 - 2 * M + 13) + 2 * M = (x0 + 2) + 11 := by
        rw [Nat.add_assoc, Nat.add_comm 13 (2 * M), ← Nat.add_assoc, Nat.sub_add_cancel hx0, Nat.add_assoc]
      rw [hrhs, ← hq2_eq]
      have hlhs : (a * (q - 2) + 1) + 2 * M = a * (q - 2) + (2 * M + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 (2 * M)]
      rw [hlhs, Nat.add_assoc]
      exact Nat.add_le_add_left h2M (a * (q - 2))
    exact nat_le_of_add_le_add_right hsum
  have hhi : x0 + M - 7 < a * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one, ← hprod]
    have hM7 : 7 ≤ x0 + M := Nat.le_trans (Nat.le_trans (Nat.le_add_left 7 12) hM) (Nat.le_add_left M x0)
    have h_eq7 : (x0 + M - 7) + 7 = x0 + M := Nat.sub_add_cancel hM7
    have hsum : ((x0 + M - 7) + 1) + 6 ≤ ((x0 + 2) + a) + 6 := by
      have hl : ((x0 + M - 7) + 1) + 6 = x0 + M := by rw [Nat.add_assoc]; exact h_eq7
      rw [hl]
      have hr : ((x0 + 2) + a) + 6 = x0 + (a + 8) := by
        rw [Nat.add_assoc (x0 + 2) a 6, Nat.add_assoc x0 2 (a + 6), Nat.add_comm 2 (a + 6), Nat.add_assoc a 6 2]
      rw [hr]
      exact Nat.add_le_add_left (Nat.le_trans hM4 (Nat.add_le_add_left (Nat.le_add_left 4 4) a)) x0
    exact nat_le_of_add_le_add_right hsum
  match mul_in_window_two_constructive a q m (x0 - 2 * M + 13) (x0 + M - 7) hq hlo hhi hmlo hmhi with
  | Or.inl h1 =>
    have hq1 : 1 ≤ q := Nat.le_trans (Nat.le_succ 1) hq
    have hqm1 : a * (q - 1) + a = x0 + 2 := by
      have hm1 : a * ((q - 1) + 1) = x0 + 2 := by rw [Nat.sub_add_cancel hq1]; exact hprod.symm
      rw [Nat.mul_add, Nat.mul_one] at hm1
      exact hm1
    have ha_le : a ≤ x0 + 2 := by rw [← hqm1]; exact Nat.le_add_left a _
    have hadd_eq : a * m + a = (x0 + 2 - a) + a := by
      rw [h1, hqm1, Nat.sub_add_cancel ha_le]
    exact Or.inl (Nat.add_right_cancel hadd_eq)
  | Or.inr h2 => exact Or.inr (h2.trans hprod.symm)

def crtTargets5 (k : Nat) : List Nat :=
  [crtX0 k - (crtM k - 2), crtX0 k - (crtM k - 3), crtX0 k - (crtM k - 6), crtX0 k, crtX0 k + 2]

def crtCore6 (k : Nat) : List Nat :=
  [crtM k - 6, crtM k - 4, crtM k - 3, crtM k - 2, crtM k - 1, crtM k]

private theorem mem_targets5_0 (k y : Nat) (h : y = crtX0 k - (crtM k - 2)) : y ∈ crtTargets5 k := by
  rw [h]; exact List.mem_cons.mpr (Or.inl rfl)
private theorem mem_targets5_1 (k y : Nat) (h : y = crtX0 k - (crtM k - 3)) : y ∈ crtTargets5 k := by
  rw [h]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
private theorem mem_targets5_2 (k y : Nat) (h : y = crtX0 k - (crtM k - 6)) : y ∈ crtTargets5 k := by
  rw [h]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
private theorem mem_targets5_3 (k y : Nat) (h : y = crtX0 k) : y ∈ crtTargets5 k := by
  rw [h]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
private theorem mem_targets5_4 (k y : Nat) (h : y = crtX0 k + 2) : y ∈ crtTargets5 k := by
  rw [h]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))

/-- T17 (0 Classical.choice): Unconditional 3*M(k) - 19 window collapse of all 6 core elements
    into 5 target multiples for EVERY k : Nat. -/
theorem bezout_crt_90k19_window_3M_minus_19_collapse (k a y : Nat)
    (ha : a ∈ crtCore6 k)
    (hdvd : a ∣ y)
    (hlo : crtX0 k - 2 * crtM k + 13 ≤ y)
    (hhi : y ≤ crtX0 k + crtM k - 7) :
    y ∈ crtTargets5 k := by
  have hM19 : 19 ≤ crtM k := Nat.le_add_left 19 (90 * k)
  have hx0_2M : 2 * crtM k ≤ crtX0 k := crtX0_ge_2M k
  have hA2 : 2 ≤ crtA k := crtA_ge_2 k
  have hB2 : 2 ≤ crtB k := crtB_ge_2 k
  have hid := bezout_crt_90k19_identity k
  rcases hdvd with ⟨m, rfl⟩
  dsimp [crtCore6] at ha
  have hM6_eq : crtM k - 6 = 90 * k + 13 := rfl
  have hM4_eq : crtM k - 4 = 15 * (6 * k + 1) := by
    change 90 * k + 15 = 15 * (6 * k + 1)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  have hM3_eq : crtM k - 3 = 90 * k + 16 := rfl
  have hM2_eq : crtM k - 2 = 90 * k + 17 := rfl
  have hM1_eq : crtM k - 1 = 18 * (5 * k + 1) := by
    change 90 * k + 18 = 18 * (5 * k + 1)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  rcases List.mem_cons.mp ha with rfl | ha1
  · let q := crtA k * ((90 * k + 16) * (90 * k + 17))
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ (90 * k + 16) * (90 * k + 17) :=
        Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      rw [← Nat.mul_one 2]; exact Nat.mul_le_mul hA2 h1
    have hprod : crtX0 k = (crtM k - 6) * q := by
      dsimp [crtX0, q]; rw [hM6_eq]
      rw [← Nat.mul_assoc (crtA k) (90 * k + 13), Nat.mul_comm (crtA k) (90 * k + 13), Nat.mul_assoc]
    match div_x0_collapse_helper (crtM k) (crtM k - 6) q m (crtX0 k) hM19 hx0_2M
        (Nat.le_refl _) (Nat.sub_le_sub_left (Nat.le_add_left 2 4) (crtM k)) hq2 hprod hlo hhi with
    | Or.inl h => exact mem_targets5_2 k _ h
    | Or.inr h => exact mem_targets5_3 k _ h
  rcases List.mem_cons.mp ha1 with rfl | ha2
  · let q := crtB k * (6 * ((5 * k + 1) * (90 * k + 19)))
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ 6 * ((5 * k + 1) * (90 * k + 19)) :=
        Nat.mul_le_mul (Nat.le_add_left 1 5) (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))
      rw [← Nat.mul_one 2]; exact Nat.mul_le_mul hB2 h1
    have hprod : crtX0 k + 2 = (crtM k - 4) * q := by
      rw [hid, hM4_eq]; dsimp [q]
      let R := (5 * k + 1) * (90 * k + 19)
      have h90 : 90 * ((6 * k + 1) * R) = (15 * (6 * k + 1)) * (6 * R) := by
        change (15 * 6) * ((6 * k + 1) * R) = (15 * (6 * k + 1)) * (6 * R)
        rw [Nat.mul_assoc 15 6, ← Nat.mul_assoc 6 (6 * k + 1) R, Nat.mul_comm 6 (6 * k + 1),
            Nat.mul_assoc (6 * k + 1) 6 R, ← Nat.mul_assoc 15 (6 * k + 1) (6 * R)]
      rw [h90, ← Nat.mul_assoc, Nat.mul_comm (crtB k), Nat.mul_assoc]
    have hsub2 : crtX0 k + 2 - (crtM k - 4) = crtX0 k - (crtM k - 6) := by
      have hM6_le : crtM k - 6 ≤ crtX0 k :=
        Nat.le_trans (Nat.sub_le (crtM k) 6)
          (Nat.le_trans (Nat.le_add_right (crtM k) (crtM k)) (by rw [← Nat.two_mul]; exact hx0_2M))
      have hM4_split : crtM k - 4 = (crtM k - 6) + 2 := rfl
      have hM4_le : crtM k - 4 ≤ crtX0 k + 2 := by rw [hM4_split]; exact Nat.add_le_add_right hM6_le 2
      have hadd_eq : (crtX0 k + 2 - (crtM k - 4)) + (crtM k - 4) = (crtX0 k - (crtM k - 6)) + (crtM k - 4) := by
        rw [Nat.sub_add_cancel hM4_le, hM4_split, ← Nat.add_assoc, Nat.sub_add_cancel hM6_le]
      exact Nat.add_right_cancel hadd_eq
    match div_x0p2_collapse_helper (crtM k) (crtM k - 4) q m (crtX0 k) hM19 hx0_2M
        (Nat.le_refl _) (Nat.sub_le (crtM k) 4) hq2 hprod hlo hhi with
    | Or.inl h => exact mem_targets5_2 k _ (h.trans hsub2)
    | Or.inr h => exact mem_targets5_4 k _ h
  rcases List.mem_cons.mp ha2 with rfl | ha3
  · let q := crtA k * ((90 * k + 13) * (90 * k + 17))
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ (90 * k + 13) * (90 * k + 17) :=
        Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      rw [← Nat.mul_one 2]; exact Nat.mul_le_mul hA2 h1
    have hprod : crtX0 k = (crtM k - 3) * q := by
      dsimp [crtX0, q]; rw [hM3_eq]
      rw [← Nat.mul_assoc (90 * k + 13) (90 * k + 16), Nat.mul_comm (90 * k + 13) (90 * k + 16),
          Nat.mul_assoc (90 * k + 16), ← Nat.mul_assoc (crtA k) (90 * k + 16),
          Nat.mul_comm (crtA k) (90 * k + 16), Nat.mul_assoc]
    match div_x0_collapse_helper (crtM k) (crtM k - 3) q m (crtX0 k) hM19 hx0_2M
        (Nat.sub_le_sub_left (Nat.le_add_left 3 3) (crtM k))
        (Nat.sub_le_sub_left (Nat.le_add_left 2 1) (crtM k)) hq2 hprod hlo hhi with
    | Or.inl h => exact mem_targets5_1 k _ h
    | Or.inr h => exact mem_targets5_3 k _ h
  rcases List.mem_cons.mp ha3 with rfl | ha4
  · let q := crtA k * ((90 * k + 13) * (90 * k + 16))
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ (90 * k + 13) * (90 * k + 16) :=
        Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      rw [← Nat.mul_one 2]; exact Nat.mul_le_mul hA2 h1
    have hprod : crtX0 k = (crtM k - 2) * q := by
      dsimp [crtX0, q]; rw [hM2_eq]
      rw [← Nat.mul_assoc (90 * k + 13) (90 * k + 16) (90 * k + 17),
          Nat.mul_comm ((90 * k + 13) * (90 * k + 16)) (90 * k + 17),
          ← Nat.mul_assoc (crtA k) (90 * k + 17), Nat.mul_comm (crtA k) (90 * k + 17), Nat.mul_assoc]
    match div_x0_collapse_helper (crtM k) (crtM k - 2) q m (crtX0 k) hM19 hx0_2M
        (Nat.sub_le_sub_left (Nat.le_add_left 2 4) (crtM k)) (Nat.le_refl _) hq2 hprod hlo hhi with
    | Or.inl h => exact mem_targets5_0 k _ h
    | Or.inr h => exact mem_targets5_3 k _ h
  rcases List.mem_cons.mp ha4 with rfl | ha5
  · let q := crtB k * (5 * ((6 * k + 1) * (90 * k + 19)))
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ 5 * ((6 * k + 1) * (90 * k + 19)) :=
        Nat.mul_le_mul (Nat.le_add_left 1 4) (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))
      rw [← Nat.mul_one 2]; exact Nat.mul_le_mul hB2 h1
    have hprod : crtX0 k + 2 = (crtM k - 1) * q := by
      rw [hid, hM1_eq]; dsimp [q]
      have h90 : 90 * ((6 * k + 1) * ((5 * k + 1) * (90 * k + 19))) =
          (18 * (5 * k + 1)) * (5 * ((6 * k + 1) * (90 * k + 19))) := by
        rw [← Nat.mul_assoc (6 * k + 1) (5 * k + 1), Nat.mul_comm (6 * k + 1) (5 * k + 1),
            Nat.mul_assoc (5 * k + 1)]
        let R := (6 * k + 1) * (90 * k + 19)
        change (18 * 5) * ((5 * k + 1) * R) = (18 * (5 * k + 1)) * (5 * R)
        rw [Nat.mul_assoc 18 5, ← Nat.mul_assoc 5 (5 * k + 1) R, Nat.mul_comm 5 (5 * k + 1),
            Nat.mul_assoc (5 * k + 1) 5 R, ← Nat.mul_assoc 18 (5 * k + 1) (5 * R)]
      rw [h90, ← Nat.mul_assoc, Nat.mul_comm (crtB k), Nat.mul_assoc]
    have hsub1 : crtX0 k + 2 - (crtM k - 1) = crtX0 k - (crtM k - 3) := by
      have hM3_le : crtM k - 3 ≤ crtX0 k :=
        Nat.le_trans (Nat.sub_le (crtM k) 3)
          (Nat.le_trans (Nat.le_add_right (crtM k) (crtM k)) (by rw [← Nat.two_mul]; exact hx0_2M))
      have hM1_split : crtM k - 1 = (crtM k - 3) + 2 := rfl
      have hM1_le : crtM k - 1 ≤ crtX0 k + 2 := by rw [hM1_split]; exact Nat.add_le_add_right hM3_le 2
      have hadd_eq : (crtX0 k + 2 - (crtM k - 1)) + (crtM k - 1) = (crtX0 k - (crtM k - 3)) + (crtM k - 1) := by
        rw [Nat.sub_add_cancel hM1_le, hM1_split, ← Nat.add_assoc, Nat.sub_add_cancel hM3_le]
      exact Nat.add_right_cancel hadd_eq
    match div_x0p2_collapse_helper (crtM k) (crtM k - 1) q m (crtX0 k) hM19 hx0_2M
        (Nat.sub_le_sub_left (Nat.le_add_left 1 3) (crtM k)) (Nat.sub_le (crtM k) 1) hq2 hprod hlo hhi with
    | Or.inl h => exact mem_targets5_1 k _ (h.trans hsub1)
    | Or.inr h => exact mem_targets5_4 k _ h
  rcases List.mem_singleton.mp ha5 with rfl
  · let q := crtB k * (90 * ((6 * k + 1) * (5 * k + 1)))
    have hq2 : 2 ≤ q := by
      have h1 : 1 ≤ 90 * ((6 * k + 1) * (5 * k + 1)) :=
        Nat.mul_le_mul (Nat.le_add_left 1 89) (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))
      rw [← Nat.mul_one 2]; exact Nat.mul_le_mul hB2 h1
    have hprod : crtX0 k + 2 = crtM k * q := by
      rw [hid]; dsimp [crtM, q]
      have hperm : 90 * ((6 * k + 1) * ((5 * k + 1) * (90 * k + 19))) =
          (90 * k + 19) * (90 * ((6 * k + 1) * (5 * k + 1))) := by
        rw [← Nat.mul_assoc (6 * k + 1) (5 * k + 1) (90 * k + 19),
            ← Nat.mul_assoc 90 ((6 * k + 1) * (5 * k + 1)) (90 * k + 19),
            Nat.mul_comm _ (90 * k + 19)]
      rw [hperm, ← Nat.mul_assoc, Nat.mul_comm (crtB k), Nat.mul_assoc]
    have hsub0 : crtX0 k + 2 - crtM k = crtX0 k - (crtM k - 2) := by
      have hM2_le : crtM k - 2 ≤ crtX0 k :=
        Nat.le_trans (Nat.sub_le (crtM k) 2)
          (Nat.le_trans (Nat.le_add_right (crtM k) (crtM k)) (by rw [← Nat.two_mul]; exact hx0_2M))
      have hM_split : crtM k = (crtM k - 2) + 2 := rfl
      have hM_le : crtM k ≤ crtX0 k + 2 := by rw [hM_split]; exact Nat.add_le_add_right hM2_le 2
      have hadd_eq : (crtX0 k + 2 - crtM k) + crtM k = (crtX0 k - (crtM k - 2)) + crtM k := by
        rw [Nat.sub_add_cancel hM_le]
        calc crtX0 k + 2
          _ = (crtX0 k - (crtM k - 2)) + (crtM k - 2) + 2 := by rw [Nat.sub_add_cancel hM2_le]
          _ = (crtX0 k - (crtM k - 2)) + ((crtM k - 2) + 2) := by rw [Nat.add_assoc]
          _ = (crtX0 k - (crtM k - 2)) + crtM k := rfl
      exact Nat.add_right_cancel hadd_eq
    match div_x0p2_collapse_helper (crtM k) (crtM k) q m (crtX0 k) hM19 hx0_2M
        (Nat.sub_le (crtM k) 4) (Nat.le_refl _) hq2 hprod hlo hhi with
    | Or.inl h => exact mem_targets5_0 k _ (h.trans hsub0)
    | Or.inr h => exact mem_targets5_4 k _ h

private theorem pairwise2_split_append {α β : Type} {R : α → β → Prop} :
    ∀ (ys1 ys2 : List β) (xs : List α),
      Pairwise2 R xs (ys1 ++ ys2) →
      ∃ xs1 xs2, xs = xs1 ++ xs2 ∧ xs1.length = ys1.length ∧ xs2.length = ys2.length ∧
        Pairwise2 R xs2 ys2
  | [], _, xs, h => ⟨[], xs, rfl, rfl, h.length_eq, h⟩
  | _ :: ys1', ys2, _ :: _, Pairwise2.cons _ hrest => by
    rcases pairwise2_split_append ys1' ys2 _ hrest with ⟨xs1, xs2, rfl, hl1, hl2, hr2⟩
    exact ⟨_ :: xs1, xs2, rfl, congrArg Nat.succ hl1, hl2, hr2⟩

private theorem core6_allDistinct (k : Nat) : AllDistinct (crtCore6 k) := by
  dsimp [crtCore6, crtM]
  have hne : ∀ {a b : Nat}, a < b → 90 * k + a ≠ 90 * k + b := fun h heq =>
    Nat.ne_of_lt h (Nat.add_left_cancel heq)
  refine AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_
    (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons (fun _ h => nomatch h) AllDistinct.nil)))))
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h1
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h.symm
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 2)) h.symm
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) h.symm
    rcases List.mem_cons.mp h3 with rfl | h4
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 4)) h.symm
    rcases List.mem_singleton.mp h4 with rfl
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 5)) h.symm
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h1
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0)) h.symm
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h.symm
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 2)) h.symm
    rcases List.mem_singleton.mp h3 with rfl
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) h.symm
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h1
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0)) h.symm
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h.symm
    rcases List.mem_singleton.mp h2 with rfl
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 2)) h.symm
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h1
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0)) h.symm
    rcases List.mem_singleton.mp h1 with rfl
    · exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h.symm
  · intro y hy
    rcases List.mem_singleton.mp hy with rfl
    exact fun h => hne (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 0)) h.symm

/-- T18 (0 Classical.choice): Unconditional lower bound ¬ Erdos709_Works n 2 for ALL n >= 6. -/
theorem not_erdos709_works_ge_6_2 (n : Nat) (hn : 6 ≤ n) : ¬ Erdos709_Works n 2 := by
  intro hw
  let pad := (List.range (n - 6)).map (· + 2)
  let core := crtCore6 n
  let A := pad ++ core
  have hlen : A.length = n := by
    dsimp [A, pad, core, crtCore6]
    rw [List.length_append, List.length_map, List.length_range]
    exact Nat.sub_add_cancel hn
  have hpad_lt : ∀ p ∈ pad, p < crtM n - 6 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    have hi_lt : i < n - 6 := List.mem_range.mp hi
    have hi_n : i + 2 < n := by
      have h1 : (i + 1) + 6 ≤ n := by
        have ha := Nat.add_le_add_right hi_lt 6
        rw [Nat.sub_add_cancel hn] at ha; exact ha
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 4)) i)
        (by rw [Nat.add_assoc i 1 6] at h1; exact h1)
    have hn_le : n ≤ 90 * n + 13 :=
      Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.zero_lt_succ 89))
        (Nat.le_add_right (90 * n) 13)
    exact Nat.lt_of_lt_of_le hi_n hn_le
  have hcore_ge : ∀ c ∈ core, crtM n - 6 ≤ c := by
    intro c hc; dsimp [core, crtCore6] at hc
    rcases List.mem_cons.mp hc with rfl | h1
    · exact Nat.le_refl _
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact Nat.sub_le_sub_left (Nat.le_add_left 4 2) (crtM n)
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact Nat.sub_le_sub_left (Nat.le_add_left 3 3) (crtM n)
    rcases List.mem_cons.mp h3 with rfl | h4
    · exact Nat.sub_le_sub_left (Nat.le_add_left 2 4) (crtM n)
    rcases List.mem_cons.mp h4 with rfl | h5
    · exact Nat.sub_le_sub_left (Nat.le_add_left 1 5) (crtM n)
    rcases List.mem_singleton.mp h5 with rfl
    · exact Nat.sub_le (crtM n) 6
  have hdist : AllDistinct A := by
    have hpad_dist : AllDistinct pad :=
      allDistinct_map_of_inj (allDistinct_range (n - 6)) (fun _ _ _ _ h => Nat.add_right_cancel h)
    exact allDistinct_append_of_disjoint pad core hpad_dist (core6_allDistinct n)
      (fun x hx hmem => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hpad_lt x hx) (hcore_ge x hmem)) rfl)
  have hge2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha
    match List.mem_append.mp ha with
    | Or.inl hp => rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact Nat.le_add_left 2 i
    | Or.inr hc =>
      have h13 : 2 ≤ crtM n - 6 := Nat.le_trans (Nat.le_add_left 2 11) (Nat.le_add_left 13 (90 * n))
      exact Nat.le_trans h13 (hcore_ge a hc)
  have hmax : listMax A = crtM n := by
    have hle : listMax A ≤ crtM n := by
      apply listMax_le_of_forall
      intro a ha
      match List.mem_append.mp ha with
      | Or.inl hp => exact Nat.le_trans (Nat.le_of_lt (hpad_lt a hp)) (Nat.sub_le (crtM n) 6)
      | Or.inr hc =>
        dsimp [core, crtCore6] at hc
        rcases List.mem_cons.mp hc with rfl | h1
        · exact Nat.sub_le (crtM n) 6
        rcases List.mem_cons.mp h1 with rfl | h2
        · exact Nat.sub_le (crtM n) 4
        rcases List.mem_cons.mp h2 with rfl | h3
        · exact Nat.sub_le (crtM n) 3
        rcases List.mem_cons.mp h3 with rfl | h4
        · exact Nat.sub_le (crtM n) 2
        rcases List.mem_cons.mp h4 with rfl | h5
        · exact Nat.sub_le (crtM n) 1
        rcases List.mem_singleton.mp h5 with rfl
        · exact Nat.le_refl _
    have hmemM : crtM n ∈ A :=
      List.mem_append.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
          (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl))))))))))))
    exact Nat.le_antisymm hle (le_listMax hmemM)
  have hx0_2M : 2 * crtM n ≤ crtX0 n := crtX0_ge_2M n
  let start := crtX0 n - 2 * crtM n + 12
  have hstart_p1 : start + 1 = crtX0 n - 2 * crtM n + 13 := rfl
  have hstart_2M : start + 2 * listMax A ≤ crtX0 n + crtM n - 7 := by
    rw [hmax]
    have h1 : start + 2 * crtM n = crtX0 n + 12 := by
      dsimp [start]; rw [Nat.add_assoc, Nat.add_comm 12 (2 * crtM n), ← Nat.add_assoc, Nat.sub_add_cancel hx0_2M]
    rw [h1]
    have hM19 : 19 ≤ crtM n := Nat.le_add_left 19 (90 * n)
    have h19 : crtX0 n + 19 ≤ crtX0 n + crtM n := Nat.add_le_add_left hM19 (crtX0 n)
    exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact h19)
  rcases hw A hlen hdist hge2 start with ⟨cs, _, hcs_dist, hfor⟩
  rcases pairwise2_split_append pad core cs hfor with ⟨cs1, cs2, rfl, _, hcs2_len, hfor2⟩
  have hcs2_dist : AllDistinct cs2 := allDistinct_of_append_right cs1 cs2 hcs_dist
  have hsub : ∀ y ∈ cs2, y ∈ crtTargets5 n := by
    have hmem_pair :
        ∀ {ys as : List Nat},
          Pairwise2 (fun m a => a ∣ m ∧ start + 1 ≤ m ∧ m ≤ start + 2 * listMax A) ys as →
          ∀ z ∈ ys, ∃ a ∈ as, a ∣ z ∧ start + 1 ≤ z ∧ z ≤ start + 2 * listMax A := by
      intro ys as hf
      induction hf with
      | nil => intro _ hz; nomatch hz
      | @cons y a _ _ hya _ ih =>
        intro z hz
        match List.mem_cons.mp hz with
        | Or.inl rfl => exact ⟨a, List.mem_cons.mpr (Or.inl rfl), hya⟩
        | Or.inr hmem =>
          rcases ih z hmem with ⟨a', ha', hza'⟩
          exact ⟨a', List.mem_cons.mpr (Or.inr ha'), hza'⟩
    intro y hy
    rcases hmem_pair hfor2 y hy with ⟨a, ha_core, hdvd, hlo, hhi⟩
    exact bezout_crt_90k19_window_3M_minus_19_collapse n a y ha_core hdvd
      (hstart_p1 ▸ hlo) (Nat.le_trans hhi hstart_2M)
  have hpig := allDistinct_subset_length_le cs2 (crtTargets5 n) hcs2_dist hsub
  have hcore_len : core.length = 6 := rfl
  have htarg_len : (crtTargets5 n).length = 5 := rfl
  rw [hcs2_len, hcore_len, htarg_len] at hpig
  exact nomatch hpig

-- ============================================================================
-- Section 4: OEIS A001971 Closed-Form Single-End Rank-Shift Capacity Threshold
-- ============================================================================

def a001971SingleEndCap (v : Nat) : Nat := ((v - 1) * (v - 1) + 4) / 8

private def checkA001971Le10 : Bool :=
  (List.range 11).all fun v =>
    if 3 ≤ v then decide (a001971SingleEndCap v ≤ v) else true

private theorem checkA001971Le10_true : checkA001971Le10 = true := rfl

/-- T19 (0 Classical.choice): Closed-form OEIS A001971 capacity satisfies U_se(v) <= v for
    3 <= v <= 10 (tight at v = 10: U_se(10) = 10) and strictly exceeds v at v = 11 (13 > 11). -/
theorem singleEnd_a001971_threshold_dichotomy :
    (∀ v : Nat, 3 ≤ v → v ≤ 10 → a001971SingleEndCap v ≤ v) ∧
    a001971SingleEndCap 10 = 10 ∧
    a001971SingleEndCap 11 = 13 := by
  refine ⟨?_, rfl, rfl⟩
  intro v hv3 hv10
  have hc := list_all_true _ checkA001971Le10_true v (mem_range_of_le_10 hv10)
  rw [my_if_pos hv3] at hc
  exact of_decide_eq_true hc

-- ============================================================================
-- Exhaustive Kernel Axiom Audit (#print axioms on all 25 Public Theorems)
-- ============================================================================

#print axioms Pairwise2.length_eq
#print axioms eraseOne_length_succ
#print axioms mem_eraseOne_of_ne
#print axioms le_listMax
#print axioms not_erdos709_works_pos_0
#print axioms allDistinct_subset_length_le
#print axioms allDistinct_append_of_disjoint
#print axioms rank_shift_arith_caseA
#print axioms rank_shift_arith_caseB
#print axioms corner_straddle_strict_lt
#print axioms corner_straddle_inj
#print axioms n12_partition_353_forced_indices
#print axioms n12_partition_353_symmetric_gaps
#print axioms n12_partition_353_j1_le_j2_contradiction
#print axioms midpoint_straddle_pair_spec
#print axioms orient_bipartite_le5_exists
#print axioms erdos709_works_le_5_2
#print axioms erdos709_works_1_1
#print axioms erdos709_isOptimal_1_1
#print axioms not_erdos709_works_ge_2_1
#print axioms erdos709_isOptimal_2_to_5
#print axioms bezout_crt_90k19_identity
#print axioms bezout_crt_90k19_window_3M_minus_19_collapse
#print axioms not_erdos709_works_ge_6_2
#print axioms singleEnd_a001971_threshold_dichotomy

end AlpLab.Erdos709ZeroChoice
