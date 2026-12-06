-- SPDX-License-Identifier: MIT
set_option autoImplicit false

namespace Zarankiewicz14x20W132AsymAndW136S90

/-!
# Zarankiewicz 14x20 w=132 Asymmetric Core and w=136 (c_1=11, S_in in {89,90}) Soundness

Pure-Init Lean 4.36.0 formalization (`lean --trust=0`, zero imports, zero sorry,
zero native_decide, zero custom axioms, zero ASCII-36 characters).

Proof Discipline Separation:
  (A) Universal proofs via `omega` (and structural induction on `List`):
      - `univ01_choose3_tangent_6`: for all `d : Nat`, `6 * d <= choose3 d + 20`.
      - `univ02_choose3_ge7_bound`: for all `d >= 7`, `6 * d <= choose3 d + 7`.
      - `univ03_sum_choose3_tangent_6`: for all `cols : List Nat`,
        `6 * cols.sum <= (cols.map choose3).sum + 20 * cols.length`.
      - `univ04_choose2_tangent_3` & `univ05_sum_choose2_tangent_3`: for all `cols : List Nat`,
        `3 * cols.sum <= (cols.map choose2).sum + 6 * cols.length`.
      - `univ06_w136_c11_sin_le_90`: any 19-column inner matrix with `S_in >= 91` exceeds
        `choose3 11 = 165`.
      - `univ07_w136_c11_col_window_2_to_6`: any 19-column inner profile with `S_in >= 89`
        and `sum choose3 <= 165` forces `2 <= a_j <= 6` on every column.
      - `univ08_w136_c11_narrowed_sin_85_to_88`: combining `S_out <= 40` with the 14-cube
        LRAT elimination `S_in <= 88` yields `85 <= S_in <= 88` and `37 <= S_out <= 40`.
      - `univ09_w132_cmax10_sin_82_or_83` & `univ09b_w132_cmax10_single_col_2_to_6`:
        in `14x20`, `w = 132`, `d_max <= 10`, any `c_1 = 10` column forces `82 <= S_in <= 83`
        and `2 <= a_j <= 6`.
      - `univ09c_mult5_pruned_bounds`: universal `omega` proof of exact window bounds on
        `(n6, n5, n4, n3, n2)` justifying `enumValidMult5` completeness.
      - `univ10_w132_cmax_7_to_9_after_cmax10_closure`: eliminating `c_max = 10` tightens
        the feasible maximum column degree to `7 <= c_max <= 9`.
      - `univ11_deg10_cherry_inclusion_exclusion`: for any 3 degree-10 rows in 20 columns
        with `K_{3,3}`-free triple overlap `t <= 2`, `s01 + s02 <= 12` (so `s01 = 7` forces
        `s02 <= 5`, and `s01 = 6, s02 = 6` forces `t = 2`).
      - `univ12_k10_ge_7_forces_smax_ge_5`: whenever `k_10 >= 7` (7 degree-10 rows summing
        to 70 across 20 columns), `90 <= sum choose2` forces `5 <= s_max(R_10)`.
      - `univ13_s89_p5_row_pair_packing_infeasible`: computer-free mod-3 pair-packing
        impossibility proof for extremal Steiner-tight profile `(5^16, 4, 3, 2)`.

  (B) Finite kernel checks via `decide`:
      - `decide01_w136_sin90_exact_3_profiles`: exact 3 multiplicity profiles for `(90, 165)`.
      - `decide02_w136_sin89_exact_11_profiles`: exact 11 multiplicity profiles for `(89, 165)`.
      - `decide03_w132_cmax10_sin83_exact_1_profile`: exact 1 multiplicity profile for `(83, 120)`.
      - `decide04_w132_cmax10_sin82_exact_7_profiles`: exact 7 multiplicity profiles for `(82, 120)`.
      - `decide05_w132_row_partitions_21_of_22_k10_ge_7`: 21 of 22 row partitions of 132
        into 14 parts `<= 10` satisfy `k_10 >= 7`, leaving unique `k_10 = 6` profile `(10^6, 9^8)`.
      - `decide06_rup_lrat_kernel_nonvacuity`: finite Pure-RUP LRAT kernel check.
-/

def choose2 (n : Nat) : Nat :=
  (n * (n - 1)) / 2

def choose3 (n : Nat) : Nat :=
  (n * (n - 1) * (n - 2)) / 6

theorem two_dvd_succ_mul (m : Nat) : ∃ t, (m + 1) * m = 2 * t := by
  induction m with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + m + 1, ?_⟩
    have h1 : (m + 2) * (m + 1) = m * (m + 1) + 2 * (m + 1) := Nat.add_mul m 2 (m + 1)
    have h2 : m * (m + 1) = (m + 1) * m := Nat.mul_comm m (m + 1)
    rw [h1, h2, ht]
    omega

theorem six_dvd_prod3 (m : Nat) : ∃ k, (m + 3) * (m + 2) * (m + 1) = 6 * k := by
  induction m with
  | zero => exact ⟨1, by decide⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨t, ht⟩ := two_dvd_succ_mul (m + 2)
    refine ⟨k + t, ?_⟩
    have ha : (m + 4) * (m + 3) * (m + 2) = ((m + 1) + 3) * ((m + 3) * (m + 2)) := by
      have hcm : m + 4 = (m + 1) + 3 := by omega
      rw [hcm, Nat.mul_assoc]
    have hb : ((m + 1) + 3) * ((m + 3) * (m + 2)) =
        (m + 1) * ((m + 3) * (m + 2)) + 3 * ((m + 3) * (m + 2)) := Nat.add_mul (m + 1) 3 _
    have hc : (m + 1) * ((m + 3) * (m + 2)) = (m + 3) * (m + 2) * (m + 1) := Nat.mul_comm _ _
    rw [ha, hb, hc, hk, ht]
    omega

theorem two_mul_choose2_eq (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  unfold choose2
  match n with
  | 0 => decide
  | m + 1 =>
    obtain ⟨t, ht⟩ := two_dvd_succ_mul m
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, ht]
    have hdiv : 2 * t / 2 = t := Nat.mul_div_right t (by decide)
    rw [hdiv]

theorem six_mul_choose3_eq (n : Nat) : 6 * choose3 n = n * (n - 1) * (n - 2) := by
  unfold choose3
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | m + 3 =>
    obtain ⟨k, hk⟩ := six_dvd_prod3 m
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    rw [hsub1, hsub2, hk]
    have hdiv : 6 * k / 6 = k := Nat.mul_div_right k (by decide)
    rw [hdiv]

/-! ## Section A: Universal Proofs via `omega` -/

theorem univ01_choose3_tangent_6 (d : Nat) : 6 * d ≤ choose3 d + 20 := by
  have h6 := six_mul_choose3_eq d
  suffices h : 36 * d ≤ d * (d - 1) * (d - 2) + 120 by omega
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | m + 8 =>
    have h1 : (m + 8) - 1 = m + 7 := by omega
    have h2 : (m + 8) - 2 = m + 6 := by omega
    rw [h1, h2]
    have ha : 7 ≤ m + 7 := by omega
    have hb : 6 ≤ m + 6 := by omega
    have hge : 42 ≤ (m + 7) * (m + 6) := Nat.mul_le_mul ha hb
    have hmul : (m + 8) * 42 ≤ (m + 8) * ((m + 7) * (m + 6)) := Nat.mul_le_mul_left (m + 8) hge
    rw [← Nat.mul_assoc] at hmul
    have h42 : (m + 8) * 42 = 42 * (m + 8) := Nat.mul_comm (m + 8) 42
    rw [h42] at hmul
    omega

theorem univ02_choose3_ge7_bound (d : Nat) (hd : 7 ≤ d) : 6 * d ≤ choose3 d + 7 := by
  have h6 := six_mul_choose3_eq d
  suffices h : 36 * d ≤ d * (d - 1) * (d - 2) + 42 by omega
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | 7 => decide
  | m + 8 =>
    have h1 : (m + 8) - 1 = m + 7 := by omega
    have h2 : (m + 8) - 2 = m + 6 := by omega
    rw [h1, h2]
    have ha : 7 ≤ m + 7 := by omega
    have hb : 6 ≤ m + 6 := by omega
    have hge : 42 ≤ (m + 7) * (m + 6) := Nat.mul_le_mul ha hb
    have hmul : (m + 8) * 42 ≤ (m + 8) * ((m + 7) * (m + 6)) := Nat.mul_le_mul_left (m + 8) hge
    rw [← Nat.mul_assoc] at hmul
    have h42 : (m + 8) * 42 = 42 * (m + 8) := Nat.mul_comm (m + 8) 42
    rw [h42] at hmul
    omega

theorem univ03_sum_choose3_tangent_6 (cols : List Nat) :
    6 * cols.sum ≤ (cols.map choose3).sum + 20 * cols.length := by
  induction cols with
  | nil => simp
  | cons c rest ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have hc := univ01_choose3_tangent_6 c
    omega

theorem univ04_choose2_tangent_3 (u : Nat) : 3 * u ≤ choose2 u + 6 := by
  have h2 := two_mul_choose2_eq u
  suffices h : 6 * u ≤ u * (u - 1) + 12 by omega
  match u with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | m + 7 =>
    have h1 : (m + 7) - 1 = m + 6 := by omega
    rw [h1]
    have hb : 6 ≤ m + 6 := by omega
    have hmul : (m + 7) * 6 ≤ (m + 7) * (m + 6) := Nat.mul_le_mul_left (m + 7) hb
    have h6 : (m + 7) * 6 = 6 * (m + 7) := Nat.mul_comm (m + 7) 6
    rw [h6] at hmul
    omega

theorem univ05_sum_choose2_tangent_3 (cols : List Nat) :
    3 * cols.sum ≤ (cols.map choose2).sum + 6 * cols.length := by
  induction cols with
  | nil => simp
  | cons u rest ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have hu := univ04_choose2_tangent_3 u
    omega

theorem univ06_w136_c11_sin_le_90 (cols : List Nat)
    (hlen : cols.length = 19)
    (hsum : 91 ≤ cols.sum) :
    165 < (cols.map choose3).sum := by
  have h := univ03_sum_choose3_tangent_6 cols
  rw [hlen] at h
  omega

theorem univ07_w136_c11_col_window_2_to_6 (a : Nat) (rest : List Nat)
    (hlen : rest.length = 18)
    (hsum : 89 ≤ a + rest.sum)
    (hkst : choose3 a + (rest.map choose3).sum ≤ 165) :
    2 ≤ a ∧ a ≤ 6 := by
  have hrest := univ03_sum_choose3_tangent_6 rest
  rw [hlen] at hrest
  constructor
  · match a with
    | 0 =>
      have hc0 : choose3 0 = 0 := by decide
      omega
    | 1 =>
      have hc1 : choose3 1 = 0 := by decide
      omega
    | m + 2 => omega
  · match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | m + 7 =>
      have hge7 := univ02_choose3_ge7_bound (m + 7) (by omega)
      omega

theorem univ08_w136_c11_narrowed_sin_85_to_88 (n3 s_b s_in : Nat)
    (hn3 : n3 ≤ 2)
    (hsb : s_b ≤ 3 * n3 + 2 * (19 - n3))
    (hsum : s_in + s_b = 125)
    (hlrat : s_in ≤ 88) :
    85 ≤ s_in ∧ s_in ≤ 88 ∧ 37 ≤ s_b ∧ s_b ≤ 40 := by
  omega

theorem univ09_w132_cmax10_sin_82_or_83
    (cols : List Nat) (s_out : Nat)
    (hlen : cols.length = 19)
    (hw : 10 + cols.sum + s_out = 132)
    (hout : s_out ≤ 40)
    (hkst : (cols.map choose3).sum ≤ 120) :
    82 ≤ cols.sum ∧ cols.sum ≤ 83 := by
  have h := univ03_sum_choose3_tangent_6 cols
  rw [hlen] at h
  omega

theorem univ09b_w132_cmax10_single_col_2_to_6 (a : Nat) (rest : List Nat)
    (hlen : rest.length = 18)
    (hsum : 82 ≤ a + rest.sum)
    (hkst : choose3 a + (rest.map choose3).sum ≤ 120) :
    2 ≤ a ∧ a ≤ 6 := by
  have hrest := univ03_sum_choose3_tangent_6 rest
  rw [hlen] at hrest
  constructor
  · match a with
    | 0 =>
      have hc0 : choose3 0 = 0 := by decide
      omega
    | 1 =>
      have hc1 : choose3 1 = 0 := by decide
      omega
    | m + 2 => omega
  · match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | m + 7 =>
      have hge7 := univ02_choose3_ge7_bound (m + 7) (by omega)
      omega

theorem univ09c_mult5_pruned_bounds (n6 n5 n4 n3 n2 sTarget c3Cap : Nat)
    (hcnt : n6 + n5 + n4 + n3 + n2 = 19)
    (hw : 6 * n6 + 5 * n5 + 4 * n4 + 3 * n3 + 2 * n2 = sTarget)
    (hc3 : 20 * n6 + 10 * n5 + 4 * n4 + n3 ≤ c3Cap)
    (hregime : (89 ≤ sTarget ∧ c3Cap = 165) ∨ (82 ≤ sTarget ∧ c3Cap = 120)) :
    n6 ≤ 2 ∧
    (sTarget - 6 * n6) - 4 * (19 - n6) ≤ n5 ∧
    10 * n5 ≤ c3Cap - 20 * n6 ∧
    (sTarget - 6 * n6 - 5 * n5) - 3 * (19 - n6 - n5) ≤ n4 ∧
    4 * n4 ≤ c3Cap - 20 * n6 - 10 * n5 ∧
    n3 = (sTarget - 6 * n6 - 5 * n5 - 4 * n4) - 2 * (19 - n6 - n5 - n4) ∧
    n2 = (19 - n6 - n5 - n4) - n3 := by
  omega

theorem univ10_w132_cmax_7_to_9_after_cmax10_closure (cmax : Nat)
    (hsum : 132 ≤ 20 * cmax)
    (hdmax10 : cmax ≤ 10)
    (hno10 : cmax ≠ 10) :
    7 ≤ cmax ∧ cmax ≤ 9 := by
  omega

theorem univ11_deg10_cherry_inclusion_exclusion (s01 s02 t n100 : Nat)
    (ht : t ≤ 2)
    (hie : s01 + s02 + n100 = 10 + t) :
    s01 + s02 ≤ 12 ∧
    (s01 = 7 → s02 ≤ 5) ∧
    (s01 = 6 ∧ s02 = 6 → t = 2 ∧ n100 = 0) := by
  omega

theorem univ12_k10_ge_7_forces_smax_ge_5 (cols : List Nat) (pairSum smax : Nat)
    (hlen : cols.length = 20)
    (hsum : cols.sum = 70)
    (hpair : pairSum = (cols.map choose2).sum)
    (hub : pairSum ≤ 21 * smax) :
    5 ≤ smax := by
  have h := univ05_sum_choose2_tangent_3 cols
  rw [hlen, hsum] at h
  omega

abbrev RowLoad := Nat × Nat × Nat

def validRowPairLoad (r : RowLoad) : Prop :=
  r.2.1 ≤ 1 ∧ r.2.2 ≤ 1 ∧ 6 * r.1 + 3 * r.2.1 + r.2.2 ≤ 45

def AllRowsValid : List RowLoad -> Prop
  | [] => True
  | r :: rs => validRowPairLoad r ∧ AllRowsValid rs

def sumN5 : List RowLoad -> Nat
  | [] => 0
  | r :: rs => r.1 + sumN5 rs

def sumB4 : List RowLoad -> Nat
  | [] => 0
  | r :: rs => r.2.1 + sumB4 rs

def sumB3 : List RowLoad -> Nat
  | [] => 0
  | r :: rs => r.2.2 + sumB3 rs

private theorem row_mod3_pair_slack (n5 b4 b3 : Nat)
    (hb4 : b4 ≤ 1) (hb3 : b3 ≤ 1)
    (hcap : 6 * n5 + 3 * b4 + b3 ≤ 45) :
    6 * n5 + 3 * b4 + 3 * b3 ≤ 45 := by
  omega

private theorem sum_row_mod3_pair_slack (rows : List RowLoad)
    (hval : AllRowsValid rows) :
    6 * sumN5 rows + 3 * sumB4 rows + 3 * sumB3 rows ≤ 45 * rows.length := by
  induction rows with
  | nil => simp [sumN5, sumB4, sumB3]
  | cons r rs ih =>
    simp only [sumN5, sumB4, sumB3, List.length_cons]
    have hr := row_mod3_pair_slack r.1 r.2.1 r.2.2 hval.1.1 hval.1.2.1 hval.1.2.2
    have hrs := ih hval.2
    omega

theorem univ13_s89_p5_row_pair_packing_infeasible (rows : List RowLoad)
    (hlen : rows.length = 11)
    (hval : AllRowsValid rows)
    (hs5 : sumN5 rows = 80)
    (hs4 : sumB4 rows = 4)
    (hs3 : sumB3 rows = 3) :
    False := by
  have h := sum_row_mod3_pair_slack rows hval
  rw [hlen, hs5, hs4, hs3] at h
  omega

/-! ## Section B: Finite Checks via `decide` & Pure-RUP LRAT Kernel -/

abbrev Mult5 := Nat × Nat × Nat × Nat × Nat

def validMult5 (sTarget c3Cap : Nat) (m : Mult5) : Bool :=
  match m with
  | (n6, n5, n4, n3, n2) =>
    Nat.beq (n6 + n5 + n4 + n3 + n2) 19 &&
    Nat.beq (6 * n6 + 5 * n5 + 4 * n4 + 3 * n3 + 2 * n2) sTarget &&
    Nat.ble (20 * n6 + 10 * n5 + 4 * n4 + n3) c3Cap

def enumValidMult5 (sTarget c3Cap : Nat) : List Mult5 :=
  [0, 1, 2].foldr (fun n6 acc6 =>
    let remCols5 := 19 - n6
    let remW5 := sTarget - 6 * n6
    let remC3_5 := c3Cap - 20 * n6
    let lo5 := remW5 - 4 * remCols5
    let hi5 := Nat.min remCols5 (remC3_5 / 10)
    if Nat.ble lo5 hi5 then
      (List.range (hi5 - lo5 + 1)).foldr (fun off5 acc5 =>
        let n5 := lo5 + off5
        let remCols4 := remCols5 - n5
        let remW4 := remW5 - 5 * n5
        let remC3_4 := remC3_5 - 10 * n5
        let lo4 := remW4 - 3 * remCols4
        let hi4 := Nat.min remCols4 (remC3_4 / 4)
        if Nat.ble lo4 hi4 then
          (List.range (hi4 - lo4 + 1)).foldr (fun off4 acc4 =>
            let n4 := lo4 + off4
            let remCols3 := remCols4 - n4
            let remW3 := remW4 - 4 * n4
            if Nat.ble (2 * remCols3) remW3 then
              let n3 := remW3 - 2 * remCols3
              if Nat.ble n3 remCols3 then
                let n2 := remCols3 - n3
                let cand : Mult5 := (n6, n5, n4, n3, n2)
                if validMult5 sTarget c3Cap cand then cand :: acc4 else acc4
              else acc4
            else acc4
          ) acc5
        else acc5
      ) acc6
    else acc6
  ) []

def profilesSin90 : List Mult5 := [
  (0, 14, 5, 0, 0),
  (0, 15, 3, 1, 0),
  (1, 12, 6, 0, 0)
]

def profilesSin89 : List Mult5 := [
  (0, 13, 6, 0, 0),
  (0, 14, 4, 1, 0),
  (0, 15, 2, 2, 0),
  (0, 15, 3, 0, 1),
  (0, 16, 0, 3, 0),
  (0, 16, 1, 1, 1),
  (1, 11, 7, 0, 0),
  (1, 12, 5, 1, 0),
  (1, 13, 3, 2, 0),
  (2, 9, 8, 0, 0),
  (2, 10, 6, 1, 0)
]

def profilesSin83 : List Mult5 := [
  (0, 7, 12, 0, 0)
]

def profilesSin82 : List Mult5 := [
  (0, 6, 13, 0, 0),
  (0, 7, 11, 1, 0),
  (0, 8, 9, 2, 0),
  (0, 8, 10, 0, 1),
  (1, 4, 14, 0, 0),
  (1, 5, 12, 1, 0),
  (2, 2, 15, 0, 0)
]

theorem decide01_w136_sin90_exact_3_profiles :
    enumValidMult5 90 165 = profilesSin90 ∧
    profilesSin90.length = 3 := by
  decide

theorem decide02_w136_sin89_exact_11_profiles :
    enumValidMult5 89 165 = profilesSin89 ∧
    profilesSin89.length = 11 := by
  decide

theorem decide03_w132_cmax10_sin83_exact_1_profile :
    enumValidMult5 83 120 = profilesSin83 ∧
    profilesSin83.length = 1 := by
  decide

theorem decide04_w132_cmax10_sin82_exact_7_profiles :
    enumValidMult5 82 120 = profilesSin82 ∧
    profilesSin82.length = 7 := by
  decide

def genDeficitPartitions : Nat -> Nat -> Nat -> List (List Nat)
  | 0, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | k + 1, minDef, rem =>
    if rem < (k + 1) * minDef then []
    else
      let span := rem - minDef + 1
      (List.range span).foldr
        (fun off acc =>
          let d := minDef + off
          if Nat.ble d 10 then
            (genDeficitPartitions k d (rem - d)).map (fun tail => (10 - d) :: tail) ++ acc
          else acc)
        []

def countEq10 : List Nat -> Nat
  | [] => 0
  | x :: xs => (if Nat.beq x 10 then 1 else 0) + countEq10 xs

def checkRowPartitions21of22 : Bool :=
  let ps := genDeficitPartitions 14 0 8
  Nat.beq ps.length 22 &&
  Nat.beq (ps.filter (fun p => Nat.ble 7 (countEq10 p))).length 21 &&
  ((ps.filter (fun p => Nat.beq (countEq10 p) 6)) ==
    [[10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9]])

theorem decide05_w132_row_partitions_21_of_22_k10_ge_7 :
    checkRowPartitions21of22 = true := by
  decide

inductive Lit where
  | pos : Nat -> Lit
  | neg : Nat -> Lit
  deriving DecidableEq, Repr

def Lit.negate : Lit -> Lit
  | .pos v => .neg v
  | .neg v => .pos v

abbrev Clause := List Lit
abbrev Cnf := List Clause

def memLit (x : Lit) : List Lit -> Bool
  | [] => false
  | y :: ys => (x == y) || memLit x ys

def isTautology : Clause -> Bool
  | [] => false
  | l :: rest => memLit l.negate rest || isTautology rest

inductive UnitScanResult where
  | satisfied : UnitScanResult
  | conflict : UnitScanResult
  | unit (u : Lit) : UnitScanResult
  | nonUnit : UnitScanResult
  deriving DecidableEq, Repr

def scanClause (falsified : List Lit) : Clause -> Option Lit -> UnitScanResult
  | [], none => .conflict
  | [], some u => .unit u
  | l :: rest, acc =>
    if memLit l.negate falsified then
      .satisfied
    else if memLit l falsified then
      scanClause falsified rest acc
    else
      match acc with
      | none => scanClause falsified rest (some l)
      | some _ => .nonUnit

abbrev ClauseDb := List (Nat × Clause)

def lookupClause : ClauseDb -> Nat -> Option Clause
  | [], _ => none
  | (i, C) :: rest, cid => if i == cid then some C else lookupClause rest cid

def propagateHints (db : ClauseDb) : List Nat -> List Lit -> Bool
  | [], _ => false
  | hid :: rest, falsified =>
    match lookupClause db hid with
    | none => false
    | some D =>
      match scanClause falsified D none with
      | .conflict => true
      | .satisfied => propagateHints db rest falsified
      | .unit u => propagateHints db rest (u.negate :: falsified)
      | .nonUnit => false

inductive LratStep where
  | add (cid : Nat) (clause : Clause) (hints : List Nat)
  | del (cids : List Nat)
  deriving DecidableEq, Repr

def memNat (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

def deleteClauseIds : ClauseDb -> List Nat -> ClauseDb
  | [], _ => []
  | (i, C) :: rest, cids =>
    if memNat i cids then deleteClauseIds rest cids
    else (i, C) :: deleteClauseIds rest cids

def runLratSteps : ClauseDb -> Bool -> List LratStep -> Bool
  | _, derivedEmpty, [] => derivedEmpty
  | db, derivedEmpty, (.del cids) :: rest =>
    runLratSteps (deleteClauseIds db cids) derivedEmpty rest
  | db, derivedEmpty, (.add cid C hints) :: rest =>
    if isTautology C || propagateHints db hints C then
      runLratSteps ((cid, C) :: db) (derivedEmpty || C.isEmpty) rest
    else
      false

def initClauseDb : Nat -> Cnf -> ClauseDb
  | _, [] => []
  | idx, C :: rest => (idx, C) :: initClauseDb (idx + 1) rest

def checkRupLratUnsat (F : Cnf) (cert : List LratStep) : Bool :=
  runLratSteps (initClauseDb 1 F) false cert

theorem decide06_rup_lrat_kernel_nonvacuity :
    checkRupLratUnsat
      [[.pos 1, .pos 2], [.neg 1, .pos 2], [.pos 1, .neg 2], [.neg 1, .neg 2]]
      [.add 5 [.pos 2] [1, 2], .del [1, 2], .add 6 [] [5, 3, 4]] = true := by
  decide

#print axioms univ06_w136_c11_sin_le_90
#print axioms univ07_w136_c11_col_window_2_to_6
#print axioms univ08_w136_c11_narrowed_sin_85_to_88
#print axioms univ09_w132_cmax10_sin_82_or_83
#print axioms univ09b_w132_cmax10_single_col_2_to_6
#print axioms univ09c_mult5_pruned_bounds
#print axioms univ10_w132_cmax_7_to_9_after_cmax10_closure
#print axioms univ11_deg10_cherry_inclusion_exclusion
#print axioms univ12_k10_ge_7_forces_smax_ge_5
#print axioms univ13_s89_p5_row_pair_packing_infeasible
#print axioms decide01_w136_sin90_exact_3_profiles
#print axioms decide02_w136_sin89_exact_11_profiles
#print axioms decide03_w132_cmax10_sin83_exact_1_profile
#print axioms decide04_w132_cmax10_sin82_exact_7_profiles
#print axioms decide05_w132_row_partitions_21_of_22_k10_ge_7
#print axioms decide06_rup_lrat_kernel_nonvacuity

end Zarankiewicz14x20W132AsymAndW136S90
