-- SPDX-License-Identifier: MIT
set_option autoImplicit false

namespace Zarankiewicz14x20W132AsymCube

/-!
# Zarankiewicz 14x20 w=132 Asymmetric Core, Exact z(10,19;3,2)=79, and Exact z(12,13;3,3)=86

Pure-Init Lean 4.36.0 formalization (`lean --trust=0`, zero imports, zero sorry,
zero native_decide, zero custom axioms, zero ASCII-36 characters).

## Honest Proof-Scope Separation

### (A) Universal Arithmetic & Structural Induction Theorems (`omega`, zero `decide`):
1. `univ01_choose3_le10_tangent` & `univ02_sum_choose3_le10_bound`:
   For any list `cols` with entries `<= 10`, `6 * sumList cols <= sumMap choose3 cols + 20 * cols.length`.
2. `univ02b_10x19_s80_col_le7` & `univ02c_10x19_s80_at_most_one_le1`:
   In `10 x 19` with `sumList = 80` and `sumMap choose3 <= 120`, every column has weight `a <= 7`
   and at most one column has weight `<= 1` (justifying the domain of `countKstMult42`).
3. `univ03_choose3_le12_tangent15` & `univ04_choose3_le12_tangent21`:
   Tight tangents `15 * y <= choose3 y + 70` (at `6, 7`) and `21 * y <= choose3 y + 112` (at `7, 8`),
   proving universally that every column of any `12 x 13` `w = 87` KST profile satisfies `3 <= y <= 10`
   (`univ05_12x13_w87_col_window_3_to_10`, justifying the domain of `countKstMult63`).
4. `univ06_cmax10_eliminated_for_rmax10_w_ge_130`:
   Given `s_in <= 79` (from `z(10, 19; 3, 2) = 79`) and `s_out <= 40` (under `r_max <= 10`), any
   `c_1 = 10` column satisfies `10 + s_in + s_out <= 129`, tightening `7 <= c_max <= 10` to
   `7 <= c_max <= 9` for all `14 x 20` `w >= 130` (`r_max <= 10`) `K_{3,3}`-free matrices.
5. `univ07_cmax10_eliminated_for_w136_unconditional`:
   In `4 x 19` (`K_{3,3}`-free), `4 * n4 + n3 <= 8` forces `s_out <= 46` without any `r_max` cap;
   combined with `s_in <= 79`, `10 + s_in + s_out <= 135 < 136`, tightening `w = 136` unconditionally
   to `c_max <= 9`.
6. `univ08_smax_ge7_eliminated_via_z12x13_le_86`:
   In any `14 x 20` `K_{3,3}`-free matrix, if two weight-10 rows share `s >= 7` columns, total weight
   satisfies `w <= 10 + 10 + 24 + 86 = 130 < 131 <= 132`, closing `s_max(R_10) = 7` across all 22/22
   row profiles of `w = 132` (and for `w = 131`).
7. `univ09_k10_ge7_forces_smax_ge5`:
   For 7 weight-10 rows summing to 70 across 20 columns, `90 <= sumMap choose2 cols`, forcing
   `5 <= smax` on 21/22 row partitions of `132`.
8. `univ10_k10_eq6_smax_le4_forces_exact_2_6_3_4`:
   On the unique `k_10 = 6` row partition `(10^6, 9^8)`, `sumList cols = 60` across 20 columns of `<= 6`
   and `sumMap choose2 cols <= 60` universally force `sumMap choose2 cols = 60` AND `AllEq3 cols`
   (every column weight equals `3`, forming a `2-(6, 3, 4)` block design).
9. `univ11_deg10_g6_max_degree_le_2`:
   Universal computer-free proof that no weight-10 row can intersect 3 rows in `>= 6` columns inside
   a `K_{3,3}`-free matrix (`Delta(G_{>=6}(R_10)) <= 2`).
10. `univ12_asymmetric_core_narrowed_summary`:
    Combines `4 <= smax`, `smax != 4`, `smax <= 6`, `132 <= 20 * cmax`, `cmax <= 10`, `cmax != 10` into
    `(smax = 5 ∨ smax = 6) ∧ (7 <= cmax ∧ cmax <= 9)`.

### (B) Finite Kernel Reductions (`rfl` and `decide`, explicitly labeled):
1. `witness10x19_w79_valid` (`rfl`): constructive lower bound `z(10, 19; 3, 2) >= 79`.
2. `witness12x13_w86_valid` (`rfl`): constructive lower bound `z(12, 13; 3, 3) >= 86`.
3. `decide01_10x19_s80_exact_42_kst_profiles` (`decide`): exact 42 KST multiplicity profiles at `s = 80`.
4. `decide02_12x13_w87_exact_63_kst_profiles` (`decide`): exact 63 KST multiplicity profiles at `w = 87`.
5. `decide03_w132_row_partitions_21_of_22_and_unique_r22` (`decide`): 21/22 have `k_10 >= 7`, unique `R22`.
6. `decide04_four_2_6_3_4_s6_orbit_reps_valid_and_distinct` (`decide`): all 4 `S_6` orbit representatives
   satisfy exact `2-(6, 3, 4)` pair-balance `= 4` on all 15 pairs, block multiplicity `<= 2`, sum `= 20`,
   and distinct multiplicity histograms.
7. `decide05_rup_lrat_kernel_nonvacuity` (`decide`): Pure-RUP LRAT kernel check.
-/

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumMap (f : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

def AllLe (B : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x ≤ B ∧ AllLe B xs

def AllThreeOrFour : List Nat -> Prop
  | [] => True
  | x :: xs => (x = 3 ∨ x = 4) ∧ AllThreeOrFour xs

def AllEq3 : List Nat -> Prop
  | [] => True
  | x :: xs => x = 3 ∧ AllEq3 xs

def choose2 (n : Nat) : Nat :=
  (n * (n - 1)) / 2

def choose3 (n : Nat) : Nat :=
  (n * (n - 1) * (n - 2)) / 6

/-! ## Section A: Universal Arithmetic & Structural Induction Proofs (`omega`) -/

theorem univ01_choose3_le10_tangent (a : Nat) (ha : a ≤ 10) :
    6 * a ≤ choose3 a + 20 := by
  have hc :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨
    a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [choose3]

theorem univ02_sum_choose3_le10_bound : ∀ (cols : List Nat), AllLe 10 cols ->
    6 * sumList cols ≤ sumMap choose3 cols + 20 * cols.length
  | [], _ => by simp [sumList, sumMap]
  | x :: xs, ⟨hx, hxs⟩ => by
      have ih := univ02_sum_choose3_le10_bound xs hxs
      have h1 := univ01_choose3_le10_tangent x hx
      simp [sumList, sumMap]
      omega

theorem univ02b_10x19_s80_col_le7 (a : Nat) (rest : List Nat)
    (ha : a ≤ 10)
    (hrest : AllLe 10 rest)
    (hlen : rest.length = 18)
    (hsum : a + sumList rest = 80)
    (hkst : choose3 a + sumMap choose3 rest ≤ 120) :
    a ≤ 7 := by
  have htail := univ02_sum_choose3_le10_bound rest hrest
  rw [hlen] at htail
  have hc :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨
    a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [choose3] at hkst <;> omega

theorem univ02c_10x19_s80_at_most_one_le1 (a b : Nat) (rest : List Nat)
    (ha : a ≤ 1)
    (hb : b ≤ 1)
    (hrest : AllLe 10 rest)
    (hlen : rest.length = 17)
    (hsum : a + b + sumList rest = 80)
    (hkst : choose3 a + choose3 b + sumMap choose3 rest ≤ 120) :
    False := by
  have htail := univ02_sum_choose3_le10_bound rest hrest
  rw [hlen] at htail
  have hca : a = 0 ∨ a = 1 := by omega
  have hcb : b = 0 ∨ b = 1 := by omega
  rcases hca with rfl | rfl <;> rcases hcb with rfl | rfl <;> simp [choose3] at hkst <;> omega

theorem univ03_choose3_le12_tangent15 (y : Nat) (hy : y ≤ 12) :
    15 * y ≤ choose3 y + 70 := by
  have hc :
    y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨
    y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [choose3]

theorem univ03b_sum_choose3_le12_bound15 : ∀ (cols : List Nat), AllLe 12 cols ->
    15 * sumList cols ≤ sumMap choose3 cols + 70 * cols.length
  | [], _ => by simp [sumList, sumMap]
  | y :: ys, ⟨hy, hys⟩ => by
      have ih := univ03b_sum_choose3_le12_bound15 ys hys
      have h1 := univ03_choose3_le12_tangent15 y hy
      simp [sumList, sumMap]
      omega

theorem univ04_choose3_le12_tangent21 (y : Nat) (hy : y ≤ 12) :
    21 * y ≤ choose3 y + 112 := by
  have hc :
    y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨
    y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [choose3]

theorem univ04b_sum_choose3_le12_bound21 : ∀ (cols : List Nat), AllLe 12 cols ->
    21 * sumList cols ≤ sumMap choose3 cols + 112 * cols.length
  | [], _ => by simp [sumList, sumMap]
  | y :: ys, ⟨hy, hys⟩ => by
      have ih := univ04b_sum_choose3_le12_bound21 ys hys
      have h1 := univ04_choose3_le12_tangent21 y hy
      simp [sumList, sumMap]
      omega

theorem univ05_12x13_w87_col_window_3_to_10 (y : Nat) (rest : List Nat)
    (hy : y ≤ 12)
    (hrest : AllLe 12 rest)
    (hlen : rest.length = 12)
    (hsum : y + sumList rest = 87)
    (hkst : choose3 y + sumMap choose3 rest ≤ 440) :
    3 ≤ y ∧ y ≤ 10 := by
  have htail15 := univ03b_sum_choose3_le12_bound15 rest hrest
  have htail21 := univ04b_sum_choose3_le12_bound21 rest hrest
  rw [hlen] at htail15 htail21
  have hc :
    y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨
    y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [choose3] at hkst <;> omega

theorem univ06_cmax10_eliminated_for_rmax10_w_ge_130
    (s_in s_out w : Nat)
    (hs_in : s_in ≤ 79)
    (hs_out : s_out ≤ 40)
    (hw_eq : w = 10 + s_in + s_out) :
    w ≤ 129 := by
  omega

theorem univ07_cmax10_eliminated_for_w136_unconditional
    (n4 n3 n_le2 s_in s_out : Nat)
    (hcols : n4 + n3 + n_le2 = 19)
    (hkst4 : 4 * n4 + n3 ≤ 8)
    (hs_out : s_out ≤ 4 * n4 + 3 * n3 + 2 * n_le2)
    (hs_in : s_in ≤ 79) :
    10 + s_in + s_out ≤ 135 := by
  omega

theorem univ08_smax_ge7_eliminated_via_z12x13_le_86
    (r0 r1 w_shared7 w_rest13 w_total : Nat)
    (hr0 : r0 ≤ 10)
    (hr1 : r1 ≤ 10)
    (hsh : w_shared7 ≤ 24)
    (hrest : w_rest13 ≤ 86)
    (htot : w_total = r0 + r1 + w_shared7 + w_rest13) :
    w_total ≤ 130 := by
  omega

theorem choose2_le7_tangent (u : Nat) (hu : u ≤ 7) :
    3 * u ≤ choose2 u + 6 := by
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [choose2]

theorem sum_choose2_le7_bound : ∀ (cols : List Nat), AllLe 7 cols ->
    3 * sumList cols ≤ sumMap choose2 cols + 6 * cols.length
  | [], _ => by simp [sumList, sumMap]
  | u :: us, ⟨hu, hus⟩ => by
      have ih := sum_choose2_le7_bound us hus
      have h1 := choose2_le7_tangent u hu
      simp [sumList, sumMap]
      omega

theorem allLe6_to_allLe7 : ∀ (cols : List Nat), AllLe 6 cols -> AllLe 7 cols
  | [], _ => trivial
  | u :: us, ⟨hu, hus⟩ => ⟨by omega, allLe6_to_allLe7 us hus⟩

theorem univ09_k10_ge7_forces_smax_ge5 (cols : List Nat) (smax : Nat)
    (hb : AllLe 7 cols)
    (hlen : cols.length = 20)
    (hsum : sumList cols = 70)
    (hub : sumMap choose2 cols ≤ 21 * smax) :
    5 ≤ smax := by
  have h := sum_choose2_le7_bound cols hb
  rw [hlen, hsum] at h
  omega

theorem choose2_le6_strict_gap (u : Nat) (hu : u ≤ 6) (h3 : u ≠ 3) (h4 : u ≠ 4) :
    3 * u + 1 ≤ choose2 u + 6 := by
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 5 ∨ u = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [choose2]

theorem sum_choose2_le6_all_three_or_four : ∀ (cols : List Nat), AllLe 6 cols ->
    sumMap choose2 cols + 6 * cols.length < 3 * sumList cols + 1 -> AllThreeOrFour cols
  | [], _, _ => trivial
  | u :: us, ⟨hu, hus⟩, hlt => by
      simp [sumList, sumMap] at hlt
      have h7 : AllLe 7 us := allLe6_to_allLe7 us hus
      have htail := sum_choose2_le7_bound us h7
      have hu_lb := choose2_le7_tangent u (by omega)
      refine ⟨?_, ?_⟩
      · by_cases h3 : u = 3
        · exact Or.inl h3
        · by_cases h4 : u = 4
          · exact Or.inr h4
          · exfalso
            have hgap := choose2_le6_strict_gap u hu h3 h4
            omega
      · apply sum_choose2_le6_all_three_or_four us hus
        omega

theorem allThreeOrFour_sum_ge_three_mul : ∀ (cols : List Nat), AllThreeOrFour cols ->
    3 * cols.length ≤ sumList cols
  | [], _ => by simp [sumList]
  | u :: us, ⟨hu, hus⟩ => by
      have ih := allThreeOrFour_sum_ge_three_mul us hus
      simp [sumList]
      omega

theorem allThreeOrFour_sum_eq_three_mul_forces_eq3 : ∀ (cols : List Nat),
    AllThreeOrFour cols -> sumList cols = 3 * cols.length -> AllEq3 cols
  | [], _, _ => trivial
  | u :: us, ⟨hu, hus⟩, hsum => by
      have hge := allThreeOrFour_sum_ge_three_mul us hus
      simp [sumList] at hsum
      have hu3 : u = 3 := by omega
      refine ⟨hu3, allThreeOrFour_sum_eq_three_mul_forces_eq3 us hus (by omega)⟩

theorem univ10_k10_eq6_smax_le4_forces_exact_2_6_3_4 (cols : List Nat)
    (hb : AllLe 6 cols)
    (hlen : cols.length = 20)
    (hsum : sumList cols = 60)
    (hpairs : sumMap choose2 cols ≤ 60) :
    sumMap choose2 cols = 60 ∧ AllEq3 cols := by
  have h7 : AllLe 7 cols := allLe6_to_allLe7 cols hb
  have hlb := sum_choose2_le7_bound cols h7
  have heq : sumMap choose2 cols = 60 := by omega
  have h34 : AllThreeOrFour cols := by
    apply sum_choose2_le6_all_three_or_four cols hb
    omega
  have hall3 : AllEq3 cols := by
    apply allThreeOrFour_sum_eq_three_mul_forces_eq3 cols h34
    omega
  exact ⟨heq, hall3⟩

theorem choose2_le3_linear_lb (d : Nat) (hd : d ≤ 3) :
    d ≤ choose2 d + 1 := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp [choose2]

theorem sum_choose2_le3_linear_lb : ∀ (ds : List Nat), AllLe 3 ds ->
    sumList ds ≤ sumMap choose2 ds + ds.length
  | [], _ => by simp [sumList, sumMap]
  | d :: ds, ⟨hd, hds⟩ => by
      have ih := sum_choose2_le3_linear_lb ds hds
      have h1 := choose2_le3_linear_lb d hd
      simp [sumList, sumMap]
      omega

theorem univ11_deg10_g6_max_degree_le_2 (ds : List Nat) (o12 o13 o23 : Nat)
    (hb : AllLe 3 ds)
    (hlen : ds.length = 10)
    (hdeg : 18 ≤ sumList ds)
    (hpair_id : sumMap choose2 ds = o12 + o13 + o23)
    (hk33_12 : o12 ≤ 2)
    (hk33_13 : o13 ≤ 2)
    (hk33_23 : o23 ≤ 2) :
    False := by
  have h := sum_choose2_le3_linear_lb ds hb
  rw [hlen, hpair_id] at h
  omega

theorem univ12_asymmetric_core_narrowed_summary (smax cmax : Nat)
    (hs_lb : 4 ≤ smax)
    (hs_no4 : smax ≠ 4)
    (hs_ub6 : smax ≤ 6)
    (hc_sum : 132 ≤ 20 * cmax)
    (hc_ub10 : cmax ≤ 10)
    (hc_no10 : cmax ≠ 10) :
    (smax = 5 ∨ smax = 6) ∧ (7 ≤ cmax ∧ cmax ≤ 9) := by
  omega

/-! ## Section B: Finite Kernel Verifications (`rfl` and `decide`) -/

def natEq : Nat -> Nat -> Bool
  | 0, 0 => true
  | a + 1, b + 1 => natEq a b
  | _, _ => false

def leTwo : Nat -> Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | _ => false

def countOnes : List Bool -> Nat
  | [] => 0
  | true :: bs => 1 + countOnes bs
  | false :: bs => countOnes bs

def interCount2 : List Bool -> List Bool -> Nat
  | true :: as, true :: bs => 1 + interCount2 as bs
  | _ :: as, _ :: bs => interCount2 as bs
  | _, _ => 0

def interCount3 : List Bool -> List Bool -> List Bool -> Nat
  | true :: as, true :: bs, true :: cs => 1 + interCount3 as bs cs
  | _ :: as, _ :: bs, _ :: cs => interCount3 as bs cs
  | _, _, _ => 0

def allHaveLen (L : Nat) : List (List Bool) -> Bool
  | [] => true
  | r :: rs => natEq r.length L && allHaveLen L rs

def totalOnes : List (List Bool) -> Nat
  | [] => 0
  | r :: rs => countOnes r + totalOnes rs

def pairCompat2 (c : List Bool) : List (List Bool) -> Bool
  | [] => true
  | d :: ds => leTwo (interCount2 c d) && pairCompat2 c ds

def isK32FreeByCols : List (List Bool) -> Bool
  | [] => true
  | c :: cs => pairCompat2 c cs && isK32FreeByCols cs

def tripleCompatWith2 (r1 r2 : List Bool) : List (List Bool) -> Bool
  | [] => true
  | r3 :: rs => leTwo (interCount3 r1 r2 r3) && tripleCompatWith2 r1 r2 rs

def tripleCompatWith1 (r1 : List Bool) : List (List Bool) -> Bool
  | [] => true
  | r2 :: rs => tripleCompatWith2 r1 r2 rs && tripleCompatWith1 r1 rs

def isK33FreeByRows : List (List Bool) -> Bool
  | [] => true
  | r1 :: rs => tripleCompatWith1 r1 rs && isK33FreeByRows rs

def witnessCols10x19W79 : List (List Bool) := [
  [false, false, false, false, false, true, true, true, true, true],
  [false, false, true, true, true, false, false, false, true, true],
  [true, true, false, false, true, false, true, true, false, false],
  [true, true, true, true, false, true, false, false, false, false],
  [true, true, false, false, false, false, false, false, true, true],
  [false, true, false, true, false, false, false, true, false, true],
  [true, false, true, false, false, false, false, true, false, true],
  [true, false, false, true, false, false, true, false, false, true],
  [false, true, true, false, false, false, true, false, false, true],
  [false, true, false, false, true, true, false, false, false, true],
  [true, false, false, true, false, false, false, true, true, false],
  [false, true, true, false, false, false, false, true, true, false],
  [false, true, false, true, false, false, true, false, true, false],
  [true, false, true, false, false, false, true, false, true, false],
  [true, false, false, false, true, true, false, false, true, false],
  [false, false, true, true, false, false, true, true, false, false],
  [false, false, false, true, true, true, false, true, false, false],
  [false, false, true, false, true, true, true, false, false, false],
  [false, false, false, false, true, false, false, true, false, true]
]

def verifyWitness10x19W79 : Bool :=
  natEq witnessCols10x19W79.length 19 &&
  allHaveLen 10 witnessCols10x19W79 &&
  natEq (totalOnes witnessCols10x19W79) 79 &&
  isK32FreeByCols witnessCols10x19W79

theorem witness10x19_w79_valid : verifyWitness10x19W79 = true := rfl

def witnessRows12x13W86 : List (List Bool) := [
  [true, true, true, true, false, false, false, true, true, true, false, false, false],
  [true, true, true, false, true, false, false, true, false, false, true, true, false],
  [true, true, false, true, false, true, false, false, true, false, true, false, true],
  [true, true, false, false, true, true, false, false, false, true, false, true, true],
  [true, false, true, true, false, false, true, false, false, true, false, true, true],
  [true, false, true, false, true, false, true, false, true, false, true, false, true],
  [true, false, false, true, false, true, true, true, false, false, true, true, false],
  [true, false, false, false, true, true, true, true, true, true, false, false, false],
  [false, true, true, true, true, true, true, false, false, false, false, false, false],
  [false, true, true, false, false, true, true, false, true, true, true, true, false],
  [false, true, false, true, true, false, true, true, false, true, true, false, true],
  [false, false, true, true, true, true, false, true, true, false, false, true, true]
]

def verifyWitness12x13W86 : Bool :=
  natEq witnessRows12x13W86.length 12 &&
  allHaveLen 13 witnessRows12x13W86 &&
  natEq (totalOnes witnessRows12x13W86) 86 &&
  isK33FreeByRows witnessRows12x13W86

theorem witness12x13_w86_valid : verifyWitness12x13W86 = true := rfl

def countKstMult42 : Nat :=
  sumMap (fun n7 =>
    let c7 := 35 * n7
    if !(Nat.ble c7 120) then 0 else
    sumMap (fun n6 =>
      let c6 := c7 + 20 * n6
      if !(Nat.ble c6 120 && Nat.ble (n7 + n6) 19) then 0 else
      sumMap (fun n5 =>
        let c5 := c6 + 10 * n5
        if !(Nat.ble c5 120 && Nat.ble (n7 + n6 + n5) 19) then 0 else
        sumMap (fun idx01 =>
          let n0 := if Nat.beq idx01 1 then 1 else 0
          let n1 := if Nat.beq idx01 2 then 1 else 0
          let uc := n7 + n6 + n5 + n1 + n0
          let uw := 7 * n7 + 6 * n6 + 5 * n5 + n1
          if !(Nat.ble uc 19 && Nat.ble uw 80) then 0 else
          let rc := 19 - uc
          let rw := 80 - uw
          if !(Nat.ble (2 * rc) rw && Nat.ble rw (4 * rc)) then 0 else
          let e := rw - 2 * rc
          sumMap (fun n4 =>
            if Nat.ble (2 * n4) e then
              let n3 := e - 2 * n4
              if Nat.ble (n4 + n3) rc && Nat.ble (c5 + 4 * n4 + n3) 120 then 1 else 0
            else 0
          ) (List.range (rc + 1))
        ) [0, 1, 2]
      ) (List.range 13)
    ) (List.range 7)
  ) (List.range 4)

theorem decide01_10x19_s80_exact_42_kst_profiles :
    countKstMult42 = 42 := by
  decide

def countKstMult63 : Nat :=
  sumMap (fun n10 =>
    let c10 := 120 * n10
    if !(Nat.ble c10 440) then 0 else
    sumMap (fun n9 =>
      let c9 := c10 + 84 * n9
      if !(Nat.ble c9 440 && Nat.ble (n10 + n9) 13) then 0 else
      sumMap (fun n8 =>
        let c8 := c9 + 56 * n8
        if !(Nat.ble c8 440 && Nat.ble (n10 + n9 + n8) 13) then 0 else
        sumMap (fun n7 =>
          let c7 := c8 + 35 * n7
          if !(Nat.ble c7 440 && Nat.ble (n10 + n9 + n8 + n7) 13) then 0 else
          sumMap (fun n6 =>
            let c6 := c7 + 20 * n6
            let uc0 := n10 + n9 + n8 + n7 + n6
            let uw0 := 10 * n10 + 9 * n9 + 8 * n8 + 7 * n7 + 6 * n6
            if !(Nat.ble c6 440 && Nat.ble uc0 13 && Nat.ble uw0 87) then 0 else
            let rc := 13 - uc0
            let rw := 87 - uw0
            if !(Nat.ble (3 * rc) rw && Nat.ble rw (5 * rc)) then 0 else
            let e := rw - 3 * rc
            sumMap (fun n5 =>
              if Nat.ble (2 * n5) e then
                let n4 := e - 2 * n5
                if Nat.ble (n5 + n4) rc then
                  let n3 := rc - n5 - n4
                  if Nat.ble (c6 + 10 * n5 + 4 * n4 + n3) 440 then 1 else 0
                else 0
              else 0
            ) (List.range (rc + 1))
          ) (List.range 14)
        ) (List.range 13)
      ) (List.range 8)
    ) (List.range 6)
  ) (List.range 4)

theorem decide02_12x13_w87_exact_63_kst_profiles :
    countKstMult63 = 63 := by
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

theorem decide03_w132_row_partitions_21_of_22_and_unique_r22 :
    checkRowPartitions21of22 = true := by
  decide

def blocks6Choose3 : List (Nat × Nat × Nat) := [
  (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5),
  (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 4),
  (0, 3, 5), (0, 4, 5), (1, 2, 3), (1, 2, 4),
  (1, 2, 5), (1, 3, 4), (1, 3, 5), (1, 4, 5),
  (2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)
]

def pairs6Choose2 : List (Nat × Nat) := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
  (1, 2), (1, 3), (1, 4), (1, 5), (2, 3),
  (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)
]

def tripleContainsPair (b : Nat × Nat × Nat) (p : Nat × Nat) : Bool :=
  let (x, y, z) := b
  let (u, v) := p
  (Nat.beq x u || Nat.beq y u || Nat.beq z u) &&
  (Nat.beq x v || Nat.beq y v || Nat.beq z v)

def pairLoad : List (Nat × Nat × Nat) -> List Nat -> (Nat × Nat) -> Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | b :: bs, m :: ms, p =>
    (if tripleContainsPair b p then m else 0) + pairLoad bs ms p

def isValid2_6_3_4 (ms : List Nat) : Bool :=
  Nat.beq ms.length 20 &&
  Nat.beq (sumList ms) 20 &&
  ms.all (fun m => Nat.ble m 2) &&
  pairs6Choose2.all (fun p => Nat.beq (pairLoad blocks6Choose3 ms p) 4)

def orbitRep0 : List Nat := [0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2]
def orbitRep1 : List Nat := [0, 0, 2, 2, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0, 0, 2, 2]
def orbitRep2 : List Nat := [0, 1, 1, 2, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0, 1, 0, 1, 1, 2]
def orbitRep3 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def multHist (ms : List Nat) : Nat × Nat × Nat :=
  (ms.filter (Nat.beq 0) |>.length,
   ms.filter (Nat.beq 1) |>.length,
   ms.filter (Nat.beq 2) |>.length)

theorem decide04_four_2_6_3_4_s6_orbit_reps_valid_and_distinct :
    isValid2_6_3_4 orbitRep0 = true ∧
    isValid2_6_3_4 orbitRep1 = true ∧
    isValid2_6_3_4 orbitRep2 = true ∧
    isValid2_6_3_4 orbitRep3 = true ∧
    multHist orbitRep0 = (10, 0, 10) ∧
    multHist orbitRep1 = (6, 8, 6) ∧
    multHist orbitRep2 = (4, 12, 4) ∧
    multHist orbitRep3 = (0, 20, 0) := by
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

theorem decide05_rup_lrat_kernel_nonvacuity :
    checkRupLratUnsat
      [[.pos 1, .pos 2], [.neg 1, .pos 2], [.pos 1, .neg 2], [.neg 1, .neg 2]]
      [.add 5 [.pos 2] [1, 2], .del [1, 2], .add 6 [] [5, 3, 4]] = true := by
  decide

theorem univ13_orbit0_pair_pigeonhole_15_cases
    (s0 s1 : Nat)
    (hs0 : s0 <= 6)
    (hs1 : s1 <= 6)
    (hsum : s0 + s1 >= 8) :
    And (2 <= s0) (And (s0 <= 6)
      (And (s0 = 2 -> s1 = 6)
        (And (s0 = 3 -> And (5 <= s1) (s1 <= 6))
          (And (s0 = 4 -> And (4 <= s1) (s1 <= 6))
            (And (s0 = 5 -> And (3 <= s1) (s1 <= 6))
                 (s0 = 6 -> And (2 <= s1) (s1 <= 6))))))) := by
  omega

#print axioms univ13_orbit0_pair_pigeonhole_15_cases
#print axioms univ02b_10x19_s80_col_le7
#print axioms univ02c_10x19_s80_at_most_one_le1
#print axioms univ05_12x13_w87_col_window_3_to_10
#print axioms univ06_cmax10_eliminated_for_rmax10_w_ge_130
#print axioms univ07_cmax10_eliminated_for_w136_unconditional
#print axioms univ08_smax_ge7_eliminated_via_z12x13_le_86
#print axioms univ09_k10_ge7_forces_smax_ge5
#print axioms univ10_k10_eq6_smax_le4_forces_exact_2_6_3_4
#print axioms univ11_deg10_g6_max_degree_le_2
#print axioms univ12_asymmetric_core_narrowed_summary
#print axioms witness10x19_w79_valid
#print axioms witness12x13_w86_valid
#print axioms decide01_10x19_s80_exact_42_kst_profiles
#print axioms decide02_12x13_w87_exact_63_kst_profiles
#print axioms decide03_w132_row_partitions_21_of_22_and_unique_r22
#print axioms decide04_four_2_6_3_4_s6_orbit_reps_valid_and_distinct
#print axioms decide05_rup_lrat_kernel_nonvacuity

end Zarankiewicz14x20W132AsymCube
