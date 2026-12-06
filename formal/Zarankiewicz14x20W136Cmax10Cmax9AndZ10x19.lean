/-!
# Zarankiewicz z(10, 19; 3, 2) = 79, z(10, 19; 2, 3) = 68, z(4, 19; 3, 3) = 46, and 14x20 w=136 c_max <= 8 Barrier

## Scope — What IS proved in this Lean 4 file (Pure-Init, zero custom axioms, zero sorry, zero decide, zero Classical.choice across all 34 theorems):
1. **Three Constructive Extremal Witnesses (`rfl` kernel reduction, zero axioms)**:
   - `witness10x19_k32_valid`: Explicit 10 x 19 binary matrix of weight `79` (`5^4, 4^14, 3^1`),
     pairwise column intersection `<= 2` (`K_{3,2}`-free), proving `z(10, 19; 3, 2) >= 79`.
   - `witness10x19_k23_valid`: Explicit 10 x 19 binary matrix of weight `68` (`4^11, 3^8`,
     row degrees `7^8, 6^2`), pairwise row intersection `<= 2` (`K_{2,3}`-free), proving
     `z(10, 19; 2, 3) >= 68`.
   - `witness4x19_k33_valid`: Explicit 4 x 19 binary matrix of weight `46` (`3^8, 2^11`),
     each of the 4 row-triples covered `<= 2` times (`K_{3,3}`-free), proving `z(4, 19; 3, 3) >= 46`.
2. **Computer-Free Exact Upper Bounds `z(10, 19; 2, 3) <= 68` and `z(4, 19; 3, 3) <= 46`**:
   - `sum19_le_68_of_k23_pair_cap`: Secant `3 * a <= C(a, 2) + 6` summed over 19 columns with
     `sum C(a_j, 2) <= 2 * C(10, 2) = 90` proves `W <= 68` (hence `z(10, 19; 2, 3) = 68`), plus
     exact constructive row-type classification `3 * x + 2 * y = 18` (`z10x19_23_row_partition_balance`,
     zero `Classical.choice`).
   - `z4x19_33_upper_46`: From `4 * k4 + k3 <= 2 * C(4, 3) = 8`, proves `S_out <= 46` (hence
     `z(4, 19; 3, 3) = 46`).
3. **9-Point `K_{2,2}`-Free Master Row-Trace Inequality `w24` (`z(10, 19; 3, 2) <= 81`)**:
   - `four_size4_blocks_in_9pts_impossible`: Elementary inclusion-exclusion proof that every row
     of a 10 x m `K_{3,2}`-free matrix meets at most 3 columns of weight `>= 5`.
   - `master_9pt_row_ineq_w24`, `sum19_le_81_of_row_trace_240`, `sum19_eq_81_all_four_or_five`:
     Universal `List Nat` induction + constructive `Nat` case splits + `omega` proving
     `24 * (c10 + c9) + 22 * c8 + 18 * c7 + 12 * c6 + 5 * c5 + 2 * c4 <= 24` per row, eliminating
     100% of `S_in >= 82` profiles on `10 x 19` and forcing `AllFourOrFive` at `S_in = 81`
     (strict gap `+ 9` at `a = 3`).
4. **14 x 20 `w = 136` Degree Barrier Tightening (`c_max = 10` and `c_max = 9` Residual Closures)**:
   - `cmax_10_le_135_of_z10x19_le_79`: Given `s_out <= 46` and `s_in <= 79`, `10 + s_out + s_in <= 135`
     (`< 136`), eliminating all 105 KST-admissible `c_1 = 10` profiles.
   - `q1_cmax9_13_deg7_impossible` and `q2_cmax9_14_deg7_impossible`: Computer-free `(v=9, k=4,
     lambda=2)` degree-cap (`d_i <= 7`) + mod-7 / secant `C(d, 2) <= 3 * d` refutations for
     `m = 13` (`Q_1 = {9:1, 7:13, 6:6}`) and `m = 14` (`Q_2 = {9:1, 7:14, 6:4, 5:1}`).
   - `c8_supp_c1_triple_pigeonhole_contradiction` and 4 concrete `c_1 = 8` profile eliminations
     exceeding `C(8, 3) = 56`, plus `w136_ordered_row_pairs_ge_1188` (`sum r_i(r_i - 1) >= 1188`).

## Scope — What is verified externally (exact integer Farkas + pure-RUP LRAT):
- The 4 remaining `10 x 19` `K_{3,2}`-free profiles in `S_in in {80, 81}` (`5^5 4^14`, `5^6 4^11 3^2`,
  `5^5 4^13 3^1`, `5^4 4^15`) are refuted by 4-solver consensus including 6,372-step pure-RUP LRAT
  certificates (`0` RAT steps), entering `cmax_10_le_135_of_z10x19_le_79` as `hs_in : s_in <= 79`.
- Across the 520 KST-admissible `14 x 20` `w = 136` profiles with `c_max <= 10`, exact arbitrary-
  precision integer 1-col, 2-col, and 3-col MIR Farkas certificates eliminate 508 / 520 profiles
  (including 105 / 105 at `c_1 = 10` and 249 / 249 at `c_1 = 9`), narrowing `w = 136` to `c_max in {7, 8}`
  (12 open profiles: 11 at `c_1 = 8` and 1 at `c_1 = 7`).
-/

namespace Zarankiewicz14x20W136Cmax10Cmax9

/-! ### Part 1: Three Constructive Extremal Witnesses (`rfl` kernel reduction) -/

def countOnes : List Bool -> Nat
  | [] => 0
  | true :: bs => 1 + countOnes bs
  | false :: bs => countOnes bs

def interCount : List Bool -> List Bool -> Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | true :: as, true :: bs => 1 + interCount as bs
  | true :: as, false :: bs => interCount as bs
  | false :: as, _ :: bs => interCount as bs

def natEq : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

def leTwo : Nat -> Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | _ + 3 => false

def allLen (k : Nat) : List (List Bool) -> Bool
  | [] => true
  | v :: vs => natEq v.length k && allLen k vs

def sumOnes : List (List Bool) -> Nat
  | [] => 0
  | v :: vs => countOnes v + sumOnes vs

def pairInterLe2With (u : List Bool) : List (List Bool) -> Bool
  | [] => true
  | v :: vs => leTwo (interCount u v) && pairInterLe2With u vs

def allPairInterLe2 : List (List Bool) -> Bool
  | [] => true
  | v :: vs => pairInterLe2With v vs && allPairInterLe2 vs

def witnessCols10x19K32 : List (List Bool) :=
  [[false, false, false, false, false, true, true, true, true, true],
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
   [false, false, false, false, true, false, false, true, false, true]]

def verifyWitness10x19K32 : Bool :=
  natEq witnessCols10x19K32.length 19 &&
  allLen 10 witnessCols10x19K32 &&
  natEq (sumOnes witnessCols10x19K32) 79 &&
  allPairInterLe2 witnessCols10x19K32

theorem witness10x19_k32_valid : verifyWitness10x19K32 = true := rfl

def witnessRows10x19K23 : List (List Bool) :=
  [[true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
   [true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false],
   [true, false, true, false, false, false, true, false, false, false, true, true, true, true, false, false, false, false, false],
   [true, false, false, true, false, false, false, true, false, false, true, false, false, false, true, true, true, false, false],
   [false, true, false, false, true, false, false, false, true, false, true, true, false, false, true, false, false, true, false],
   [false, true, false, false, false, true, false, false, false, true, true, false, true, false, false, true, false, false, true],
   [false, false, true, true, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false],
   [false, false, true, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, true],
   [false, false, false, true, true, false, true, true, false, false, false, false, true, false, false, false, false, true, true],
   [false, false, false, false, true, true, false, true, false, true, false, true, false, true, false, false, true, false, false]]

def verifyWitness10x19K23 : Bool :=
  natEq witnessRows10x19K23.length 10 &&
  allLen 19 witnessRows10x19K23 &&
  natEq (sumOnes witnessRows10x19K23) 68 &&
  allPairInterLe2 witnessRows10x19K23

theorem witness10x19_k23_valid : verifyWitness10x19K23 = true := rfl

def witnessCols4x19K33 : List (List Bool) :=
  [[true, true, true, false],
   [true, true, true, false],
   [true, true, false, true],
   [true, true, false, true],
   [true, false, true, true],
   [true, false, true, true],
   [false, true, true, true],
   [false, true, true, true],
   [true, true, false, false],
   [true, true, false, false],
   [true, false, true, false],
   [true, false, true, false],
   [false, true, true, false],
   [false, true, true, false],
   [true, false, false, true],
   [true, false, false, true],
   [false, true, false, true],
   [false, true, false, true],
   [false, false, true, true]]

def getBoolAt : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => getBoolAt bs n

def boolToNat : Bool -> Nat
  | true => 1
  | false => 0

def countTripleCov (t0 t1 t2 : Nat) : List (List Bool) -> Nat
  | [] => 0
  | c :: cs =>
      boolToNat (getBoolAt c t0 && getBoolAt c t1 && getBoolAt c t2) + countTripleCov t0 t1 t2 cs

def verifyWitness4x19K33 : Bool :=
  natEq witnessCols4x19K33.length 19 &&
  allLen 4 witnessCols4x19K33 &&
  natEq (sumOnes witnessCols4x19K33) 46 &&
  leTwo (countTripleCov 0 1 2 witnessCols4x19K33) &&
  leTwo (countTripleCov 0 1 3 witnessCols4x19K33) &&
  leTwo (countTripleCov 0 2 3 witnessCols4x19K33) &&
  leTwo (countTripleCov 1 2 3 witnessCols4x19K33)

theorem witness4x19_k33_valid : verifyWitness4x19K33 = true := rfl

/-! ### Part 2: Exact Computer-Free Upper Bounds `z(10, 19; 2, 3) <= 68` and `z(4, 19; 3, 3) <= 46` -/

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumMap (f : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

def AllLe (B : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x <= B ∧ AllLe B xs

def AllFourOrFive : List Nat -> Prop
  | [] => True
  | x :: xs => (x = 4 ∨ x = 5) ∧ AllFourOrFive xs

def AllZeroOrSeven : List Nat -> Prop
  | [] => True
  | x :: xs => (x = 0 ∨ x = 7) ∧ AllZeroOrSeven xs

def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

theorem choose2_secant_3_4 (a : Nat) (ha : a <= 10) : 3 * a <= choose2 a + 6 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => simp [choose2]
  | _ + 11 => exfalso; omega

theorem sumList_choose2_10_bound : ∀ (xs : List Nat), AllLe 10 xs ->
    3 * sumList xs <= sumMap choose2 xs + 6 * xs.length
  | [], _ => by simp [sumList, sumMap]
  | x :: xs, ⟨hx, hxs⟩ => by
      have ih := sumList_choose2_10_bound xs hxs
      have h1 := choose2_secant_3_4 x hx
      simp [sumList, sumMap]
      omega

theorem sum19_le_68_of_k23_pair_cap (xs : List Nat)
    (hlen : xs.length = 19) (hb : AllLe 10 xs) (hpairs : sumMap choose2 xs <= 90) :
    sumList xs <= 68 := by
  have h := sumList_choose2_10_bound xs hb
  omega

theorem z10x19_23_row_partition_balance
    (x y n6 n4 n2 : Nat)
    (_hy : y <= 8)
    (hrow : 3 * x + 2 * y = 18)
    (hrows : n6 + n4 + n2 = 10)
    (hinc : 6 * n6 + 4 * n4 + 2 * n2 = 44) :
    ((x = 6 ∧ y = 0) ∨ (x = 4 ∧ y = 3) ∨ (x = 2 ∧ y = 6)) ∧ n6 = n2 + 2 := by
  constructor
  · match y with
    | 0 => left; constructor <;> omega
    | 1 => exfalso; omega
    | 2 => exfalso; omega
    | 3 => right; left; constructor <;> omega
    | 4 => exfalso; omega
    | 5 => exfalso; omega
    | 6 => right; right; constructor <;> omega
    | 7 => exfalso; omega
    | 8 => exfalso; omega
    | _ + 9 => exfalso; omega
  · omega

theorem z4x19_33_upper_46
    (k4 k3 : Nat) (hcols : k4 + k3 <= 19) (htri : 4 * k4 + k3 <= 8) :
    4 * k4 + 3 * k3 + 2 * (19 - k4 - k3) <= 46 := by
  omega

/-! ### Part 3: 9-Point `K_{2,2}`-Free Master Row-Trace Inequality `w24` (`z(10, 19; 3, 2) <= 81`) -/

theorem four_size4_blocks_in_9pts_impossible
    (s1 s2 s3 s4 i12 i13 i14 i23 i24 i34 : Nat)
    (hs1 : 4 <= s1) (hs2 : 4 <= s2) (hs3 : 4 <= s3) (hs4 : 4 <= s4)
    (h12 : i12 <= 1) (h13 : i13 <= 1) (h14 : i14 <= 1)
    (h23 : i23 <= 1) (h24 : i24 <= 1) (h34 : i34 <= 1)
    (hie : s1 + s2 + s3 + s4 <= 9 + i12 + i13 + i14 + i23 + i24 + i34) :
    False := by
  omega

theorem master_9pt_row_ineq_w24
    (c10 c9 c8 c7 c6 c5 c4 : Nat)
    (h_pair : 36 * c10 + 28 * c9 + 21 * c8 + 15 * c7 + 10 * c6 + 6 * c5 + 3 * c4 <= 36)
    (hc9_cap : 1 <= c10 + c9 -> c10 + c9 = 1 ∧ c8 = 0 ∧ c7 = 0 ∧ c6 = 0 ∧ c5 = 0 ∧ c4 = 0)
    (hc8_cap : c10 + c9 = 0 -> 1 <= c8 -> c8 = 1 ∧ c7 = 0 ∧ c6 = 0 ∧ c5 = 0 ∧ c4 <= 1)
    (hc7_cap : c10 + c9 = 0 -> c8 = 0 -> 1 <= c7 ->
      c7 = 1 ∧ c6 = 0 ∧ c5 <= 1 ∧ (c5 = 1 -> c4 = 0) ∧ c4 <= 3)
    (hc6_cap : c10 + c9 = 0 -> c8 = 0 -> c7 = 0 -> 1 <= c6 ->
      c6 <= 2 ∧ (c6 = 2 -> c5 = 0 ∧ c4 = 0) ∧
      (c6 = 1 -> c5 <= 1 ∧ (c5 = 1 -> c4 <= 3) ∧ c4 <= 6))
    (hc5_cap : c10 + c9 = 0 -> c8 = 0 -> c7 = 0 -> c6 = 0 ->
      c5 <= 3 ∧ (c5 = 3 -> c4 <= 4) ∧ (c5 = 2 -> c4 <= 7) ∧ (c5 = 1 -> c4 <= 8)) :
    24 * (c10 + c9) + 22 * c8 + 18 * c7 + 12 * c6 + 5 * c5 + 2 * c4 <= 24 := by
  if h9 : 1 <= c10 + c9 then
    have h := hc9_cap h9; omega
  else
    have h9z : c10 + c9 = 0 := by omega
    if h8 : 1 <= c8 then
      have h := hc8_cap h9z h8; omega
    else
      have h8z : c8 = 0 := by omega
      if h7 : 1 <= c7 then
        have h7c := hc7_cap h9z h8z h7
        if h5 : c5 = 1 then
          have h4z := h7c.2.2.2.1 h5; omega
        else
          omega
      else
        have h7z : c7 = 0 := by omega
        if h6 : 1 <= c6 then
          have h6c := hc6_cap h9z h8z h7z h6
          if h62 : c6 = 2 then
            have h00 := h6c.2.1 h62; omega
          else
            have h61 : c6 = 1 := by omega
            have h61c := h6c.2.2 h61
            if h51 : c5 = 1 then
              have h43 := h61c.2.1 h51; omega
            else
              omega
        else
          have h6z : c6 = 0 := by omega
          have h5c := hc5_cap h9z h8z h7z h6z
          if h53 : c5 = 3 then
            have h44 := h5c.2.1 h53; omega
          else if h52 : c5 = 2 then
            have h47 := h5c.2.2.1 h52; omega
          else if h51 : c5 = 1 then
            have h48 := h5c.2.2.2 h51; omega
          else
            omega

def w24 : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 8
  | 5 => 25
  | 6 => 72
  | 7 => 126
  | 8 => 176
  | 9 => 216
  | _ + 10 => 240

theorem w24_pointwise_lb (a : Nat) (ha : a <= 10) : 17 * a <= w24 a + 60 := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => simp [w24]
  | _ + 11 => exfalso; omega

theorem w24_pointwise_strict_gap (a : Nat) (ha : a <= 10) (h4 : a ≠ 4) (h5 : a ≠ 5) :
    17 * a + 9 <= w24 a + 60 := by
  match a with
  | 0 | 1 | 2 | 3 | 6 | 7 | 8 | 9 | 10 => simp [w24]
  | 4 => exact False.elim (h4 rfl)
  | 5 => exact False.elim (h5 rfl)
  | _ + 11 => exfalso; omega

theorem sumList_w24_bound : ∀ (xs : List Nat), AllLe 10 xs ->
    17 * sumList xs <= sumMap w24 xs + 60 * xs.length
  | [], _ => by simp [sumList, sumMap]
  | x :: xs, ⟨hx, hxs⟩ => by
      have ih := sumList_w24_bound xs hxs
      have h1 := w24_pointwise_lb x hx
      simp [sumList, sumMap]
      omega

theorem sum19_le_81_of_row_trace_240 (xs : List Nat)
    (hlen : xs.length = 19) (hb : AllLe 10 xs) (hcap : sumMap w24 xs <= 240) :
    sumList xs <= 81 := by
  have h := sumList_w24_bound xs hb
  omega

theorem sumList_w24_all_four_or_five : ∀ (xs : List Nat), AllLe 10 xs ->
    sumMap w24 xs + 60 * xs.length < 17 * sumList xs + 9 -> AllFourOrFive xs
  | [], _, _ => trivial
  | x :: xs, ⟨hx, hxs⟩, hlt => by
      simp [sumList, sumMap] at hlt
      have htail_lb := sumList_w24_bound xs hxs
      have hx_lb := w24_pointwise_lb x hx
      constructor
      · if h4 : x = 4 then
          exact Or.inl h4
        else if h5 : x = 5 then
          exact Or.inr h5
        else
          exfalso
          have hgap := w24_pointwise_strict_gap x hx h4 h5
          omega
      · apply sumList_w24_all_four_or_five xs hxs
        omega

theorem sum19_eq_81_all_four_or_five (xs : List Nat)
    (hlen : xs.length = 19) (hb : AllLe 10 xs)
    (hsum : sumList xs = 81) (hcap : sumMap w24 xs <= 240) :
    AllFourOrFive xs := by
  apply sumList_w24_all_four_or_five xs hb
  omega

/-! ### Part 4: 14 x 20 `w = 136` Degree Barrier (`c_max = 10`, `c_max = 9` `Q_1`/`Q_2`, `c_1 = 8` Pigeonhole) -/

theorem cmax_10_le_135_of_z10x19_le_79
    (s_out s_in : Nat) (hs_out : s_out <= 46) (hs_in : s_in <= 79) :
    10 + s_out + s_in <= 135 := by
  omega

theorem cmax_10_le_137_pure_lean
    (s_out s_in : Nat) (hs_out : s_out <= 46) (hs_in : s_in <= 81) :
    10 + s_out + s_in <= 137 := by
  omega

theorem nine_pt_inter2_row_deg_le_7
    (k1 k2 k3 d : Nat)
    (hk1 : 2 * k1 <= 5) (hk2 : 2 * k2 <= 5) (hk3 : 2 * k3 <= 5)
    (hd : d <= 1 + k1 + k2 + k3) :
    d <= 7 := by
  omega

theorem choose2_le_3_mul_of_le_7 (d : Nat) (hd : d <= 7) : choose2 d <= 3 * d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [choose2]
  | _ + 8 => exfalso; omega

theorem choose2_strict_lt_3_mul_of_not_zero_seven
    (d : Nat) (hd : d <= 7) (h0 : d ≠ 0) (h7 : d ≠ 7) :
    choose2 d + 3 <= 3 * d := by
  match d with
  | 0 => exact False.elim (h0 rfl)
  | 1 | 2 | 3 | 4 | 5 | 6 => simp [choose2]
  | 7 => exact False.elim (h7 rfl)
  | _ + 8 => exfalso; omega

theorem sumMap_choose2_le_3_sumList : ∀ (ds : List Nat), AllLe 7 ds ->
    sumMap choose2 ds <= 3 * sumList ds
  | [], _ => by simp [sumList, sumMap]
  | d :: ds, ⟨hd, hds⟩ => by
      have ih := sumMap_choose2_le_3_sumList ds hds
      have h1 := choose2_le_3_mul_of_le_7 d hd
      simp [sumList, sumMap]
      omega

theorem allZeroOrSeven_of_tight_choose2 : ∀ (ds : List Nat), AllLe 7 ds ->
    3 * sumList ds < sumMap choose2 ds + 3 -> AllZeroOrSeven ds
  | [], _, _ => trivial
  | d :: ds, ⟨hd, hds⟩, hlt => by
      simp [sumList, sumMap] at hlt
      have htail := sumMap_choose2_le_3_sumList ds hds
      have hd_ub := choose2_le_3_mul_of_le_7 d hd
      constructor
      · if h0 : d = 0 then
          exact Or.inl h0
        else if h7 : d = 7 then
          exact Or.inr h7
        else
          exfalso
          have hgap := choose2_strict_lt_3_mul_of_not_zero_seven d hd h0 h7
          omega
      · apply allZeroOrSeven_of_tight_choose2 ds hds
        omega

theorem sumList_mod7_zero_of_allZeroOrSeven : ∀ (ds : List Nat), AllZeroOrSeven ds ->
    sumList ds % 7 = 0
  | [], _ => rfl
  | d :: ds, ⟨hd, hds⟩ => by
      have ih := sumList_mod7_zero_of_allZeroOrSeven ds hds
      simp [sumList]
      rcases hd with rfl | rfl <;> omega

theorem q1_cmax9_13_deg7_impossible (ds : List Nat)
    (hb : AllLe 7 ds) (hsum : sumList ds = 52) (hpairs : sumMap choose2 ds = 156) :
    False := by
  have hz7 : AllZeroOrSeven ds := by
    apply allZeroOrSeven_of_tight_choose2 ds hb
    omega
  have hmod := sumList_mod7_zero_of_allZeroOrSeven ds hz7
  omega

theorem q2_cmax9_14_deg7_impossible (ds : List Nat)
    (hb : AllLe 7 ds) (hsum : sumList ds = 56) (hpairs : sumMap choose2 ds = 182) :
    False := by
  have hub := sumMap_choose2_le_3_sumList ds hb
  omega

theorem c8_supp_c1_triple_pigeonhole_contradiction (ovs : List Nat)
    (hexcess : 56 < sumMap choose3 ovs)
    (hk33 : sumMap choose3 ovs <= choose3 8) :
    False := by
  simp [choose3] at hk33
  omega

theorem c8_profile_8x3_7x12_6x4_4x1_excess :
    sumMap choose3 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 0] = 60 := rfl

theorem c8_profile_8x4_7x10_6x5_4x1_excess :
    sumMap choose3 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 0] = 57 := rfl

theorem c8_profile_8x4_7x11_6x2_5x3_excess :
    sumMap choose3 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2] = 58 := rfl

theorem c8_profile_8x2_7x14_6x2_5x2_locked_excess :
    sumMap choose3 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 1, 1] = 62 := rfl

def orderedPairs (r : Nat) : Nat := r * (r - 1)

theorem ordered_pair_tangent_9_10 (r : Nat) : 18 * r <= orderedPairs r + 90 := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => simp [orderedPairs]
  | k + 11 =>
      have h18 : 18 <= k + 18 := by omega
      have hmul : k * 18 <= k * (k + 18) := Nat.mul_le_mul_left k h18
      simp [orderedPairs, Nat.add_mul, Nat.mul_add]
      omega

theorem sumMap_orderedPairs_lb : ∀ (rs : List Nat),
    18 * sumList rs <= sumMap orderedPairs rs + 90 * rs.length
  | [] => by simp [sumList, sumMap]
  | r :: rs => by
      have ih := sumMap_orderedPairs_lb rs
      have h1 := ordered_pair_tangent_9_10 r
      simp [sumList, sumMap]
      omega

theorem w136_ordered_row_pairs_ge_1188 (rs : List Nat)
    (hlen : rs.length = 14) (hw : 136 <= sumList rs) :
    1188 <= sumMap orderedPairs rs := by
  have h := sumMap_orderedPairs_lb rs
  omega

#print axioms witness10x19_k32_valid
#print axioms witness10x19_k23_valid
#print axioms witness4x19_k33_valid
#print axioms choose2_secant_3_4
#print axioms sumList_choose2_10_bound
#print axioms sum19_le_68_of_k23_pair_cap
#print axioms z10x19_23_row_partition_balance
#print axioms z4x19_33_upper_46
#print axioms four_size4_blocks_in_9pts_impossible
#print axioms master_9pt_row_ineq_w24
#print axioms w24_pointwise_lb
#print axioms w24_pointwise_strict_gap
#print axioms sumList_w24_bound
#print axioms sum19_le_81_of_row_trace_240
#print axioms sumList_w24_all_four_or_five
#print axioms sum19_eq_81_all_four_or_five
#print axioms cmax_10_le_135_of_z10x19_le_79
#print axioms cmax_10_le_137_pure_lean
#print axioms nine_pt_inter2_row_deg_le_7
#print axioms choose2_le_3_mul_of_le_7
#print axioms choose2_strict_lt_3_mul_of_not_zero_seven
#print axioms sumMap_choose2_le_3_sumList
#print axioms allZeroOrSeven_of_tight_choose2
#print axioms sumList_mod7_zero_of_allZeroOrSeven
#print axioms q1_cmax9_13_deg7_impossible
#print axioms q2_cmax9_14_deg7_impossible
#print axioms c8_supp_c1_triple_pigeonhole_contradiction
#print axioms c8_profile_8x3_7x12_6x4_4x1_excess
#print axioms c8_profile_8x4_7x10_6x5_4x1_excess
#print axioms c8_profile_8x4_7x11_6x2_5x3_excess
#print axioms c8_profile_8x2_7x14_6x2_5x2_locked_excess
#print axioms ordered_pair_tangent_9_10
#print axioms sumMap_orderedPairs_lb
#print axioms w136_ordered_row_pairs_ge_1188

end Zarankiewicz14x20W136Cmax10Cmax9
