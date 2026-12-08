/-!
# Zarankiewicz 14 x 20 Weight 135 (`n_8 = 0`) Structural & Automorphism Soundness

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Date: 2026-12-08

## Scope Declaration (Honesty & Anti-Inflation Contract)
- **What this module proves inside the Lean 4 kernel**:
  1. **Universal KST Linear Farkas Submatrix Bounds (`S_IN` & `S_OUT` Soundness)**:
     - Universally quantified pointwise inequalities (`omega`, zero `decide`):
       `3 * a <= choose3 a + 8` and `a <= choose3 a + 2` for all `a : Nat`.
     - List-induction theorems over any 19-column overlap vector `xs : List Nat` (`xs.length = 19`):
       - `sumChoose3 xs <= 35 -> sumList xs <= 62` (`S_IN[7] = 62`, i.e., `z(7, 19; 3, 2) <= 62`),
       - `sumChoose3 xs <= 70 -> sumList xs <= 74` (`S_OUT[7] = 74`, i.e., `z(7, 19; 3, 3) <= 74`),
       - `sumChoose3 xs <= 20 -> sumList xs <= 57` (`S_IN[6] = 57`, i.e., `z(6, 19; 3, 2) <= 57`),
       - `sumChoose3 xs <= 10 -> sumList xs <= 48` (`S_IN[5] = 48`, i.e., `z(5, 19; 3, 2) <= 48`).
  2. **Universal Global Ordered-Pair Overlap Lower Bound (`GLOBAL_SIN_LB = 1170`)**:
     - Using the exact discrete tangent `18 * R <= R * (R - 1) + 90` (tight at `R = 9` and `R = 10`),
       proves by list induction that any 14 row sums `rs : List Nat` (`rs.length = 14`, `sumList rs >= 135`)
       satisfy `sumOrderedPairs rs >= 1170`.
  3. **Universal Case-B Overlap-4 Graph Maximum-Degree Forcing (`Delta(G_4) >= 4`)**:
     - For `7:16,6:3,5:1` (`n_7 = 16`, total weight-7 ones `112`): proves `sumChoose2 rs >= 392` for any
       14 row sums summing to `>= 112`, forcing `e_4 >= 32` and `2 * e_4 >= 64 > 3 * 16` (`Delta(G_4) >= 4`).
     - For `7:15,6:5` (`n_7 = 15`, total weight-7 ones `105`): proves `sumChoose2 rs >= 343` for any
       14 row sums summing to `>= 105`, forcing `e_4 >= 28` and `2 * e_4 >= 56 > 3 * 15` (`Delta(G_4) >= 4`).
  4. **Exact `S_7`-Induced Column Automorphism Group Orders `(6, 24, 4)` (`rfl` finite kernel evaluation)**:
     - Checking each of the `4! = 24` column permutations against a structural depth-7 backtracking search over
       point bijections `p : {0..6} -> {0..6}` (using exact incidence pruning: `idx in B_q <-> p(idx) in B_{colPerm[q]}`),
       proves that `top0, top1, top2` have exact induced column automorphism group orders `6`, `24`, and `4`
       (`C_2 x C_2 = {[0,1,2,3], [1,0,2,3], [0,1,3,2], [1,0,3,2]}`), refuting the erroneous order-24 (`S_4`)
       assumption on `top2` and verifying `840 + 210 + 1260 = 2310`.
- **What this module does NOT prove inside Lean**:
  - Numerical replay of the domain-guarded 2-column Venn certificates, complete Case-A (`ov(7, 7) = 5`)
    projected-Venn Farkas elimination on both `n_8 = 0` profiles, and the 1-step `MASK_BOX_FARKAS` Case-B
    5-column orbit certificates (with surviving LP-feasible Case-B orbits recorded explicitly as open residuals) in
    `data/zar14x20_w135_n8_eq0_certificates_20261208.json` is verified externally by exact integer arithmetic
    in `tools/zar14x20_w135_n8_eq0_unconditional_closer_20261208.py`.

Pure-Init Lean 4 module: zero Mathlib imports, zero sorry, zero decide, zero native_decide, zero ASCII-36.
-/

namespace Zarankiewicz14x20W135N8Eq0Soundness

def choose2 (a : Nat) : Nat :=
  a * (a - 1) / 2

def choose3 (a : Nat) : Nat :=
  a * (a - 1) * (a - 2) / 6

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumChoose2 : List Nat -> Nat
  | [] => 0
  | x :: xs => choose2 x + sumChoose2 xs

def sumChoose3 : List Nat -> Nat
  | [] => 0
  | x :: xs => choose3 x + sumChoose3 xs

def sumOrderedPairs : List Nat -> Nat
  | [] => 0
  | x :: xs => x * (x - 1) + sumOrderedPairs xs

theorem three_mul_le_choose3_add_eight (a : Nat) :
    3 * a <= choose3 a + 8 := by
  unfold choose3
  match a with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | n + 6 =>
    have hs1 : n + 6 - 1 = n + 5 := by omega
    have hs2 : n + 6 - 2 = n + 4 := by omega
    rw [hs1, hs2]
    have hquad : 18 * (n + 6) <= (n + 6) * (n + 5) * (n + 4) := by
      have h20 : 18 <= (n + 5) * (n + 4) := by
        have : 5 * 4 <= (n + 5) * (n + 4) := Nat.mul_le_mul (by omega) (by omega)
        omega
      calc
        18 * (n + 6) = (n + 6) * 18 := Nat.mul_comm 18 (n + 6)
        _ <= (n + 6) * ((n + 5) * (n + 4)) := Nat.mul_le_mul_left (n + 6) h20
        _ = (n + 6) * (n + 5) * (n + 4) := (Nat.mul_assoc (n + 6) (n + 5) (n + 4)).symm
    omega

theorem le_choose3_add_two (a : Nat) :
    a <= choose3 a + 2 := by
  have h3 := three_mul_le_choose3_add_eight a
  match a with
  | 0 => unfold choose3; omega
  | 1 => unfold choose3; omega
  | 2 => unfold choose3; omega
  | 3 => unfold choose3; omega
  | n + 4 => omega

theorem three_mul_sum_le_sumChoose3_add_eight_len :
    ∀ (xs : List Nat), 3 * sumList xs <= sumChoose3 xs + 8 * xs.length
  | [] => by simp [sumList, sumChoose3]
  | x :: xs => by
      have hx := three_mul_le_choose3_add_eight x
      have ih := three_mul_sum_le_sumChoose3_add_eight_len xs
      simp only [sumList, sumChoose3, List.length_cons]
      omega

theorem sum_le_sumChoose3_add_two_len :
    ∀ (xs : List Nat), sumList xs <= sumChoose3 xs + 2 * xs.length
  | [] => by simp [sumList, sumChoose3]
  | x :: xs => by
      have hx := le_choose3_add_two x
      have ih := sum_le_sumChoose3_add_two_len xs
      simp only [sumList, sumChoose3, List.length_cons]
      omega

theorem kst_s_in_7_le_62 (xs : List Nat) (hlen : xs.length = 19) (htri : sumChoose3 xs <= 35) :
    sumList xs <= 62 := by
  have h := three_mul_sum_le_sumChoose3_add_eight_len xs
  rw [hlen] at h
  omega

theorem kst_s_out_7_le_74 (xs : List Nat) (hlen : xs.length = 19) (htri : sumChoose3 xs <= 70) :
    sumList xs <= 74 := by
  have h := three_mul_sum_le_sumChoose3_add_eight_len xs
  rw [hlen] at h
  omega

theorem kst_s_in_6_le_57 (xs : List Nat) (hlen : xs.length = 19) (htri : sumChoose3 xs <= 20) :
    sumList xs <= 57 := by
  have h := three_mul_sum_le_sumChoose3_add_eight_len xs
  rw [hlen] at h
  omega

theorem kst_s_in_5_le_48 (xs : List Nat) (hlen : xs.length = 19) (htri : sumChoose3 xs <= 10) :
    sumList xs <= 48 := by
  have h := sum_le_sumChoose3_add_two_len xs
  rw [hlen] at h
  omega

theorem tangent_9_10_ordered_pair (r : Nat) :
    18 * r <= r * (r - 1) + 90 := by
  by_cases h10 : r <= 10
  · match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => omega
    | n + 11 => omega
  · have hk : 10 <= r := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmul : (10 + d) * (9 + d) = 90 + 19 * d + d * d := by
      calc
        (10 + d) * (9 + d) = 10 * (9 + d) + d * (9 + d) := Nat.add_mul 10 d (9 + d)
        _ = (90 + 10 * d) + (d * 9 + d * d) := by rw [Nat.mul_add, Nat.mul_add]
        _ = 90 + 19 * d + d * d := by omega
    have hsub : 10 + d - 1 = 9 + d := by omega
    rw [hsub, hmul]
    omega

theorem sumOrderedPairs_tangent_9_10 :
    ∀ (rs : List Nat), 18 * sumList rs <= sumOrderedPairs rs + 90 * rs.length
  | [] => by simp [sumList, sumOrderedPairs]
  | r :: rs => by
      have hr := tangent_9_10_ordered_pair r
      have ih := sumOrderedPairs_tangent_9_10 rs
      simp only [sumList, sumOrderedPairs, List.length_cons]
      omega

theorem global_sin_lb_1170 (rs : List Nat) (hlen : rs.length = 14) (hw : 135 <= sumList rs) :
    1170 <= sumOrderedPairs rs := by
  have h := sumOrderedPairs_tangent_9_10 rs
  rw [hlen] at h
  omega

theorem tangent_7_8_choose2 (r : Nat) :
    7 * r <= choose2 r + 28 := by
  unfold choose2
  by_cases h8 : r <= 8
  · match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
    | n + 9 => omega
  · have hk : 8 <= r := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmul : (8 + d) * (7 + d) = 56 + 15 * d + d * d := by
      calc
        (8 + d) * (7 + d) = 8 * (7 + d) + d * (7 + d) := Nat.add_mul 8 d (7 + d)
        _ = (56 + 8 * d) + (d * 7 + d * d) := by rw [Nat.mul_add, Nat.mul_add]
        _ = 56 + 15 * d + d * d := by omega
    have hsub : 8 + d - 1 = 7 + d := by omega
    have heven : 2 * (28 + 7 * d) <= (8 + d) * (8 + d - 1) := by
      rw [hsub, hmul]
      omega
    omega

theorem sumChoose2_tangent_7_8 :
    ∀ (rs : List Nat), 7 * sumList rs <= sumChoose2 rs + 28 * rs.length
  | [] => by simp [sumList, sumChoose2]
  | r :: rs => by
      have hr := tangent_7_8_choose2 r
      have ih := sumChoose2_tangent_7_8 rs
      simp only [sumList, sumChoose2, List.length_cons]
      omega

theorem caseB_g4_max_deg_ge_4_profile_7_16
    (rs : List Nat) (e4 : Nat)
    (hlen : rs.length = 14)
    (hw7 : 112 <= sumList rs)
    (hov_ub : sumChoose2 rs <= 3 * 120 + e4) :
    32 <= e4 ∧ 3 * 16 < 2 * e4 := by
  have h := sumChoose2_tangent_7_8 rs
  rw [hlen] at h
  omega

theorem caseB_g4_max_deg_ge_4_profile_7_15
    (rs : List Nat) (e4 : Nat)
    (hlen : rs.length = 14)
    (hw7 : 105 <= sumList rs)
    (hov_ub : sumChoose2 rs <= 3 * 105 + e4) :
    28 <= e4 ∧ 3 * 15 < 2 * e4 := by
  have h := sumChoose2_tangent_7_8 rs
  rw [hlen] at h
  omega

def insertAll (x : Nat) : List Nat -> List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (fun zs => y :: zs)

def perms : List Nat -> List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def s4Perms : List (List Nat) := perms [0, 1, 2, 3]
def domain7 : List Nat := [0, 1, 2, 3, 4, 5, 6]

theorem s4_card_eq_24 : s4Perms.length = 24 := rfl

def blkMask (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

def top0 : List Nat := [blkMask 0 1 2, blkMask 0 3 4, blkMask 0 5 6, blkMask 1 3 5]
def top1 : List Nat := [blkMask 0 1 2, blkMask 0 3 4, blkMask 1 3 5, blkMask 2 4 5]
def top2 : List Nat := [blkMask 0 1 2, blkMask 0 3 4, blkMask 1 3 5, blkMask 2 4 6]

def getAt (xs : List Nat) (idx : Nat) : Nat :=
  match xs, idx with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getAt rest k

def existsS7WitnessFullPruned (b0 b1 b2 b3 : Nat) (t0 t1 t2 t3 : Nat) :
    List Nat -> Nat -> Bool
  | [], _ => true
  | idx :: restPts, usedMask =>
      let in0 := ((b0 >>> idx) &&& 1) == 1
      let in1 := ((b1 >>> idx) &&& 1) == 1
      let in2 := ((b2 >>> idx) &&& 1) == 1
      let in3 := ((b3 >>> idx) &&& 1) == 1
      domain7.any (fun img =>
        let bit := 1 <<< img
        if (usedMask &&& bit) != 0 then false
        else if (in0 != (((t0 >>> img) &&& 1) == 1)) then false
        else if (in1 != (((t1 >>> img) &&& 1) == 1)) then false
        else if (in2 != (((t2 >>> img) &&& 1) == 1)) then false
        else if (in3 != (((t3 >>> img) &&& 1) == 1)) then false
        else existsS7WitnessFullPruned b0 b1 b2 b3 t0 t1 t2 t3 restPts (usedMask ||| bit))

def isInducedColAut (blocks : List Nat) (colPerm : List Nat) : Bool :=
  let b0 := getAt blocks 0
  let b1 := getAt blocks 1
  let b2 := getAt blocks 2
  let b3 := getAt blocks 3
  let t0 := getAt blocks (getAt colPerm 0)
  let t1 := getAt blocks (getAt colPerm 1)
  let t2 := getAt blocks (getAt colPerm 2)
  let t3 := getAt blocks (getAt colPerm 3)
  existsS7WitnessFullPruned b0 b1 b2 b3 t0 t1 t2 t3 domain7 0

def inducedColAuts (blocks : List Nat) : List (List Nat) :=
  s4Perms.filter (isInducedColAut blocks)

theorem top0_col_aut_card_eq_6 : (inducedColAuts top0).length = 6 := rfl
theorem top1_col_aut_card_eq_24 : (inducedColAuts top1).length = 24 := rfl
theorem top2_col_aut_card_eq_4 : (inducedColAuts top2).length = 4 := rfl

theorem top2_col_auts_explicit :
    inducedColAuts top2 = [[0, 1, 2, 3], [1, 0, 2, 3], [0, 1, 3, 2], [1, 0, 3, 2]] := rfl

theorem partial_steiner_4block_orbit_partition :
    5040 / (inducedColAuts top0).length +
    5040 / (inducedColAuts top1).length +
    5040 / (inducedColAuts top2).length = 2310 := rfl

end Zarankiewicz14x20W135N8Eq0Soundness
