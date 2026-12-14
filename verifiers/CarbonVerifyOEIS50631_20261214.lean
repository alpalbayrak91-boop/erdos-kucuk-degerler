/-
Carbon Independent Verification (COI=0) for OEIS-50631-1F9722-1 / IS-BLG-92A807BE
Sequence: a(n) = C(n, 3) - 3 * D(n, 4, 3)
  Minimum number of edge-disjoint copies of K_3^3 and K_4^3 partitioning K_n^3.
Reference: Bao & Ji (2015), Theorem 1.2 (exact values of D(n, 4, 3) = A001843(n)).
Pure-Init Lean 4 (no Mathlib, no sorry, no axiom, no native_decide).
Explicitly separates universal algebraic theorems from finite rfl/decide checks.
-/

namespace CarbonOEIS50631

def choose3 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) / 6

/-- Johnson upper bound inner factor floor((n-1)/3 * floor((n-2)/2)). -/
def johnsonInner (n : Nat) : Nat :=
  ((n - 1) * ((n - 2) / 2)) / 3

/-- Johnson upper bound U(n, 4, 3) = floor(n/4 * johnsonInner(n)). -/
def johnsonUB (n : Nat) : Nat :=
  if n < 4 then 0
  else (n * johnsonInner n) / 4

/-- Bao & Ji (2015, Thm 1.2) exact inner factor for D(n, 4, 3) = A001843(n). -/
def baoJiInner (n : Nat) : Nat :=
  if n % 6 = 0 then johnsonInner n - 1 else johnsonInner n

/-- Exact packing number D(n, 4, 3) = A001843(n) per Bao & Ji (2015, Thm 1.2). -/
def D43 (n : Nat) : Nat :=
  if n < 4 then 0
  else (n * baoJiInner n) / 4

/-- Target sequence a(n) = C(n, 3) - 3 * D(n, 4, 3). -/
def aSeq (n : Nat) : Nat :=
  choose3 n - 3 * D43 n

/-- Universal theorem: whenever 3 * D(n, 4, 3) <= C(n, 3), the partition identity holds. -/
theorem aSeq_add_three_D43 (n : Nat) (h : 3 * D43 n ≤ choose3 n) :
    aSeq n + 3 * D43 n = choose3 n := by
  unfold aSeq
  exact Nat.sub_add_cancel h

/-- Universal theorem: baoJiInner n <= johnsonInner n for all n : Nat. -/
theorem baoJiInner_le_johnsonInner (n : Nat) : baoJiInner n ≤ johnsonInner n := by
  unfold baoJiInner
  split
  · exact Nat.sub_le _ 1
  · exact Nat.le_refl _

/-- Universal theorem: D43 n <= johnsonUB n for all n : Nat. -/
theorem D43_le_johnsonUB (n : Nat) : D43 n ≤ johnsonUB n := by
  unfold D43 johnsonUB
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left n (baoJiInner_le_johnsonInner n))

/-- Universal theorem: for n < 4, D43 n = 0 and aSeq n = choose3 n. -/
theorem aSeq_lt_four (n : Nat) (h : n < 4) : aSeq n = choose3 n := by
  unfold aSeq D43
  simp [h]

/-- Universal theorem: if 4 * D43 n <= choose3 n then 3 * D43 n <= choose3 n. -/
theorem three_D43_le_of_four_D43_le (n : Nat) (h : 4 * D43 n ≤ choose3 n) :
    3 * D43 n ≤ choose3 n := by
  have h34 : 3 * D43 n ≤ 4 * D43 n := Nat.mul_le_mul_right (D43 n) (by decide : 3 ≤ 4)
  exact Nat.le_trans h34 h

/-- Finite verification (rfl): first 16 terms of OEIS-50631-1F9722-1 (n = 1..16). -/
theorem first_16_terms_rfl :
    [aSeq 1, aSeq 2, aSeq 3, aSeq 4, aSeq 5, aSeq 6, aSeq 7, aSeq 8,
     aSeq 9, aSeq 10, aSeq 11, aSeq 12, aSeq 13, aSeq 14, aSeq 15, aSeq 16]
    = [0, 0, 1, 1, 7, 11, 14, 14, 30, 30, 60, 67, 91, 91, 140, 140] := rfl

/-- Finite verification (rfl): extended terms n = 17..24. -/
theorem extended_17_24_rfl :
    [aSeq 17, aSeq 18, aSeq 19, aSeq 20, aSeq 21, aSeq 22, aSeq 23, aSeq 24]
    = [209, 222, 285, 285, 385, 385, 514, 530] := rfl

/-- Finite verification (rfl): first 16 values of D(n, 4, 3) = A001843(n). -/
theorem D43_first_16_rfl :
    [D43 1, D43 2, D43 3, D43 4, D43 5, D43 6, D43 7, D43 8,
     D43 9, D43 10, D43 11, D43 12, D43 13, D43 14, D43 15, D43 16]
    = [0, 0, 0, 1, 1, 3, 7, 14, 18, 30, 35, 51, 65, 91, 105, 140] := rfl

/-- Finite verification (decide): 4 * D43 n <= choose3 n for all n in 0..30. -/
theorem packing_bound_0_30_decide :
    (List.range 31).all (fun n => decide (4 * D43 n ≤ choose3 n)) = true := by
  decide

end CarbonOEIS50631
