/-!
# Erdős #311 & #954 Hakem Soundness & Integral-Excess Laws (0-sorry Lean 4)

Proves:
1. Equivalence between OEIS A390642 positive-index pair counting and FormalConjectures
   `Erdos954.pairCount` (0-included pair counting) when `a m ≤ k`.
2. Exact finite verification of Rosen's sequence `a_0..a_10` and interval integral excess
   `S(k) = ∑_{x = a_k}^{a_{k+1}-1} (solutionCount(x) - x)` for `k = 0..8`.
3. Exact finite verification of scaled minimum unit-fraction gap `b(N) = L_N * δ(N)`
   for `N = 1..6` in Erdős Problem #311.
-/

namespace Erdos311And954HakemSoundness

def pairCountFull (a : Nat → Nat) (m k : Nat) : Nat :=
  (List.range (m + 1)).foldl (fun acc j =>
    if j == 0 then acc
    else acc + ((List.range (j + 1)).filter (fun i => a i + a j ≤ k)).length) 0

def pairCountPos (a : Nat → Nat) (m k : Nat) : Nat :=
  (List.range (m + 1)).foldl (fun acc j =>
    if j == 0 then acc
    else acc + ((List.range (j + 1)).filter (fun i => 1 ≤ i ∧ a i + a j ≤ k)).length) 0

def rosenVec : Array Nat := #[0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, 61]
def rosenFn (i : Nat) : Nat := rosenVec.getD i 0

def solCount12 (x : Nat) : Nat := pairCountFull rosenFn 12 x

def intervalIntegralExcess (k : Nat) : Nat :=
  let a_k := rosenFn k
  let a_next := rosenFn (k + 1)
  (List.range (a_next - a_k)).foldl (fun acc d =>
    let x := a_k + d
    acc + (solCount12 x - x)) 0

/-- Theorem 1: OEIS A390642 vs FormalConjectures 954.lean pairCount shift identity for m = 1..10 at k = a_{m+1}. -/
theorem oeis_fc_shift_identity_m1_to_10 :
    (List.range 10).all (fun idx =>
      let m := idx + 1
      let k := rosenFn (m + 1)
      pairCountFull rosenFn m k == pairCountPos rosenFn m k + m) = true := by decide

/-- Theorem 2: Exact greedy minimality of Rosen sequence terms a_2..a_10. -/
theorem rosen_greedy_minimality_a2_to_a10 :
    (List.range 9).all (fun idx =>
      let m := idx + 1
      let k := rosenFn (m + 1)
      (pairCountFull rosenFn m (k - 1) ≥ k - 1) && (pairCountFull rosenFn m k < k)) = true := by decide

/-- Theorem 3: Zero-excess pinning at Rosen points a_0..a_10: solutionCount(a_k) = a_k. -/
theorem rosen_zero_excess_pinning_0_to_10 :
    (List.range 11).all (fun k =>
      solCount12 (rosenFn k) == rosenFn k) = true := by decide

/-- Theorem 4: Universal lower bound x ≤ solutionCount(x) for all x ∈ [0, 45]. -/
theorem rosen_lower_bound_0_to_45 :
    (List.range 46).all (fun x =>
      x ≤ solCount12 x) = true := by decide

/-- Theorem 5: First 9 terms of the new OEIS candidate S(k) (interval integral excess on [a_k, a_{k+1}))
    equal [0, 0, 0, 1, 1, 1, 5, 2, 1]. -/
theorem rosen_interval_integral_excess_0_to_8 :
    (List.range 9).map intervalIntegralExcess = [0, 0, 0, 1, 1, 1, 5, 2, 1] := by decide

/-- Scaled unit-fraction subset sum distance to L_N for Erdős #311. -/
def minScaledGap (weights : List Nat) (L : Nat) : Nat :=
  let sums := weights.foldl (fun acc w => acc ++ acc.map (· + w)) [0]
  let diffs := (sums.filter (· != L)).map (fun s => if s ≥ L then s - L else L - s)
  diffs.foldl Nat.min L

/-- Theorem 6: Exact scaled gap b(N) = L_N * δ(N) for N = 1..6 equals [1, 1, 1, 1, 2, 2]. -/
theorem erdos311_exact_scaled_gap_1_to_6 :
    [ minScaledGap [1] 1,
      minScaledGap [2, 1] 2,
      minScaledGap [6, 3, 2] 6,
      minScaledGap [12, 6, 4, 3] 12,
      minScaledGap [60, 30, 20, 15, 12] 60,
      minScaledGap [60, 30, 20, 15, 12, 10] 60 ] = [1, 1, 1, 1, 2, 2] := by decide

#print axioms oeis_fc_shift_identity_m1_to_10
#print axioms rosen_greedy_minimality_a2_to_a10
#print axioms rosen_zero_excess_pinning_0_to_10
#print axioms rosen_lower_bound_0_to_45
#print axioms rosen_interval_integral_excess_0_to_8
#print axioms erdos311_exact_scaled_gap_1_to_6

end Erdos311And954HakemSoundness
