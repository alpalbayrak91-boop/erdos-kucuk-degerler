namespace Erdos360_538_542

/-- Bitmask subset-sum check: returns true iff a non-empty subset of elements in `mask` (bit `k-1` represents `k` in `{1..n-1}`) sums to `n`. -/
def maskHasSubsetSum (n : Nat) (mask : Nat) : Bool :=
  let rec loop (i : Nat) (dp : Nat) : Bool :=
    match i with
    | 0 => ((dp >>> n) &&& 1) == 1
    | k + 1 =>
      let dp' := if ((mask >>> k) &&& 1) == 1 then dp ||| (dp <<< (k + 1)) else dp
      loop k dp'
  loop (n - 1) 1

/-- Number of admissible subset masks of `{1..n-1}` avoiding subset sum `n`. -/
def countAdmissibleSubsets360 (n : Nat) : Nat :=
  (List.range (2 ^ (n - 1))).countP (fun m => !(maskHasSubsetSum n m))

/-- Lowest set bit value of a positive natural number `rem`. -/
def lowestBit (n : Nat) (rem : Nat) : Nat :=
  let rec find (i : Nat) : Nat :=
    match i with
    | 0 => 0
    | k + 1 =>
      let bit := 1 <<< (n - 1 - (k + 1))
      if (rem &&& bit) != 0 then bit else find k
  find (n - 1)

/-- Count of set partitions of `{1..n-1}` into non-empty parts none of which has a subset summing to `n`. -/
def countPartitions360 (n : Nat) : Nat :=
  if n <= 1 then 1
  else
    let full := 2 ^ (n - 1) - 1
    let adm : List Nat := (List.range (full + 1)).filter (fun m => m > 0 && !(maskHasSubsetSum n m))
    let rec solve (fuel : Nat) (rem : Nat) : Nat :=
      match fuel with
      | 0 => 0
      | f + 1 =>
        if rem == 0 then 1
        else
          let low := lowestBit n rem
          let validSubs := adm.filter (fun s => (s &&& rem) == s && (s &&& low) != 0)
          validSubs.foldl (fun acc s => acc + solve f (rem ^^^ s)) 0
    solve n full

/-- Helper: prime test for small naturals. -/
def isSmallPrime (p : Nat) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23

/-- Two elements `a, b` conflict at `r = 1` in Erdos #538 iff `p * a = q * b` for distinct primes `p, q`. -/
def conflict538 (a b : Nat) : Bool :=
  if a == b || a == 0 || b == 0 then false
  else
    let g := Nat.gcd a b
    isSmallPrime (a / g) && isSmallPrime (b / g)

/-- Adjacency bitmask for element `i` (`1 <= i <= N`) in the Erdos #538 (`r=1`) conflict graph. -/
def conflictMask538 (N i : Nat) : Nat :=
  (List.range N).foldl (fun acc j =>
    if conflict538 i (j + 1) then acc ||| (1 <<< j) else acc) 0

/-- Recursive independent-set counter on `{1..N}` with conflict bitmasks `adj`. -/
def countIndep (N : Nat) (adj : Nat → Nat) : Nat :=
  let rec go (i : Nat) (allowed : Nat) : Nat :=
    match i with
    | 0 => 1
    | k + 1 =>
      let without_k := go k allowed
      if ((allowed >>> k) &&& 1) == 1 then
        without_k + go k (allowed &&& (2 ^ N - 1 - (adj (k + 1) &&& allowed)))
      else
        without_k
  go N (2 ^ N - 1)

def countAdmissible538R1 (N : Nat) : Nat :=
  countIndep N (conflictMask538 N)

/-- Adjacency bitmask for element `i` (`1 <= i <= n`) in the Erdos #542 `lcm(a,b) <= n` conflict graph. -/
def conflictMask542 (n i : Nat) : Nat :=
  (List.range n).foldl (fun acc j =>
    let b := j + 1
    if i != b && Nat.lcm i b <= n then acc ||| (1 <<< j) else acc) 0

def countLcmFree542 (n : Nat) : Nat :=
  countIndep n (conflictMask542 n)

theorem erdos360_partitions_n1_to_6 :
    [countPartitions360 1, countPartitions360 2, countPartitions360 3,
     countPartitions360 4, countPartitions360 5, countPartitions360 6] = [1, 1, 1, 3, 7, 25] := by
  decide

theorem erdos360_partitions_n7 : countPartitions360 7 = 82 := by
  decide

theorem erdos360_subsets_n1_to_8 :
    [countAdmissibleSubsets360 1, countAdmissibleSubsets360 2, countAdmissibleSubsets360 3,
     countAdmissibleSubsets360 4, countAdmissibleSubsets360 5, countAdmissibleSubsets360 6,
     countAdmissibleSubsets360 7, countAdmissibleSubsets360 8] = [1, 2, 3, 6, 9, 17, 26, 49] := by
  decide

theorem erdos538_r1_n1_to_8 :
    [countAdmissible538R1 1, countAdmissible538R1 2, countAdmissible538R1 3, countAdmissible538R1 4,
     countAdmissible538R1 5, countAdmissible538R1 6, countAdmissible538R1 7, countAdmissible538R1 8] =
    [2, 4, 6, 12, 16, 24, 30, 60] := by
  decide

theorem erdos538_r1_n9_to_12 :
    [countAdmissible538R1 9, countAdmissible538R1 10, countAdmissible538R1 11, countAdmissible538R1 12] =
    [100, 140, 168, 252] := by
  decide

theorem erdos542_lcmfree_n1_to_8 :
    [countLcmFree542 1, countLcmFree542 2, countLcmFree542 3, countLcmFree542 4,
     countLcmFree542 5, countLcmFree542 6, countLcmFree542 7, countLcmFree542 8] =
    [2, 3, 5, 7, 13, 15, 29, 41] := by
  decide

theorem erdos542_lcmfree_n9_to_12 :
    [countLcmFree542 9, countLcmFree542 10, countLcmFree542 11, countLcmFree542 12] =
    [69, 95, 189, 201] := by
  decide

end Erdos360_538_542
