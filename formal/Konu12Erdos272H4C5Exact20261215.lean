import Init

/-!
# Erdos Problem 272 — H4 Case III (c = 5, N = 33, z = 17) Exact 524/525 Witness & Zero-Private-Kill Theory

**Task:** `IS-E272-A` / `E272-H4-C5-WITNESS` / `E272-H4-C5-MAXSAT-EXACT`
**Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
**Date:** 2026-12-15 | **Toolchain:** Pure-Init Lean 4.36.0 (`0` Mathlib imports, `0` sorry, `0` native_decide, `0` axiom, `0` set_option)

## Explicit Scope Header
### What this module formally proves in the Lean 4.36.0 kernel:
1. **Universal Length-1/2 AP Intersection Lemma (`ap_of_sorted_len_one_or_two`, zero `decide`)**:
   Every strictly sorted natural-number list of length `1` or `2` is a valid non-empty arithmetic progression.
2. **Universal Zero-Private-Kill Optimality Laws (`minimal_maximizer_zero_private_kills` & `positive_private_kill_nonincreasing`, zero `decide`)**:
   For `f(Z) = |Z| - |kills(Z)|`, if `cardZ = cardZ' + 1` and `killsZ = killsZ' + privKills`, then strict optimality over
   the sub-clique `Z \ {S}` (`cardZ' + killsZ < cardZ + killsZ'`) forces `privKills = 0`.
3. **Universal Dyadic Partition & Zigzag Recurrence Identities (`h4_partition_binomial_identity`, `dyadic_zigzag_recurrence`, zero `decide`)**:
   Exact doubled binomial gap `(c + 1) * c` for any partition `N = 1 + c + q` and recurrence for `zz2(c)`.
4. **Concrete `N = 33, z = 17, C_abs = [9, 15, 18, 21, 33]` `524`-Member (`c5G524`) and `525`-Member (`c5F525`) Witness Verification**:
   - Structured 32-row table `c5YRows` (`max depth <= 32`, zero `maxRecDepth` override) with exact sum `482` (`486 - 4`),
     giving `27 + 482 + 15 = 524 = choose2 33 - 4` (`525 = choose2 33 - 3` with `c5Q`).
   - All `15` core sets in `c5Z15` (`12` pure APs including the `4` recovered `|S & C| = 1` 4-APs + `3` crooked zero-kill 4-sets)
     contain `17`, lie in `[1..33]`, intersect `c5Q` in a non-empty AP, satisfy pairwise non-empty AP intersection across all
     `105` pairs (`c5_z15_core_valid`), and satisfy the Zero-Private-Kill co-coverage certificate on all `4` killed triples
     `[[1,17,25], [13,17,19], [13,17,25], [16,17,19]]` (`c5_killed4_double_covered_in_z15`).
   - Every one of the `482` triples in `c5YRows` contains `17`, lies in `[1..33]`, intersects `c5Q` in a non-empty AP, and
     intersects every member of `c5Z15` in a non-empty AP (`c5_yrows_first16_valid`, `c5_yrows_rest16_valid`).

### What this module does NOT prove in Lean:
- The exhaustive enumeration of all `21,504` vertices of `V(S_{17, Q})` (`20,991 -> 42 -> 32 -> 24 -> 22` peeling fixed point
  and `99,712`-clique global upper-bound scan proving `max |G| <= 524`, plus the `78`-class alternative `|C| = 5` census)
  is machine-verified in `denetim/audit_e272_h4_c5_maxsat_n33_20261215.py` (`python3 -O`, `exit_code = 0`).
-/

namespace Konu12Erdos272H4C5Exact

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def zz2 (c : Nat) : Nat := c * (c - 1) + 8 - 4 * c

def rangeIcc (a b : Nat) : List Nat :=
  if b < a then [] else (List.range (b - a + 1)).map (fun k => a + k)

def natMember (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natMember x ys

def interSorted (xs ys : List Nat) : List Nat :=
  xs.filter (fun x => natMember x ys)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

def isSortedNatAP : List Nat → Bool
  | [] => false
  | [_] => true
  | [a, b] => a < b
  | a :: b :: c :: rest =>
      let d := b - a
      (0 < d) && go d (b :: c :: rest)
where
  go (d : Nat) : List Nat → Bool
    | x :: y :: zs => (x < y) && (y - x == d) && go d (y :: zs)
    | _ => true

def isAPTripleWithZ (a b z : Nat) : Bool :=
  if z < a then (b - a == a - z)
  else if b < z then (z - b == b - a)
  else (b - z == z - a)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def sumLengths : List (List (List Nat)) → Nat
  | [] => 0
  | r :: rs => r.length + sumLengths rs

-- ============================================================================
-- PART 1: Universal Structural & Submodular Peeling Theorems (Zero `decide`)
-- ============================================================================

theorem ap_of_sorted_len_one_or_two (l : List Nat)
    (hs : isStrictlySorted l = true) (h1 : 1 ≤ l.length) (h2 : l.length ≤ 2) :
    isSortedNatAP l = true := by
  cases l with
  | nil => simp at h1
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
        simp [isSortedNatAP, hs.1]
      | cons c cs =>
        simp at h2

theorem minimal_maximizer_zero_private_kills
    (cardZ cardZ' killsZ killsZ' privKills : Nat)
    (hCard : cardZ = cardZ' + 1)
    (hKills : killsZ = killsZ' + privKills)
    (hStrict : cardZ' + killsZ < cardZ + killsZ') :
    privKills = 0 := by
  omega

theorem positive_private_kill_nonincreasing
    (cardZ cardZ' killsZ killsZ' privKills : Nat)
    (hCard : cardZ = cardZ' + 1)
    (hKills : killsZ = killsZ' + privKills)
    (hPos : 1 ≤ privKills) :
    cardZ + killsZ' ≤ cardZ' + killsZ := by
  omega

theorem dyadic_zigzag_recurrence (c : Nat) (hc : 2 ≤ c) :
    zz2 (c + 1) = zz2 c + 2 * (c - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  unfold zz2
  have hsub1 : (2 + m) - 1 = m + 1 := by omega
  have hsub2 : (2 + m + 1) - 1 = m + 2 := by omega
  have hsub3 : (2 + m) - 2 = m := by omega
  have hcomm1 : 2 + m = m + 2 := by omega
  rw [hsub1, hsub2, hsub3, hcomm1]
  have hm1 : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hm2 : (m + 2 + 1) * (m + 2) = m * m + 5 * m + 6 := by
    have h3 : m + 2 + 1 = m + 3 := by omega
    rw [h3, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hsq : m ≤ m * m := by
    cases m with
    | zero => exact Nat.le_refl 0
    | succ k =>
      have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      calc k + 1 = (k + 1) * 1 := (Nat.mul_one (k + 1)).symm
        _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left (k + 1) h1
  rw [hm1, hm2]
  omega

theorem h4_partition_binomial_identity (c q : Nat) :
    let N := 1 + c + q
    (2 * q + q * (q - 1) + 2 * (q * c)) + (c + 1) * c = N * (N - 1) := by
  intro N
  have hN1 : N - 1 = c + q := by dsimp [N]; omega
  rw [hN1]
  have hq : q * (q - 1) + q = q * q := by
    cases q with
    | zero => rfl
    | succ k =>
      have hk : k + 1 - 1 = k := by omega
      rw [hk, Nat.mul_succ]
  have hexp : (1 + c + q) * (c + q) = (c + q) + (c * c + c * q) + (q * c + q * q) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
  have hcc : (c + 1) * c = c * c + c := by
    rw [Nat.add_mul, Nat.one_mul]
  have hcomm : c * q = q * c := Nat.mul_comm c q
  dsimp [N]
  rw [hexp, hcc, hcomm]
  omega

theorem c5_exact_arithmetic :
    choose2 33 = 528 ∧
    choose2 33 - 4 = 524 ∧
    choose2 33 - 3 = 525 ∧
    513 + 15 - 4 = 524 ∧
    choose2 525 = 137550 ∧
    zz2 5 / 2 = 4 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- PART 2: Concrete N = 33, z = 17, C_abs = [9, 15, 18, 21, 33] 524/525 Witness
-- ============================================================================

def c5N : Nat := 33
def c5Z : Nat := 17
def c5CAbs : List Nat := [9, 15, 18, 21, 33]
def c5Q : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]

def c5Z12AP : List (List Nat) :=
  [ [1, 9, 17, 25],
    [1, 9, 17, 25, 33],
    [9, 13, 17, 21],
    [9, 13, 17, 21, 25],
    [9, 17, 25, 33],
    [13, 15, 17, 19],
    [13, 15, 17, 19, 21],
    [13, 17, 21, 25],
    [15, 16, 17, 18],
    [15, 16, 17, 18, 19],
    [15, 17, 19, 21],
    [16, 17, 18, 19] ]

def c5Z3Crooked : List (List Nat) :=
  [ [9, 13, 15, 17],
    [17, 18, 19, 21],
    [17, 21, 25, 33] ]

def c5Z15 : List (List Nat) := c5Z3Crooked ++ c5Z12AP

def c5Killed4 : List (List Nat) :=
  [ [1, 17, 25],
    [13, 17, 19],
    [13, 17, 25],
    [16, 17, 19] ]

def c5Surv22 : List (List Nat) :=
  c5Z15 ++
  [ [1, 9, 17, 33],
    [13, 15, 17, 21],
    [9, 13, 15, 17, 21],
    [15, 17, 18, 19],
    [15, 17, 18, 19, 21],
    [9, 17, 21, 25],
    [9, 17, 21, 25, 33] ]

def c5X : List (List Nat) :=
  c5Q.map (fun q => insertSorted c5Z [q])

def buildC5YRows : List Nat → List (List (List Nat))
  | [] => []
  | a :: rest =>
      let aInQ := natMember a c5Q
      let row := rest.foldr (fun b acc =>
        if (!aInQ) && (!natMember b c5Q) then acc
        else if isAPTripleWithZ a b c5Z then insertSorted c5Z [a, b] :: acc
        else if c5Z15.any (fun zc => natMember a zc && natMember b zc) then acc
        else insertSorted c5Z [a, b] :: acc) []
      row :: buildC5YRows rest

def c5PtsNoZ : List Nat := (rangeIcc 1 c5N).filter (fun x => x != c5Z)

def c5YRows : List (List (List Nat)) := buildC5YRows c5PtsNoZ

-- ============================================================================
-- PART 3: Kernel-Checked Cardinalities, Co-Coverage & Pairwise AP Compatibility
-- ============================================================================

theorem c5_partition_counts :
    c5Q.length = 27 ∧
    c5X.length = 27 ∧
    sumLengths c5YRows = 482 ∧
    c5Z12AP.length = 12 ∧
    c5Z3Crooked.length = 3 ∧
    c5Z15.length = 15 ∧
    c5Killed4.length = 4 ∧
    c5Surv22.length = 22 ∧
    c5X.length + sumLengths c5YRows + c5Z15.length = 524 ∧
    1 + c5X.length + sumLengths c5YRows + c5Z15.length = 525 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c5_crooked_vs_ap_classification :
    c5Z3Crooked.all (fun s => !isSortedNatAP s) = true ∧
    c5Z12AP.all isSortedNatAP = true := by
  decide

def allPairsInterAP : List (List Nat) → Bool
  | [] => true
  | s :: rest => rest.all (fun t => isSortedNatAP (interSorted s t)) && allPairsInterAP rest

theorem c5_z15_core_valid :
    c5Z15.all (fun zc =>
      (4 <= zc.length) && isStrictlySorted zc &&
      zc.all (fun x => (1 <= x) && (x <= c5N)) &&
      natMember c5Z zc &&
      isSortedNatAP (interSorted zc c5Q)) = true ∧
    allPairsInterAP c5Z15 = true := by
  decide

theorem c5_killed4_double_covered_in_z15 :
    c5Killed4.all (fun kt =>
      (!isSortedNatAP kt) &&
      (2 <= (c5Z15.filter (fun zc => kt.all (fun v => natMember v zc))).length)) = true := by
  decide

theorem c5_surv22_pool_valid :
    c5Surv22.all (fun zc =>
      (4 <= zc.length) && isStrictlySorted zc &&
      zc.all (fun x => (1 <= x) && (x <= c5N)) &&
      natMember c5Z zc &&
      isSortedNatAP (interSorted zc c5Q)) = true := by
  decide

theorem c5_x_and_q_valid :
    isStrictlySorted c5Q = true ∧
    c5Q.all (fun v => (1 <= v) && (v <= c5N) && (v != c5Z) && !natMember v c5CAbs) = true ∧
    c5X.all (fun x =>
      (x.length == 2) && isStrictlySorted x &&
      x.all (fun v => (1 <= v) && (v <= c5N)) &&
      natMember c5Z x &&
      isSortedNatAP (interSorted x c5Q)) = true := by
  decide

theorem c5_yrows_first16_valid :
    (c5YRows.take 16).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= c5N)) &&
        natMember c5Z y &&
        isSortedNatAP (interSorted y c5Q) &&
        c5Z15.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem c5_yrows_rest16_valid :
    (c5YRows.drop 16).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= c5N)) &&
        natMember c5Z y &&
        isSortedNatAP (interSorted y c5Q) &&
        c5Z15.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

end Konu12Erdos272H4C5Exact
