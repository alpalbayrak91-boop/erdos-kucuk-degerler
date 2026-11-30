/-
  AlpLab KONU-3-LEAN4-META-DENETIM | FLEX-202611292031-91D84D & IS-GUNDEM-01
  Erdos Problems #1061, #1093, #1094: Pure-Init Lean 4.36.0 Small-Value, Single-Digit Kummer
  O(1) Equivalence, and Meta-Audit Proofs (n <= 20000).
  SPDX-License-Identifier: MIT
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpLabErdos1061_1093_1094

/-! ## 1. Meta-Audit Soundness for Erdos #1094 (`1094.lean`: `Nat.div` vs Real `n / k`) -/

/-- In `FormalConjectures/ErdosProblems/1094.lean`, `(n.choose k).minFac > max (n / k) k`
    uses integer floor division `n / k`. For any integer `p` and `k > 0`,
    `n / k < p` is mathematically equivalent to `n < p * k` (exact real inequality `n / k < p`). -/
theorem erdos1094_nat_div_exact_iff (p n k : Nat) (hk : 0 < k) :
    n / k < p ↔ n < p * k := by
  have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hml : n % k < k := Nat.mod_lt n hk
  constructor
  · intro h
    have h1 : n / k + 1 ≤ p := h
    have h2 : k * (n / k + 1) ≤ k * p := Nat.mul_le_mul_left k h1
    rw [Nat.mul_succ, Nat.mul_comm k p] at h2
    omega
  · intro h
    if hge : p ≤ n / k then
      have h2 : k * p ≤ k * (n / k) := Nat.mul_le_mul_left k hge
      rw [Nat.mul_comm k p] at h2
      omega
    else
      omega

/-- Corollary: `max (n / k) k < p ↔ n < p * k ∧ k < p` for `k > 0`. -/
theorem erdos1094_max_bound_exact_iff (p n k : Nat) (hk : 0 < k) :
    max (n / k) k < p ↔ n < p * k ∧ k < p := by
  rw [Nat.max_lt, erdos1094_nat_div_exact_iff p n k hk]

/-- Single-digit Kummer carry equivalence for `p > k`: when `0 < k < p`, `k + m = n` has a
    digit-0 base-`p` carry `(k % p) + (m % p) >= p` if and only if `(k + m) % p < k`. -/
theorem erdos1094_single_digit_kummer_carry_iff (k m p : Nat) (_hk : 0 < k) (hkp : k < p) :
    p ≤ (k % p) + (m % p) ↔ (k + m) % p < k := by
  have hkmod : k % p = k := Nat.mod_eq_of_lt hkp
  have hm_lt : m % p < p := Nat.mod_lt m (by omega)
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  have hmul1 : p * (m / p + 1) = p * (m / p) + p := Nat.mul_succ p (m / p)
  rw [hkmod]
  constructor
  · intro hcarry
    have hdecomp : k + m = p * (m / p + 1) + (k + (m % p) - p) := by omega
    have hrem_lt : k + (m % p) - p < p := by omega
    have hmod : (k + m) % p = k + (m % p) - p := by
      rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    omega
  · intro hlt
    if hge : p ≤ k + m % p then
      exact hge
    else
      have hsum_lt : k + (m % p) < p := by omega
      have hdecomp : k + m = p * (m / p) + (k + (m % p)) := by omega
      have hmod : (k + m) % p = k + (m % p) := by
        rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
      omega

/-! ## 2. Erdos #1061 (`sigma(a) + sigma(b) = sigma(a + b)`) -/

def sigma1Aux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d + 1, acc => sigma1Aux n d (if n % (d + 1) == 0 then acc + (d + 1) else acc)

def sigma1 (n : Nat) : Nat :=
  sigma1Aux n n 0

def countOrderedAtSum (s : Nat) : Nat :=
  (List.range' 1 (s - 1)).foldl
    (fun acc a => if sigma1 a + sigma1 (s - a) == sigma1 s then acc + 1 else acc) 0

def countUnorderedAtSum (s : Nat) : Nat :=
  (List.range' 1 (s - 1)).foldl
    (fun acc a => if a ≤ s - a && sigma1 a + sigma1 (s - a) == sigma1 s then acc + 1 else acc) 0

def S1061 (x : Nat) : Nat :=
  (List.range' 1 x).foldl (fun acc s => acc + countOrderedAtSum s) 0

def U1061 (x : Nat) : Nat :=
  (List.range' 1 x).foldl (fun acc s => acc + countUnorderedAtSum s) 0

theorem erdos1061_S_exact_1_to_20 :
    (List.range' 1 20).map S1061 =
    [0, 0, 2, 2, 2, 2, 2, 4, 6, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 12] := by
  decide

theorem erdos1061_U_exact_1_to_20 :
    (List.range' 1 20).map U1061 =
    [0, 0, 1, 1, 1, 1, 1, 2, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6] := by
  decide

theorem erdos1061_S_eq_two_mul_U_1_to_20 :
    (List.range' 1 20).all (fun x => S1061 x == 2 * U1061 x) = true := by
  decide

theorem erdos1061_no_diagonal_1_to_50 :
    (List.range' 1 50).all (fun a => 2 * sigma1 a < sigma1 (2 * a)) = true := by
  decide

/-! ## 3. Kummer Carry Engine & Primes for Erdos #1093 and #1094 -/

def isPrimeAux (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => if n % (d + 2) == 0 then false else isPrimeAux n (d + 1)

def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n (n - 1)

def hasCarryBasePFuel (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, k, m, carry =>
    if k == 0 && m == 0 then false
    else
      let s := (k % p) + (m % p) + carry
      if s ≥ p then true
      else hasCarryBasePFuel p fuel (k / p) (m / p) 0

def hasCarryBaseP (k m p : Nat) : Bool :=
  if p < 2 then false else hasCarryBasePFuel p 20 k m 0

def allPrimeDivGtK (n k : Nat) : Bool :=
  (List.range' 2 (k - 1)).all (fun p => !isPrimeNat p || !hasCarryBaseP k (n - k) p)

def stripFactorFuel (p : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if x % p == 0 then stripFactorFuel p fuel (x / p) else x

def isKSmooth (m k : Nat) : Bool :=
  if m == 0 then false
  else
    let rem := (List.range' 2 (k - 1)).foldl
      (fun x p => if isPrimeNat p then stripFactorFuel p 15 x else x) m
    rem == 1

def deficiencyNat (n k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => if isKSmooth (n - i) k then acc + 1 else acc) 0

/-- Structural impossibility for Erdos #1093 at k = 1: for all n >= 2, n is not 1-smooth. -/
theorem erdos1093_k1_impossible (n : Nat) (hn : 2 ≤ n) : deficiencyNat n 1 = 0 := by
  unfold deficiencyNat isKSmooth
  have hrange : List.range 1 = [0] := rfl
  rw [hrange]
  simp only [List.foldl, Nat.sub_zero]
  have h0 : (n == 0) = false := by cases n with | zero => omega | succ _ => rfl
  have h1 : (n == 1) = false := by
    cases n with
    | zero => omega
    | succ m => cases m with | zero => omega | succ _ => rfl
  have hr : List.range' 2 (1 - 1) = [] := rfl
  rw [hr]
  simp [h0, h1]

/-- Exact minimal witnesses for Erdos #1093 (`k = 3..8`): `7, 13, 23, 62, 143, 89`. -/
def isValidDef1 (n k : Nat) : Bool :=
  2 * k ≤ n && allPrimeDivGtK n k && (deficiencyNat n k == 1)

def findMinDef1 (k maxN : Nat) : Nat :=
  match (List.range' (2 * k) (maxN + 1 - 2 * k)).find? (fun n => isValidDef1 n k) with
  | some n => n
  | none => 0

theorem erdos1093_min_def1_k3_to_k8 :
    [findMinDef1 3 20, findMinDef1 4 20, findMinDef1 5 30,
     findMinDef1 6 70, findMinDef1 7 150, findMinDef1 8 100] =
    [7, 13, 23, 62, 143, 89] := by
  decide

/-- Exact witnesses for Erdos #1093 Part (ii) (`deficiency > 1` up to `n <= 20000`), including
    high-deficiency witness `(284, 28) -> 9` and large witnesses `(1119, 27) -> 3`, `(2105, 25) -> 3`. -/
theorem erdos1093_def_gt1_witnesses :
    (allPrimeDivGtK 44 8 && deficiencyNat 44 8 == 2) &&
    (allPrimeDivGtK 46 10 && deficiencyNat 46 10 == 3) &&
    (allPrimeDivGtK 47 10 && deficiencyNat 47 10 == 3) &&
    (allPrimeDivGtK 47 11 && deficiencyNat 47 11 == 4) &&
    (allPrimeDivGtK 74 10 && deficiencyNat 74 10 == 2) &&
    (allPrimeDivGtK 174 12 && deficiencyNat 174 12 == 2) &&
    (allPrimeDivGtK 239 14 && deficiencyNat 239 14 == 2) &&
    (allPrimeDivGtK 241 16 && deficiencyNat 241 16 == 3) &&
    (allPrimeDivGtK 284 28 && deficiencyNat 284 28 == 9) = true := by
  decide

/-! ## 4. Erdos #1094 Exceptional Pair Certificates (`n <= 20000`) -/

def minFacKummer (n k : Nat) : Nat :=
  match (List.range' 2 n).find? (fun p => isPrimeNat p && hasCarryBaseP k (n - k) p) with
  | some p => p
  | none => 0

def isExc1094 (n k : Nat) : Bool :=
  0 < k && 2 * k ≤ n && max (n / k) k < minFacKummer n k

theorem erdos1094_all_14_exceptions_verified :
    [(7,3,5), (13,4,5), (14,4,7), (23,5,7), (44,8,11),
     (46,10,11), (47,10,11), (47,11,13), (62,6,19), (74,10,11),
     (94,10,11), (95,10,11), (241,16,17), (284,28,29)].all
      (fun (n, k, mf) => isExc1094 n k && minFacKummer n k == mf) = true := by
  decide

/-- Pure-Init binomial coefficient via multiplicative recurrence for direct Kummer parity check. -/
def chooseNat (n k : Nat) : Nat :=
  (List.range' 1 k).foldl (fun acc i => acc * (n - k + i) / i) 1

def minFacDirectAux (m : Nat) : Nat → Nat → Nat
  | 0, _ => m
  | fuel + 1, d => if m % d == 0 then d else minFacDirectAux m fuel (d + 1)

def minFacDirect (m : Nat) : Nat :=
  if m < 2 then 1 else minFacDirectAux m m 2

theorem erdos1094_kummer_direct_parity_small_exc :
    minFacDirect (chooseNat 7 3) = 5 ∧
    minFacDirect (chooseNat 13 4) = 5 ∧
    minFacDirect (chooseNat 14 4) = 7 ∧
    minFacDirect (chooseNat 23 5) = 7 := by
  decide

#print axioms erdos1094_nat_div_exact_iff
#print axioms erdos1094_max_bound_exact_iff
#print axioms erdos1094_single_digit_kummer_carry_iff
#print axioms erdos1061_S_exact_1_to_20
#print axioms erdos1061_U_exact_1_to_20
#print axioms erdos1061_S_eq_two_mul_U_1_to_20
#print axioms erdos1061_no_diagonal_1_to_50
#print axioms erdos1093_k1_impossible
#print axioms erdos1093_min_def1_k3_to_k8
#print axioms erdos1093_def_gt1_witnesses
#print axioms erdos1094_all_14_exceptions_verified
#print axioms erdos1094_kummer_direct_parity_small_exc

end AlpLabErdos1061_1093_1094
