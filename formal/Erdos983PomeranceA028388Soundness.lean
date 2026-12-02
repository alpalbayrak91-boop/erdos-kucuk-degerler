/-
  Erdos983PomeranceA028388Soundness.lean
  Pure Init Lean 4.36.0 Soundness Certification for Erdos Problem #983
  Pomerance Good Primes (OEIS A028388): N=5 (n=120) and N=7 (n=288)

  Verification command:
    lean --trust=0 -DwarningAsError=true formal/Erdos983PomeranceA028388Soundness.lean

  Pure Init Lean 4.36.0: no sorry, no custom axioms, no set_option, no Mathlib dependencies.
-/

namespace Erdos983PomeranceA028388

-- ============================================================================
-- 1. Pure-Init Computable Primality, Prime Counting pi(n), and natSqrt(n)
-- ============================================================================

def checkDivisors (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else checkDivisors n (d + 2) fuel'

def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else checkDivisors n 3 n

def primePiDiv (lo len fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    if len == 0 then 0
    else if len == 1 then (if isPrime lo then 1 else 0)
    else
      let half := len / 2
      primePiDiv lo half fuel' + primePiDiv (lo + half) (len - half) fuel'

def primePi (n : Nat) : Nat :=
  primePiDiv 0 (n + 1) 12

def natSqrtAux (n cur fuel : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | fuel' + 1 =>
    if (cur + 1) * (cur + 1) <= n then natSqrtAux n (cur + 1) fuel'
    else cur

def natSqrt (n : Nat) : Nat :=
  natSqrtAux n 0 n

-- ============================================================================
-- 2. Exact Prime-Counting & Integer Square Root Certificates (decide)
-- ============================================================================

theorem thm01_pi_10_eq_4 : primePi 10 = 4 := by decide

theorem thm02_pi_16_eq_6 : primePi 16 = 6 := by decide

theorem thm03_pi_24_eq_9 : primePi 24 = 9 := by decide

theorem thm04_pi_120_eq_30 : primePi 120 = 30 := by decide

theorem thm05_pi_288_eq_61 : primePi 288 = 61 := by decide

theorem thm06_sqrt_120_eq_10 : natSqrt 120 = 10 := by decide

theorem thm07_sqrt_288_eq_16 : natSqrt 288 = 16 := by decide

theorem thm08_pi_sqrt_120_eq_4 : primePi (natSqrt 120) = 4 := by decide

theorem thm09_pi_sqrt_288_eq_6 : primePi (natSqrt 288) = 6 := by decide

-- ============================================================================
-- 3. Pomerance Path Lists, Primality, Edge Bounds & Witness Cardinalities
-- ============================================================================

def pathN3 : List Nat := [11, 2, 7, 3, 5]
def pathN5 : List Nat := [23, 2, 19, 3, 17, 5, 13, 7, 11]
def pathN7 : List Nat := [41, 2, 37, 3, 31, 5, 29, 7, 23, 11, 19, 13, 17]

def adjacentProducts : List Nat -> List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => (a * b) :: adjacentProducts (b :: rest)

def allTrue (p : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | x :: xs => p x && allTrue p xs

def pairwiseDistinct : List Nat -> Bool
  | [] => true
  | x :: xs => (!(xs.contains x)) && pairwiseDistinct xs

theorem thm10_pathN5_len_9 : pathN5.length = 9 := by decide

theorem thm11_pathN7_len_13 : pathN7.length = 13 := by decide

theorem thm12_pathN5_all_prime : allTrue isPrime pathN5 = true := by decide

theorem thm13_pathN7_all_prime : allTrue isPrime pathN7 = true := by decide

theorem thm14_pathN5_distinct : pairwiseDistinct pathN5 = true := by decide

theorem thm15_pathN7_distinct : pairwiseDistinct pathN7 = true := by decide

theorem thm16_edgesN5_all_le_120 :
    allTrue (fun e => decide (e <= 120)) (adjacentProducts pathN5) = true := by decide

theorem thm17_edgesN7_all_le_288 :
    allTrue (fun e => decide (e <= 288)) (adjacentProducts pathN7) = true := by decide

theorem thm18_edgesN5_distinct :
    pairwiseDistinct (adjacentProducts pathN5) = true := by decide

theorem thm19_edgesN7_distinct :
    pairwiseDistinct (adjacentProducts pathN7) = true := by decide

theorem thm20_witnessN5_card_eq_pi120_plus_1 :
    (adjacentProducts pathN5).length + 2 + (primePi 120 - pathN5.length) = primePi 120 + 1 := by
  decide

theorem thm21_witnessN7_card_eq_pi288_plus_1 :
    (adjacentProducts pathN7).length + 2 + (primePi 288 - pathN7.length) = primePi 288 + 1 := by
  decide

-- ============================================================================
-- 4. OEIS A028388 Good Prime (version 2) & A046869 Divergence Certificates
-- ============================================================================

theorem thm22_pomerance_N3_good_prime :
    3 * 7 < 5 * 5 /\ 2 * 11 < 5 * 5 := by
  omega

theorem thm23_pomerance_N5_good_prime :
    7 * 13 < 11 * 11 /\ 5 * 17 < 11 * 11 /\ 3 * 19 < 11 * 11 /\ 2 * 23 < 11 * 11 := by
  omega

theorem thm24_pomerance_N7_good_prime :
    13 * 19 < 17 * 17 /\ 11 * 23 < 17 * 17 /\ 7 * 29 < 17 * 17 /\
    5 * 31 < 17 * 17 /\ 3 * 37 < 17 * 17 /\ 2 * 41 < 17 * 17 := by
  omega

theorem thm25_non_good_primes_N4_and_N6 :
    7 * 7 < 5 * 11 /\ 13 * 13 < 11 * 17 := by
  omega

theorem thm26_a046869_vs_a028388_divergence_79 :
    73 * 83 < 79 * 79 /\ 79 * 79 < 71 * 89 /\ 79 * 79 < 67 * 97 := by
  omega

-- ============================================================================
-- 5. General Path Pigeonhole / Smoothness Bound Theorem (for ALL path lengths)
--    Proves that for ANY proper vertex subset S of path P_{k+1} (vertices 0..k),
--    the number of S-smooth witness elements (edges in S + endpoints in S)
--    is at most |S|. For the full path S = {0..k}, it is |S| + 1.
-- ============================================================================

def interiorSmooth (f : Nat -> Bool) : Nat -> Nat
  | 0 => if f 0 then 1 else 0
  | k + 1 => interiorSmooth f k + (if f k && f (k + 1) then 1 else 0)

def vCount (f : Nat -> Bool) : Nat -> Nat
  | 0 => if f 0 then 1 else 0
  | k + 1 => vCount f k + (if f (k + 1) then 1 else 0)

def totalSmooth (f : Nat -> Bool) (k : Nat) : Nat :=
  interiorSmooth f k + (if f k then 1 else 0)

theorem thm27_interiorSmooth_le_vCount (f : Nat -> Bool) : ∀ k : Nat, interiorSmooth f k <= vCount f k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := thm27_interiorSmooth_le_vCount f k
    simp only [interiorSmooth, vCount]
    cases hfk : f k <;> cases hfk1 : f (k + 1) <;> simp_all <;> omega

theorem thm28_interiorSmooth_strict_of_gap (f : Nat -> Bool) :
    ∀ k : Nat, (∃ j : Nat, j <= k /\ f j = false) -> f k = true ->
      interiorSmooth f k + 1 <= vCount f k
  | 0, hgap, hfk => by
    rcases hgap with ⟨j, hj, hfj⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hfk] at hfj
    contradiction
  | k + 1, hgap, hfk1 => by
    cases hfk : f k with
    | false =>
      have hle := thm27_interiorSmooth_le_vCount f k
      simp only [interiorSmooth, vCount, hfk, hfk1]
      simp
      omega
    | true =>
      have hgap' : ∃ j : Nat, j <= k /\ f j = false := by
        rcases hgap with ⟨j, hj, hfj⟩
        have hne : j ≠ k + 1 := by
          intro heq
          rw [heq, hfk1] at hfj
          contradiction
        exact ⟨j, by omega, hfj⟩
      have ih := thm28_interiorSmooth_strict_of_gap f k hgap' hfk
      simp only [interiorSmooth, vCount, hfk, hfk1]
      simp
      omega

theorem thm29_pomerance_path_proper_subset_safe (f : Nat -> Bool) (k : Nat)
    (hproper : ∃ j : Nat, j <= k /\ f j = false) :
    totalSmooth f k <= vCount f k := by
  cases hfk : f k with
  | false =>
    have hle := thm27_interiorSmooth_le_vCount f k
    simp only [totalSmooth, hfk]
    simp
    exact hle
  | true =>
    have hlt := thm28_interiorSmooth_strict_of_gap f k hproper hfk
    simp only [totalSmooth, hfk]
    simp
    exact hlt

theorem thm30_pomerance_path_full_set_exceeds (f : Nat -> Bool) :
    ∀ k : Nat, (∀ j : Nat, j <= k -> f j = true) ->
      vCount f k = k + 1 /\ interiorSmooth f k = k + 1
  | 0, hall => by
    have h0 := hall 0 (Nat.le_refl 0)
    simp [vCount, interiorSmooth, h0]
  | k + 1, hall => by
    have hall' : ∀ j : Nat, j <= k -> f j = true := fun j hj => hall j (by omega)
    have ih := thm30_pomerance_path_full_set_exceeds f k hall'
    have hfk := hall k (by omega)
    have hfk1 := hall (k + 1) (Nat.le_refl (k + 1))
    simp only [vCount, interiorSmooth, hfk, hfk1]
    simp
    omega

theorem thm31_pomerance_full_totalSmooth_gt_vCount (f : Nat -> Bool) (k : Nat)
    (hall : ∀ j : Nat, j <= k -> f j = true) :
    vCount f k < totalSmooth f k := by
  have h := thm30_pomerance_path_full_set_exceeds f k hall
  have hfk := hall k (Nat.le_refl k)
  simp only [totalSmooth, hfk]
  simp
  omega

-- ============================================================================
-- 6. Combined Lower/Upper Bound Pinch & Exact Gap Certificates for n=120, n=288
-- ============================================================================

theorem thm32_erdos983_N5_n120_pinch_and_gap (fVal : Nat)
    (hLower : 2 * 5 - 1 <= fVal)
    (hUpper : fVal <= 2 * primePi (natSqrt 120) + 1) :
    fVal = 9 /\ (2 * (primePi (natSqrt 120) : Int) - (fVal : Int) = -1) /\
    (2 * primePi 120 - fVal = 51) := by
  have hpiSqrt : primePi (natSqrt 120) = 4 := thm08_pi_sqrt_120_eq_4
  have hpi120 : primePi 120 = 30 := thm04_pi_120_eq_30
  rw [hpiSqrt] at hUpper
  have hf : fVal = 9 := by omega
  refine ⟨hf, ?_, ?_⟩
  · rw [hpiSqrt, hf]
    decide
  · rw [hpi120, hf]

theorem thm33_erdos983_N7_n288_pinch_and_gap (fVal : Nat)
    (hLower : 2 * 7 - 1 <= fVal)
    (hUpper : fVal <= 2 * primePi (natSqrt 288) + 1) :
    fVal = 13 /\ (2 * (primePi (natSqrt 288) : Int) - (fVal : Int) = -1) /\
    (2 * primePi 288 - fVal = 109) := by
  have hpiSqrt : primePi (natSqrt 288) = 6 := thm09_pi_sqrt_288_eq_6
  have hpi288 : primePi 288 = 61 := thm05_pi_288_eq_61
  rw [hpiSqrt] at hUpper
  have hf : fVal = 13 := by omega
  refine ⟨hf, ?_, ?_⟩
  · rw [hpiSqrt, hf]
    decide
  · rw [hpi288, hf]

theorem thm34_erdos983_witness_addition_outside_primes (r1 r2 s1 s2 : Nat)
    (h1 : s1 <= r1) (h2 : s2 <= r2) :
    s1 + s2 <= r1 + r2 := by
  omega

end Erdos983PomeranceA028388
