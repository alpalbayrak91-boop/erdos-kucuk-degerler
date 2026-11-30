/-!
# Erdos #126, #311, #392 Small-Value & Structural Soundness (Pure-Init Lean 4.36.0)

Proves:
1. Erdos #126: General parametric theorem that no 3 distinct natural numbers a < b < c
   can have all three pairwise sums a+b, a+c, b+c equal to powers of a single base p >= 2
   (hence f_126(n) >= 2 for all n >= 3), plus finite-witness smooth upper bounds for n=4,7,8.
2. Erdos #311: Scaled integer lower bound (nonzero |L - S| >= 1) and exact rational
   unit-fraction closeness witnesses for N = 7, 11, 14, 17.
3. Erdos #392: General parametric Cambie pairing theorem (product preservation,
   length = (m+1)/2, factor bound <= n^2) and general product upper bound (prod <= B^len),
   plus exact factorization witnesses for A(4..12).
-/

namespace Erdos126_311_392

/-! ## Part 1: Erdos #126 (Unconditional Lower Bound + Smooth Witnesses) -/

theorem pow_lt_pow_right_of_lt {p i j : Nat} (hp : 2 ≤ p) (hij : i < j) : p ^ i < p ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
    by_cases h : i = k
    · subst h
      rw [Nat.pow_succ]
      have : p ^ i * 1 < p ^ i * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      simpa using this
    · have hik : i < k := by omega
      have h1 : p ^ i < p ^ k := ih hik
      have h2 : p ^ k < p ^ (k + 1) := by
        rw [Nat.pow_succ]
        have : p ^ k * 1 < p ^ k * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        simpa using this
      omega

theorem pow_le_pow_right_of_le {p i j : Nat} (hp : 2 ≤ p) (hij : i ≤ j) : p ^ i ≤ p ^ j := by
  by_cases h : i = j
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (pow_lt_pow_right_of_lt hp (by omega))

/-- General parametric theorem (Erdos #126): for any base p >= 2 and any a < b < c in Nat,
    the three pairwise sums a+b, a+c, b+c cannot all be powers of p. -/
theorem erdos126_no_three_single_base_powers
    (a b c p i j k : Nat)
    (hab : a < b) (hbc : b < c) (hp : 2 ≤ p)
    (h1 : a + b = p ^ i) (h2 : a + c = p ^ j) (h3 : b + c = p ^ k) : False := by
  have hij_pow : p ^ i < p ^ j := by omega
  have hjk_pow : p ^ j < p ^ k := by omega
  have hij : i < j := by
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact hlt
    · have := pow_le_pow_right_of_le hp hge; omega
  have hjk : j < k := by
    rcases Nat.lt_or_ge j k with hlt | hge
    · exact hlt
    · have := pow_le_pow_right_of_le hp hge; omega
  have h_sum_lt : p ^ i + p ^ j < p ^ k := by
    have hlt1 : p ^ i + p ^ j < p ^ j + p ^ j := by omega
    have h2le : p ^ j + p ^ j ≤ p ^ (j + 1) := by
      rw [Nat.pow_succ]
      have : p ^ j * 2 ≤ p ^ j * p := Nat.mul_le_mul_left (p ^ j) hp
      omega
    have hle2 : p ^ (j + 1) ≤ p ^ k := pow_le_pow_right_of_le hp (by omega)
    omega
  omega

def stripPrime (x p : Nat) : Nat :=
  if p ≤ 1 then x else go x x
where
  go : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur => if cur % p = 0 then go fuel (cur / p) else cur

def isSmooth (primes : List Nat) (x : Nat) : Bool :=
  x > 0 && primes.foldl stripPrime x == 1

def allPairSumsSmooth (primes : List Nat) : List Nat → Bool
  | [] => true
  | a :: rest => rest.all (fun b => isSmooth primes (a + b)) && allPairSumsSmooth primes rest

/-- Finite witness check (decide): {1, 5, 7, 11} has all 6 pairwise sums {2,3}-smooth -> f_126(4) <= 2. -/
theorem erdos126_n4_witness_2primes : allPairSumsSmooth [2, 3] [1, 5, 7, 11] = true := by decide

/-- Finite witness check (decide): {0, 1, 3, 5, 9, 15, 27} has all 21 pairwise sums {2,3,5,7}-smooth -> f_126(7) <= 4. -/
theorem erdos126_n7_witness_4primes : allPairSumsSmooth [2, 3, 5, 7] [0, 1, 3, 5, 9, 15, 27] = true := by decide

/-- Finite witness check (decide): {0, 1, 2, 4, 6, 8, 10, 14} has all 28 pairwise sums {2,3,5,7,11}-smooth -> f_126(8) <= 5. -/
theorem erdos126_n8_witness_5primes : allPairSumsSmooth [2, 3, 5, 7, 11] [0, 1, 2, 4, 6, 8, 10, 14] = true := by decide

/-! ## Part 2: Erdos #311 (Scaled Integer Lower Bound + Exact Unit-Fraction Witnesses) -/

theorem erdos311_scaled_nonzero_ge_one (L S : Int) (hne : S ≠ L) : 1 ≤ Int.natAbs (L - S) := by
  omega

def scaledSum (L : Nat) (A : List Nat) : Nat :=
  A.foldl (fun acc k => acc + L / k) 0

theorem erdos311_n7_witness : Int.natAbs ((420 : Int) - scaledSum 420 [2, 5, 6, 7]) = 4 := by decide

theorem erdos311_n11_witness : Int.natAbs ((27720 : Int) - scaledSum 27720 [2, 6, 7, 10, 11]) = 12 := by decide

theorem erdos311_n14_witness : Int.natAbs ((360360 : Int) - scaledSum 360360 [2, 7, 9, 11, 12, 14]) = 130 := by decide

theorem erdos311_n17_witness : Int.natAbs ((12252240 : Int) - scaledSum 12252240 [2, 7, 12, 13, 14, 15, 17]) = 396 := by decide

/-! ## Part 3: Erdos #392 (General Cambie Pairing Theorem + General Product Bound) -/

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def pairProd : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a * b) :: pairProd rest

theorem listProd_pairProd (xs : List Nat) : listProd (pairProd xs) = listProd xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [pairProd, listProd]
    rw [listProd_pairProd rest, Nat.mul_assoc]

theorem length_pairProd (xs : List Nat) : (pairProd xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => rfl
  | [a] => simp [pairProd]
  | a :: b :: rest =>
    simp only [pairProd, List.length_cons]
    rw [length_pairProd rest]
    omega

theorem pairProd_bound (n : Nat) (hn : 1 ≤ n) (xs : List Nat)
    (hxs : ∀ x, x ∈ xs → x ≤ n) : ∀ y, y ∈ pairProd xs → y ≤ n * n := by
  match xs with
  | [] => intro y hy; cases hy
  | [a] =>
    intro y hy
    simp only [pairProd, List.mem_singleton] at hy
    subst hy
    have hy_le : y ≤ n := hxs y (by simp)
    have h1 : n * 1 ≤ n * n := Nat.mul_le_mul_left n hn
    omega
  | a :: b :: rest =>
    intro y hy
    simp only [pairProd, List.mem_cons] at hy
    cases hy with
    | inl h =>
      subst h
      have ha : a ≤ n := hxs a (by simp)
      have hb : b ≤ n := hxs b (by simp)
      exact Nat.mul_le_mul ha hb
    | inr h =>
      exact pairProd_bound n hn rest (fun x hx => hxs x (by simp [hx])) y h

theorem listProd_le_pow_length (B : Nat) (xs : List Nat) (h : ∀ x, x ∈ xs → x ≤ B) :
    listProd xs ≤ B ^ xs.length := by
  induction xs with
  | nil => simp [listProd]
  | cons a rest ih =>
    simp only [listProd, List.length_cons, Nat.pow_succ]
    have ha : a ≤ B := h a (by simp)
    have hr : listProd rest ≤ B ^ rest.length := ih (fun x hx => h x (by simp [hx]))
    have hmul : a * listProd rest ≤ B * B ^ rest.length := Nat.mul_le_mul ha hr
    have : B * B ^ rest.length = B ^ rest.length * B := Nat.mul_comm _ _
    omega

theorem erdos392_witnesses :
    listProd [2, 12] = 24 ∧
    listProd [8, 15] = 120 ∧
    listProd [24, 30] = 720 ∧
    listProd [4, 35, 36] = 5040 ∧
    listProd [32, 35, 36] = 40320 ∧
    listProd [64, 70, 81] = 362880 ∧
    listProd [8, 70, 72, 90] = 3628800 ∧
    listProd [64, 75, 77, 108] = 39916800 ∧
    listProd [8, 75, 77, 81, 128] = 479001600 := by decide

#print axioms erdos126_no_three_single_base_powers
#print axioms erdos311_scaled_nonzero_ge_one
#print axioms listProd_pairProd
#print axioms length_pairProd
#print axioms pairProd_bound
#print axioms listProd_le_pow_length

end Erdos126_311_392
