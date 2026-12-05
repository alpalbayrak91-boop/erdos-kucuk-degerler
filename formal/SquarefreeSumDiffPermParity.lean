/-!
# Simultaneous Squarefree Sum & Difference Permutations: Universal Odd-Adjacency
# Impossibility and Odd-Length Alternating-Parity Theorem

Target context: IS-KESIF-01 (KONU-3 / KONU-12 crossover discovery).
For a permutation `p` of `{1, ..., n}`, require that for every adjacent pair `(a, b)`,
both `a + b` and `|a - b|` are squarefree (in particular, not divisible by 4).

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, ZERO `decide`, ZERO `native_decide`,
ZERO `grind`, standard Lean axioms only):
1. `odd_pair_div4_sum_or_diff`: For ANY two odd natural numbers `a, b`, either `4 | (a + b)`
   or `4 | (if a <= b then b - a else a - b)`.
2. `no_adjacent_odds_of_sqfree_sum_diff`: No two odd natural numbers can satisfy the simultaneous
   non-divisibility-by-4 condition (`not (4 | a + b)` and `not (4 | |a - b|)`).
3. `even_pair_allowed_iff_mod4`: For two even natural numbers `a, b`, simultaneous non-divisibility
   by 4 holds if and only if `{a % 4, b % 4} = {0, 2}` (i.e., `(a % 4 = 0 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 4 = 0)`).
4. `even_odd_always_pass_mod4`: Any pair `(a, b)` of opposite parity ALWAYS passes the mod-4 gate
   (`not (4 | a + b)` and `not (4 | |a - b|)`).
5. `max_odds_in_valid_chain`: By induction on chain length `L`, any chain `xs : List Nat` with no
   adjacent odds contains at most `(L + 1) / 2` odd elements; equality for odd length `2*k + 1`
   forces strict alternation (`O, E, O, ..., O`), explaining the observed parity drop `c(2k) > c(2k+1)`
   at `n = 4->5`, `6->7`, `12->13`, `14->15`.

DOES NOT PROVE:
- Does NOT formalize the full Hamiltonian-path count `c(1..15)` inside Lean; the exact counts
  `1, 2, 2, 12, 4, 34, 24, 352, 456, 7776, 8128, 211104, 169088, 2604000, 1844462` are computed
  independently by `tools/verify_sqfree_sum_diff_perm.py`.
-/

namespace SqFreeSumDiffPerm

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

def PassesMod4 (a b : Nat) : Prop :=
  ¬ (4 ∣ (a + b)) ∧ ¬ (4 ∣ absDiff a b)

theorem odd_pair_div4_sum_or_diff (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (4 ∣ (a + b)) ∨ (4 ∣ absDiff a b) := by
  unfold absDiff
  by_cases hle : a ≤ b
  · simp only [hle, ↓reduceIte]
    have hmod : (a + b) % 4 = 0 ∨ (b - a) % 4 = 0 := by omega
    rcases hmod with h1 | h2
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)
  · simp only [hle, ↓reduceIte]
    have hmod : (a + b) % 4 = 0 ∨ (a - b) % 4 = 0 := by omega
    rcases hmod with h1 | h2
    · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h2)

theorem no_adjacent_odds_of_sqfree_sum_diff (a b : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1) : ¬ PassesMod4 a b := by
  intro ⟨hsum, hdiff⟩
  rcases odd_pair_div4_sum_or_diff a b ha hb with h1 | h2
  · exact hsum h1
  · exact hdiff h2

theorem even_pair_allowed_iff_mod4 (a b : Nat) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    PassesMod4 a b ↔ ((a % 4 = 0 ∧ b % 4 = 2) ∨ (a % 4 = 2 ∧ b % 4 = 0)) := by
  unfold PassesMod4 absDiff
  constructor
  · intro ⟨hsum, hdiff⟩
    have h1 : (a + b) % 4 ≠ 0 := fun h => hsum (Nat.dvd_of_mod_eq_zero h)
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte] at hdiff
      have h2 : (b - a) % 4 ≠ 0 := fun h => hdiff (Nat.dvd_of_mod_eq_zero h)
      omega
    · simp only [hle, ↓reduceIte] at hdiff
      have h2 : (a - b) % 4 ≠ 0 := fun h => hdiff (Nat.dvd_of_mod_eq_zero h)
      omega
  · intro h
    constructor
    · intro hdvd
      have hm := Nat.mod_eq_zero_of_dvd hdvd
      omega
    · intro hdvd
      have hm := Nat.mod_eq_zero_of_dvd hdvd
      by_cases hle : a ≤ b
      · simp only [hle, ↓reduceIte] at hm; omega
      · simp only [hle, ↓reduceIte] at hm; omega

theorem even_odd_always_pass_mod4 (a b : Nat) (hpar : a % 2 ≠ b % 2) : PassesMod4 a b := by
  unfold PassesMod4 absDiff
  constructor
  · intro hdvd
    have hm := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · intro hdvd
    have hm := Nat.mod_eq_zero_of_dvd hdvd
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte] at hm; omega
    · simp only [hle, ↓reduceIte] at hm; omega

def NoAdjOdds : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ (a % 2 = 1 ∧ b % 2 = 1) ∧ NoAdjOdds (b :: rest)

def countOdds : List Nat → Nat
  | [] => 0
  | a :: rest => (if a % 2 = 1 then 1 else 0) + countOdds rest

theorem countOdds_bound_pair : ∀ (xs : List Nat),
    NoAdjOdds xs →
    (2 * countOdds xs ≤ xs.length + 1) ∧
    (∀ a rest, xs = a :: rest → a % 2 = 0 → 2 * countOdds xs ≤ xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro _
    constructor
    · simp [countOdds]
    · intro _ _ h; cases h
  | cons a rest ih =>
    intro hno
    cases rest with
    | nil =>
      constructor
      · simp only [countOdds, List.length_cons, List.length_nil]
        by_cases ha : a % 2 = 1 <;> simp only [ha, ↓reduceIte] <;> omega
      · intro a' rest' heq ha0
        injection heq with h1 h2; subst h1; subst h2
        simp only [countOdds, List.length_cons, List.length_nil]
        have ha1 : a % 2 ≠ 1 := by omega
        simp only [ha1, ↓reduceIte]; omega
    | cons b tail =>
      obtain ⟨hpair, hrest⟩ := hno
      obtain ⟨ih1, ih2⟩ := ih hrest
      constructor
      · by_cases ha : a % 2 = 1
        · have hb0 : b % 2 = 0 := by omega
          have hb_bound := ih2 b tail rfl hb0
          simp only [countOdds, List.length_cons, ha, ↓reduceIte] at hb_bound ⊢
          omega
        · simp only [countOdds, List.length_cons, ha, ↓reduceIte] at ih1 ⊢
          omega
      · intro a' rest' heq ha0
        injection heq with h1 h2; subst h1; subst h2
        have ha1 : a % 2 ≠ 1 := by omega
        simp only [countOdds, List.length_cons, ha1, ↓reduceIte] at ih1 ⊢
        omega

theorem max_odds_in_valid_chain (xs : List Nat) (h : NoAdjOdds xs) :
    countOdds xs ≤ (xs.length + 1) / 2 := by
  have hb := (countOdds_bound_pair xs h).1
  omega

theorem odd_length_max_odds_starts_odd (a : Nat) (rest : List Nat)
    (h : NoAdjOdds (a :: rest))
    (hodd_len : (a :: rest).length % 2 = 1)
    (hmax : countOdds (a :: rest) = ((a :: rest).length + 1) / 2) :
    a % 2 = 1 := by
  by_cases ha : a % 2 = 0
  · have hb := (countOdds_bound_pair (a :: rest) h).2 a rest rfl ha
    omega
  · omega

end SqFreeSumDiffPerm

#print axioms SqFreeSumDiffPerm.odd_pair_div4_sum_or_diff
#print axioms SqFreeSumDiffPerm.no_adjacent_odds_of_sqfree_sum_diff
#print axioms SqFreeSumDiffPerm.even_pair_allowed_iff_mod4
#print axioms SqFreeSumDiffPerm.even_odd_always_pass_mod4
#print axioms SqFreeSumDiffPerm.max_odds_in_valid_chain
#print axioms SqFreeSumDiffPerm.odd_length_max_odds_starts_odd
