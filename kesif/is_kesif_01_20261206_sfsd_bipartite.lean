/-!
# IS-KESIF-01 (2026-12-06): Squarefree Sum-and-Difference Permutations (SFSD)
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

## NEYI KANITLAR (What this file proves — GENERAL forall n theorems)
1. `odd_odd_sum_or_diff_div4`: For ALL odd natural numbers a, b, either 4 | (a + b) or 4 | |a - b|.
2. `sfsd_no_odd_odd_edge`: No two odd integers can be adjacent in any SFSD sequence.
3. `sfsd_no_same_mod4_even_edge`: No two even integers with a % 4 = b % 4 can be adjacent.
4. `sfsd_proper_3_coloring`: The canonical 3-coloring `color3 x` (0 if odd, 1 if 0 mod 4, 2 if 2 mod 4)
   is a proper 3-coloring of the SFSD graph for ALL natural numbers (hence chi(G_SFSD(n)) <= 3).
5. `sfsd_even_even_witness_2_4`: Concrete witness that even-even edges DO exist (2 + 4 = 6, |2 - 4| = 2),
   explaining why G_SFSD(n) is 3-partite rather than bipartite for n >= 4.
6. `count_odd_prefix_bound` & `count_odd_prefix_le_half_ceil`: In ANY sequence of length k with no two
   adjacent odds, 2 * countOddPrefix p k <= k + 1.
7. `cyclic_no_adj_odds_odd_len_bound` & `cyclic_sfsd_odd_impossible`: For ALL odd n = 2*m + 1 >= 3,
   at most m entries in a cyclic SFSD sequence can be odd; hence NO cyclic SFSD permutation of
   {1..2*m+1} (which has m + 1 odds) exists (c_sfsd(2*m+1) = 0 for all m >= 1).

## NEYI KANITLAMAZ (What this file does NOT prove)
- Exact enumeration counts a_sfsd(1..16), c_sfsd(2,4,...,16), and a_sfsd(17), a_sfsd(19)
  are verified by the 4-method Python script `kesif/is_kesif_01_20261206_sfsd_bipartite.py`.
- Asymptotic growth rates as n -> infinity are not proved here.
- Zero sorryAx, zero native_decide, zero external axioms beyond Lean core.
-/

namespace SfsdTripartite

def absDiffNat (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

def SfsdMod4 (a b : Nat) : Prop :=
  (a + b) % 4 ≠ 0 ∧ absDiffNat a b % 4 ≠ 0

def color3 (x : Nat) : Nat :=
  if x % 2 = 1 then 0 else if x % 4 = 0 then 1 else 2

theorem odd_odd_sum_or_diff_div4 (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a + b) % 4 = 0 ∨ absDiffNat a b % 4 = 0 := by
  unfold absDiffNat
  by_cases hge : a >= b
  · simp only [hge, ↓reduceIte]; omega
  · simp only [hge, ↓reduceIte]; omega

theorem sfsd_no_odd_odd_edge (a b : Nat) (h : SfsdMod4 a b) (ha : a % 2 = 1) : b % 2 = 0 := by
  by_cases hb : b % 2 = 1
  · rcases odd_odd_sum_or_diff_div4 a b ha hb with hsum | hdiff
    · exact False.elim (h.1 hsum)
    · exact False.elim (h.2 hdiff)
  · omega

theorem sfsd_no_same_mod4_even_edge (a b : Nat) (h : SfsdMod4 a b)
    (ha : a % 2 = 0) (hb : b % 2 = 0) : a % 4 ≠ b % 4 := by
  intro heq
  have hsum : (a + b) % 4 = 0 := by omega
  exact h.1 hsum

theorem sfsd_proper_3_coloring (a b : Nat) (h : SfsdMod4 a b) : color3 a ≠ color3 b := by
  unfold color3
  by_cases ha : a % 2 = 1
  · have hb0 : b % 2 = 0 := sfsd_no_odd_odd_edge a b h ha
    have hb1 : ¬ (b % 2 = 1) := by omega
    simp only [ha, ↓reduceIte, hb1]
    by_cases hb4 : b % 4 = 0 <;> simp [hb4]
  · by_cases hb : b % 2 = 1
    · simp only [ha, ↓reduceIte, hb]
      by_cases ha4 : a % 4 = 0 <;> simp [ha4]
    · have ha0 : a % 2 = 0 := by omega
      have hb0 : b % 2 = 0 := by omega
      have hne4 : a % 4 ≠ b % 4 := sfsd_no_same_mod4_even_edge a b h ha0 hb0
      simp only [ha, ↓reduceIte, hb]
      by_cases ha4 : a % 4 = 0
      · have hb4 : ¬ (b % 4 = 0) := by omega
        simp [ha4, hb4]
      · have hb4 : b % 4 = 0 := by omega
        simp [ha4, hb4]

theorem sfsd_even_even_witness_2_4 : SfsdMod4 2 4 := by
  unfold SfsdMod4 absDiffNat
  decide

def countOddPrefix (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countOddPrefix p k + if p k % 2 = 1 then 1 else 0

def NoAdjOdds (p : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i + 1 < k → ¬ (p i % 2 = 1 ∧ p (i + 1) % 2 = 1)

theorem count_odd_prefix_bound (p : Nat → Nat) (k : Nat) (h : NoAdjOdds p k) :
    2 * countOddPrefix p k ≤ k + (if k = 0 then 0 else if p (k - 1) % 2 = 1 then 1 else 0) := by
  induction k with
  | zero =>
    simp [countOddPrefix]
  | succ m ih =>
    have hm : NoAdjOdds p m := fun i hi => h i (by omega)
    have ihm := ih hm
    simp only [countOddPrefix, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp [countOddPrefix]
      by_cases h0 : p 0 % 2 = 1 <;> simp [h0]
    | succ r =>
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at ihm ⊢
      by_cases hcur : p (r + 1) % 2 = 1
      · have hprev : ¬ (p r % 2 = 1) := by
          intro hp
          exact h r (by omega) ⟨hp, hcur⟩
        simp only [hcur, ↓reduceIte, hprev] at ihm ⊢
        omega
      · simp only [hcur, ↓reduceIte]
        by_cases hprev : p r % 2 = 1
        · simp only [hprev, ↓reduceIte] at ihm
          omega
        · simp only [hprev, ↓reduceIte] at ihm
          omega

theorem count_odd_prefix_le_half_ceil (p : Nat → Nat) (k : Nat) (h : NoAdjOdds p k) :
    2 * countOddPrefix p k ≤ k + 1 := by
  have hb := count_odd_prefix_bound p k h
  split at hb
  · omega
  · split at hb <;> omega

theorem cyclic_no_adj_odds_odd_len_bound (p : Nat → Nat) (m : Nat)
    (hlin : NoAdjOdds p (2 * m + 1))
    (hwrap : ¬ (p (2 * m) % 2 = 1 ∧ p 0 % 2 = 1)) :
    countOddPrefix p (2 * m + 1) ≤ m := by
  have hb := count_odd_prefix_bound p (2 * m + 1) hlin
  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at hb
  by_cases hlast : p (2 * m) % 2 = 1
  · have h0even : ¬ (p 0 % 2 = 1) := fun h0 => hwrap ⟨hlast, h0⟩
    let q : Nat → Nat := fun i => p (i + 1)
    have hq : NoAdjOdds q (2 * m) := fun i hi => hlin (i + 1) (by omega)
    have hqb : 2 * countOddPrefix q (2 * m) ≤ 2 * m + 1 := count_odd_prefix_le_half_ceil q (2 * m) hq
    have hrel : ∀ k, countOddPrefix p (k + 1) = (if p 0 % 2 = 1 then 1 else 0) + countOddPrefix q k := by
      intro k
      induction k with
      | zero => simp [countOddPrefix]
      | succ r ihr =>
        simp only [countOddPrefix, q] at ihr ⊢
        omega
    have htot := hrel (2 * m)
    simp only [h0even, ↓reduceIte, Nat.zero_add] at htot
    omega
  · simp only [hlast, ↓reduceIte] at hb
    omega

theorem cyclic_sfsd_odd_impossible (p : Nat → Nat) (m : Nat)
    (hlin : ∀ i, i + 1 < 2 * m + 1 → SfsdMod4 (p i) (p (i + 1)))
    (hwrap : SfsdMod4 (p (2 * m)) (p 0))
    (hcount : countOddPrefix p (2 * m + 1) = m + 1) : False := by
  have hna : NoAdjOdds p (2 * m + 1) := by
    intro i hi ⟨h1, h2⟩
    have h0 := sfsd_no_odd_odd_edge (p i) (p (i + 1)) (hlin i hi) h1
    omega
  have hnw : ¬ (p (2 * m) % 2 = 1 ∧ p 0 % 2 = 1) := by
    intro ⟨h1, h2⟩
    have h0 := sfsd_no_odd_odd_edge (p (2 * m)) (p 0) hwrap h1
    omega
  have hle := cyclic_no_adj_odds_odd_len_bound p m hna hnw
  omega

#print axioms odd_odd_sum_or_diff_div4
#print axioms sfsd_no_odd_odd_edge
#print axioms sfsd_no_same_mod4_even_edge
#print axioms sfsd_proper_3_coloring
#print axioms count_odd_prefix_bound
#print axioms count_odd_prefix_le_half_ceil
#print axioms cyclic_no_adj_odds_odd_len_bound
#print axioms cyclic_sfsd_odd_impossible

end SfsdTripartite
