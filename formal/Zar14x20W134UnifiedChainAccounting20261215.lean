/-
Zar14x20W134UnifiedChainAccounting20261215.lean
Task: ZAR14X20-ZINCIR-BIRLESTIR-01 (Package: FLEX-202612120344-BF07AB)
Pure-Init Lean 4.36.0 formalization (zero Mathlib imports, zero ASCII-36 bytes).

Part 1 (Universal Theorems - proved constructively / via omega, NOT decide):
  - int_weighted_sum_nonneg: non-negative linear combination of non-negative integers is >= 0
  - int_farkas_infeasibility_sound: universal integer Farkas infeasibility soundness
  - chain_reconciliation_disjoint_union: universal accounting conservation across Chain A and Chain B
  - subset_elimination_monotone: universal monotonicity when openA <= openB
  - two_column_overlap_pigeonhole: universal pigeonhole lower/upper bounds for 2-column overlap

Part 2 (Finite Arithmetic Accounting Checks - explicitly labeled `by decide`):
  - KST census sum = 1857
  - Chain B stepwise reduction 1857 -> 112 -> 109 -> 102 -> 81 -> 75 -> 72 -> 65 -> 60 -> 52 (1805 closed)
  - Diff-22 bucket & 177-certificate breakdown (20 from d88 + 2 from d79)
  - Unified Chain reconciliation: 1805 + 22 = 1827 closed, 30 open (n_8 <= 3)
  - Post-Dec-11 overlay accounting: 1827 + 7 = 1834 closed, 23 open (n_8 <= 3)
-/

namespace Zar14x20W134UnifiedChain20261215

/-- Exact integer dot product of two integer lists. -/
def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- All elements of an integer list are non-negative. -/
def AllNonneg : List Int -> Prop
  | [] => True
  | x :: xs => 0 <= x /\ AllNonneg xs

/-- Universal lemma: dot product of two non-negative integer lists is non-negative. -/
theorem dotInt_nonneg : ∀ (u v : List Int), AllNonneg u -> AllNonneg v -> 0 <= dotInt u v
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | a :: as, b :: bs, ⟨ha, has⟩, ⟨hb, hbs⟩ => by
    simp only [dotInt]
    have hmul : 0 <= a * b := Int.mul_nonneg ha hb
    have hrest : 0 <= dotInt as bs := dotInt_nonneg as bs has hbs
    omega

/--
Universal Integer Farkas Soundness (exact arithmetic):
If a non-negative primal assignment `x` satisfies `dotInt lhs x >= 0` (from non-negative
reduced costs `lhs`) AND `dotInt lhs x <= rhs` (from combining primal constraints with
non-negative dual multipliers), yet the certificate establishes `rhs < 0`, then no such
primal assignment can exist.
-/
theorem int_farkas_infeasibility_sound
    (lhs x : List Int) (rhs : Int)
    (hlhs : AllNonneg lhs)
    (hx : AllNonneg x)
    (hbound : dotInt lhs x <= rhs)
    (hneg : rhs < 0) : False := by
  have hge : 0 <= dotInt lhs x := dotInt_nonneg lhs x hlhs hx
  omega

/--
Universal Chain Reconciliation Conservation:
Given total universe size `total`, Chain B closed count `closedB`, Chain B open count `openB`,
verified difference count `diff`, and Chain A remaining count `openA`:
if `closedB + openB = total` and `openB = diff + openA`,
then `(closedB + diff) + openA = total`.
-/
theorem chain_reconciliation_disjoint_union
    (total closedB openB diff openA : Nat)
    (hB : closedB + openB = total)
    (hSplit : openB = diff + openA) :
    (closedB + diff) + openA = total := by
  omega

/--
Universal Subset Elimination Monotonicity:
If `openA <= openB` and `closedB + openB = total`, then defining `diff = openB - openA`
preserves total conservation and monotonically increases certified closures.
-/
theorem subset_elimination_monotone
    (total closedB openB openA : Nat)
    (hB : closedB + openB = total)
    (hSub : openA <= openB) :
    (closedB + (openB - openA)) + openA = total /\ closedB <= closedB + (openB - openA) := by
  omega

/--
Universal Two-Column Overlap Pigeonhole Bound:
In an `R`-row binary matrix, two columns of degrees `a` and `b` with intersection `ov`
where `ov <= a`, `ov <= b`, and the union size `a + b - ov <= R` satisfy
`a + b <= R + ov` and `ov <= min a b`.
-/
theorem two_column_overlap_pigeonhole
    (R a b ov : Nat)
    (h1 : ov <= a)
    (h2 : ov <= b)
    (hUnion : a + b - ov <= R) :
    a + b <= R + ov /\ ov <= min a b := by
  omega

/-- Concrete instantiation of universal conservation for (1857, 1805, 52, 22, 30). -/
theorem zar14x20_w134_unified_conservation :
    (1805 + 22) + 30 = 1857 := by
  exact chain_reconciliation_disjoint_union 1857 1805 52 22 30 (by omega) (by omega)

/-- Concrete instantiation of universal conservation for post-Dec-11 overlay (1857, 1827, 30, 7, 23). -/
theorem zar14x20_w134_post_dec11_conservation :
    (1827 + 7) + 23 = 1857 := by
  exact chain_reconciliation_disjoint_union 1857 1827 30 7 23 (by omega) (by omega)

-- =========================================================================
-- Finite Arithmetic Accounting Checks (explicitly proved via `by decide`)
-- =========================================================================

theorem kst_census_sum_1857_decide :
    3 + 119 + 500 + 822 + 300 + 38 + 28 + 21 + 15 + 11 = 1857 := by
  decide

theorem chain_b_stepwise_1805_decide :
    (1857 - 112 = 1745) /\
    (112 - 3 - 7 - 21 - 6 - 3 - 7 - 5 - 8 = 52) /\
    (1805 + 52 = 1857) := by
  decide

theorem open52_bucket_sum_decide :
    10 + 11 + 13 + 16 + 2 = 52 := by
  decide

theorem open79_n8_le_3_bucket_sum_decide :
    4 + 7 + 8 + 11 = 30 := by
  decide

theorem diff22_bucket_and_cert_sum_decide :
    (6 + 4 + 5 + 5 + 2 = 22) /\
    (20 + 2 = 22) /\
    (14 + 26 + 57 + 80 = 177) := by
  decide

theorem unified_chain_1827_plus_30_decide :
    (1805 + 22 = 1827) /\ (1827 + 30 = 1857) := by
  decide

theorem post_dec11_overlay_1834_plus_23_decide :
    (3 + 0 + 4 = 7) /\
    (5 + 2 + 0 = 7) /\
    (1827 + 7 = 1834) /\
    (1834 + 23 = 1857) /\
    (4 + 7 + 8 + 4 = 23) := by
  decide

end Zar14x20W134UnifiedChain20261215
