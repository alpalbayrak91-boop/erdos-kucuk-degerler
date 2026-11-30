/-!
# Erdos Problem #52 (n = 1..26): 512-Bit Truncation Root-Cause & Conservation Proof

Pure-Init Lean 4.36.0 formalization for `IS-OEIS-52-N23-UZLASI` (`0` external imports,
`0` axioms across all 12 declarations: zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `sorryAx`).

## Structure of Declarations (Explicit Honesty Classification)
1. **Universal (`forall`) Structural Theorems (No `decide`)**:
   - `lt_of_diff` & `le_of_diff`: Constructive witness-based inequalities on `Nat`.
   - `non_apex_product_lt_512_right` / `non_apex_product_lt_512_left`: Universally proves that
     for all `a b : Nat`, if `a <= 23` and `b <= 22` (or symmetrically `a <= 22` and `b <= 23`),
     then `a * b < 8 * 64` (`512` bits, fitting strictly inside `uint64_t prod_mask[8]`).
   - `not_fits_8_words_of_ge_512`: Universally proves that any product `p >= 8 * 64` cannot fit
     inside an 8-word (`512`-bit) bitset (`¬ (p < 8 * 64)`).
   - `unit_loss_partition_conservation`: Universally proves that for ANY prefix counts
     `(gt_prev, eq_prev, lt_prev)` and ANY non-singleton `max(A) = 23` bucket decomposition
     `(gt_stay, c_plus1, c_zero, lt_true)`, losing 1 product element shifts `c_plus1` from `gt`
     to `eq` and `c_zero` from `eq` to `lt` while **identically preserving total sum**
     `gt_trunc + eq_trunc + lt_trunc = gt_true + eq_true + lt_true` (explaining why Carbon's
     `pg + eq + sg == 2^n - 1` check silently passed without firing).
   - `unit_loss_gt_deficit`, `unit_loss_lt_excess`, `unit_loss_eq_balance`: Universal exact
     transfer equations across all `Nat` parameters.
2. **Finite Numerical Witness Checks (`rfl` / `lt_of_diff rfl`, explicitly labeled as finite checks)**:
   - `apex_23_sq_word8_bit17_finite`: Verifies `23 * 23 = 8 * 64 + 17`, `17 < 64`, and
     `¬ (23 * 23 < 8 * 64)`.
   - `n23_reconciliation_finite_witness`: Verifies exact Carbon vs Neon reconciliation
     `(8361038, 23801, 3768)` vs `(8348351, 30817, 9439)` from `(c_plus1 = 12687, c_zero = 5671)`.
   - `n23_to_n26_partition_sums_finite`: Verifies `(gt + eq + lt) + 1 = 2^n` for `n = 23..26`.
-/

namespace Erdos52Reconciliation

/-- Constructive strict inequality witness on `Nat` without `propext` or `omega`. -/
theorem lt_of_diff {a b : Nat} (h : (a + 1) + (b - (a + 1)) = b) : a < b :=
  h ▸ Nat.le_add_right (a + 1) (b - (a + 1))

/-- Constructive non-strict inequality witness on `Nat` without `propext` or `omega`. -/
theorem le_of_diff {a b : Nat} (h : a + (b - a) = b) : a <= b :=
  h ▸ Nat.le_add_right a (b - a)

/-- Predicate expressing that bit index `p` fits inside `w` 64-bit words (`uint64_t[w]`). -/
def fitsInWords (w p : Nat) : Prop := p < w * 64

/-- Universal bound: if `a <= 23` and `b <= 22`, then `a * b <= 506`. -/
theorem mul_le_506_right (a b : Nat) (ha : a <= 23) (hb : b <= 22) : a * b <= 506 :=
  have h1 : a * b <= 23 * 22 := Nat.mul_le_mul ha hb
  have h2 : 23 * 22 = 506 := rfl
  h2 ▸ h1

/-- Universal bound: if `a <= 23` and `b <= 22`, then `fitsInWords 8 (a * b)` (`a * b < 512`). -/
theorem non_apex_product_lt_512_right (a b : Nat) (ha : a <= 23) (hb : b <= 22) :
    fitsInWords 8 (a * b) :=
  have hle : a * b <= 506 := mul_le_506_right a b ha hb
  have hlt : 506 < 8 * 64 := lt_of_diff rfl
  Nat.lt_of_le_of_lt hle hlt

/-- Symmetric universal bound: if `a <= 22` and `b <= 23`, then `fitsInWords 8 (a * b)`. -/
theorem non_apex_product_lt_512_left (a b : Nat) (ha : a <= 22) (hb : b <= 23) :
    fitsInWords 8 (a * b) :=
  Nat.mul_comm a b ▸ non_apex_product_lt_512_right b a hb ha

/-- Universal overflow criterion: if `8 * 64 <= p`, then `¬ fitsInWords 8 p` (zero axioms). -/
theorem not_fits_8_words_of_ge_512 (p : Nat) (hge : 8 * 64 <= p) : ¬ fitsInWords 8 p :=
  fun hlt => Nat.not_le_of_gt hlt hge

/-- Exact true trichotomy counts at `n = 23` decomposed by `n = 22` prefix + singleton `{23}` +
    non-singleton `max(A) = 23` boundary buckets `(gt_stay, c_plus1, c_zero, lt_true)`. -/
def trueGt (gt_prev gt_stay c_plus1 : Nat) : Nat := gt_prev + (gt_stay + c_plus1)
def trueEq (eq_prev c_zero : Nat) : Nat := eq_prev + (1 + c_zero)
def trueLt (lt_prev lt_true : Nat) : Nat := lt_prev + lt_true

/-- Truncated 512-bit trichotomy counts when every non-singleton with `23 in A` loses `23^2 = 529`. -/
def truncGt (gt_prev gt_stay : Nat) : Nat := gt_prev + gt_stay
def truncEq (eq_prev c_plus1 : Nat) : Nat := eq_prev + (1 + c_plus1)
def truncLt (lt_prev c_zero lt_true : Nat) : Nat := lt_prev + (c_zero + lt_true)

/-- Helper rearrangement without `propext`: `(a + b) + (c + (d + e)) = (a + (b + e)) + (c + d)`. -/
theorem rearrange_left (a b c d e : Nat) :
    (a + b) + (c + (d + e)) = (a + (b + e)) + (c + d) :=
  calc
    (a + b) + (c + (d + e))
      = (a + b) + ((c + d) + e) := congrArg ((a + b) + ·) (Nat.add_assoc c d e).symm
    _ = (a + b) + (e + (c + d)) := congrArg ((a + b) + ·) (Nat.add_comm (c + d) e)
    _ = ((a + b) + e) + (c + d) := (Nat.add_assoc (a + b) e (c + d)).symm
    _ = (a + (b + e)) + (c + d) := congrArg (· + (c + d)) (Nat.add_assoc a b e)

/-- Helper rearrangement without `propext`: `(x + 1) + (y + (z + w)) = (x + (1 + z)) + (y + w)`. -/
theorem rearrange_right (x y z w : Nat) :
    (x + 1) + (y + (z + w)) = (x + (1 + z)) + (y + w) :=
  calc
    (x + 1) + (y + (z + w))
      = (x + 1) + ((y + z) + w) := congrArg ((x + 1) + ·) (Nat.add_assoc y z w).symm
    _ = (x + 1) + ((z + y) + w) := congrArg (fun k => (x + 1) + (k + w)) (Nat.add_comm y z)
    _ = (x + 1) + (z + (y + w)) := congrArg ((x + 1) + ·) (Nat.add_assoc z y w)
    _ = ((x + 1) + z) + (y + w) := (Nat.add_assoc (x + 1) z (y + w)).symm
    _ = (x + (1 + z)) + (y + w) := congrArg (· + (y + w)) (Nat.add_assoc x 1 z)

/-- Universal Theorem: Losing 1 product element on all non-singletons identically preserves
    the total count `gt + eq + lt` (explaining why `pg + eq + sg == 2^n - 1` did not fire). -/
theorem unit_loss_partition_conservation
    (gt_prev eq_prev lt_prev gt_stay c_plus1 c_zero lt_true : Nat) :
    truncGt gt_prev gt_stay + truncEq eq_prev c_plus1 + truncLt lt_prev c_zero lt_true =
    trueGt gt_prev gt_stay c_plus1 + trueEq eq_prev c_zero + trueLt lt_prev lt_true :=
  calc
    (gt_prev + gt_stay + (eq_prev + (1 + c_plus1))) + (lt_prev + (c_zero + lt_true))
      = ((gt_prev + (gt_stay + c_plus1)) + (eq_prev + 1)) + (lt_prev + (c_zero + lt_true)) :=
          congrArg (· + (lt_prev + (c_zero + lt_true)))
            (rearrange_left gt_prev gt_stay eq_prev 1 c_plus1)
    _ = (gt_prev + (gt_stay + c_plus1)) + ((eq_prev + 1) + (lt_prev + (c_zero + lt_true))) :=
          Nat.add_assoc (gt_prev + (gt_stay + c_plus1)) (eq_prev + 1) (lt_prev + (c_zero + lt_true))
    _ = (gt_prev + (gt_stay + c_plus1)) + ((eq_prev + (1 + c_zero)) + (lt_prev + lt_true)) :=
          congrArg ((gt_prev + (gt_stay + c_plus1)) + ·)
            (rearrange_right eq_prev lt_prev c_zero lt_true)
    _ = ((gt_prev + (gt_stay + c_plus1)) + (eq_prev + (1 + c_zero))) + (lt_prev + lt_true) :=
          (Nat.add_assoc (gt_prev + (gt_stay + c_plus1)) (eq_prev + (1 + c_zero)) (lt_prev + lt_true)).symm

/-- Universal Theorem: Exact `|AA| > |A+A|` deficit equals `c_plus1`. -/
theorem unit_loss_gt_deficit (gt_prev gt_stay c_plus1 : Nat) :
    truncGt gt_prev gt_stay + c_plus1 = trueGt gt_prev gt_stay c_plus1 :=
  Nat.add_assoc gt_prev gt_stay c_plus1

/-- Universal Theorem: Exact `|A+A| > |AA|` excess equals `c_zero`. -/
theorem unit_loss_lt_excess (lt_prev c_zero lt_true : Nat) :
    truncLt lt_prev c_zero lt_true = trueLt lt_prev lt_true + c_zero := by
  unfold truncLt trueLt
  rw [Nat.add_comm c_zero lt_true]
  rw [← Nat.add_assoc lt_prev lt_true c_zero]

/-- Universal Theorem: Exact `|AA| = |A+A|` cross-balance `truncEq + c_zero = trueEq + c_plus1`. -/
theorem unit_loss_eq_balance (eq_prev c_plus1 c_zero : Nat) :
    truncEq eq_prev c_plus1 + c_zero = trueEq eq_prev c_zero + c_plus1 := by
  unfold truncEq trueEq
  rw [Nat.add_assoc eq_prev (1 + c_plus1) c_zero]
  rw [Nat.add_assoc eq_prev (1 + c_zero) c_plus1]
  rw [Nat.add_assoc 1 c_plus1 c_zero]
  rw [Nat.add_assoc 1 c_zero c_plus1]
  rw [Nat.add_comm c_plus1 c_zero]

-- ============================================================================
-- FINITE NUMERICAL WITNESS CHECKS (SONLU HESAP / rfl DOGRULAMALARI)
-- ============================================================================

/-- Finite witness: `23 * 23 = 8 * 64 + 17`, `17 < 64`, `¬ fitsInWords 8 (23 * 23)`, and `fitsInWords 12 (26 * 26)`. -/
theorem apex_23_sq_word8_bit17_finite :
    23 * 23 = 8 * 64 + 17 ∧
    17 < 64 ∧
    ¬ fitsInWords 8 (23 * 23) ∧
    fitsInWords 12 (26 * 26) :=
  ⟨rfl, lt_of_diff rfl, not_fits_8_words_of_ge_512 (23 * 23) (le_of_diff rfl), lt_of_diff rfl⟩

/-- Finite witness: Exact reconciliation of Neon/C++ true `(8361038, 23801, 3768)` vs Carbon
    truncated `(8348351, 30817, 9439)` at `n = 23` from `(c_plus1 = 12687, c_zero = 5671)`. -/
theorem n23_reconciliation_finite_witness :
    trueGt 4173057 4175294 12687 = 8361038 ∧
    trueEq 18129 5671 = 23801 ∧
    trueLt 3117 651 = 3768 ∧
    truncGt 4173057 4175294 = 8348351 ∧
    truncEq 18129 12687 = 30817 ∧
    truncLt 3117 5671 651 = 9439 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Finite witness: Exact `(gt + eq + lt) + 1 = 2^n` partition conservation for `n = 23, 24, 25, 26`.
    Note: `2^n` is written in binary power-of-1024 factored form (`8192 * 1024`, etc.) to avoid unary `Nat.pow` WHNF depth. -/
theorem n23_to_n26_partition_sums_finite :
    (8361038 + 23801 + 3768) + 1 = 8192 * 1024 ∧
    (16736016 + 34218 + 6981) + 1 = 16384 * 1024 ∧
    (33495955 + 47644 + 10832) + 1 = 32768 * 1024 ∧
    (67031827 + 62784 + 14252) + 1 = 65536 * 1024 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms lt_of_diff
#print axioms le_of_diff
#print axioms non_apex_product_lt_512_right
#print axioms non_apex_product_lt_512_left
#print axioms not_fits_8_words_of_ge_512
#print axioms unit_loss_partition_conservation
#print axioms unit_loss_gt_deficit
#print axioms unit_loss_lt_excess
#print axioms unit_loss_eq_balance
#print axioms apex_23_sq_word8_bit17_finite
#print axioms n23_reconciliation_finite_witness
#print axioms n23_to_n26_partition_sums_finite

end Erdos52Reconciliation
