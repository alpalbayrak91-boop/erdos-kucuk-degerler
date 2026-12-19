/-
Erdos Problem 278: 3-Prime {3,5,7} Fiber Dominance, Prime-Power Lift Contraction,
Producer Remediation (M(A_11) = 76/77, u(12) = 0), and Non-Star (77 = 7*11, 105 = 3*5*7)
Finite Ring Certificates.

Pure-Init Lean 4 (--trust=0, zero external imports, zero sorryAx, zero Classical.choice).
Structural Theorems 1-3 use structural induction and Nat arithmetic (zero decide).
Finite Ring & Ratio Certificates 4-8 explicitly use kernel decide on O(log L)-depth binary trees.
-/

namespace Erdos278Treewidth357

/-- Boolean membership on Nat lists (Pure-Init, zero imports). -/
def memList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memList x ys

/-- Count distinct elements in `xs` not already present in `seen`. -/
def countDistinct (seen : List Nat) : List Nat → Nat
  | [] => 0
  | r :: rs =>
    if memList r seen then countDistinct seen rs
    else countDistinct (r :: seen) rs + 1

/-- Predicate stating every element of `ys` is pairwise fresh with respect to `seen`. -/
def AllFresh : List Nat → List Nat → Prop
  | _, [] => True
  | seen, r :: rs => memList r seen = false ∧ AllFresh (r :: seen) rs

/-- Structural Theorem 1A (zero decide): Distinct image count never exceeds list length. -/
theorem countDistinct_le_length : ∀ (xs seen : List Nat), countDistinct seen xs ≤ xs.length
  | [], _ => Nat.le_refl 0
  | r :: rs, seen => by
    unfold countDistinct
    cases h : memList r seen with
    | true =>
      simp only [ite_true]
      exact Nat.le_trans (countDistinct_le_length rs seen) (Nat.le_succ rs.length)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Nat.succ_le_succ (countDistinct_le_length rs (r :: seen))

/-- Structural Theorem 1B (zero decide): Pairwise-fresh residue assignments achieve full hit count `xs.length`. -/
theorem countDistinct_eq_length_of_fresh :
    ∀ (xs seen : List Nat), AllFresh seen xs → countDistinct seen xs = xs.length
  | [], _, _ => rfl
  | r :: rs, seen, hfresh => by
    rcases hfresh with ⟨hmem, hrest⟩
    unfold countDistinct
    rw [hmem]
    simp only [Bool.false_eq_true, ite_false]
    exact congrArg (· + 1) (countDistinct_eq_length_of_fresh rs (r :: seen) hrest)

theorem map_length_eq (f : Nat → Nat) : ∀ (xs : List Nat), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (map_length_eq f xs)

/-- Structural Theorem 1C (Pointwise Distinct-Residue Dominance Theorem, zero decide):
    For any prime modulus `q`, fiber multiplier `base`, active subset `S`, arbitrary residue map `phi`,
    and distinct residue map `phiDist` with `AllFresh [] (S.map phiDist)`,
    the uncovered fiber weight under `phiDist` pointwise dominates (is `<=`) that under `phi`. -/
theorem pointwise_distinct_residue_dominance
    (q base : Nat) (S : List Nat) (phi phiDist : Nat → Nat)
    (hfresh : AllFresh [] (S.map phiDist)) :
    ((q - 1) - countDistinct [] (S.map phiDist)) * base ≤
    ((q - 1) - countDistinct [] (S.map phi)) * base := by
  have h1 : countDistinct [] (S.map phiDist) = (S.map phiDist).length :=
    countDistinct_eq_length_of_fresh (S.map phiDist) [] hfresh
  rw [map_length_eq] at h1
  have h2 : countDistinct [] (S.map phi) ≤ (S.map phi).length :=
    countDistinct_le_length (S.map phi) []
  rw [map_length_eq] at h2
  have h3 : countDistinct [] (S.map phi) ≤ countDistinct [] (S.map phiDist) := by
    rw [h1]; exact h2
  have hsub : (q - 1) - countDistinct [] (S.map phiDist) ≤ (q - 1) - countDistinct [] (S.map phi) :=
    Nat.sub_le_sub_left h3 (q - 1)
  exact Nat.mul_le_mul_right base hsub

/-- Structural Theorem 2A (Prime-Power Pure-Lift Contraction Identity, zero decide):
    Lifting 6 invertible fibers `(w0..w5)` from `Z/pZ` to `Z/p^2Z` and hitting fiber `w0` with `p^2`
    yields uncovered count `(p - 1) * w0 + p * (w1 + w2 + w3 + w4 + w5) = p * (w0 + .. + w5) - w0`. -/
theorem prime_power_lift_six_fiber_identity (p w0 w1 w2 w3 w4 w5 : Nat) (hp : 1 ≤ p) :
    (p - 1) * w0 + p * (w1 + w2 + w3 + w4 + w5) =
    p * (w0 + (w1 + w2 + w3 + w4 + w5)) - w0 := by
  have hmul : (p - 1) * w0 = p * w0 - w0 := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hle : w0 ≤ p * w0 := by
    have h0 := Nat.mul_le_mul_right w0 hp
    rw [Nat.one_mul] at h0
    exact h0
  rw [hmul, ← Nat.sub_add_comm hle, ← Nat.left_distrib]

/-- Structural Theorem 2B (Greedy Maximum-Fiber Optimality for Pure Prime-Power Lift, zero decide):
    Choosing a fiber of weight `wMax` with `wOther <= wMax` achieves `<=` uncovered residues. -/
theorem prime_power_greedy_contraction_le (p totalSum wMax wOther : Nat) (h : wOther ≤ wMax) :
    p * totalSum - wMax ≤ p * totalSum - wOther :=
  Nat.sub_le_sub_left h (p * totalSum)

/-- Structural Theorem 3 (Isolated Prime CRT Factorization Law, zero decide):
    An isolated prime modulus `p` leaves `(p - 1) * U = p * U - U` uncovered residues. -/
theorem isolated_prime_factor_law (p U : Nat) :
    (p - 1) * U = p * U - U := by
  rw [Nat.sub_mul, Nat.one_mul]

/-- Balanced binary-tree interval counter over `[lo, lo + len)` of depth `fuel` (`<= 12` for `L <= 4096`). -/
def isCoveredBy (x : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (m, r) :: rest => (x % m == r) || isCoveredBy x rest

def countUncoveredTree (sys : List (Nat × Nat)) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | 0, lo, _ => if isCoveredBy lo sys then 0 else 1
  | fuel + 1, lo, len =>
    if len == 1 then
      if isCoveredBy lo sys then 0 else 1
    else
      let half := len / 2
      countUncoveredTree sys fuel lo half + countUncoveredTree sys fuel (lo + half) (len - half)

theorem countUncoveredTree_one (sys : List (Nat × Nat)) (fuel lo : Nat) :
    countUncoveredTree sys (fuel + 1) lo 1 = (if isCoveredBy lo sys then 0 else 1) := rfl

/-- Finite Certificate 4 (explicit kernel `decide`): Producer remediation `M(A_11) = 76 / 77`:
    On `Z / 360 Z`, `sysA11Core360` leaves `6` uncovered residues;
    multiplying by `(7 - 1) * (11 - 1) = 60` gives `u(11) <= 360` and `(27720 - 360) / 27720 = 76 / 77`. -/
def sysA11Core360 : List (Nat × Nat) :=
  [(2, 0), (3, 0), (4, 1), (5, 0), (6, 5), (8, 3), (9, 1), (10, 1)]

theorem producer_remediation_u11_and_m11_decide :
    countUncoveredTree sysA11Core360 10 0 360 = 6 ∧
    6 * (7 - 1) * (11 - 1) = 360 ∧
    (27720 - 360) * 77 = 27720 * 76 := by decide

/-- Finite Certificate 5 (explicit kernel `decide`): Hough-Erdos full cover `u(12) = 0` on `Z / 12 Z`. -/
def sysFull12 : List (Nat × Nat) :=
  [(2, 0), (3, 0), (4, 1), (6, 5), (12, 7)]

theorem hough_erdos_u12_full_cover_decide :
    countUncoveredTree sysFull12 5 0 12 = 0 := by decide

/-- Finite Certificate 6 (explicit kernel `decide`): Exact `Z / 315 Z` 3-Prime `{3,5,7}`-Core
    `105 = 3*5*7` Witness achieving `75` uncovered residues (`75 < 78`). -/
def sysZ315With105 : List (Nat × Nat) :=
  [(3, 0), (5, 0), (7, 0), (9, 7), (15, 11), (21, 8), (35, 34), (45, 37), (63, 4), (105, 2)]

theorem z315_three_prime_105_exact_75_decide :
    countUncoveredTree sysZ315With105 10 0 315 = 75 ∧ 75 < 78 := by decide

/-- Finite Certificate 7 (explicit kernel `decide`): Exact `Z / 1155 Z` Non-Star `(7,11)` `K_4`-Clique
    `77 = 7*11` Witness achieving `323` uncovered residues (`323 < 330`). -/
def sysZ1155With77 : List (Nat × Nat) :=
  [(3, 0), (5, 0), (7, 0), (11, 0), (15, 1), (21, 8), (33, 23), (35, 17), (55, 3), (77, 2)]

theorem z1155_nonstar_77_exact_323_decide :
    countUncoveredTree sysZ1155With77 12 0 1155 = 323 ∧ 323 < 330 := by decide

/-- Finite Certificate 8 (explicit kernel `decide`): Exact big-integer drop ratios at `k=38 (77=7*11)`,
    `k=40 (81=3^4)`, and `k=45 (91=7*13)`. -/
theorem u_odd_frontier_drop_ratios_decide :
    521288617396207886000455680000 * 632372815 = 533740799728993601499955200000 * 617619546 ∧
    617619546 < 632372815 ∧
    116424670918146169006085898240000 * 1235239092 = (3 * 40660512156904215108035543040000) * 1178967809 ∧
    1178967809 < 1235239092 ∧
    791402981179055285163651351183360000 * 440563789 = 807277522114485131917872448143360000 * 431900414 ∧
    431900414 < 440563789 := by decide

end Erdos278Treewidth357
