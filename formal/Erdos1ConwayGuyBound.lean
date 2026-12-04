/-
  Erdos Problem #1 (Distinct Subset Sums): Conway-Guy Sequence & Naive Bound Refutation
  Package: STRAT-EC4483CBBB | Eylem #68503
  Zero-sorry, pure Init Lean 4 formalization.

  Mathematical clarification:
  Erdos Problem #1 asks whether N >> 2^n (i.e. exists c > 0, N >= c * 2^n) for every
  sum-distinct set A subset {1..N} of size |A| = n. That conjecture remains OPEN:
  the Conway-Guy sequence u_n (OEIS A005318) satisfies u_n / 2^n -> c_CG ~= 0.235125 > 0
  (and Bohman 1998 achieved 0.22002 * 2^n), which is still Theta(2^n) and therefore does
  NOT refute N >> 2^n. What Conway-Guy DOES refute are naive constant lower bounds
  N >= c * 2^n for c > c_CG (specifically c = 1/2 for n >= 4, c = 1/3 for n >= 8,
  c = 309/1024 for n >= 10, c = 3/10 for n >= 11, and c = 1/4 for n >= 23).
-/

namespace Erdos1ConwayGuy

/-- Structural search for the smallest r >= 1 with 2*n <= r*(r + 1),
    which equals floor(1/2 + sqrt(2*n)) for all n >= 1. -/
def cgShiftGo (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r =>
    if 2 * n ≤ r * (r + 1) then r else cgShiftGo n fuel (r + 1)

def cgShift (n : Nat) : Nat :=
  if n = 0 then 0 else cgShiftGo n n 1

/-- Reversed prefix list [u_n, u_{n-1}, ..., u_1, u_0] of the Conway-Guy sequence
    (OEIS A005318), computed by linear-time structural recursion. -/
def conwayGuyRev : Nat → List Nat
  | 0 => [0]
  | 1 => [1, 0]
  | n + 1 =>
    let prev := conwayGuyRev n
    let un := prev.getD 0 0
    let r := cgShift n
    let u_sub := prev.getD r 0
    (2 * un - u_sub) :: prev

/-- Conway-Guy sequence u_n (OEIS A005318). -/
def conwayGuy (n : Nat) : Nat :=
  (conwayGuyRev n).getD 0 0

theorem conwayGuy_zero : conwayGuy 0 = 0 := rfl
theorem conwayGuy_one : conwayGuy 1 = 1 := rfl

theorem cgShiftGo_ge (n fuel r : Nat) : r ≤ cgShiftGo n fuel r := by
  induction fuel generalizing r with
  | zero => exact Nat.le_refl r
  | succ f ih =>
    unfold cgShiftGo
    split
    · exact Nat.le_refl r
    · exact Nat.le_trans (Nat.le_succ r) (ih (r + 1))

theorem cgShift_pos (n : Nat) (hn : n ≥ 1) : cgShift n ≥ 1 := by
  unfold cgShift
  have hne : n ≠ 0 := by omega
  simp [hne]
  exact cgShiftGo_ge n n 1

theorem cgShiftGo_le_of_bound (n fuel r bound : Nat)
    (hbr : r ≤ bound)
    (hf : bound - r ≤ fuel)
    (hb : 2 * n ≤ bound * (bound + 1)) :
    cgShiftGo n fuel r ≤ bound := by
  induction fuel generalizing r with
  | zero =>
    have : r = bound := by omega
    rw [this]; exact Nat.le_refl bound
  | succ f ih =>
    unfold cgShiftGo
    split
    · exact hbr
    · rename_i hnot
      have hrlt : r < bound := by
        by_cases hreq : r = bound
        · subst hreq; exact False.elim (hnot hb)
        · omega
      exact ih (r + 1) (by omega) (by omega)

theorem cgShift_lt (n : Nat) (hn : n ≥ 3) : cgShift n < n := by
  unfold cgShift
  have hne : n ≠ 0 := by omega
  simp [hne]
  have hbound : 2 * n ≤ (n - 1) * ((n - 1) + 1) := by
    have h1 : (n - 1) + 1 = n := by omega
    rw [h1]
    have h2 : 2 ≤ n - 1 := by omega
    exact Nat.mul_le_mul_right n h2
  have hle : cgShiftGo n n 1 ≤ n - 1 :=
    cgShiftGo_le_of_bound n n 1 (n - 1) (by omega) (by omega) hbound
  omega

theorem cgShift_le (n : Nat) (hn : n ≥ 1) : cgShift n ≤ n := by
  by_cases h3 : n ≥ 3
  · exact Nat.le_of_lt (cgShift_lt n h3)
  · have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> decide

theorem conwayGuyRev_getD (n k : Nat) (hk : k ≤ n) :
    (conwayGuyRev n).getD k 0 = conwayGuy (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, conwayGuy]
    | succ j =>
      cases m with
      | zero =>
        have hj0 : j = 0 := by omega
        subst hj0
        rfl
      | succ p =>
        simp only [conwayGuyRev, List.getD_cons_succ, Nat.succ_sub_succ]
        exact ih j (by omega)

theorem conwayGuy_succ (n : Nat) (hn : n ≥ 1) :
    conwayGuy (n + 1) = 2 * conwayGuy n - conwayGuy (n - cgShift n) := by
  cases n with
  | zero => omega
  | succ k =>
    have hle : cgShift (k + 1) ≤ k + 1 := cgShift_le (k + 1) (by omega)
    simp only [conwayGuy, conwayGuyRev, List.getD_cons_zero]
    rw [conwayGuyRev_getD (k + 1) (cgShift (k + 1)) hle]
    rfl

/-- Strong induction: u_n is strictly increasing for all n >= 0. -/
theorem conwayGuy_strictMono_aux :
    ∀ n : Nat, (∀ a b, a < b → b ≤ n → conwayGuy a < conwayGuy b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab hb
    omega
  | succ k ih =>
    intro a b hab hb
    by_cases hbk : b ≤ k
    · exact ih a b hab hbk
    · have hbeq : b = k + 1 := by omega
      subst hbeq
      have hstep : conwayGuy k < conwayGuy (k + 1) := by
        cases k with
        | zero =>
          simp [conwayGuy_zero, conwayGuy_one]
        | succ m =>
          have hm1 : m + 1 ≥ 1 := by omega
          rw [conwayGuy_succ (m + 1) hm1]
          have hpos : cgShift (m + 1) ≥ 1 := cgShift_pos (m + 1) hm1
          have hlt : (m + 1) - cgShift (m + 1) < m + 1 := by omega
          have hprev : conwayGuy ((m + 1) - cgShift (m + 1)) < conwayGuy (m + 1) :=
            ih ((m + 1) - cgShift (m + 1)) (m + 1) hlt (Nat.le_refl _)
          omega
      by_cases hak : a = k
      · subst hak; exact hstep
      · have hak' : a < k := by omega
        exact Nat.lt_trans (ih a k hak' (Nat.le_refl _)) hstep

theorem conwayGuy_lt_of_lt {a b : Nat} (h : a < b) : conwayGuy a < conwayGuy b :=
  conwayGuy_strictMono_aux b a b h (Nat.le_refl b)

theorem conwayGuy_pos (n : Nat) (hn : n ≥ 1) : conwayGuy n ≥ 1 := by
  have h := conwayGuy_lt_of_lt (show 0 < n by omega)
  rw [conwayGuy_zero] at h
  omega

/-- Core decay step: for all n >= 3, u_{n+1} < 2 * u_n. -/
theorem conwayGuy_step_lt_double (n : Nat) (hn : n ≥ 3) :
    conwayGuy (n + 1) < 2 * conwayGuy n := by
  rw [conwayGuy_succ n (by omega)]
  have hlt : cgShift n < n := cgShift_lt n hn
  have hsub_pos : n - cgShift n ≥ 1 := by omega
  have hu_sub : conwayGuy (n - cgShift n) ≥ 1 := conwayGuy_pos (n - cgShift n) hsub_pos
  have hu_n : conwayGuy n ≥ 1 := conwayGuy_pos n (by omega)
  omega

/-- Universal monotonicity of the normalized ratio u_n / 2^n for 3 <= m <= n:
    2^m * u_n <= 2^n * u_m. -/
theorem conwayGuy_ratio_le (m n : Nat) (hm : m ≥ 3) (hmn : m ≤ n) :
    2 ^ m * conwayGuy n ≤ 2 ^ n * conwayGuy m := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact Nat.le_refl _
    · have hle : m ≤ k := by omega
      have ihk : 2 ^ m * conwayGuy k ≤ 2 ^ k * conwayGuy m := ih hle
      have hstep : conwayGuy (k + 1) < 2 * conwayGuy k :=
        conwayGuy_step_lt_double k (by omega)
      have h1 : 2 ^ m * conwayGuy (k + 1) ≤ 2 ^ m * (2 * conwayGuy k) :=
        Nat.mul_le_mul_left (2 ^ m) (Nat.le_of_lt hstep)
      have h2 : 2 ^ m * (2 * conwayGuy k) = 2 * (2 ^ m * conwayGuy k) := by
        rw [Nat.mul_left_comm]
      have h3 : 2 * (2 ^ m * conwayGuy k) ≤ 2 * (2 ^ k * conwayGuy m) :=
        Nat.mul_le_mul_left 2 ihk
      have h4 : 2 * (2 ^ k * conwayGuy m) = 2 ^ (k + 1) * conwayGuy m := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      exact Nat.le_trans h1 (by rw [h2, ← h4]; exact h3)

/-- Strict ratio decay for 3 <= m < n: 2^m * u_n < 2^n * u_m. -/
theorem conwayGuy_ratio_lt (m n : Nat) (hm : m ≥ 3) (hmn : m < n) :
    2 ^ m * conwayGuy n < 2 ^ n * conwayGuy m := by
  cases n with
  | zero => omega
  | succ k =>
    have hmk : m ≤ k := by omega
    have hle : 2 ^ m * conwayGuy k ≤ 2 ^ k * conwayGuy m :=
      conwayGuy_ratio_le m k hm hmk
    have hstep : conwayGuy (k + 1) < 2 * conwayGuy k :=
      conwayGuy_step_lt_double k (by omega)
    have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by omega : 0 < 2)
    have h1 : 2 ^ m * conwayGuy (k + 1) < 2 ^ m * (2 * conwayGuy k) :=
      Nat.mul_lt_mul_of_pos_left hstep hpow_pos
    have h2 : 2 ^ m * (2 * conwayGuy k) = 2 * (2 ^ m * conwayGuy k) := by
      rw [Nat.mul_left_comm]
    have h3 : 2 * (2 ^ m * conwayGuy k) ≤ 2 * (2 ^ k * conwayGuy m) :=
      Nat.mul_le_mul_left 2 hle
    have h4 : 2 * (2 ^ k * conwayGuy m) = 2 ^ (k + 1) * conwayGuy m := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le h1 (by rw [h2, ← h4]; exact h3)

/-! Exact numerical anchor values (definitional rfl via linear-time structural recursion). -/
theorem conwayGuy_4 : conwayGuy 4 = 7 := rfl
theorem conwayGuy_8 : conwayGuy 8 = 84 := rfl
theorem conwayGuy_10 : conwayGuy 10 = 309 := rfl
theorem conwayGuy_11 : conwayGuy 11 = 594 := rfl
theorem conwayGuy_22 : conwayGuy 22 = 1051905 := rfl
theorem conwayGuy_23 : conwayGuy 23 = 2095003 := rfl

/-- Exact threshold n >= 4: Conway-Guy breaks the naive powers-of-two bound N >= 2^(n-1). -/
theorem conway_guy_breaks_half_bound (n : Nat) (h : n ≥ 4) :
    conwayGuy n < 2 ^ (n - 1) := by
  have hrat := conwayGuy_ratio_le 4 n (by omega) h
  rw [conwayGuy_4] at hrat
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.pow_succ]
      rw [Nat.mul_comm]
  rw [hpow] at hrat
  have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega : 0 < 2)
  have h16 : (2 : Nat) ^ 4 = 16 := rfl
  rw [h16] at hrat
  omega

/-- Exact threshold n >= 8: Conway-Guy breaks N >= (1/3) * 2^n. -/
theorem conway_guy_breaks_third_bound (n : Nat) (h : n ≥ 8) :
    3 * conwayGuy n < 2 ^ n := by
  have hrat := conwayGuy_ratio_le 8 n (by omega) h
  rw [conwayGuy_8] at hrat
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  rw [h256] at hrat
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  omega

/-- Primary target theorem (Eylem #68503): for all n >= 10, the Conway-Guy bound
    strictly breaks the naive bounds N >= 2^(n-1) and 3*N >= 2^n, and satisfies
    the sharp normalized upper bound 1024 * u_n <= 309 * 2^n (u_n / 2^n <= 309/1024 ~= 0.30176). -/
theorem conway_guy_breaks_naive_bound (n : Nat) (h : n ≥ 10) :
    1024 * conwayGuy n ≤ 309 * 2 ^ n ∧
    3 * conwayGuy n < 2 ^ n ∧
    conwayGuy n < 2 ^ (n - 1) := by
  have hrat := conwayGuy_ratio_le 10 n (by omega) h
  rw [conwayGuy_10] at hrat
  have h1024 : (2 : Nat) ^ 10 = 1024 := rfl
  rw [h1024] at hrat
  have hmul : 1024 * conwayGuy n ≤ 309 * 2 ^ n := by
    rw [Nat.mul_comm (2 ^ n) 309] at hrat
    exact hrat
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  have hthird : 3 * conwayGuy n < 2 ^ n := by omega
  have hhalf : conwayGuy n < 2 ^ (n - 1) := conway_guy_breaks_half_bound n (by omega)
  exact ⟨hmul, hthird, hhalf⟩

/-- Exact threshold n >= 11: Conway-Guy breaks N >= 0.3 * 2^n (10 * u_n < 3 * 2^n). -/
theorem conway_guy_breaks_three_tenths_bound (n : Nat) (h : n ≥ 11) :
    10 * conwayGuy n < 3 * 2 ^ n := by
  have hrat := conwayGuy_ratio_le 11 n (by omega) h
  rw [conwayGuy_11] at hrat
  have h2048 : (2 : Nat) ^ 11 = 2048 := rfl
  rw [h2048] at hrat
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  omega

/-- Exact threshold n >= 23: Conway-Guy breaks N >= 2^(n-2) (4 * u_n < 2^n). -/
theorem conway_guy_breaks_quarter_bound (n : Nat) (h : n ≥ 23) :
    4 * conwayGuy n < 2 ^ n := by
  have hrat := conwayGuy_ratio_le 23 n (by omega) h
  rw [conwayGuy_23] at hrat
  have h23 : (2 : Nat) ^ 23 = 8388608 := rfl
  rw [h23] at hrat
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega : 0 < 2)
  omega

/-- Sum-distinctness predicate and finite counterexample witnesses. -/
def subsetSums : List Nat → List Nat
  | [] => [0]
  | x :: xs =>
    let s := subsetSums xs
    s ++ s.map (· + x)

abbrev IsSumDistinctList (A : List Nat) (N : Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) ∧ (subsetSums A).Nodup

/-- Finite witness for n = 4 (first counterexample to N >= 2^(n-1): max = 7 < 8 = 2^3).
    Note: finite Nodup check uses `decide`. -/
theorem witness_n4_breaks_half :
    IsSumDistinctList [3, 5, 6, 7] (conwayGuy 4) ∧ conwayGuy 4 < 2 ^ (4 - 1) := by
  decide

/-- Finite witness for n = 5 (max = 13 < 16 = 2^4). Note: finite Nodup check uses `decide`. -/
theorem witness_n5_breaks_half :
    IsSumDistinctList [6, 9, 11, 12, 13] (conwayGuy 5) ∧ conwayGuy 5 < 2 ^ (5 - 1) := by
  decide

end Erdos1ConwayGuy
