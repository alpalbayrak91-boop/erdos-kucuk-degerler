/-
  Pure-Init Lean 4.36.0 (NO import Mathlib)
  Combinatorial formalization of 2-dominating sets on the path graph P_n

  WHAT THIS PROVES (universal, zero Mathlib, zero sorry):
  1. `d2Path_recurrence`: For all n >= 1, d_2(P_{n+2}) = d_2(P_{n+1}) + d_2(P_n) (Fibonacci).
  2. `d2Path_le_pow2`: For all n, d_2(P_n) <= 2^n.
  3. `d2Path_pos`: For all n, 1 <= d_2(P_n).
  4. `d2Path_exp_lower`: For all k, 2^k <= d_2(P_{2k+1}).

  WHAT THIS DOES NOT PROVE:
  - Does not formalize the ladder/wheel recurrences or the E_2 + 3*K_3 log-concavity
    counterexample inside Lean (those are verified by exact Python scripts + brute-force).
-/

namespace Path2Domination

def allSubsets : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allSubsets n).map (false :: ·) ++ (allSubsets n).map (true :: ·)

def validTail : Bool → List Bool → Bool
  | prev, [] => prev
  | _, [b] => b
  | prev, b :: rest =>
    if !prev && !b then false else validTail b rest

def is2DomPath : List Bool → Bool
  | [] => true
  | [b] => b
  | b :: rest => b && validTail true rest

def d2Path (n : Nat) : Nat :=
  ((allSubsets n).filter is2DomPath).length

def countT (n : Nat) : Nat :=
  ((allSubsets n).filter (validTail true)).length

def countF (n : Nat) : Nat :=
  ((allSubsets n).filter (validTail false)).length

theorem filter_map_length {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.map, List.filter]
    cases p (f a) <;> simp [ih]

theorem filter_false_length {α : Type} (l : List α) :
    (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [List.filter, ih]

theorem filter_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp [List.filter]
    cases p a
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem length_allSubsets (n : Nat) : (allSubsets n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [allSubsets, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem validTail_false_cons_true (l : List Bool) :
    validTail false (true :: l) = validTail true l := by
  cases l <;> rfl

theorem validTail_true_cons_true (l : List Bool) :
    validTail true (true :: l) = validTail true l := by
  cases l <;> rfl

theorem allSubsets_nonempty_forall (k : Nat) :
    ∀ l ∈ allSubsets (k + 1), l ≠ [] := by
  intro l hl
  simp [allSubsets] at hl
  rcases hl with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> intro h <;> cases h

theorem filter_congr_mem {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : p a = q a := h a (List.Mem.head t)
    have ht : ∀ x ∈ t, p x = q x := fun x hx => h x (List.Mem.tail a hx)
    simp [List.filter, ha, ih ht]

theorem countF_succ (k : Nat) (hk : 1 ≤ k) : countF (k + 1) = countT k := by
  cases k with
  | zero => omega
  | succ m =>
    unfold countF countT
    rw [allSubsets, List.filter_append, List.length_append]
    rw [filter_map_length, filter_map_length]
    have h1 : (allSubsets (m + 1)).filter (fun x => validTail false (false :: x)) =
              (allSubsets (m + 1)).filter (fun _ => false) := by
      apply filter_congr_mem
      intro x hx
      cases x with
      | nil => exact False.elim (allSubsets_nonempty_forall m [] hx rfl)
      | cons a rest => rfl
    have h2 : (allSubsets (m + 1)).filter (fun x => validTail false (true :: x)) =
              (allSubsets (m + 1)).filter (validTail true) := by
      apply filter_congr_mem
      intro x _
      exact validTail_false_cons_true x
    rw [h1, h2, filter_false_length, Nat.zero_add]

theorem countT_succ (k : Nat) (hk : 1 ≤ k) : countT (k + 1) = countF k + countT k := by
  cases k with
  | zero => omega
  | succ m =>
    unfold countT countF
    rw [allSubsets, List.filter_append, List.length_append]
    rw [filter_map_length, filter_map_length]
    have h1 : (allSubsets (m + 1)).filter (fun x => validTail true (false :: x)) =
              (allSubsets (m + 1)).filter (validTail false) := by
      apply filter_congr_mem
      intro x hx
      cases x with
      | nil => exact False.elim (allSubsets_nonempty_forall m [] hx rfl)
      | cons a rest => rfl
    have h2 : (allSubsets (m + 1)).filter (fun x => validTail true (true :: x)) =
              (allSubsets (m + 1)).filter (validTail true) := by
      apply filter_congr_mem
      intro x _
      exact validTail_true_cons_true x
    rw [h1, h2]

theorem d2Path_eq_countT (n : Nat) (hn : 1 ≤ n) : d2Path (n + 1) = countT n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold d2Path countT
    rw [allSubsets, List.filter_append, List.length_append]
    rw [filter_map_length, filter_map_length]
    have h1 : (allSubsets (m + 1)).filter (fun x => is2DomPath (false :: x)) =
              (allSubsets (m + 1)).filter (fun _ => false) := by
      apply filter_congr_mem
      intro x hx
      cases x with
      | nil => exact False.elim (allSubsets_nonempty_forall m [] hx rfl)
      | cons a rest => rfl
    have h2 : (allSubsets (m + 1)).filter (fun x => is2DomPath (true :: x)) =
              (allSubsets (m + 1)).filter (validTail true) := by
      apply filter_congr_mem
      intro x hx
      cases x with
      | nil => exact False.elim (allSubsets_nonempty_forall m [] hx rfl)
      | cons a rest => rfl
    rw [h1, h2, filter_false_length, Nat.zero_add]

theorem d2Path_1 : d2Path 1 = 1 := rfl
theorem d2Path_2 : d2Path 2 = 1 := rfl
theorem d2Path_3 : d2Path 3 = 2 := rfl

theorem d2Path_recurrence (n : Nat) (hn : 1 ≤ n) :
    d2Path (n + 2) = d2Path (n + 1) + d2Path n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      have h1 : 1 ≤ m + 1 := by omega
      have h2 : 1 ≤ m + 2 := by omega
      have h3 : 1 ≤ m + 3 := by omega
      rw [d2Path_eq_countT (m + 3) h3]
      rw [d2Path_eq_countT (m + 2) h2]
      rw [d2Path_eq_countT (m + 1) h1]
      rw [countT_succ (m + 2) h2, countF_succ (m + 1) h1, Nat.add_comm]

theorem d2Path_le_pow2 (n : Nat) : d2Path n ≤ 2 ^ n := by
  unfold d2Path
  calc
    ((allSubsets n).filter is2DomPath).length ≤ (allSubsets n).length :=
      filter_length_le _ _
    _ = 2 ^ n := length_allSubsets n

theorem d2Path_pos (n : Nat) : 1 ≤ d2Path n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have hrec : d2Path (m + 3) = d2Path (m + 2) + d2Path (m + 1) :=
        d2Path_recurrence (m + 1) (by omega)
      have hm2 : 1 ≤ d2Path (m + 2) := ih (m + 2) (by omega)
      rw [hrec]
      omega

theorem d2Path_exp_lower (k : Nat) : 2 ^ k ≤ d2Path (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ j =>
      have h1 : d2Path (2 * (j + 1) + 3) = d2Path (2 * (j + 1) + 2) + d2Path (2 * (j + 1) + 1) :=
        d2Path_recurrence (2 * (j + 1) + 1) (by omega)
      have h2 : d2Path (2 * (j + 1) + 2) = d2Path (2 * (j + 1) + 1) + d2Path (2 * (j + 1)) :=
        d2Path_recurrence (2 * (j + 1)) (by omega)
      have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      have hgoal : 2 * (j + 2) + 1 = 2 * (j + 1) + 3 := by omega
      rw [hgoal, h1, h2, hpow]
      omega

end Path2Domination

#print axioms Path2Domination.d2Path_recurrence
#print axioms Path2Domination.d2Path_le_pow2
#print axioms Path2Domination.d2Path_pos
#print axioms Path2Domination.d2Path_exp_lower
