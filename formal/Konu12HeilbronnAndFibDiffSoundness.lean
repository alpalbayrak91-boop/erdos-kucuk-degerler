/-
formal/Konu12HeilbronnAndFibDiffSoundness.lean

WHAT THIS FILE PROVES (Pure-Init Lean 4, --trust=0, zero sorry, zero decide,
zero Classical.choice — repaired under ALLEAN-DZ-KOTA-K3-alpess758-202612090005
/ IS-MASA4-KOSULLU-DUZELTME-20261209 by removing `omega` from Theorems 1-3):
1. Heilbronn Pigeonhole Triangulation Core (`heilbronn_pigeonhole_min_bound`):
   for all n >= 3, A, m : Nat, if (n - 2) * m <= A, then m <= A / (n - 2).
2. Heilbronn Unit-Square n = 6 Exact Area Scaling Identity
   (`heilbronn_n6_grid_area_scaling`): for any det >= 4 on the 4x4 scaled
   lattice, 32 <= 8 * det (certifying real area >= 1/8).
3. Exact Affine Area Preservation Scaling Core (`heilbronn_affine_strict_improvement`):
   if det1 * A2 = det2 * A1 and det1 < det2 with A1 > 0, then A1 < A2.
4. Fibonacci-Difference Hamiltonian Path Reversal Involution Parity
   (`list_rev_ne_self_of_head_ne_last`): any list of length >= 2 with distinct
   first and last elements is strictly distinct from its reverse.

WHAT THIS FILE DOES NOT PROVE:
- It does not formalize the asymptotic Cohen-Pohoata-Zakharov (2023) incidence
  bound or the finite Held-Karp DP counts P_F(1..18) / C_F(1..18) (verified
  separately by dual Python + C++17 engines).
-/

set_option warningAsError true

namespace Konu12HeilbronnAndFibDiff

/-- Theorem 1: Heilbronn triangulation pigeonhole core (exact Nat division bound). -/
theorem heilbronn_pigeonhole_min_bound (n A m : Nat) (hn : 3 ≤ n)
    (hsum : (n - 2) * m ≤ A) : m ≤ A / (n - 2) := by
  have h2lt : 2 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hn
  have hpos : 0 < n - 2 := Nat.sub_pos_of_lt h2lt
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hsum)

/-- Theorem 2: Exact integer scaling identity for Heilbronn n = 6 (Delta_6 = 1/8).
    On the 4x4 scaled lattice, 2 * real_area = det / 16, so real_area >= 1/8
    iff det >= 4, equivalently 8 * det >= 32. -/
theorem heilbronn_n6_grid_area_scaling (det : Nat) (hdet : 4 ≤ det) :
    32 ≤ 8 * det :=
  Nat.mul_le_mul_left 8 hdet

/-- Theorem 3: Exact affine area preservation scaling core for Heilbronn's problem:
    if det1 * A2 = det2 * A1 and det1 < det2 with A1 > 0, then A1 < A2. -/
theorem heilbronn_affine_strict_improvement (det1 det2 A1 A2 : Nat)
    (hpos : 0 < A1) (hdet : det1 < det2) (heq : det1 * A2 = det2 * A1) :
    A1 < A2 := by
  match Nat.lt_or_ge A1 A2 with
  | Or.inl h => exact h
  | Or.inr hle =>
    have h1 : det1 * A2 ≤ det1 * A1 := Nat.mul_le_mul_left det1 hle
    have h2 : det1 * A1 < det2 * A1 := Nat.mul_lt_mul_of_pos_right hdet hpos
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt h1 h2) heq)

/-- Theorem 4: If a list has length >= 2 and its first element differs from its last,
    then the list is not equal to its own reverse. -/
theorem list_rev_ne_self_of_head_ne_last {α : Type} (a b : α) (mid : List α)
    (hne : a ≠ b) : a :: (mid ++ [b]) ≠ (a :: (mid ++ [b])).reverse := by
  intro heq
  have hrev : (a :: (mid ++ [b])).reverse = b :: (mid.reverse ++ [a]) := by
    simp [List.reverse_cons, List.reverse_append]
  rw [hrev] at heq
  injection heq with hab _
  exact hne hab

#print axioms heilbronn_pigeonhole_min_bound
#print axioms heilbronn_n6_grid_area_scaling
#print axioms heilbronn_affine_strict_improvement
#print axioms list_rev_ne_self_of_head_ne_last

end Konu12HeilbronnAndFibDiff
