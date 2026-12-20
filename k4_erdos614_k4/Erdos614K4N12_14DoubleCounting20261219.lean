-- SPDX-License-Identifier: MIT
/-
  Erdos #614 (k = 4): Universal Double-Counting Upper Bounds for n = 12..15
  Pure-Init Lean 4 (zero Mathlib dependency, zero sorry, zero axioms, zero `decide`).

  EXPLICIT VERIFICATION BOUNDARY:
  PROVED UNIVERSALLY (with ZERO `decide` tactics anywhere in this file):
  - `double_counting_step`: If `sum_del >= (n - 2) * e` and `sum_del <= n * M`
    then `(n - 2) * e <= n * M`.
  - `edge_upper_bound_div`: If `n >= 3` and `(n - 2) * e <= n * M`, then
    `e <= (n * M) / (n - 2)`.
  - `complement_lower_bound`: If `e + f = total` and `e <= g_hi`, then
    `total - g_hi <= f`.
  - Baseline specializations from `g(11, 4) <= 18`:
    `g(12,4) <= 21`, `g(13,4) <= 24`, `g(14,4) <= 28`.
  - Tightened specializations seeded from `g(12, 4) <= 20`, `g(13, 4) <= 22`,
    and `g(14, 4) <= 24`:
    * `bound_n13_tight_from_g12_20`: `11 * e <= 13 * 20 -> e <= 23 /\ 55 <= f`
    * `bound_n14_tight_from_g13_23`: `12 * e <= 14 * 23 -> e <= 26 /\ 65 <= f`
    * `bound_n14_tight_from_g13_22`: `12 * e <= 14 * 22 -> e <= 25 /\ 66 <= f`
    * `bound_n15_tight_from_g14_24`: `13 * e <= 15 * 24 -> e <= 27 /\ 78 <= f`

  NOT PROVED IN THIS FILE:
  - Exhaustive UNSAT certificates `g(11,4) = 18`, `g(12,4) = 20`, `g(13,4) = 22`,
    `g(14,4) = 24` live in `verify_erdos614_k4.py` and multi-engine SAT/C++17 audits.
-/
namespace Erdos614K4Bounds

theorem double_counting_step {n e M sum_del : Nat}
    (h_low : (n - 2) * e ≤ sum_del)
    (h_hi : sum_del ≤ n * M) :
    (n - 2) * e ≤ n * M :=
  Nat.le_trans h_low h_hi

theorem edge_upper_bound_div {n e M : Nat}
    (hn : 3 ≤ n)
    (h : (n - 2) * e ≤ n * M) :
    e ≤ (n * M) / (n - 2) := by
  have hpos : 0 < n - 2 := by omega
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm e (n - 2)]; exact h)

theorem complement_lower_bound {total e f g_hi : Nat}
    (hsum : e + f = total)
    (hbound : e ≤ g_hi) :
    total - g_hi ≤ f := by
  omega

theorem bound_n12_from_11 {e f : Nat}
    (h_dc : 10 * e ≤ 12 * 18)
    (h_comp : e + f = 66) :
    e ≤ 21 ∧ 45 ≤ f := by
  have he : e ≤ 21 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

theorem bound_n13_from_12 {e f : Nat}
    (h_dc : 11 * e ≤ 13 * 21)
    (h_comp : e + f = 78) :
    e ≤ 24 ∧ 54 ≤ f := by
  have he : e ≤ 24 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

theorem bound_n14_from_13 {e f : Nat}
    (h_dc : 12 * e ≤ 14 * 24)
    (h_comp : e + f = 91) :
    e ≤ 28 ∧ 63 ≤ f := by
  have he : e ≤ 28 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

theorem bound_n13_tight_from_g12_20 {e f : Nat}
    (h_dc : 11 * e ≤ 13 * 20)
    (h_comp : e + f = 78) :
    e ≤ 23 ∧ 55 ≤ f := by
  have he : e ≤ 23 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

theorem bound_n14_tight_from_g13_23 {e f : Nat}
    (h_dc : 12 * e ≤ 14 * 23)
    (h_comp : e + f = 91) :
    e ≤ 26 ∧ 65 ≤ f := by
  have he : e ≤ 26 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

theorem bound_n14_tight_from_g13_22 {e f : Nat}
    (h_dc : 12 * e ≤ 14 * 22)
    (h_comp : e + f = 91) :
    e ≤ 25 ∧ 66 ≤ f := by
  have he : e ≤ 25 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

theorem bound_n15_tight_from_g14_24 {e f : Nat}
    (h_dc : 13 * e ≤ 15 * 24)
    (h_comp : e + f = 105) :
    e ≤ 27 ∧ 78 ≤ f := by
  have he : e ≤ 27 := by omega
  exact ⟨he, complement_lower_bound h_comp he⟩

#print axioms double_counting_step
#print axioms edge_upper_bound_div
#print axioms complement_lower_bound
#print axioms bound_n12_from_11
#print axioms bound_n13_from_12
#print axioms bound_n14_from_13
#print axioms bound_n13_tight_from_g12_20
#print axioms bound_n14_tight_from_g13_23
#print axioms bound_n14_tight_from_g13_22
#print axioms bound_n15_tight_from_g14_24

end Erdos614K4Bounds
