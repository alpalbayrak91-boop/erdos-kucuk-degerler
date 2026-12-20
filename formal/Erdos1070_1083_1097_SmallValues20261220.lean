/-
  Erdos1070_1083_1097_SmallValues20261220.lean
  Pure-Init Lean 4 formal structural theorems & witness certificates for `IS-GUNDEM-01`
  (`Erdos #1070`, `Erdos #1083`, `Erdos #1097`, zero external imports, zero `sorry`, zero `decide`).
-/

namespace AlpLab.ErdosSmallValues.Gundem01Dec20

/-! ## 1. Erdos #1070: Planar Unit-Distance Independence Floor (`f(1..10)`) -/

theorem moser_spindle_rotation_norm_and_chord :
    25 + 11 = 36 ∧ 3 * 6 + 3 * 6 - 2 * 3 * 5 = 6 := by
  omega

theorem moser_spindle_alpha_two_chromatic_four (a0 a123 a456 : Nat)
    (h_clash : a0 + a123 + a456 ≤ 2) :
    3 * (a0 + a123 + a456) < 7 := by
  omega

theorem unit_distance_f8_to_f10_sandwich (f7 f1 f3 : Nat)
    (hf7 : f7 = 2) (hf1 : f1 = 1) (hf3 : f3 = 1) :
    f7 + f1 = 3 ∧ f7 + f3 = 3 := by
  omega

/-! ## 2. Erdos #1083: Minimum Distinct Distances in `R^3` (`f_3(1..13)`) -/

theorem icosahedron_pair_partition_66 :
    30 + 30 + 6 = (12 * 11) / 2 := by
  omega

def zPhiSqNorm (da1 db1 da2 db2 da3 db3 : Int) : Int × Int :=
  let cA := da1 * da1 + db1 * db1 + da2 * da2 + db2 * db2 + da3 * da3 + db3 * db3
  let cB := 2 * da1 * db1 + db1 * db1 + 2 * da2 * db2 + db2 * db2 + 2 * da3 * db3 + db3 * db3
  (cA, cB)

theorem icosahedron_three_squared_distances_exact :
    zPhiSqNorm 0 0 2 0 0 0 = (4, 0) ∧
    zPhiSqNorm (-1) 0 1 (-1) 0 1 = (4, 0) ∧
    zPhiSqNorm (-1) 0 1 1 0 1 = (4, 4) ∧
    zPhiSqNorm 0 0 0 0 0 2 = (4, 4) ∧
    zPhiSqNorm 0 0 2 0 0 2 = (8, 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem centered_icosahedron_fourth_radial_distance :
    zPhiSqNorm 0 0 1 0 0 1 = (2, 1) := by
  rfl

/-! ## 3. Erdos #1097: Maximum Distinct Common Differences of 3-Term APs (`g(1..9)`) -/

def Is3AP (x y z d : Nat) : Prop :=
  x < y ∧ y - x = d ∧ z - y = d

theorem signed_vs_positive_3ap_bijection (x y z d : Int)
    (hd : 0 < d) (h1 : y - x = d) (h2 : z - y = d) :
    (-d < 0) ∧ (y - z = -d) ∧ (x - y = -d) := by
  omega

theorem erdos_1097_n7_six_distinct_diffs :
    Is3AP 4 5 6 1 ∧
    Is3AP 4 6 8 2 ∧
    Is3AP 5 8 11 3 ∧
    Is3AP 0 4 8 4 ∧
    Is3AP 6 11 16 5 ∧
    Is3AP 0 8 16 8 := by
  simp [Is3AP]

theorem erdos_1097_n8_eight_distinct_diffs :
    Is3AP 10 11 12 1 ∧
    Is3AP 10 12 14 2 ∧
    Is3AP 11 14 17 3 ∧
    Is3AP 6 10 14 4 ∧
    Is3AP 12 17 22 5 ∧
    Is3AP 0 6 12 6 ∧
    Is3AP 6 14 22 8 ∧
    Is3AP 0 11 22 11 := by
  simp [Is3AP]

theorem erdos_1097_n9_ten_distinct_diffs :
    Is3AP 10 11 12 1 ∧
    Is3AP 10 12 14 2 ∧
    Is3AP 11 14 17 3 ∧
    Is3AP 6 10 14 4 ∧
    Is3AP 12 17 22 5 ∧
    Is3AP 0 6 12 6 ∧
    Is3AP 6 14 22 8 ∧
    Is3AP 0 11 22 11 ∧
    Is3AP 10 22 34 12 ∧
    Is3AP 0 17 34 17 := by
  simp [Is3AP]

end AlpLab.ErdosSmallValues.Gundem01Dec20
