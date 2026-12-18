/-
SPDX-License-Identifier: MIT
STRAT-A422853472 (KONU-4-ONCU-ARGE-VITRIN)
Pure-Init Lean 4.36.0 (--trust=0, zero Mathlib, zero sorry, zero Classical.choice)
Universal Lower-Bound Theorems for Translation-Invariant Injective Weighted 3-AP
Rado Numbers W_2(a) on x + a * y = (a + 1) * z (x != y) for ALL infinitely many a >= 1,
plus K_8 3-Bipartite {C_3, C_5}-Free Witness proving R({C_3, C_5}; 3) >= 9.

Methodological honesty note:
- Theorems 1, 2, 3, and 4 (`w2_lower_bound_all_a`) are universally quantified over
  ALL natural numbers `a >= 1` and proved via algebraic step-decomposition + Presburger
  `omega` arithmetic (NOT finite `decide` table lookup).
- Theorem 5 (`k8_three_bipartite_c3_c5_free`) verifies the finite 8-vertex K_8
  3-bipartite bitwise-XOR coloring witness via `decide`.
-/

namespace AlpLab.Weighted3ApAndOddCycleRamsey

/-- Period-4 2-coloring 0,0,1,1,... on positive integers (values in {0, 1}). -/
def period4Color (t : Nat) : Nat :=
  ((t - 1) / 2) % 2

/-- Half-flipped parity 2-coloring on [1 .. 4a+4] for all odd a >= 1. -/
def halfFlipOddColor (a t : Nat) : Nat :=
  if t <= 2 * a + 2 then (t - 1) % 2 else t % 2

/-- Symmetric 5-block [a, a, 2, a, a] parity 2-coloring on [1 .. 4a+2] for all a divisible by 4. -/
def fiveBlockDiv4Color (a t : Nat) : Nat :=
  if t <= a then (t - 1) % 2
  else if t <= 2 * a then t % 2
  else if t <= 2 * a + 2 then (t - 1) % 2
  else if t <= 3 * a + 2 then t % 2
  else (t - 1) % 2

/-- Unified closed-form 2-coloring for every a >= 1 up to F(a) - 1. -/
def canonicalW2Color (a t : Nat) : Nat :=
  if a % 4 = 0 then fiveBlockDiv4Color a t
  else if a % 4 = 3 then halfFlipOddColor a t
  else period4Color t

/-- Target optimal SAT horizon F(a) - 1 = 4a + 4 (when 4 does not divide a) or 4a + 2 (when 4 divides a). -/
def optimalSatHorizon (a : Nat) : Nat :=
  if a % 4 = 0 then 4 * a + 2 else 4 * a + 4

/-- Algebraic step decomposition: every injective solution x + a*y = (a+1)*z with x != y
    has an integer step d >= 1 with either (z = y + d, x = y + d + d*a)
    or (z = x + d*a, y = x + d + d*a). -/
theorem weighted3ap_step_decomposition (a x y z : Nat)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    (∃ d : Nat, 1 <= d ∧ z = y + d ∧ x = y + d + d * a) ∨
    (∃ d : Nat, 1 <= d ∧ z = x + d * a ∧ y = x + d + d * a) := by
  have h_expand : (a + 1) * z = a * z + z := by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases hyz : y < z
  · left
    have hz_eq : z = y + (z - y) := by omega
    have h1 : x + a * y = (a + 1) * (y + (z - y)) := by
      rw [← hz_eq]
      exact heq
    rw [Nat.left_distrib, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at h1
    have hcomm : a * (z - y) = (z - y) * a := Nat.mul_comm a (z - y)
    refine ⟨z - y, by omega, by omega, by omega⟩
  · by_cases hzy : z < y
    · right
      have hy_eq : y = z + (y - z) := by omega
      have h2 : x + a * (z + (y - z)) = a * z + z := by
        rw [← hy_eq, ← h_expand]
        exact heq
      rw [Nat.left_distrib] at h2
      have hcomm : a * (y - z) = (y - z) * a := Nat.mul_comm a (y - z)
      refine ⟨y - z, by omega, by omega, by omega⟩
    · have heq_yz : y = z := by omega
      subst heq_yz
      rw [h_expand] at heq
      omega

theorem step_le_three_of_le_4a_plus_4 (a u d : Nat)
    (hu : 1 <= u) (hd : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    d = 1 ∨ d = 2 ∨ d = 3 := by
  by_cases h4 : 4 <= d
  · have hmul : 4 * a <= d * a := Nat.mul_le_mul_right a h4
    omega
  · omega

theorem step_le_three_of_le_4a_plus_2 (a u d : Nat)
    (hu : 1 <= u) (hd : 1 <= d) (hub : u + d + d * a <= 4 * a + 2) :
    d = 1 ∨ d = 2 ∨ d = 3 := by
  by_cases h4 : 4 <= d
  · have hmul : 4 * a <= d * a := Nat.mul_le_mul_right a h4
    omega
  · omega

theorem period4_fwd_no_mono (a u d : Nat)
    (ha : a % 4 = 1 ∨ a % 4 = 2)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (period4Color u = period4Color (u + d) ∧
       period4Color (u + d) = period4Color (u + d + d * a)) := by
  have hd3 := step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub
  rcases hd3 with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    unfold period4Color
    omega
  · unfold period4Color
    omega
  · unfold period4Color
    omega

theorem period4_mir_no_mono (a u d : Nat)
    (ha : a % 4 = 1 ∨ a % 4 = 2)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (period4Color u = period4Color (u + d * a) ∧
       period4Color (u + d * a) = period4Color (u + d + d * a)) := by
  have hd3 := step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub
  rcases hd3 with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    unfold period4Color
    omega
  · unfold period4Color
    omega
  · unfold period4Color
    omega

/-- Theorem 1 (Universal): For ALL a with a % 4 in {1, 2}, period4Color has zero
    monochromatic solutions to x + a*y = (a+1)*z (x != y) on [1 .. 4a+4], proving W_2(a) >= 4a+5. -/
theorem w2_period4_lower_bound_universal (a x y z : Nat)
    (ha : a % 4 = 1 ∨ a % 4 = 2)
    (hx1 : 1 <= x) (hxn : x <= 4 * a + 4)
    (hy1 : 1 <= y) (hyn : y <= 4 * a + 4)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    ¬ (period4Color x = period4Color y ∧ period4Color y = period4Color z) := by
  rcases weighted3ap_step_decomposition a x y z hne heq with ⟨d, hd1, hzy, hxy⟩ | ⟨d, hd1, hzx, hyx⟩
  · subst hzy; subst hxy
    intro ⟨h1, h2⟩
    exact period4_fwd_no_mono a y d ha hy1 hd1 hxn ⟨h2, h2.symm.trans h1.symm⟩
  · subst hzx; subst hyx
    intro ⟨h1, h2⟩
    exact period4_mir_no_mono a x d ha hx1 hd1 hyn ⟨h1.trans h2, h2.symm⟩

theorem halfflip_odd_fwd_no_mono (a u d : Nat)
    (ha : a % 2 = 1)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (halfFlipOddColor a u = halfFlipOddColor a (u + d) ∧
       halfFlipOddColor a (u + d) = halfFlipOddColor a (u + d + d * a)) := by
  have hd3 := step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub
  rcases hd3 with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    unfold halfFlipOddColor
    repeat (split <;> try omega)
  · unfold halfFlipOddColor
    repeat (split <;> try omega)
  · unfold halfFlipOddColor
    repeat (split <;> try omega)

theorem halfflip_odd_mir_no_mono (a u d : Nat)
    (ha : a % 2 = 1)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (halfFlipOddColor a u = halfFlipOddColor a (u + d * a) ∧
       halfFlipOddColor a (u + d * a) = halfFlipOddColor a (u + d + d * a)) := by
  have hd3 := step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub
  rcases hd3 with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    unfold halfFlipOddColor
    repeat (split <;> try omega)
  · unfold halfFlipOddColor
    repeat (split <;> try omega)
  · unfold halfFlipOddColor
    repeat (split <;> try omega)

/-- Theorem 2 (Universal): For ALL odd a (including all a % 4 = 3), halfFlipOddColor has zero
    monochromatic solutions to x + a*y = (a+1)*z (x != y) on [1 .. 4a+4], proving W_2(a) >= 4a+5. -/
theorem w2_odd_halfflip_lower_bound_universal (a x y z : Nat)
    (ha : a % 2 = 1)
    (hx1 : 1 <= x) (hxn : x <= 4 * a + 4)
    (hy1 : 1 <= y) (hyn : y <= 4 * a + 4)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    ¬ (halfFlipOddColor a x = halfFlipOddColor a y ∧ halfFlipOddColor a y = halfFlipOddColor a z) := by
  rcases weighted3ap_step_decomposition a x y z hne heq with ⟨d, hd1, hzy, hxy⟩ | ⟨d, hd1, hzx, hyx⟩
  · subst hzy; subst hxy
    intro ⟨h1, h2⟩
    exact halfflip_odd_fwd_no_mono a y d ha hy1 hd1 hxn ⟨h2, h2.symm.trans h1.symm⟩
  · subst hzx; subst hyx
    intro ⟨h1, h2⟩
    exact halfflip_odd_mir_no_mono a x d ha hx1 hd1 hyn ⟨h1.trans h2, h2.symm⟩

theorem fiveblock_div4_fwd_no_mono (a u d : Nat)
    (ha4 : a % 4 = 0)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 2) :
    ¬ (fiveBlockDiv4Color a u = fiveBlockDiv4Color a (u + d) ∧
       fiveBlockDiv4Color a (u + d) = fiveBlockDiv4Color a (u + d + d * a)) := by
  have hd3 := step_le_three_of_le_4a_plus_2 a u d hu1 hd1 hub
  rcases hd3 with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    unfold fiveBlockDiv4Color
    repeat (split <;> try omega)
  · unfold fiveBlockDiv4Color
    repeat (split <;> try omega)
  · unfold fiveBlockDiv4Color
    repeat (split <;> try omega)

theorem fiveblock_div4_mir_no_mono (a u d : Nat)
    (ha4 : a % 4 = 0)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 2) :
    ¬ (fiveBlockDiv4Color a u = fiveBlockDiv4Color a (u + d * a) ∧
       fiveBlockDiv4Color a (u + d * a) = fiveBlockDiv4Color a (u + d + d * a)) := by
  have hd3 := step_le_three_of_le_4a_plus_2 a u d hu1 hd1 hub
  rcases hd3 with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    unfold fiveBlockDiv4Color
    repeat (split <;> try omega)
  · unfold fiveBlockDiv4Color
    repeat (split <;> try omega)
  · unfold fiveBlockDiv4Color
    repeat (split <;> try omega)

/-- Theorem 3 (Universal): For ALL a with a % 4 = 0, fiveBlockDiv4Color has zero
    monochromatic solutions to x + a*y = (a+1)*z (x != y) on [1 .. 4a+2], proving W_2(a) >= 4a+3. -/
theorem w2_div4_fiveblock_lower_bound_universal (a x y z : Nat)
    (ha4 : a % 4 = 0)
    (hx1 : 1 <= x) (hxn : x <= 4 * a + 2)
    (hy1 : 1 <= y) (hyn : y <= 4 * a + 2)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    ¬ (fiveBlockDiv4Color a x = fiveBlockDiv4Color a y ∧
       fiveBlockDiv4Color a y = fiveBlockDiv4Color a z) := by
  rcases weighted3ap_step_decomposition a x y z hne heq with ⟨d, hd1, hzy, hxy⟩ | ⟨d, hd1, hzx, hyx⟩
  · subst hzy; subst hxy
    intro ⟨h1, h2⟩
    exact fiveblock_div4_fwd_no_mono a y d ha4 hy1 hd1 hxn ⟨h2, h2.symm.trans h1.symm⟩
  · subst hzx; subst hyx
    intro ⟨h1, h2⟩
    exact fiveblock_div4_mir_no_mono a x d ha4 hx1 hd1 hyn ⟨h1.trans h2, h2.symm⟩

/-- Theorem 4 (Master Universal Lower Bound for ALL a >= 1):
    For every integer a, canonicalW2Color avoids monochromatic solutions to
    x + a*y = (a+1)*z (x != y) on {1 .. optimalSatHorizon a}, establishing
    W_2(a) >= 4a + 5 (when a % 4 != 0) and W_2(a) >= 4a + 3 (when a % 4 == 0). -/
theorem w2_lower_bound_all_a (a x y z : Nat)
    (hx1 : 1 <= x) (hxn : x <= optimalSatHorizon a)
    (hy1 : 1 <= y) (hyn : y <= optimalSatHorizon a)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    ¬ (canonicalW2Color a x = canonicalW2Color a y ∧
       canonicalW2Color a y = canonicalW2Color a z) := by
  unfold canonicalW2Color
  unfold optimalSatHorizon at hxn hyn
  by_cases h0 : a % 4 = 0
  · simp only [h0, ↓reduceIte] at hxn hyn ⊢
    exact w2_div4_fiveblock_lower_bound_universal a x y z h0 hx1 hxn hy1 hyn hne heq
  · simp only [h0, ↓reduceIte] at hxn hyn ⊢
    by_cases h3 : a % 4 = 3
    · simp only [h3, ↓reduceIte]
      have hodd : a % 2 = 1 := by omega
      exact w2_odd_halfflip_lower_bound_universal a x y z hodd hx1 hxn hy1 hyn hne heq
    · simp only [h3, ↓reduceIte]
      have h12 : a % 4 = 1 ∨ a % 4 = 2 := by omega
      exact w2_period4_lower_bound_universal a x y z h12 hx1 hxn hy1 hyn hne heq

/-- 3-bipartite bitwise-XOR coloring of K_8: lowest differing bit in {0, 1, 2}. -/
def k8EdgeColor (u v : Fin 8) : Nat :=
  let x := Nat.xor u.val v.val
  if x % 2 == 1 then 0
  else if (x / 2) % 2 == 1 then 1
  else 2

def k8NoMonoC3 : Bool :=
  (List.finRange 8).all fun a =>
  (List.finRange 8).all fun b =>
  (List.finRange 8).all fun c =>
    if a.val < b.val && b.val < c.val then
      !(k8EdgeColor a b == k8EdgeColor b c && k8EdgeColor b c == k8EdgeColor a c)
    else true

def k8NoMonoC5 : Bool :=
  (List.finRange 8).all fun v0 =>
  (List.finRange 8).all fun v1 =>
  (List.finRange 8).all fun v2 =>
  (List.finRange 8).all fun v3 =>
  (List.finRange 8).all fun v4 =>
    if v0 != v1 && v0 != v2 && v0 != v3 && v0 != v4 &&
       v1 != v2 && v1 != v3 && v1 != v4 &&
       v2 != v3 && v2 != v4 && v3 != v4 then
      let c0 := k8EdgeColor v0 v1
      !(k8EdgeColor v1 v2 == c0 && k8EdgeColor v2 v3 == c0 &&
        k8EdgeColor v3 v4 == c0 && k8EdgeColor v4 v0 == c0)
    else true

/-- Theorem 5 (Finite K_8 Witness via `decide`): K_8 admits a 3-edge-coloring with zero
    monochromatic C_3 and zero monochromatic C_5, establishing R({C_3, C_5}; 3) >= 9. -/
theorem k8_three_bipartite_c3_c5_free :
    k8NoMonoC3 = true ∧ k8NoMonoC5 = true := by
  decide

#print axioms w2_lower_bound_all_a
#print axioms k8_three_bipartite_c3_c5_free

end AlpLab.Weighted3ApAndOddCycleRamsey
