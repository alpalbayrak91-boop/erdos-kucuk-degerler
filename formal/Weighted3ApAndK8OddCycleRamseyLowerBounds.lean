/-
SPDX-License-Identifier: MIT
STRAT-A422853472 (KONU-4-ONCU-ARGE-VITRIN)
Pure-Init Lean 4.36.0 (--trust=0, zero Mathlib, zero sorry; w2_upper_bound_4a_plus_5_all_a uses only [propext, Quot.sound], lower-bound/K8 theorems use standard [propext, Classical.choice, Quot.sound])
Universal Lower-Bound AND Universal Upper-Bound Theorems for Translation-Invariant
Injective Weighted 3-AP Rado Numbers W_2(a) on x + a * y = (a + 1) * z (x != y)
for ALL infinitely many a >= 1, proving the exact closed-form W_2(a) = 4a + 5
for all a >= 1 with a % 4 != 0 (and 4a + 3 <= W_2(a) <= 4a + 5 for all 4 | a),
plus K_8 3-Bipartite {C_3, C_5}-Free Witness proving R({C_3, C_5}; 3) >= 9.

Methodological honesty note:
- Theorems 1-6 (all W_2(a) lower-bound, 15-point/19-triple upper-bound, and exact
  closed-form theorems) are universally quantified over ALL natural numbers a >= 1
  and proved constructively via algebraic step-decomposition, Presburger `omega`,
  and an explicit 34-leaf unit-propagation DPLL refutation (ZERO `decide`).
- Theorem 7 (`k8_three_bipartite_c3_c5_free`) verifies the finite 8-vertex K_8
  3-bipartite bitwise-XOR coloring witness via `decide`.
-/

namespace AlpLab.Weighted3ApAndOddCycleRamsey

def period4Color (t : Nat) : Nat :=
  ((t - 1) / 2) % 2

def halfFlipOddColor (a t : Nat) : Nat :=
  if t <= 2 * a + 2 then (t - 1) % 2 else t % 2

def fiveBlockDiv4Color (a t : Nat) : Nat :=
  if t <= a then (t - 1) % 2
  else if t <= 2 * a then t % 2
  else if t <= 2 * a + 2 then (t - 1) % 2
  else if t <= 3 * a + 2 then t % 2
  else (t - 1) % 2

def canonicalW2Color (a t : Nat) : Nat :=
  if a % 4 == 0 then fiveBlockDiv4Color a t
  else if a % 4 == 3 then halfFlipOddColor a t
  else period4Color t

def optimalSatHorizon (a : Nat) : Nat :=
  if a % 4 == 0 then 4 * a + 2 else 4 * a + 4

theorem fiveblock_char (a t : Nat) :
    ((t <= a ∨ (2 * a + 1 <= t ∧ t <= 2 * a + 2) ∨ 3 * a + 3 <= t) ∧ fiveBlockDiv4Color a t = (t - 1) % 2) ∨
    (((a + 1 <= t ∧ t <= 2 * a) ∨ (2 * a + 3 <= t ∧ t <= 3 * a + 2)) ∧ fiveBlockDiv4Color a t = t % 2) := by
  unfold fiveBlockDiv4Color
  split
  · left; refine ⟨Or.inl ‹_›, rfl⟩
  · split
    · right; refine ⟨Or.inl ⟨by omega, ‹_›⟩, rfl⟩
    · split
      · left; refine ⟨Or.inr (Or.inl ⟨by omega, ‹_›⟩), rfl⟩
      · split
        · right; refine ⟨Or.inr ⟨by omega, ‹_›⟩, rfl⟩
        · left; refine ⟨Or.inr (Or.inr (by omega)), rfl⟩

theorem halfflip_char (a t : Nat) :
    (t <= 2 * a + 2 ∧ halfFlipOddColor a t = (t - 1) % 2) ∨
    (2 * a + 3 <= t ∧ halfFlipOddColor a t = t % 2) := by
  unfold halfFlipOddColor
  split
  · left; exact ⟨‹_›, rfl⟩
  · right; exact ⟨by omega, rfl⟩

theorem weighted3ap_step_decomposition (a x y z : Nat)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    (∃ d : Nat, 1 <= d ∧ z = y + d ∧ x = y + d + d * a) ∨
    (∃ d : Nat, 1 <= d ∧ z = x + d * a ∧ y = x + d + d * a) := by
  by_cases hyz : y < z
  · left
    refine ⟨z - y, by omega, by omega, ?_⟩
    have hz_eq : y + (z - y) = z := by omega
    have h1 : x + a * y = (a + 1) * (y + (z - y)) := by
      rw [hz_eq]; exact heq
    rw [Nat.left_distrib, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at h1
    have hcomm : a * (z - y) = (z - y) * a := Nat.mul_comm a (z - y)
    rw [hcomm] at h1
    omega
  · by_cases hzy : z < y
    · right
      have hy_eq : z + (y - z) = y := by omega
      have h2 : x + a * (z + (y - z)) = (a + 1) * z := by
        rw [hy_eq]; exact heq
      rw [Nat.left_distrib, Nat.add_mul, Nat.one_mul] at h2
      have hcomm : a * (y - z) = (y - z) * a := Nat.mul_comm a (y - z)
      rw [hcomm] at h2
      refine ⟨y - z, by omega, by omega, by omega⟩
    · have heq_yz : y = z := by omega
      subst heq_yz
      rw [Nat.add_mul, Nat.one_mul] at heq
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

theorem period4_step_plus_no_mono (a u d : Nat)
    (ha : a % 4 = 1 ∨ a % 4 = 2)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (period4Color u = period4Color (u + d) ∧
       period4Color (u + d) = period4Color (u + d + d * a)) := by
  rcases step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢; unfold period4Color; omega
  · unfold period4Color; omega
  · unfold period4Color; omega

theorem period4_step_minus_no_mono (a u d : Nat)
    (ha : a % 4 = 1 ∨ a % 4 = 2)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (period4Color u = period4Color (u + d * a) ∧
       period4Color (u + d * a) = period4Color (u + d + d * a)) := by
  rcases step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢; unfold period4Color; omega
  · unfold period4Color; omega
  · unfold period4Color; omega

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
    exact period4_step_plus_no_mono a y d ha hy1 hd1 hxn ⟨h2, h2.symm.trans h1.symm⟩
  · subst hzx; subst hyx
    intro ⟨h1, h2⟩
    exact period4_step_minus_no_mono a x d ha hx1 hd1 hyn ⟨h1.trans h2, h2.symm⟩

theorem halfflip_odd_step_plus_no_mono (a u d : Nat)
    (ha : a % 2 = 1)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (halfFlipOddColor a u = halfFlipOddColor a (u + d) ∧
       halfFlipOddColor a (u + d) = halfFlipOddColor a (u + d + d * a)) := by
  rcases step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    rcases halfflip_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases halfflip_char a (u + 1) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases halfflip_char a (u + 1 + a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases halfflip_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases halfflip_char a (u + 2) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases halfflip_char a (u + 2 + 2 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases halfflip_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases halfflip_char a (u + 3) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases halfflip_char a (u + 3 + 3 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega

theorem halfflip_odd_step_minus_no_mono (a u d : Nat)
    (ha : a % 2 = 1)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 4) :
    ¬ (halfFlipOddColor a u = halfFlipOddColor a (u + d * a) ∧
       halfFlipOddColor a (u + d * a) = halfFlipOddColor a (u + d + d * a)) := by
  rcases step_le_three_of_le_4a_plus_4 a u d hu1 hd1 hub with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    rcases halfflip_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases halfflip_char a (u + a) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases halfflip_char a (u + 1 + a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases halfflip_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases halfflip_char a (u + 2 * a) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases halfflip_char a (u + 2 + 2 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases halfflip_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases halfflip_char a (u + 3 * a) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases halfflip_char a (u + 3 + 3 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega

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
    exact halfflip_odd_step_plus_no_mono a y d ha hy1 hd1 hxn ⟨h2, h2.symm.trans h1.symm⟩
  · subst hzx; subst hyx
    intro ⟨h1, h2⟩
    exact halfflip_odd_step_minus_no_mono a x d ha hx1 hd1 hyn ⟨h1.trans h2, h2.symm⟩

theorem fiveblock_div4_step_plus_no_mono (a u d : Nat)
    (_ha_pos : 1 <= a) (ha4 : a % 4 = 0)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 2) :
    ¬ (fiveBlockDiv4Color a u = fiveBlockDiv4Color a (u + d) ∧
       fiveBlockDiv4Color a (u + d) = fiveBlockDiv4Color a (u + d + d * a)) := by
  rcases step_le_three_of_le_4a_plus_2 a u d hu1 hd1 hub with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    rcases fiveblock_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases fiveblock_char a (u + 1) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases fiveblock_char a (u + 1 + a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases fiveblock_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases fiveblock_char a (u + 2) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases fiveblock_char a (u + 2 + 2 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases fiveblock_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases fiveblock_char a (u + 3) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases fiveblock_char a (u + 3 + 3 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega

theorem fiveblock_div4_step_minus_no_mono (a u d : Nat)
    (_ha_pos : 1 <= a) (ha4 : a % 4 = 0)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= 4 * a + 2) :
    ¬ (fiveBlockDiv4Color a u = fiveBlockDiv4Color a (u + d * a) ∧
       fiveBlockDiv4Color a (u + d * a) = fiveBlockDiv4Color a (u + d + d * a)) := by
  rcases step_le_three_of_le_4a_plus_2 a u d hu1 hd1 hub with rfl | rfl | rfl
  · simp only [Nat.one_mul] at hub ⊢
    rcases fiveblock_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases fiveblock_char a (u + a) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases fiveblock_char a (u + 1 + a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases fiveblock_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases fiveblock_char a (u + 2 * a) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases fiveblock_char a (u + 2 + 2 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega
  · rcases fiveblock_char a u with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases fiveblock_char a (u + 3 * a) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rcases fiveblock_char a (u + 3 + 3 * a) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> omega

theorem w2_div4_fiveblock_lower_bound_universal (a x y z : Nat)
    (ha_pos : 1 <= a) (ha4 : a % 4 = 0)
    (hx1 : 1 <= x) (hxn : x <= 4 * a + 2)
    (hy1 : 1 <= y) (hyn : y <= 4 * a + 2)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    ¬ (fiveBlockDiv4Color a x = fiveBlockDiv4Color a y ∧
       fiveBlockDiv4Color a y = fiveBlockDiv4Color a z) := by
  rcases weighted3ap_step_decomposition a x y z hne heq with ⟨d, hd1, hzy, hxy⟩ | ⟨d, hd1, hzx, hyx⟩
  · subst hzy; subst hxy
    intro ⟨h1, h2⟩
    exact fiveblock_div4_step_plus_no_mono a y d ha_pos ha4 hy1 hd1 hxn ⟨h2, h2.symm.trans h1.symm⟩
  · subst hzx; subst hyx
    intro ⟨h1, h2⟩
    exact fiveblock_div4_step_minus_no_mono a x d ha_pos ha4 hx1 hd1 hyn ⟨h1.trans h2, h2.symm⟩

theorem w2_lower_bound_all_a (a x y z : Nat)
    (ha_pos : 1 <= a)
    (hx1 : 1 <= x) (hxn : x <= optimalSatHorizon a)
    (hy1 : 1 <= y) (hyn : y <= optimalSatHorizon a)
    (hne : x ≠ y)
    (heq : x + a * y = (a + 1) * z) :
    ¬ (canonicalW2Color a x = canonicalW2Color a y ∧
       canonicalW2Color a y = canonicalW2Color a z) := by
  have hhor_and_col :
      (a % 4 = 0 ∧ optimalSatHorizon a = 4 * a + 2 ∧
        canonicalW2Color a x = fiveBlockDiv4Color a x ∧
        canonicalW2Color a y = fiveBlockDiv4Color a y ∧
        canonicalW2Color a z = fiveBlockDiv4Color a z) ∨
      (a % 4 = 3 ∧ optimalSatHorizon a = 4 * a + 4 ∧
        canonicalW2Color a x = halfFlipOddColor a x ∧
        canonicalW2Color a y = halfFlipOddColor a y ∧
        canonicalW2Color a z = halfFlipOddColor a z) ∨
      ((a % 4 = 1 ∨ a % 4 = 2) ∧ optimalSatHorizon a = 4 * a + 4 ∧
        canonicalW2Color a x = period4Color x ∧
        canonicalW2Color a y = period4Color y ∧
        canonicalW2Color a z = period4Color z) := by
    unfold canonicalW2Color optimalSatHorizon
    by_cases h0 : a % 4 = 0
    · have hb0 : (a % 4 == 0) = true := beq_iff_eq.mpr h0
      left
      refine ⟨h0, by rw [hb0]; rfl, by rw [hb0]; rfl, by rw [hb0]; rfl, by rw [hb0]; rfl⟩
    · have hb0 : (a % 4 == 0) = false := by
        cases h : (a % 4 == 0)
        · rfl
        · exact False.elim (h0 (beq_iff_eq.mp h))
      by_cases h3 : a % 4 = 3
      · have hb3 : (a % 4 == 3) = true := beq_iff_eq.mpr h3
        right; left
        refine ⟨h3, by rw [hb0]; rfl, by rw [hb0, hb3]; rfl, by rw [hb0, hb3]; rfl, by rw [hb0, hb3]; rfl⟩
      · have hb3 : (a % 4 == 3) = false := by
          cases h : (a % 4 == 3)
          · rfl
          · exact False.elim (h3 (beq_iff_eq.mp h))
        right; right
        refine ⟨by omega, by rw [hb0]; rfl, by rw [hb0, hb3]; rfl, by rw [hb0, hb3]; rfl, by rw [hb0, hb3]; rfl⟩
  rcases hhor_and_col with ⟨h0, hh, cx, cy, cz⟩ | ⟨h3, hh, cx, cy, cz⟩ | ⟨h12, hh, cx, cy, cz⟩
  · rw [hh] at hxn hyn; rw [cx, cy, cz]
    exact w2_div4_fiveblock_lower_bound_universal a x y z ha_pos h0 hx1 hxn hy1 hyn hne heq
  · rw [hh] at hxn hyn; rw [cx, cy, cz]
    exact w2_odd_halfflip_lower_bound_universal a x y z (by omega) hx1 hxn hy1 hyn hne heq
  · rw [hh] at hxn hyn; rw [cx, cy, cz]
    exact w2_period4_lower_bound_universal a x y z h12 hx1 hxn hy1 hyn hne heq

theorem nomono_conflict_true {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hx : x = true) (hy : y = true) (hz : z = true) : False := by
  subst hx; subst hy; subst hz; contradiction

theorem nomono_conflict_false {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hx : x = false) (hy : y = false) (hz : z = false) : False := by
  subst hx; subst hy; subst hz; contradiction

theorem nomono_unit1_false {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hy : y = true) (hz : z = true) : x = false := by
  subst hy; subst hz; cases x <;> first | rfl | contradiction

theorem nomono_unit2_false {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hx : x = true) (hz : z = true) : y = false := by
  subst hx; subst hz; cases y <;> first | rfl | contradiction

theorem nomono_unit3_false {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hx : x = true) (hy : y = true) : z = false := by
  subst hx; subst hy; cases z <;> first | rfl | contradiction

theorem nomono_unit1_true {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hy : y = false) (hz : z = false) : x = true := by
  subst hy; subst hz; cases x <;> first | rfl | contradiction

theorem nomono_unit2_true {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hx : x = false) (hz : z = false) : y = true := by
  subst hx; subst hz; cases y <;> first | rfl | contradiction

theorem nomono_unit3_true {x y z : Bool} (h : !((x == y) && (y == z)) = true)
    (hx : x = false) (hy : y = false) : z = true := by
  subst hx; subst hy; cases z <;> first | rfl | contradiction

theorem gadget19_bool_unsat (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool)
    (ht0 : !((b1 == b3) && (b3 == b2)) = true)
    (ht1 : !((b2 == b5) && (b5 == b4)) = true)
    (ht2 : !((b3 == b6) && (b6 == b5)) = true)
    (ht3 : !((b4 == b8) && (b8 == b7)) = true)
    (ht4 : !((b6 == b10) && (b10 == b9)) = true)
    (ht5 : !((b7 == b12) && (b12 == b11)) = true)
    (ht6 : !((b8 == b13) && (b13 == b12)) = true)
    (ht7 : !((b9 == b14) && (b14 == b13)) = true)
    (ht8 : !((b10 == b15) && (b15 == b14)) = true)
    (ht9 : !((b1 == b6) && (b6 == b4)) = true)
    (ht10 : !((b2 == b9) && (b9 == b7)) = true)
    (ht11 : !((b3 == b10) && (b10 == b8)) = true)
    (ht12 : !((b4 == b13) && (b13 == b11)) = true)
    (ht13 : !((b5 == b14) && (b14 == b12)) = true)
    (ht14 : !((b6 == b15) && (b15 == b13)) = true)
    (ht15 : !((b1 == b10) && (b10 == b7)) = true)
    (ht16 : !((b2 == b14) && (b14 == b11)) = true)
    (ht17 : !((b3 == b15) && (b15 == b12)) = true)
    (ht18 : !((b1 == b15) && (b15 == b11)) = true) :
    False := by
  cases hb1 : b1
  ·
    cases hb3 : b3
    ·
      have hb2 : b2 = true := nomono_unit3_true ht0 hb1 hb3
      cases hb4 : b4
      ·
        have hb6 : b6 = true := nomono_unit2_true ht9 hb1 hb4
        cases hb7 : b7
        ·
          have hb8 : b8 = true := nomono_unit2_true ht3 hb4 hb7
          have hb10 : b10 = true := nomono_unit2_true ht15 hb1 hb7
          have hb9 : b9 = false := nomono_unit3_false ht4 hb6 hb10
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb14 : b14 = false := nomono_unit2_false ht16 hb2 hb11
            have hb15 : b15 = true := nomono_unit2_true ht17 hb3 hb12
            have hb13 : b13 = true := nomono_unit3_true ht7 hb9 hb14
            have hb5 : b5 = true := nomono_unit1_true ht13 hb14 hb12
            exact nomono_conflict_true ht14 hb6 hb15 hb13
          ·
            have hb13 : b13 = false := nomono_unit2_false ht6 hb8 hb12
            have hb14 : b14 = true := nomono_unit2_true ht7 hb9 hb13
            have hb15 : b15 = false := nomono_unit2_false ht8 hb10 hb14
            have hb11 : b11 = true := nomono_unit3_true ht12 hb4 hb13
            have hb5 : b5 = false := nomono_unit1_false ht13 hb14 hb12
            exact nomono_conflict_true ht16 hb2 hb14 hb11
        ·
          have hb9 : b9 = false := nomono_unit2_false ht10 hb2 hb7
          cases hb12 : b12
          ·
            have hb15 : b15 = true := nomono_unit2_true ht17 hb3 hb12
            have hb13 : b13 = false := nomono_unit3_false ht14 hb6 hb15
            have hb8 : b8 = true := nomono_unit1_true ht6 hb13 hb12
            have hb14 : b14 = true := nomono_unit2_true ht7 hb9 hb13
            have hb10 : b10 = false := nomono_unit1_false ht8 hb15 hb14
            have hb11 : b11 = true := nomono_unit3_true ht12 hb4 hb13
            exact nomono_conflict_true ht16 hb2 hb14 hb11
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb13 : b13 = true := nomono_unit2_true ht12 hb4 hb11
            have hb15 : b15 = false := nomono_unit2_false ht14 hb6 hb13
            exact nomono_conflict_false ht18 hb1 hb15 hb11
      ·
        have hb5 : b5 = false := nomono_unit2_false ht1 hb2 hb4
        have hb6 : b6 = true := nomono_unit2_true ht2 hb3 hb5
        cases hb7 : b7
        ·
          have hb10 : b10 = true := nomono_unit2_true ht15 hb1 hb7
          have hb9 : b9 = false := nomono_unit3_false ht4 hb6 hb10
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb13 : b13 = false := nomono_unit2_false ht12 hb4 hb11
            have hb14 : b14 = true := nomono_unit2_true ht13 hb5 hb12
            exact nomono_conflict_true ht16 hb2 hb14 hb11
          ·
            cases hb13 : b13
            ·
              have hb14 : b14 = true := nomono_unit2_true ht7 hb9 hb13
              have hb15 : b15 = false := nomono_unit2_false ht8 hb10 hb14
              have hb11 : b11 = false := nomono_unit3_false ht16 hb2 hb14
              exact nomono_conflict_false ht18 hb1 hb15 hb11
            ·
              have hb8 : b8 = false := nomono_unit1_false ht6 hb13 hb12
              have hb11 : b11 = false := nomono_unit3_false ht12 hb4 hb13
              have hb15 : b15 = false := nomono_unit2_false ht14 hb6 hb13
              exact nomono_conflict_false ht18 hb1 hb15 hb11
        ·
          have hb8 : b8 = false := nomono_unit2_false ht3 hb4 hb7
          have hb9 : b9 = false := nomono_unit2_false ht10 hb2 hb7
          have hb10 : b10 = true := nomono_unit2_true ht11 hb3 hb8
          cases hb12 : b12
          ·
            have hb13 : b13 = true := nomono_unit2_true ht6 hb8 hb12
            have hb11 : b11 = false := nomono_unit3_false ht12 hb4 hb13
            have hb14 : b14 = true := nomono_unit2_true ht13 hb5 hb12
            have hb15 : b15 = false := nomono_unit2_false ht14 hb6 hb13
            exact nomono_conflict_false ht17 hb3 hb15 hb12
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb15 : b15 = true := nomono_unit2_true ht18 hb1 hb11
            have hb14 : b14 = false := nomono_unit3_false ht8 hb10 hb15
            have hb13 : b13 = false := nomono_unit3_false ht14 hb6 hb15
            exact nomono_conflict_false ht7 hb9 hb14 hb13
    ·
      cases hb4 : b4
      ·
        have hb6 : b6 = true := nomono_unit2_true ht9 hb1 hb4
        have hb5 : b5 = false := nomono_unit3_false ht2 hb3 hb6
        have hb2 : b2 = true := nomono_unit1_true ht1 hb5 hb4
        cases hb7 : b7
        ·
          have hb8 : b8 = true := nomono_unit2_true ht3 hb4 hb7
          have hb10 : b10 = false := nomono_unit2_false ht11 hb3 hb8
          exact nomono_conflict_false ht15 hb1 hb10 hb7
        ·
          have hb9 : b9 = false := nomono_unit2_false ht10 hb2 hb7
          cases hb12 : b12
          ·
            have hb14 : b14 = true := nomono_unit2_true ht13 hb5 hb12
            have hb11 : b11 = false := nomono_unit3_false ht16 hb2 hb14
            have hb15 : b15 = true := nomono_unit2_true ht18 hb1 hb11
            have hb10 : b10 = false := nomono_unit1_false ht8 hb15 hb14
            have hb13 : b13 = true := nomono_unit2_true ht12 hb4 hb11
            exact nomono_conflict_true ht14 hb6 hb15 hb13
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb13 : b13 = true := nomono_unit2_true ht12 hb4 hb11
            have hb15 : b15 = false := nomono_unit2_false ht14 hb6 hb13
            exact nomono_conflict_false ht18 hb1 hb15 hb11
      ·
        cases hb7 : b7
        ·
          have hb10 : b10 = true := nomono_unit2_true ht15 hb1 hb7
          have hb8 : b8 = false := nomono_unit3_false ht11 hb3 hb10
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb13 : b13 = true := nomono_unit2_true ht6 hb8 hb12
            exact nomono_conflict_true ht12 hb4 hb13 hb11
          ·
            have hb15 : b15 = false := nomono_unit2_false ht17 hb3 hb12
            have hb11 : b11 = true := nomono_unit3_true ht18 hb1 hb15
            have hb13 : b13 = false := nomono_unit2_false ht12 hb4 hb11
            have hb6 : b6 = true := nomono_unit1_true ht14 hb15 hb13
            have hb5 : b5 = false := nomono_unit3_false ht2 hb3 hb6
            have hb9 : b9 = false := nomono_unit3_false ht4 hb6 hb10
            have hb14 : b14 = true := nomono_unit2_true ht7 hb9 hb13
            have hb2 : b2 = true := nomono_unit1_true ht10 hb9 hb7
            exact nomono_conflict_true ht16 hb2 hb14 hb11
        ·
          have hb8 : b8 = false := nomono_unit2_false ht3 hb4 hb7
          cases hb12 : b12
          ·
            have hb13 : b13 = true := nomono_unit2_true ht6 hb8 hb12
            have hb11 : b11 = false := nomono_unit3_false ht12 hb4 hb13
            have hb15 : b15 = true := nomono_unit2_true ht18 hb1 hb11
            have hb6 : b6 = false := nomono_unit1_false ht14 hb15 hb13
            cases hb14 : b14
            ·
              have hb5 : b5 = true := nomono_unit1_true ht13 hb14 hb12
              have hb2 : b2 = true := nomono_unit1_true ht16 hb14 hb11
              exact nomono_conflict_true ht1 hb2 hb5 hb4
            ·
              have hb9 : b9 = false := nomono_unit1_false ht7 hb14 hb13
              have hb10 : b10 = false := nomono_unit1_false ht8 hb15 hb14
              exact nomono_conflict_false ht4 hb6 hb10 hb9
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb15 : b15 = false := nomono_unit2_false ht17 hb3 hb12
            exact nomono_conflict_false ht18 hb1 hb15 hb11
  ·
    cases hb3 : b3
    ·
      cases hb4 : b4
      ·
        cases hb7 : b7
        ·
          have hb8 : b8 = true := nomono_unit2_true ht3 hb4 hb7
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb15 : b15 = true := nomono_unit2_true ht17 hb3 hb12
            exact nomono_conflict_true ht18 hb1 hb15 hb11
          ·
            have hb13 : b13 = false := nomono_unit2_false ht6 hb8 hb12
            have hb11 : b11 = true := nomono_unit3_true ht12 hb4 hb13
            have hb15 : b15 = false := nomono_unit2_false ht18 hb1 hb11
            have hb6 : b6 = true := nomono_unit1_true ht14 hb15 hb13
            cases hb14 : b14
            ·
              have hb9 : b9 = true := nomono_unit1_true ht7 hb14 hb13
              have hb10 : b10 = true := nomono_unit1_true ht8 hb15 hb14
              exact nomono_conflict_true ht4 hb6 hb10 hb9
            ·
              have hb5 : b5 = false := nomono_unit1_false ht13 hb14 hb12
              have hb2 : b2 = false := nomono_unit1_false ht16 hb14 hb11
              exact nomono_conflict_false ht1 hb2 hb5 hb4
        ·
          have hb10 : b10 = false := nomono_unit2_false ht15 hb1 hb7
          have hb8 : b8 = true := nomono_unit3_true ht11 hb3 hb10
          cases hb12 : b12
          ·
            have hb15 : b15 = true := nomono_unit2_true ht17 hb3 hb12
            have hb11 : b11 = false := nomono_unit3_false ht18 hb1 hb15
            have hb13 : b13 = true := nomono_unit2_true ht12 hb4 hb11
            have hb6 : b6 = false := nomono_unit1_false ht14 hb15 hb13
            have hb5 : b5 = true := nomono_unit3_true ht2 hb3 hb6
            have hb9 : b9 = true := nomono_unit3_true ht4 hb6 hb10
            have hb14 : b14 = false := nomono_unit2_false ht7 hb9 hb13
            have hb2 : b2 = false := nomono_unit1_false ht10 hb9 hb7
            exact nomono_conflict_false ht16 hb2 hb14 hb11
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb13 : b13 = false := nomono_unit2_false ht6 hb8 hb12
            exact nomono_conflict_false ht12 hb4 hb13 hb11
      ·
        have hb6 : b6 = false := nomono_unit2_false ht9 hb1 hb4
        have hb5 : b5 = true := nomono_unit3_true ht2 hb3 hb6
        have hb2 : b2 = false := nomono_unit1_false ht1 hb5 hb4
        cases hb7 : b7
        ·
          have hb9 : b9 = true := nomono_unit2_true ht10 hb2 hb7
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb13 : b13 = false := nomono_unit2_false ht12 hb4 hb11
            have hb15 : b15 = true := nomono_unit2_true ht14 hb6 hb13
            exact nomono_conflict_true ht18 hb1 hb15 hb11
          ·
            have hb14 : b14 = false := nomono_unit2_false ht13 hb5 hb12
            have hb11 : b11 = true := nomono_unit3_true ht16 hb2 hb14
            have hb15 : b15 = false := nomono_unit2_false ht18 hb1 hb11
            have hb10 : b10 = true := nomono_unit1_true ht8 hb15 hb14
            have hb13 : b13 = false := nomono_unit2_false ht12 hb4 hb11
            exact nomono_conflict_false ht14 hb6 hb15 hb13
        ·
          have hb8 : b8 = false := nomono_unit2_false ht3 hb4 hb7
          have hb10 : b10 = true := nomono_unit2_true ht11 hb3 hb8
          exact nomono_conflict_true ht15 hb1 hb10 hb7
    ·
      have hb2 : b2 = false := nomono_unit3_false ht0 hb1 hb3
      cases hb4 : b4
      ·
        have hb5 : b5 = true := nomono_unit2_true ht1 hb2 hb4
        have hb6 : b6 = false := nomono_unit2_false ht2 hb3 hb5
        cases hb7 : b7
        ·
          have hb8 : b8 = true := nomono_unit2_true ht3 hb4 hb7
          have hb9 : b9 = true := nomono_unit2_true ht10 hb2 hb7
          have hb10 : b10 = false := nomono_unit2_false ht11 hb3 hb8
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb15 : b15 = false := nomono_unit2_false ht18 hb1 hb11
            have hb14 : b14 = true := nomono_unit3_true ht8 hb10 hb15
            have hb13 : b13 = true := nomono_unit3_true ht14 hb6 hb15
            exact nomono_conflict_true ht7 hb9 hb14 hb13
          ·
            have hb13 : b13 = false := nomono_unit2_false ht6 hb8 hb12
            have hb11 : b11 = true := nomono_unit3_true ht12 hb4 hb13
            have hb14 : b14 = false := nomono_unit2_false ht13 hb5 hb12
            have hb15 : b15 = true := nomono_unit2_true ht14 hb6 hb13
            exact nomono_conflict_true ht17 hb3 hb15 hb12
        ·
          have hb10 : b10 = false := nomono_unit2_false ht15 hb1 hb7
          have hb9 : b9 = true := nomono_unit3_true ht4 hb6 hb10
          cases hb12 : b12
          ·
            cases hb13 : b13
            ·
              have hb8 : b8 = true := nomono_unit1_true ht6 hb13 hb12
              have hb11 : b11 = true := nomono_unit3_true ht12 hb4 hb13
              have hb15 : b15 = true := nomono_unit2_true ht14 hb6 hb13
              exact nomono_conflict_true ht18 hb1 hb15 hb11
            ·
              have hb14 : b14 = false := nomono_unit2_false ht7 hb9 hb13
              have hb15 : b15 = true := nomono_unit2_true ht8 hb10 hb14
              have hb11 : b11 = true := nomono_unit3_true ht16 hb2 hb14
              exact nomono_conflict_true ht18 hb1 hb15 hb11
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb13 : b13 = true := nomono_unit2_true ht12 hb4 hb11
            have hb14 : b14 = false := nomono_unit2_false ht13 hb5 hb12
            exact nomono_conflict_false ht16 hb2 hb14 hb11
      ·
        have hb6 : b6 = false := nomono_unit2_false ht9 hb1 hb4
        cases hb7 : b7
        ·
          have hb9 : b9 = true := nomono_unit2_true ht10 hb2 hb7
          cases hb12 : b12
          ·
            have hb11 : b11 = true := nomono_unit3_true ht5 hb7 hb12
            have hb13 : b13 = false := nomono_unit2_false ht12 hb4 hb11
            have hb15 : b15 = true := nomono_unit2_true ht14 hb6 hb13
            exact nomono_conflict_true ht18 hb1 hb15 hb11
          ·
            have hb15 : b15 = false := nomono_unit2_false ht17 hb3 hb12
            have hb13 : b13 = true := nomono_unit3_true ht14 hb6 hb15
            have hb8 : b8 = false := nomono_unit1_false ht6 hb13 hb12
            have hb14 : b14 = false := nomono_unit2_false ht7 hb9 hb13
            have hb10 : b10 = true := nomono_unit1_true ht8 hb15 hb14
            have hb11 : b11 = false := nomono_unit3_false ht12 hb4 hb13
            exact nomono_conflict_false ht16 hb2 hb14 hb11
        ·
          have hb8 : b8 = false := nomono_unit2_false ht3 hb4 hb7
          have hb10 : b10 = false := nomono_unit2_false ht15 hb1 hb7
          have hb9 : b9 = true := nomono_unit3_true ht4 hb6 hb10
          cases hb12 : b12
          ·
            have hb13 : b13 = true := nomono_unit2_true ht6 hb8 hb12
            have hb14 : b14 = false := nomono_unit2_false ht7 hb9 hb13
            have hb15 : b15 = true := nomono_unit2_true ht8 hb10 hb14
            have hb11 : b11 = false := nomono_unit3_false ht12 hb4 hb13
            have hb5 : b5 = true := nomono_unit1_true ht13 hb14 hb12
            exact nomono_conflict_false ht16 hb2 hb14 hb11
          ·
            have hb11 : b11 = false := nomono_unit3_false ht5 hb7 hb12
            have hb14 : b14 = true := nomono_unit2_true ht16 hb2 hb11
            have hb15 : b15 = false := nomono_unit2_false ht17 hb3 hb12
            have hb13 : b13 = false := nomono_unit3_false ht7 hb9 hb14
            have hb5 : b5 = false := nomono_unit1_false ht13 hb14 hb12
            exact nomono_conflict_false ht14 hb6 hb15 hb13

theorem tminus_weighted3ap_identity (a u d : Nat) :
    u + a * (u + (a + 1) * d) = (a + 1) * (u + d * a) := by
  have h1 : a * (u + (a + 1) * d) = a * u + a * ((a + 1) * d) := Nat.left_distrib a u ((a + 1) * d)
  have h2 : (a + 1) * d = a * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : a * (a * d + d) = a * (a * d) + a * d := Nat.left_distrib a (a * d) d
  have h4 : (a + 1) * (u + d * a) = a * u + a * (d * a) + (u + d * a) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.left_distrib]
  have h5 : d * a = a * d := Nat.mul_comm d a
  rw [h1, h2, h3, h4, h5]
  omega

def HasMonoTriple (a : Nat) (col : Nat -> Bool) : Prop :=
  ∃ x y z : Nat,
    1 <= x ∧ x <= 4 * a + 5 ∧
    1 <= y ∧ y <= 4 * a + 5 ∧
    1 <= z ∧ z <= 4 * a + 5 ∧
    x ≠ y ∧ x + a * y = (a + 1) * z ∧
    col x = col y ∧ col y = col z

theorem mk_tminus_witness (a u d x y z : Nat) (col : Nat -> Bool)
    (hx_eq : x = u)
    (hy_eq : u + d + d * a = y)
    (hz_eq : u + d * a = z)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : y <= 4 * a + 5)
    (hnot : ¬ (!((col x == col y) && (col y == col z)) = true)) :
    HasMonoTriple a col := by
  have hm : col x = col y ∧ col y = col z := by
    cases hcx : col x <;> cases hcy : col y <;> cases hcz : col z <;> simp [hcx, hcy, hcz] at hnot ⊢
  refine ⟨x, y, z, by omega, by omega, by omega, hub, by omega, by omega, by omega, ?_, hm.1, hm.2⟩
  have hid := tminus_weighted3ap_identity a u d
  have hy2 : u + (a + 1) * d = y := by
    rw [Nat.add_mul, Nat.one_mul]; have hc : a * d = d * a := Nat.mul_comm a d; omega
  rw [hy2, hz_eq] at hid
  rw [hx_eq]
  exact hid

theorem w2_upper_bound_4a_plus_5_all_a (a : Nat) (ha_pos : 1 <= a) (col : Nat -> Bool) :
    HasMonoTriple a col := by
  have hw0 : ¬ (!((col (1) == col (a + 2)) && (col (a + 2) == col (a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (1) 1 (1) (a + 2) (a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw1 : ¬ (!((col (a + 1) == col (2 * a + 2)) && (col (2 * a + 2) == col (2 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (a + 1) 1 (a + 1) (2 * a + 2) (2 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw2 : ¬ (!((col (a + 2) == col (2 * a + 3)) && (col (2 * a + 3) == col (2 * a + 2))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (a + 2) 1 (a + 2) (2 * a + 3) (2 * a + 2) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw3 : ¬ (!((col (2 * a + 1) == col (3 * a + 2)) && (col (3 * a + 2) == col (3 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (2 * a + 1) 1 (2 * a + 1) (3 * a + 2) (3 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw4 : ¬ (!((col (2 * a + 3) == col (3 * a + 4)) && (col (3 * a + 4) == col (3 * a + 3))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (2 * a + 3) 1 (2 * a + 3) (3 * a + 4) (3 * a + 3) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw5 : ¬ (!((col (3 * a + 1) == col (4 * a + 2)) && (col (4 * a + 2) == col (4 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (3 * a + 1) 1 (3 * a + 1) (4 * a + 2) (4 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw6 : ¬ (!((col (3 * a + 2) == col (4 * a + 3)) && (col (4 * a + 3) == col (4 * a + 2))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (3 * a + 2) 1 (3 * a + 2) (4 * a + 3) (4 * a + 2) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw7 : ¬ (!((col (3 * a + 3) == col (4 * a + 4)) && (col (4 * a + 4) == col (4 * a + 3))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (3 * a + 3) 1 (3 * a + 3) (4 * a + 4) (4 * a + 3) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw8 : ¬ (!((col (3 * a + 4) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 4))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (3 * a + 4) 1 (3 * a + 4) (4 * a + 5) (4 * a + 4) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw9 : ¬ (!((col (1) == col (2 * a + 3)) && (col (2 * a + 3) == col (2 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (1) 2 (1) (2 * a + 3) (2 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw10 : ¬ (!((col (a + 1) == col (3 * a + 3)) && (col (3 * a + 3) == col (3 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (a + 1) 2 (a + 1) (3 * a + 3) (3 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw11 : ¬ (!((col (a + 2) == col (3 * a + 4)) && (col (3 * a + 4) == col (3 * a + 2))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (a + 2) 2 (a + 2) (3 * a + 4) (3 * a + 2) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw12 : ¬ (!((col (2 * a + 1) == col (4 * a + 3)) && (col (4 * a + 3) == col (4 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (2 * a + 1) 2 (2 * a + 1) (4 * a + 3) (4 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw13 : ¬ (!((col (2 * a + 2) == col (4 * a + 4)) && (col (4 * a + 4) == col (4 * a + 2))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (2 * a + 2) 2 (2 * a + 2) (4 * a + 4) (4 * a + 2) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw14 : ¬ (!((col (2 * a + 3) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 3))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (2 * a + 3) 2 (2 * a + 3) (4 * a + 5) (4 * a + 3) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw15 : ¬ (!((col (1) == col (3 * a + 4)) && (col (3 * a + 4) == col (3 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (1) 3 (1) (3 * a + 4) (3 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw16 : ¬ (!((col (a + 1) == col (4 * a + 4)) && (col (4 * a + 4) == col (4 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (a + 1) 3 (a + 1) (4 * a + 4) (4 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw17 : ¬ (!((col (a + 2) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 2))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (a + 2) 3 (a + 2) (4 * a + 5) (4 * a + 2) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw18 : ¬ (!((col (1) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 1))) = true) -> HasMonoTriple a col :=
    mk_tminus_witness a (1) 4 (1) (4 * a + 5) (4 * a + 1) col rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  if ht0 : (!((col (1) == col (a + 2)) && (col (a + 2) == col (a + 1))) = true) then
  if ht1 : (!((col (a + 1) == col (2 * a + 2)) && (col (2 * a + 2) == col (2 * a + 1))) = true) then
  if ht2 : (!((col (a + 2) == col (2 * a + 3)) && (col (2 * a + 3) == col (2 * a + 2))) = true) then
  if ht3 : (!((col (2 * a + 1) == col (3 * a + 2)) && (col (3 * a + 2) == col (3 * a + 1))) = true) then
  if ht4 : (!((col (2 * a + 3) == col (3 * a + 4)) && (col (3 * a + 4) == col (3 * a + 3))) = true) then
  if ht5 : (!((col (3 * a + 1) == col (4 * a + 2)) && (col (4 * a + 2) == col (4 * a + 1))) = true) then
  if ht6 : (!((col (3 * a + 2) == col (4 * a + 3)) && (col (4 * a + 3) == col (4 * a + 2))) = true) then
  if ht7 : (!((col (3 * a + 3) == col (4 * a + 4)) && (col (4 * a + 4) == col (4 * a + 3))) = true) then
  if ht8 : (!((col (3 * a + 4) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 4))) = true) then
  if ht9 : (!((col (1) == col (2 * a + 3)) && (col (2 * a + 3) == col (2 * a + 1))) = true) then
  if ht10 : (!((col (a + 1) == col (3 * a + 3)) && (col (3 * a + 3) == col (3 * a + 1))) = true) then
  if ht11 : (!((col (a + 2) == col (3 * a + 4)) && (col (3 * a + 4) == col (3 * a + 2))) = true) then
  if ht12 : (!((col (2 * a + 1) == col (4 * a + 3)) && (col (4 * a + 3) == col (4 * a + 1))) = true) then
  if ht13 : (!((col (2 * a + 2) == col (4 * a + 4)) && (col (4 * a + 4) == col (4 * a + 2))) = true) then
  if ht14 : (!((col (2 * a + 3) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 3))) = true) then
  if ht15 : (!((col (1) == col (3 * a + 4)) && (col (3 * a + 4) == col (3 * a + 1))) = true) then
  if ht16 : (!((col (a + 1) == col (4 * a + 4)) && (col (4 * a + 4) == col (4 * a + 1))) = true) then
  if ht17 : (!((col (a + 2) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 2))) = true) then
  if ht18 : (!((col (1) == col (4 * a + 5)) && (col (4 * a + 5) == col (4 * a + 1))) = true) then
    exact False.elim (gadget19_bool_unsat (col (1)) (col (a + 1)) (col (a + 2)) (col (2 * a + 1)) (col (2 * a + 2)) (col (2 * a + 3)) (col (3 * a + 1)) (col (3 * a + 2)) (col (3 * a + 3)) (col (3 * a + 4)) (col (4 * a + 1)) (col (4 * a + 2)) (col (4 * a + 3)) (col (4 * a + 4)) (col (4 * a + 5)) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14 ht15 ht16 ht17 ht18)
  else exact hw18 ht18
  else exact hw17 ht17
  else exact hw16 ht16
  else exact hw15 ht15
  else exact hw14 ht14
  else exact hw13 ht13
  else exact hw12 ht12
  else exact hw11 ht11
  else exact hw10 ht10
  else exact hw9 ht9
  else exact hw8 ht8
  else exact hw7 ht7
  else exact hw6 ht6
  else exact hw5 ht5
  else exact hw4 ht4
  else exact hw3 ht3
  else exact hw2 ht2
  else exact hw1 ht1
  else exact hw0 ht0

theorem w2_exact_closed_form_non_div4 (a : Nat) (ha_pos : 1 <= a) (hndiv4 : a % 4 ≠ 0) :
    (∃ col_lb : Nat -> Bool,
      ∀ x y z : Nat,
        1 <= x -> x <= 4 * a + 4 ->
        1 <= y -> y <= 4 * a + 4 ->
        x ≠ y -> x + a * y = (a + 1) * z ->
        ¬ (col_lb x = col_lb y ∧ col_lb y = col_lb z)) ∧
    (∀ col_ub : Nat -> Bool, HasMonoTriple a col_ub) := by
  constructor
  · refine ⟨fun t => canonicalW2Color a t == 1, ?_⟩
    intro x y z hx1 hxn hy1 hyn hne heq hmono
    have hhor : optimalSatHorizon a = 4 * a + 4 := by
      unfold optimalSatHorizon
      have hb0 : (a % 4 == 0) = false := by
        cases h : (a % 4 == 0)
        · rfl
        · exact False.elim (hndiv4 (beq_iff_eq.mp h))
      simp [hb0]
    have hxn' : x <= optimalSatHorizon a := by omega
    have hyn' : y <= optimalSatHorizon a := by omega
    have hnot := w2_lower_bound_all_a a x y z ha_pos hx1 hxn' hy1 hyn' hne heq
    have hbound : ∀ t : Nat, canonicalW2Color a t = 0 ∨ canonicalW2Color a t = 1 := by
      intro t
      unfold canonicalW2Color
      split
      · rcases fiveblock_char a t with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
      · split
        · rcases halfflip_char a t with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
        · unfold period4Color; omega
    apply hnot
    rcases hbound x with hcx | hcx <;>
    rcases hbound y with hcy | hcy <;>
    rcases hbound z with hcz | hcz <;>
    simp [hcx, hcy, hcz] at hmono ⊢
  · intro col_ub
    exact w2_upper_bound_4a_plus_5_all_a a ha_pos col_ub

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

theorem k8_three_bipartite_c3_c5_free :
    k8NoMonoC3 = true ∧ k8NoMonoC5 = true := by
  decide

#print axioms w2_lower_bound_all_a
#print axioms w2_upper_bound_4a_plus_5_all_a
#print axioms w2_exact_closed_form_non_div4
#print axioms k8_three_bipartite_c3_c5_free

end AlpLab.Weighted3ApAndOddCycleRamsey
