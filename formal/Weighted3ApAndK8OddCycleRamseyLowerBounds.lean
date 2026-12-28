/-
SPDX-License-Identifier: MIT
STRAT-A422853472 (KONU-4-ONCU-ARGE-VITRIN)
Pure-Init Lean 4.36.0 (--trust=0, zero Mathlib, zero sorry; w2_upper_bound_4a_plus_5_all_a uses only [propext, Quot.sound], lower-bound/K8 theorems use standard [propext, Classical.choice, Quot.sound])
Universal Lower-Bound AND Universal Upper-Bound Theorems for Translation-Invariant
Injective Weighted 3-AP Rado Numbers W_2(a) on x + a * y = (a + 1) * z (x != y)
for ALL infinitely many a >= 1, proving the COMPLETE piecewise exact closed-form
  W_2(a) = 4a + 3  if 4 | a,
  W_2(a) = 4a + 5  if 4 ∤ a,
for ALL a >= 1 (including w2_upper_bound_16k_plus_3_div4 via 4-row column
transfer-automaton R12 period-4 reduction, ZERO `decide`, Pure-Init Lean 4.36.0),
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


/-! ### Universal Upper Bound W_2(4k) <= 16k + 3 (ALL k >= 1, ZERO decide) -/

def HasMonoTripleWithin (a N : Nat) (col : Nat -> Bool) : Prop :=
  ∃ x y z : Nat,
    1 <= x ∧ x <= N ∧
    1 <= y ∧ y <= N ∧
    1 <= z ∧ z <= N ∧
    x ≠ y ∧ x + a * y = (a + 1) * z ∧
    col x = col y ∧ col y = col z

theorem tplus_weighted3ap_identity (a u d : Nat) :
    (u + (a + 1) * d) + a * u = (a + 1) * (u + d) := by
  have h1 : (a + 1) * (u + d) = (a + 1) * u + (a + 1) * d := Nat.left_distrib (a + 1) u d
  have h2 : (a + 1) * u = a * u + u := by rw [Nat.add_mul, Nat.one_mul]
  rw [h1, h2]
  omega

theorem not_mono_of_no_triple_tplus (a N u d : Nat) (col : Nat -> Bool)
    (hno : ¬ HasMonoTripleWithin a N col)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= N) :
    !((col u == col (u + d)) && (col (u + d) == col (u + d + d * a))) = true := by
  cases h1 : col u <;> cases h2 : col (u + d) <;> cases h3 : col (u + d + d * a)
  · exfalso; apply hno
    refine ⟨u + d + d * a, u, u + d, by omega, hub, hu1, by omega, by omega, by omega, by omega, ?_, by rw [h3, h1], by rw [h1, h2]⟩
    have hid := tplus_weighted3ap_identity a u d
    have hmul : (a + 1) * d = d + d * a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a d]; omega
    rw [hmul, ← Nat.add_assoc] at hid; exact hid
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso; apply hno
    refine ⟨u + d + d * a, u, u + d, by omega, hub, hu1, by omega, by omega, by omega, by omega, ?_, by rw [h3, h1], by rw [h1, h2]⟩
    have hid := tplus_weighted3ap_identity a u d
    have hmul : (a + 1) * d = d + d * a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a d]; omega
    rw [hmul, ← Nat.add_assoc] at hid; exact hid

theorem not_mono_of_no_triple_tminus (a N u d : Nat) (col : Nat -> Bool)
    (hno : ¬ HasMonoTripleWithin a N col)
    (hu1 : 1 <= u) (hd1 : 1 <= d) (hub : u + d + d * a <= N) :
    !((col u == col (u + d * a)) && (col (u + d * a) == col (u + d + d * a))) = true := by
  cases h1 : col u <;> cases h2 : col (u + d * a) <;> cases h3 : col (u + d + d * a)
  · exfalso; apply hno
    refine ⟨u, u + d + d * a, u + d * a, hu1, by omega, by omega, hub, by omega, by omega, by omega, ?_, by rw [h1, h3], by rw [h3, h2]⟩
    have hid := tminus_weighted3ap_identity a u d
    have hmul : (a + 1) * d = d + d * a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a d]; omega
    rw [hmul, ← Nat.add_assoc] at hid; exact hid
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso; apply hno
    refine ⟨u, u + d + d * a, u + d * a, hu1, by omega, by omega, hub, by omega, by omega, by omega, ?_, by rw [h1, h3], by rw [h3, h2]⟩
    have hid := tminus_weighted3ap_identity a u d
    have hmul : (a + 1) * d = d + d * a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a d]; omega
    rw [hmul, ← Nat.add_assoc] at hid; exact hid

structure Col4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
deriving DecidableEq

structure OkPair1 (u v : Col4) : Prop where
  p0 : !((u.b0 == v.b0) && (v.b0 == v.b1)) = true
  m0 : !((u.b0 == u.b1) && (u.b1 == v.b1)) = true
  p1 : !((u.b1 == v.b1) && (v.b1 == v.b2)) = true
  m1 : !((u.b1 == u.b2) && (u.b2 == v.b2)) = true
  p2 : !((u.b2 == v.b2) && (v.b2 == v.b3)) = true
  m2 : !((u.b2 == u.b3) && (u.b3 == v.b3)) = true

structure OkPair2 (u v : Col4) : Prop where
  p0 : !((u.b0 == v.b0) && (v.b0 == v.b2)) = true
  m0 : !((u.b0 == u.b2) && (u.b2 == v.b2)) = true
  p1 : !((u.b1 == v.b1) && (v.b1 == v.b3)) = true
  m1 : !((u.b1 == u.b3) && (u.b3 == v.b3)) = true

structure OkPair3 (u v : Col4) : Prop where
  p0 : !((u.b0 == v.b0) && (v.b0 == v.b3)) = true
  m0 : !((u.b0 == u.b3) && (u.b3 == v.b3)) = true

structure ValidWin3 (v0 v1 v2 : Col4) : Prop where
  h01 : OkPair1 v0 v1
  h12 : OkPair1 v1 v2
  h02 : OkPair2 v0 v2

structure StepWin3 (v0 v1 v2 v3 : Col4) : Prop where
  h23 : OkPair1 v2 v3
  h13 : OkPair2 v1 v3
  h03 : OkPair3 v0 v3

structure OkLeftExtra (v1 v2 v3 : Col4) (e1 e2 e3 : Bool) : Prop where
  p31 : !((v1.b3 == v2.b3) && (v2.b3 == e2)) = true
  m31 : !((v1.b3 == e1) && (e1 == e2)) = true
  p32 : !((v2.b3 == v3.b3) && (v3.b3 == e3)) = true
  m32 : !((v2.b3 == e2) && (e2 == e3)) = true
  p21 : !((v1.b2 == v3.b2) && (v3.b2 == e3)) = true
  m21 : !((v1.b2 == e1) && (e1 == e3)) = true

def shiftUpCol (v : Col4) (e : Bool) : Col4 :=
  ⟨v.b1, v.b2, v.b3, e⟩
inductive Core12
  | c0
  | c1
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
  | c8
  | c9
  | c10
  | c11

def coreCol0 : Core12 -> Col4
  | .c0 => ⟨false, false, true, true⟩
  | .c1 => ⟨false, false, true, true⟩
  | .c2 => ⟨false, true, false, true⟩
  | .c3 => ⟨false, true, false, true⟩
  | .c4 => ⟨false, true, true, false⟩
  | .c5 => ⟨false, true, true, false⟩
  | .c6 => ⟨true, false, false, true⟩
  | .c7 => ⟨true, false, false, true⟩
  | .c8 => ⟨true, false, true, false⟩
  | .c9 => ⟨true, false, true, false⟩
  | .c10 => ⟨true, true, false, false⟩
  | .c11 => ⟨true, true, false, false⟩

def coreCol1 : Core12 -> Col4
  | .c0 => ⟨false, true, true, false⟩
  | .c1 => ⟨true, true, false, false⟩
  | .c2 => ⟨false, true, false, true⟩
  | .c3 => ⟨true, false, true, false⟩
  | .c4 => ⟨true, false, false, true⟩
  | .c5 => ⟨true, true, false, false⟩
  | .c6 => ⟨false, false, true, true⟩
  | .c7 => ⟨false, true, true, false⟩
  | .c8 => ⟨false, true, false, true⟩
  | .c9 => ⟨true, false, true, false⟩
  | .c10 => ⟨false, false, true, true⟩
  | .c11 => ⟨true, false, false, true⟩

def coreCol2 : Core12 -> Col4
  | .c0 => ⟨true, true, false, false⟩
  | .c1 => ⟨false, false, true, true⟩
  | .c2 => ⟨true, false, true, false⟩
  | .c3 => ⟨true, false, true, false⟩
  | .c4 => ⟨false, true, true, false⟩
  | .c5 => ⟨true, false, false, true⟩
  | .c6 => ⟨false, true, true, false⟩
  | .c7 => ⟨true, false, false, true⟩
  | .c8 => ⟨false, true, false, true⟩
  | .c9 => ⟨false, true, false, true⟩
  | .c10 => ⟨true, true, false, false⟩
  | .c11 => ⟨false, false, true, true⟩

def nextCore : Core12 -> Core12
  | .c0 => .c5
  | .c1 => .c10
  | .c2 => .c3
  | .c3 => .c9
  | .c4 => .c7
  | .c5 => .c11
  | .c6 => .c0
  | .c7 => .c4
  | .c8 => .c2
  | .c9 => .c8
  | .c10 => .c1
  | .c11 => .c6

theorem nextCore_four (c : Core12) :
    nextCore (nextCore (nextCore (nextCore c))) = c := by
  cases c <;> rfl

theorem lemma1_core_entry (v0 v1 v2 v3 v4 v5 v6 : Col4)
    (h01 : OkPair1 v0 v1) (h12 : OkPair1 v1 v2) (h23 : OkPair1 v2 v3)
    (h34 : OkPair1 v3 v4) (h45 : OkPair1 v4 v5) (h56 : OkPair1 v5 v6)
    (h02 : OkPair2 v0 v2) (h13 : OkPair2 v1 v3) (h24 : OkPair2 v2 v4)
    (h35 : OkPair2 v3 v5) (h46 : OkPair2 v4 v6)
    (h03 : OkPair3 v0 v3) (h14 : OkPair3 v1 v4) (h25 : OkPair3 v2 v5)
    (h36 : OkPair3 v3 v6) :
    ∃ c : Core12, v2 = coreCol0 c ∧ v3 = coreCol1 c ∧ v4 = coreCol2 c := by
  cases v0 with | mk v0b0 v0b1 v0b2 v0b3 =>
  cases v1 with | mk v1b0 v1b1 v1b2 v1b3 =>
  cases v2 with | mk v2b0 v2b1 v2b2 v2b3 =>
  cases v3 with | mk v3b0 v3b1 v3b2 v3b3 =>
  cases v4 with | mk v4b0 v4b1 v4b2 v4b3 =>
  cases v5 with | mk v5b0 v5b1 v5b2 v5b3 =>
  cases v6 with | mk v6b0 v6b1 v6b2 v6b3 =>
  cases h_v2b1 : v2b1
  ·
    cases h_v2b2 : v2b2
    ·
      have h_v1b1 : v1b1 = true := nomono_unit1_true h12.p1 h_v2b1 h_v2b2
      have h_v3b2 : v3b2 = true := nomono_unit3_true h23.m1 h_v2b1 h_v2b2
      cases h_v3b3 : v3b3
      ·
        have h_v2b3 : v2b3 = true := nomono_unit2_true h23.m2 h_v2b2 h_v3b3
        cases h_v0b0 : v0b0
        ·
          have h_v2b0 : v2b0 = true := nomono_unit2_true h02.p0 h_v0b0 h_v2b2
          have h_v0b2 : v0b2 = true := nomono_unit2_true h02.m0 h_v0b0 h_v2b2
          have h_v3b0 : v3b0 = true := nomono_unit2_true h03.p0 h_v0b0 h_v3b3
          have h_v0b3 : v0b3 = true := nomono_unit2_true h03.m0 h_v0b0 h_v3b3
          have h_v1b0 : v1b0 = false := nomono_unit1_false h13.p0 h_v3b0 h_v3b2
          have h_v3b1 : v3b1 = false := nomono_unit3_false h23.p0 h_v2b0 h_v3b0
          have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 h_v2b0 h_v2b3
          have h_v5b2 : v5b2 = false := nomono_unit3_false h35.m0 h_v3b0 h_v3b2
          have h_v5b1 : v5b1 = true := nomono_unit2_true h35.p1 h_v3b1 h_v5b3
          exact False.elim (nomono_conflict_false h35.m1 h_v3b1 h_v3b3 h_v5b3)
        ·
          have h_v1b0 : v1b0 = false := nomono_unit2_false h01.p0 h_v0b0 h_v1b1
          have h_v0b1 : v0b1 = false := nomono_unit2_false h01.m0 h_v0b0 h_v1b1
          have h_v2b0 : v2b0 = true := nomono_unit2_true h12.p0 h_v1b0 h_v2b1
          have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 h_v2b0 h_v2b3
          have h_v3b1 : v3b1 = true := nomono_unit1_true h35.m1 h_v3b3 h_v5b3
          have h_v3b0 : v3b0 = false := nomono_unit2_false h23.p0 h_v2b0 h_v3b1
          have h_v4b2 : v4b2 = false := nomono_unit3_false h34.m1 h_v3b1 h_v3b2
          have h_v6b3 : v6b3 = true := nomono_unit3_true h36.m0 h_v3b0 h_v3b3
          have h_v5b2 : v5b2 = true := nomono_unit2_true h45.p2 h_v4b2 h_v5b3
          have h_v4b3 : v4b3 = true := nomono_unit2_true h45.m2 h_v4b2 h_v5b3
          have h_v4b1 : v4b1 = false := nomono_unit1_false h46.m1 h_v4b3 h_v6b3
          have h_v6b2 : v6b2 = false := nomono_unit2_false h56.p2 h_v5b2 h_v6b3
          have h_v4b0 : v4b0 = true := nomono_unit2_true h34.p0 h_v3b0 h_v4b1
          refine ⟨Core12.c7, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
      ·
        have h_v3b1 : v3b1 = false := nomono_unit2_false h13.p1 h_v1b1 h_v3b3
        have h_v1b3 : v1b3 = false := nomono_unit2_false h13.m1 h_v1b1 h_v3b3
        have h_v2b0 : v2b0 = true := nomono_unit1_true h23.m0 h_v2b1 h_v3b1
        have h_v4b3 : v4b3 = false := nomono_unit3_false h34.m2 h_v3b2 h_v3b3
        have h_v1b0 : v1b0 = true := nomono_unit1_true h14.m0 h_v1b3 h_v4b3
        have h_v4b1 : v4b1 = true := nomono_unit2_true h24.p1 h_v2b1 h_v4b3
        have h_v2b3 : v2b3 = true := nomono_unit2_true h24.m1 h_v2b1 h_v4b3
        have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 h_v2b0 h_v2b3
        have h_v5b1 : v5b1 = true := nomono_unit2_true h35.p1 h_v3b1 h_v5b3
        have h_v4b0 : v4b0 = false := nomono_unit1_false h45.m0 h_v4b1 h_v5b1
        have h_v5b2 : v5b2 = false := nomono_unit3_false h45.p1 h_v4b1 h_v5b1
        have h_v4b2 : v4b2 = true := nomono_unit1_true h45.p2 h_v5b2 h_v5b3
        have h_v6b3 : v6b3 = true := nomono_unit3_true h56.m2 h_v5b2 h_v5b3
        have h_v0b0 : v0b0 = false := nomono_unit1_false h01.p0 h_v1b0 h_v1b1
        have h_v0b2 : v0b2 = true := nomono_unit2_true h02.m0 h_v0b0 h_v2b2
        have h_v3b0 : v3b0 = false := nomono_unit2_false h13.p0 h_v1b0 h_v3b2
        have h_v1b2 : v1b2 = false := nomono_unit2_false h13.m0 h_v1b0 h_v3b2
        have h_v5b0 : v5b0 = true := nomono_unit2_true h35.p0 h_v3b0 h_v5b2
        have h_v6b1 : v6b1 = false := nomono_unit2_false h46.p1 h_v4b1 h_v6b3
        refine ⟨Core12.c6, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
    ·
      cases h_v2b0 : v2b0
      ·
        have h_v1b0 : v1b0 = true := nomono_unit1_true h12.p0 h_v2b0 h_v2b1
        have h_v3b1 : v3b1 = true := nomono_unit3_true h23.m0 h_v2b0 h_v2b1
        cases h_v2b3 : v2b3
        ·
          have h_v0b1 : v0b1 = true := nomono_unit1_true h02.p1 h_v2b1 h_v2b3
          have h_v4b3 : v4b3 = true := nomono_unit3_true h24.m1 h_v2b1 h_v2b3
          have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 h_v2b0 h_v2b3
          have h_v5b1 : v5b1 = false := nomono_unit2_false h35.p1 h_v3b1 h_v5b3
          have h_v3b3 : v3b3 = false := nomono_unit2_false h35.m1 h_v3b1 h_v5b3
          have h_v4b2 : v4b2 = false := nomono_unit1_false h45.m2 h_v4b3 h_v5b3
          have h_v4b0 : v4b0 = false := nomono_unit2_false h14.p0 h_v1b0 h_v4b3
          have h_v1b3 : v1b3 = false := nomono_unit2_false h14.m0 h_v1b0 h_v4b3
          exact False.elim (nomono_conflict_false h24.p0 h_v2b0 h_v4b0 h_v4b2)
        ·
          have h_v1b2 : v1b2 = false := nomono_unit1_false h12.p2 h_v2b2 h_v2b3
          have h_v3b3 : v3b3 = false := nomono_unit3_false h23.m2 h_v2b2 h_v2b3
          cases h_v3b0 : v3b0
          ·
            have h_v0b0 : v0b0 = true := nomono_unit1_true h03.p0 h_v3b0 h_v3b3
            have h_v6b3 : v6b3 = true := nomono_unit3_true h36.m0 h_v3b0 h_v3b3
            have h_v1b1 : v1b1 = false := nomono_unit3_false h01.p0 h_v0b0 h_v1b0
            have h_v0b1 : v0b1 = true := nomono_unit1_true h01.p1 h_v1b1 h_v1b2
            have h_v0b2 : v0b2 = false := nomono_unit2_false h02.m0 h_v0b0 h_v2b2
            have h_v0b3 : v0b3 = false := nomono_unit2_false h02.m1 h_v0b1 h_v2b3
            have h_v1b3 : v1b3 = true := nomono_unit2_true h13.m1 h_v1b1 h_v3b3
            have h_v4b3 : v4b3 = false := nomono_unit3_false h14.m0 h_v1b0 h_v1b3
            have h_v4b1 : v4b1 = true := nomono_unit2_true h24.p1 h_v2b1 h_v4b3
            have h_v4b2 : v4b2 = false := nomono_unit3_false h34.p1 h_v3b1 h_v4b1
            have h_v3b2 : v3b2 = true := nomono_unit1_true h34.p2 h_v4b2 h_v4b3
            have h_v5b3 : v5b3 = true := nomono_unit3_true h45.m2 h_v4b2 h_v4b3
            have h_v6b1 : v6b1 = false := nomono_unit2_false h46.p1 h_v4b1 h_v6b3
            have h_v5b2 : v5b2 = false := nomono_unit1_false h56.m2 h_v5b3 h_v6b3
            have h_v4b0 : v4b0 = true := nomono_unit2_true h24.p0 h_v2b0 h_v4b2
            have h_v5b0 : v5b0 = true := nomono_unit2_true h35.p0 h_v3b0 h_v5b2
            have h_v5b1 : v5b1 = false := nomono_unit2_false h35.p1 h_v3b1 h_v5b3
            have h_v6b2 : v6b2 = true := nomono_unit3_true h56.p1 h_v5b1 h_v6b1
            have h_v6b0 : v6b0 = false := nomono_unit2_false h46.p0 h_v4b0 h_v6b2
            refine ⟨Core12.c0, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
          ·
            have h_v3b2 : v3b2 = false := nomono_unit3_false h13.p0 h_v1b0 h_v3b0
            have h_v4b1 : v4b1 = false := nomono_unit3_false h34.m0 h_v3b0 h_v3b1
            have h_v4b3 : v4b3 = true := nomono_unit3_true h34.m2 h_v3b2 h_v3b3
            have h_v4b0 : v4b0 = false := nomono_unit2_false h14.p0 h_v1b0 h_v4b3
            have h_v1b3 : v1b3 = false := nomono_unit2_false h14.m0 h_v1b0 h_v4b3
            have h_v4b2 : v4b2 = true := nomono_unit3_true h24.p0 h_v2b0 h_v4b0
            have h_v5b1 : v5b1 = true := nomono_unit3_true h45.m0 h_v4b0 h_v4b1
            have h_v5b3 : v5b3 = false := nomono_unit3_false h45.m2 h_v4b2 h_v4b3
            have h_v0b2 : v0b2 = true := nomono_unit1_true h01.p2 h_v1b2 h_v1b3
            have h_v0b0 : v0b0 = false := nomono_unit1_false h02.m0 h_v0b2 h_v2b2
            have h_v0b3 : v0b3 = true := nomono_unit2_true h03.m0 h_v0b0 h_v3b3
            have h_v1b1 : v1b1 = true := nomono_unit1_true h13.m1 h_v1b3 h_v3b3
            have h_v5b0 : v5b0 = true := nomono_unit2_true h25.p0 h_v2b0 h_v5b3
            have h_v5b2 : v5b2 = false := nomono_unit3_false h35.p0 h_v3b0 h_v5b0
            have h_v6b1 : v6b1 = false := nomono_unit3_false h56.m0 h_v5b0 h_v5b1
            have h_v6b3 : v6b3 = true := nomono_unit3_true h56.m2 h_v5b2 h_v5b3
            have h_v0b1 : v0b1 = false := nomono_unit1_false h02.m1 h_v0b3 h_v2b3
            have h_v6b0 : v6b0 = false := nomono_unit2_false h36.p0 h_v3b0 h_v6b3
            have h_v6b2 : v6b2 = true := nomono_unit3_true h46.p0 h_v4b0 h_v6b0
            refine ⟨Core12.c1, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
      ·
        have h_v0b0 : v0b0 = false := nomono_unit1_false h02.p0 h_v2b0 h_v2b2
        have h_v4b2 : v4b2 = false := nomono_unit3_false h24.m0 h_v2b0 h_v2b2
        cases h_v2b3 : v2b3
        ·
          have h_v0b1 : v0b1 = true := nomono_unit1_true h02.p1 h_v2b1 h_v2b3
          have h_v4b3 : v4b3 = true := nomono_unit3_true h24.m1 h_v2b1 h_v2b3
          cases h_v3b1 : v3b1
          ·
            have h_v3b2 : v3b2 = true := nomono_unit3_true h23.p1 h_v2b1 h_v3b1
            have h_v3b3 : v3b3 = false := nomono_unit3_false h23.p2 h_v2b2 h_v3b2
            have h_v4b1 : v4b1 = true := nomono_unit2_true h34.p1 h_v3b1 h_v4b2
            have h_v5b3 : v5b3 = true := nomono_unit3_true h35.m1 h_v3b1 h_v3b3
            have h_v6b3 : v6b3 = false := nomono_unit3_false h46.m1 h_v4b1 h_v4b3
            have h_v3b0 : v3b0 = true := nomono_unit2_true h03.p0 h_v0b0 h_v3b3
            have h_v0b3 : v0b3 = true := nomono_unit2_true h03.m0 h_v0b0 h_v3b3
            have h_v1b0 : v1b0 = false := nomono_unit1_false h13.p0 h_v3b0 h_v3b2
            have h_v1b1 : v1b1 = true := nomono_unit1_true h13.p1 h_v3b1 h_v3b3
            have h_v5b0 : v5b0 = false := nomono_unit2_false h25.p0 h_v2b0 h_v5b3
            have h_v4b0 : v4b0 = false := nomono_unit2_false h34.p0 h_v3b0 h_v4b1
            have h_v5b2 : v5b2 = false := nomono_unit3_false h35.m0 h_v3b0 h_v3b2
            have h_v5b1 : v5b1 = true := nomono_unit3_true h45.p0 h_v4b0 h_v5b0
            have h_v6b2 : v6b2 = true := nomono_unit3_true h46.m0 h_v4b0 h_v4b2
            have h_v6b1 : v6b1 = false := nomono_unit2_false h56.p1 h_v5b1 h_v6b2
            have h_v1b2 : v1b2 = false := nomono_unit3_false h01.p1 h_v0b1 h_v1b1
            have h_v1b3 : v1b3 = true := nomono_unit2_true h12.m2 h_v1b2 h_v2b3
            have h_v6b0 : v6b0 = true := nomono_unit2_true h56.p0 h_v5b0 h_v6b1
            have h_v0b2 : v0b2 = false := nomono_unit1_false h01.m2 h_v0b3 h_v1b3
            refine ⟨Core12.c9, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
          ·
            have h_v3b0 : v3b0 = false := nomono_unit2_false h23.p0 h_v2b0 h_v3b1
            have h_v3b3 : v3b3 = true := nomono_unit3_true h03.p0 h_v0b0 h_v3b0
            have h_v1b1 : v1b1 = false := nomono_unit1_false h13.p1 h_v3b1 h_v3b3
            have h_v3b2 : v3b2 = false := nomono_unit2_false h23.p2 h_v2b2 h_v3b3
            have h_v5b2 : v5b2 = true := nomono_unit3_true h35.m0 h_v3b0 h_v3b2
            have h_v5b3 : v5b3 = false := nomono_unit3_false h35.m1 h_v3b1 h_v3b3
            have h_v1b0 : v1b0 = true := nomono_unit2_true h01.p0 h_v0b0 h_v1b1
            have h_v4b0 : v4b0 = false := nomono_unit2_false h14.p0 h_v1b0 h_v4b3
            have h_v1b3 : v1b3 = false := nomono_unit2_false h14.m0 h_v1b0 h_v4b3
            have h_v4b1 : v4b1 = true := nomono_unit3_true h34.p0 h_v3b0 h_v4b0
            have h_v5b1 : v5b1 = false := nomono_unit2_false h45.p1 h_v4b1 h_v5b2
            have h_v6b2 : v6b2 = true := nomono_unit3_true h46.m0 h_v4b0 h_v4b2
            have h_v6b3 : v6b3 = false := nomono_unit3_false h46.m1 h_v4b1 h_v4b3
            have h_v1b2 : v1b2 = true := nomono_unit1_true h12.m2 h_v1b3 h_v2b3
            have h_v6b0 : v6b0 = true := nomono_unit2_true h36.p0 h_v3b0 h_v6b3
            have h_v5b0 : v5b0 = true := nomono_unit2_true h45.p0 h_v4b0 h_v5b1
            have h_v6b1 : v6b1 = false := nomono_unit3_false h56.p0 h_v5b0 h_v6b0
            have h_v0b2 : v0b2 = false := nomono_unit2_false h01.m1 h_v0b1 h_v1b2
            have h_v0b3 : v0b3 = true := nomono_unit2_true h01.m2 h_v0b2 h_v1b3
            refine ⟨Core12.c8, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
        ·
          have h_v1b2 : v1b2 = false := nomono_unit1_false h12.p2 h_v2b2 h_v2b3
          have h_v3b3 : v3b3 = false := nomono_unit3_false h23.m2 h_v2b2 h_v2b3
          have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 h_v2b0 h_v2b3
          have h_v3b1 : v3b1 = true := nomono_unit1_true h35.m1 h_v3b3 h_v5b3
          have h_v5b2 : v5b2 = true := nomono_unit2_true h45.p2 h_v4b2 h_v5b3
          have h_v4b3 : v4b3 = true := nomono_unit2_true h45.m2 h_v4b2 h_v5b3
          have h_v3b0 : v3b0 = true := nomono_unit2_true h03.p0 h_v0b0 h_v3b3
          have h_v0b3 : v0b3 = true := nomono_unit2_true h03.m0 h_v0b0 h_v3b3
          exact False.elim (nomono_conflict_true h23.p0 h_v2b0 h_v3b0 h_v3b1)
  ·
    cases h_v2b2 : v2b2
    ·
      cases h_v2b0 : v2b0
      ·
        have h_v0b0 : v0b0 = true := nomono_unit1_true h02.p0 h_v2b0 h_v2b2
        have h_v4b2 : v4b2 = true := nomono_unit3_true h24.m0 h_v2b0 h_v2b2
        cases h_v2b3 : v2b3
        ·
          have h_v1b2 : v1b2 = true := nomono_unit1_true h12.p2 h_v2b2 h_v2b3
          have h_v3b3 : v3b3 = true := nomono_unit3_true h23.m2 h_v2b2 h_v2b3
          have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 h_v2b0 h_v2b3
          have h_v3b1 : v3b1 = false := nomono_unit1_false h35.m1 h_v3b3 h_v5b3
          have h_v5b2 : v5b2 = false := nomono_unit2_false h45.p2 h_v4b2 h_v5b3
          have h_v4b3 : v4b3 = false := nomono_unit2_false h45.m2 h_v4b2 h_v5b3
          have h_v3b0 : v3b0 = false := nomono_unit2_false h03.p0 h_v0b0 h_v3b3
          have h_v0b3 : v0b3 = false := nomono_unit2_false h03.m0 h_v0b0 h_v3b3
          exact False.elim (nomono_conflict_false h23.p0 h_v2b0 h_v3b0 h_v3b1)
        ·
          have h_v0b1 : v0b1 = false := nomono_unit1_false h02.p1 h_v2b1 h_v2b3
          have h_v4b3 : v4b3 = false := nomono_unit3_false h24.m1 h_v2b1 h_v2b3
          cases h_v3b1 : v3b1
          ·
            have h_v3b0 : v3b0 = true := nomono_unit2_true h23.p0 h_v2b0 h_v3b1
            have h_v3b3 : v3b3 = false := nomono_unit3_false h03.p0 h_v0b0 h_v3b0
            have h_v1b1 : v1b1 = true := nomono_unit1_true h13.p1 h_v3b1 h_v3b3
            have h_v3b2 : v3b2 = true := nomono_unit2_true h23.p2 h_v2b2 h_v3b3
            have h_v5b2 : v5b2 = false := nomono_unit3_false h35.m0 h_v3b0 h_v3b2
            have h_v5b3 : v5b3 = true := nomono_unit3_true h35.m1 h_v3b1 h_v3b3
            have h_v1b0 : v1b0 = false := nomono_unit2_false h01.p0 h_v0b0 h_v1b1
            have h_v4b0 : v4b0 = true := nomono_unit2_true h14.p0 h_v1b0 h_v4b3
            have h_v1b3 : v1b3 = true := nomono_unit2_true h14.m0 h_v1b0 h_v4b3
            have h_v4b1 : v4b1 = false := nomono_unit3_false h34.p0 h_v3b0 h_v4b0
            have h_v5b1 : v5b1 = true := nomono_unit2_true h45.p1 h_v4b1 h_v5b2
            have h_v6b2 : v6b2 = false := nomono_unit3_false h46.m0 h_v4b0 h_v4b2
            have h_v6b3 : v6b3 = true := nomono_unit3_true h46.m1 h_v4b1 h_v4b3
            have h_v1b2 : v1b2 = false := nomono_unit1_false h12.m2 h_v1b3 h_v2b3
            have h_v6b0 : v6b0 = false := nomono_unit2_false h36.p0 h_v3b0 h_v6b3
            have h_v5b0 : v5b0 = false := nomono_unit2_false h45.p0 h_v4b0 h_v5b1
            have h_v6b1 : v6b1 = true := nomono_unit3_true h56.p0 h_v5b0 h_v6b0
            have h_v0b2 : v0b2 = true := nomono_unit2_true h01.m1 h_v0b1 h_v1b2
            have h_v0b3 : v0b3 = false := nomono_unit2_false h01.m2 h_v0b2 h_v1b3
            refine ⟨Core12.c3, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
          ·
            have h_v3b2 : v3b2 = false := nomono_unit3_false h23.p1 h_v2b1 h_v3b1
            have h_v3b3 : v3b3 = true := nomono_unit3_true h23.p2 h_v2b2 h_v3b2
            have h_v4b1 : v4b1 = false := nomono_unit2_false h34.p1 h_v3b1 h_v4b2
            have h_v5b3 : v5b3 = false := nomono_unit3_false h35.m1 h_v3b1 h_v3b3
            have h_v6b3 : v6b3 = true := nomono_unit3_true h46.m1 h_v4b1 h_v4b3
            have h_v3b0 : v3b0 = false := nomono_unit2_false h03.p0 h_v0b0 h_v3b3
            have h_v0b3 : v0b3 = false := nomono_unit2_false h03.m0 h_v0b0 h_v3b3
            have h_v1b0 : v1b0 = true := nomono_unit1_true h13.p0 h_v3b0 h_v3b2
            have h_v1b1 : v1b1 = false := nomono_unit1_false h13.p1 h_v3b1 h_v3b3
            have h_v5b0 : v5b0 = true := nomono_unit2_true h25.p0 h_v2b0 h_v5b3
            have h_v4b0 : v4b0 = true := nomono_unit2_true h34.p0 h_v3b0 h_v4b1
            have h_v5b2 : v5b2 = true := nomono_unit3_true h35.m0 h_v3b0 h_v3b2
            have h_v5b1 : v5b1 = false := nomono_unit3_false h45.p0 h_v4b0 h_v5b0
            have h_v6b2 : v6b2 = false := nomono_unit3_false h46.m0 h_v4b0 h_v4b2
            have h_v6b1 : v6b1 = true := nomono_unit2_true h56.p1 h_v5b1 h_v6b2
            have h_v1b2 : v1b2 = true := nomono_unit3_true h01.p1 h_v0b1 h_v1b1
            have h_v1b3 : v1b3 = false := nomono_unit2_false h12.m2 h_v1b2 h_v2b3
            have h_v6b0 : v6b0 = false := nomono_unit2_false h56.p0 h_v5b0 h_v6b1
            have h_v0b2 : v0b2 = true := nomono_unit1_true h01.m2 h_v0b3 h_v1b3
            refine ⟨Core12.c2, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
      ·
        have h_v1b0 : v1b0 = false := nomono_unit1_false h12.p0 h_v2b0 h_v2b1
        have h_v3b1 : v3b1 = false := nomono_unit3_false h23.m0 h_v2b0 h_v2b1
        cases h_v2b3 : v2b3
        ·
          have h_v1b2 : v1b2 = true := nomono_unit1_true h12.p2 h_v2b2 h_v2b3
          have h_v3b3 : v3b3 = true := nomono_unit3_true h23.m2 h_v2b2 h_v2b3
          cases h_v3b0 : v3b0
          ·
            have h_v3b2 : v3b2 = true := nomono_unit3_true h13.p0 h_v1b0 h_v3b0
            have h_v4b1 : v4b1 = true := nomono_unit3_true h34.m0 h_v3b0 h_v3b1
            have h_v4b3 : v4b3 = false := nomono_unit3_false h34.m2 h_v3b2 h_v3b3
            have h_v4b0 : v4b0 = true := nomono_unit2_true h14.p0 h_v1b0 h_v4b3
            have h_v1b3 : v1b3 = true := nomono_unit2_true h14.m0 h_v1b0 h_v4b3
            have h_v4b2 : v4b2 = false := nomono_unit3_false h24.p0 h_v2b0 h_v4b0
            have h_v5b1 : v5b1 = false := nomono_unit3_false h45.m0 h_v4b0 h_v4b1
            have h_v5b3 : v5b3 = true := nomono_unit3_true h45.m2 h_v4b2 h_v4b3
            have h_v0b2 : v0b2 = false := nomono_unit1_false h01.p2 h_v1b2 h_v1b3
            have h_v0b0 : v0b0 = true := nomono_unit1_true h02.m0 h_v0b2 h_v2b2
            have h_v0b3 : v0b3 = false := nomono_unit2_false h03.m0 h_v0b0 h_v3b3
            have h_v1b1 : v1b1 = false := nomono_unit1_false h13.m1 h_v1b3 h_v3b3
            have h_v5b0 : v5b0 = false := nomono_unit2_false h25.p0 h_v2b0 h_v5b3
            have h_v5b2 : v5b2 = true := nomono_unit3_true h35.p0 h_v3b0 h_v5b0
            have h_v6b1 : v6b1 = true := nomono_unit3_true h56.m0 h_v5b0 h_v5b1
            have h_v6b3 : v6b3 = false := nomono_unit3_false h56.m2 h_v5b2 h_v5b3
            have h_v0b1 : v0b1 = true := nomono_unit1_true h02.m1 h_v0b3 h_v2b3
            have h_v6b0 : v6b0 = true := nomono_unit2_true h36.p0 h_v3b0 h_v6b3
            have h_v6b2 : v6b2 = false := nomono_unit3_false h46.p0 h_v4b0 h_v6b0
            refine ⟨Core12.c10, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
          ·
            have h_v0b0 : v0b0 = false := nomono_unit1_false h03.p0 h_v3b0 h_v3b3
            have h_v6b3 : v6b3 = false := nomono_unit3_false h36.m0 h_v3b0 h_v3b3
            have h_v1b1 : v1b1 = true := nomono_unit3_true h01.p0 h_v0b0 h_v1b0
            have h_v0b1 : v0b1 = false := nomono_unit1_false h01.p1 h_v1b1 h_v1b2
            have h_v0b2 : v0b2 = true := nomono_unit2_true h02.m0 h_v0b0 h_v2b2
            have h_v0b3 : v0b3 = true := nomono_unit2_true h02.m1 h_v0b1 h_v2b3
            have h_v1b3 : v1b3 = false := nomono_unit2_false h13.m1 h_v1b1 h_v3b3
            have h_v4b3 : v4b3 = true := nomono_unit3_true h14.m0 h_v1b0 h_v1b3
            have h_v4b1 : v4b1 = false := nomono_unit2_false h24.p1 h_v2b1 h_v4b3
            have h_v4b2 : v4b2 = true := nomono_unit3_true h34.p1 h_v3b1 h_v4b1
            have h_v3b2 : v3b2 = false := nomono_unit1_false h34.p2 h_v4b2 h_v4b3
            have h_v5b3 : v5b3 = false := nomono_unit3_false h45.m2 h_v4b2 h_v4b3
            have h_v6b1 : v6b1 = true := nomono_unit2_true h46.p1 h_v4b1 h_v6b3
            have h_v5b2 : v5b2 = true := nomono_unit1_true h56.m2 h_v5b3 h_v6b3
            have h_v4b0 : v4b0 = false := nomono_unit2_false h24.p0 h_v2b0 h_v4b2
            have h_v5b0 : v5b0 = false := nomono_unit2_false h35.p0 h_v3b0 h_v5b2
            have h_v5b1 : v5b1 = true := nomono_unit2_true h35.p1 h_v3b1 h_v5b3
            have h_v6b2 : v6b2 = false := nomono_unit3_false h56.p1 h_v5b1 h_v6b1
            have h_v6b0 : v6b0 = true := nomono_unit2_true h46.p0 h_v4b0 h_v6b2
            refine ⟨Core12.c11, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
        ·
          have h_v0b1 : v0b1 = false := nomono_unit1_false h02.p1 h_v2b1 h_v2b3
          have h_v4b3 : v4b3 = false := nomono_unit3_false h24.m1 h_v2b1 h_v2b3
          have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 h_v2b0 h_v2b3
          have h_v5b1 : v5b1 = true := nomono_unit2_true h35.p1 h_v3b1 h_v5b3
          have h_v3b3 : v3b3 = true := nomono_unit2_true h35.m1 h_v3b1 h_v5b3
          have h_v4b2 : v4b2 = true := nomono_unit1_true h45.m2 h_v4b3 h_v5b3
          have h_v4b0 : v4b0 = true := nomono_unit2_true h14.p0 h_v1b0 h_v4b3
          have h_v1b3 : v1b3 = true := nomono_unit2_true h14.m0 h_v1b0 h_v4b3
          exact False.elim (nomono_conflict_true h24.p0 h_v2b0 h_v4b0 h_v4b2)
    ·
      have h_v1b1 : v1b1 = false := nomono_unit1_false h12.p1 h_v2b1 h_v2b2
      have h_v3b2 : v3b2 = false := nomono_unit3_false h23.m1 h_v2b1 h_v2b2
      cases h_v3b3 : v3b3
      ·
        have h_v3b1 : v3b1 = true := nomono_unit2_true h13.p1 h_v1b1 h_v3b3
        have h_v1b3 : v1b3 = true := nomono_unit2_true h13.m1 h_v1b1 h_v3b3
        have h_v2b0 : v2b0 = false := nomono_unit1_false h23.m0 h_v2b1 h_v3b1
        have h_v4b3 : v4b3 = true := nomono_unit3_true h34.m2 h_v3b2 h_v3b3
        have h_v1b0 : v1b0 = false := nomono_unit1_false h14.m0 h_v1b3 h_v4b3
        have h_v4b1 : v4b1 = false := nomono_unit2_false h24.p1 h_v2b1 h_v4b3
        have h_v2b3 : v2b3 = false := nomono_unit2_false h24.m1 h_v2b1 h_v4b3
        have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 h_v2b0 h_v2b3
        have h_v5b1 : v5b1 = false := nomono_unit2_false h35.p1 h_v3b1 h_v5b3
        have h_v4b0 : v4b0 = true := nomono_unit1_true h45.m0 h_v4b1 h_v5b1
        have h_v5b2 : v5b2 = true := nomono_unit3_true h45.p1 h_v4b1 h_v5b1
        have h_v4b2 : v4b2 = false := nomono_unit1_false h45.p2 h_v5b2 h_v5b3
        have h_v6b3 : v6b3 = false := nomono_unit3_false h56.m2 h_v5b2 h_v5b3
        have h_v0b0 : v0b0 = true := nomono_unit1_true h01.p0 h_v1b0 h_v1b1
        have h_v0b2 : v0b2 = false := nomono_unit2_false h02.m0 h_v0b0 h_v2b2
        have h_v3b0 : v3b0 = true := nomono_unit2_true h13.p0 h_v1b0 h_v3b2
        have h_v1b2 : v1b2 = true := nomono_unit2_true h13.m0 h_v1b0 h_v3b2
        have h_v5b0 : v5b0 = false := nomono_unit2_false h35.p0 h_v3b0 h_v5b2
        have h_v6b1 : v6b1 = true := nomono_unit2_true h46.p1 h_v4b1 h_v6b3
        refine ⟨Core12.c5, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
      ·
        have h_v2b3 : v2b3 = false := nomono_unit2_false h23.m2 h_v2b2 h_v3b3
        cases h_v0b0 : v0b0
        ·
          have h_v1b0 : v1b0 = true := nomono_unit2_true h01.p0 h_v0b0 h_v1b1
          have h_v0b1 : v0b1 = true := nomono_unit2_true h01.m0 h_v0b0 h_v1b1
          have h_v2b0 : v2b0 = false := nomono_unit2_false h12.p0 h_v1b0 h_v2b1
          have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 h_v2b0 h_v2b3
          have h_v3b1 : v3b1 = false := nomono_unit1_false h35.m1 h_v3b3 h_v5b3
          have h_v3b0 : v3b0 = true := nomono_unit2_true h23.p0 h_v2b0 h_v3b1
          have h_v4b2 : v4b2 = true := nomono_unit3_true h34.m1 h_v3b1 h_v3b2
          have h_v6b3 : v6b3 = false := nomono_unit3_false h36.m0 h_v3b0 h_v3b3
          have h_v5b2 : v5b2 = false := nomono_unit2_false h45.p2 h_v4b2 h_v5b3
          have h_v4b3 : v4b3 = false := nomono_unit2_false h45.m2 h_v4b2 h_v5b3
          have h_v4b1 : v4b1 = true := nomono_unit1_true h46.m1 h_v4b3 h_v6b3
          have h_v6b2 : v6b2 = true := nomono_unit2_true h56.p2 h_v5b2 h_v6b3
          have h_v4b0 : v4b0 = false := nomono_unit2_false h34.p0 h_v3b0 h_v4b1
          refine ⟨Core12.c4, ?_, ?_, ?_⟩ <;> simp_all [coreCol0, coreCol1, coreCol2]
        ·
          have h_v2b0 : v2b0 = false := nomono_unit2_false h02.p0 h_v0b0 h_v2b2
          have h_v0b2 : v0b2 = false := nomono_unit2_false h02.m0 h_v0b0 h_v2b2
          have h_v3b0 : v3b0 = false := nomono_unit2_false h03.p0 h_v0b0 h_v3b3
          have h_v0b3 : v0b3 = false := nomono_unit2_false h03.m0 h_v0b0 h_v3b3
          have h_v1b0 : v1b0 = true := nomono_unit1_true h13.p0 h_v3b0 h_v3b2
          have h_v3b1 : v3b1 = true := nomono_unit3_true h23.p0 h_v2b0 h_v3b0
          have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 h_v2b0 h_v2b3
          have h_v5b2 : v5b2 = true := nomono_unit3_true h35.m0 h_v3b0 h_v3b2
          have h_v5b1 : v5b1 = false := nomono_unit2_false h35.p1 h_v3b1 h_v5b3
          exact False.elim (nomono_conflict_true h35.m1 h_v3b1 h_v3b3 h_v5b3)

theorem lemma2_core_step (c : Core12) (v3 v4 v5 : Col4)
    (h23 : OkPair1 (coreCol2 c) v3) (h34 : OkPair1 v3 v4) (h45 : OkPair1 v4 v5)
    (h13 : OkPair2 (coreCol1 c) v3) (h24 : OkPair2 (coreCol2 c) v4) (h35 : OkPair2 v3 v5)
    (h03 : OkPair3 (coreCol0 c) v3) (h14 : OkPair3 (coreCol1 c) v4) (h25 : OkPair3 (coreCol2 c) v5) :
    coreCol1 c = coreCol0 (nextCore c) ∧
    coreCol2 c = coreCol1 (nextCore c) ∧
    v3 = coreCol2 (nextCore c) := by
  cases v3 with | mk v3b0 v3b1 v3b2 v3b3 =>
  cases v4 with | mk v4b0 v4b1 v4b2 v4b3 =>
  cases v5 with | mk v5b0 v5b1 v5b2 v5b3 =>
  cases c
  ·
    have hc_0_0 : (coreCol0 Core12.c0).b0 = false := rfl
    have hc_0_1 : (coreCol0 Core12.c0).b1 = false := rfl
    have hc_0_2 : (coreCol0 Core12.c0).b2 = true := rfl
    have hc_0_3 : (coreCol0 Core12.c0).b3 = true := rfl
    have hc_1_0 : (coreCol1 Core12.c0).b0 = false := rfl
    have hc_1_1 : (coreCol1 Core12.c0).b1 = true := rfl
    have hc_1_2 : (coreCol1 Core12.c0).b2 = true := rfl
    have hc_1_3 : (coreCol1 Core12.c0).b3 = false := rfl
    have hc_2_0 : (coreCol2 Core12.c0).b0 = true := rfl
    have hc_2_1 : (coreCol2 Core12.c0).b1 = true := rfl
    have hc_2_2 : (coreCol2 Core12.c0).b2 = false := rfl
    have hc_2_3 : (coreCol2 Core12.c0).b3 = false := rfl
    have h_v4b3 : v4b3 = true := nomono_unit3_true h14.m0 hc_1_0 hc_1_3
    have h_v3b1 : v3b1 = false := nomono_unit3_false h23.m0 hc_2_0 hc_2_1
    have h_v3b3 : v3b3 = true := nomono_unit3_true h23.m2 hc_2_2 hc_2_3
    have h_v4b1 : v4b1 = false := nomono_unit2_false h24.p1 hc_2_1 h_v4b3
    have h_v3b0 : v3b0 = true := nomono_unit1_true h34.m0 h_v3b1 h_v4b1
    have h_v4b2 : v4b2 = true := nomono_unit3_true h34.p1 h_v3b1 h_v4b1
    have h_v3b2 : v3b2 = false := nomono_unit1_false h34.p2 h_v4b2 h_v4b3
    have h_v5b3 : v5b3 = false := nomono_unit3_false h45.m2 h_v4b2 h_v4b3
    have h_v4b0 : v4b0 = false := nomono_unit2_false h24.p0 hc_2_0 h_v4b2
    have h_v5b1 : v5b1 = true := nomono_unit2_true h35.p1 h_v3b1 h_v5b3
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c1).b0 = false := rfl
    have hc_0_1 : (coreCol0 Core12.c1).b1 = false := rfl
    have hc_0_2 : (coreCol0 Core12.c1).b2 = true := rfl
    have hc_0_3 : (coreCol0 Core12.c1).b3 = true := rfl
    have hc_1_0 : (coreCol1 Core12.c1).b0 = true := rfl
    have hc_1_1 : (coreCol1 Core12.c1).b1 = true := rfl
    have hc_1_2 : (coreCol1 Core12.c1).b2 = false := rfl
    have hc_1_3 : (coreCol1 Core12.c1).b3 = false := rfl
    have hc_2_0 : (coreCol2 Core12.c1).b0 = false := rfl
    have hc_2_1 : (coreCol2 Core12.c1).b1 = false := rfl
    have hc_2_2 : (coreCol2 Core12.c1).b2 = true := rfl
    have hc_2_3 : (coreCol2 Core12.c1).b3 = true := rfl
    have h_v3b1 : v3b1 = true := nomono_unit3_true h23.m0 hc_2_0 hc_2_1
    have h_v3b3 : v3b3 = false := nomono_unit3_false h23.m2 hc_2_2 hc_2_3
    have h_v3b0 : v3b0 = true := nomono_unit2_true h03.p0 hc_0_0 h_v3b3
    have h_v3b2 : v3b2 = false := nomono_unit3_false h13.p0 hc_1_0 h_v3b0
    have h_v4b1 : v4b1 = false := nomono_unit3_false h34.m0 h_v3b0 h_v3b1
    have h_v4b3 : v4b3 = true := nomono_unit3_true h34.m2 h_v3b2 h_v3b3
    have h_v4b0 : v4b0 = false := nomono_unit2_false h14.p0 hc_1_0 h_v4b3
    have h_v4b2 : v4b2 = true := nomono_unit3_true h24.p0 hc_2_0 h_v4b0
    have h_v5b1 : v5b1 = true := nomono_unit3_true h45.m0 h_v4b0 h_v4b1
    have h_v5b3 : v5b3 = false := nomono_unit3_false h45.m2 h_v4b2 h_v4b3
    have h_v5b0 : v5b0 = true := nomono_unit2_true h25.p0 hc_2_0 h_v5b3
    have h_v5b2 : v5b2 = false := nomono_unit3_false h35.p0 h_v3b0 h_v5b0
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c2).b0 = false := rfl
    have hc_0_1 : (coreCol0 Core12.c2).b1 = true := rfl
    have hc_0_2 : (coreCol0 Core12.c2).b2 = false := rfl
    have hc_0_3 : (coreCol0 Core12.c2).b3 = true := rfl
    have hc_1_0 : (coreCol1 Core12.c2).b0 = false := rfl
    have hc_1_1 : (coreCol1 Core12.c2).b1 = true := rfl
    have hc_1_2 : (coreCol1 Core12.c2).b2 = false := rfl
    have hc_1_3 : (coreCol1 Core12.c2).b3 = true := rfl
    have hc_2_0 : (coreCol2 Core12.c2).b0 = true := rfl
    have hc_2_1 : (coreCol2 Core12.c2).b1 = false := rfl
    have hc_2_2 : (coreCol2 Core12.c2).b2 = true := rfl
    have hc_2_3 : (coreCol2 Core12.c2).b3 = false := rfl
    have h_v3b2 : v3b2 = true := nomono_unit3_true h13.m0 hc_1_0 hc_1_2
    have h_v3b3 : v3b3 = false := nomono_unit3_false h13.m1 hc_1_1 hc_1_3
    have h_v4b2 : v4b2 = false := nomono_unit3_false h24.m0 hc_2_0 hc_2_2
    have h_v4b3 : v4b3 = true := nomono_unit3_true h24.m1 hc_2_1 hc_2_3
    have h_v3b0 : v3b0 = true := nomono_unit2_true h03.p0 hc_0_0 h_v3b3
    have h_v3b1 : v3b1 = false := nomono_unit3_false h23.p0 hc_2_0 h_v3b0
    have h_v4b1 : v4b1 = true := nomono_unit2_true h34.p1 h_v3b1 h_v4b2
    have h_v5b2 : v5b2 = false := nomono_unit3_false h35.m0 h_v3b0 h_v3b2
    have h_v5b3 : v5b3 = true := nomono_unit3_true h35.m1 h_v3b1 h_v3b3
    have h_v5b0 : v5b0 = false := nomono_unit2_false h25.p0 hc_2_0 h_v5b3
    have h_v4b0 : v4b0 = false := nomono_unit2_false h34.p0 h_v3b0 h_v4b1
    have h_v5b1 : v5b1 = true := nomono_unit3_true h45.p0 h_v4b0 h_v5b0
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c3).b0 = false := rfl
    have hc_0_1 : (coreCol0 Core12.c3).b1 = true := rfl
    have hc_0_2 : (coreCol0 Core12.c3).b2 = false := rfl
    have hc_0_3 : (coreCol0 Core12.c3).b3 = true := rfl
    have hc_1_0 : (coreCol1 Core12.c3).b0 = true := rfl
    have hc_1_1 : (coreCol1 Core12.c3).b1 = false := rfl
    have hc_1_2 : (coreCol1 Core12.c3).b2 = true := rfl
    have hc_1_3 : (coreCol1 Core12.c3).b3 = false := rfl
    have hc_2_0 : (coreCol2 Core12.c3).b0 = true := rfl
    have hc_2_1 : (coreCol2 Core12.c3).b1 = false := rfl
    have hc_2_2 : (coreCol2 Core12.c3).b2 = true := rfl
    have hc_2_3 : (coreCol2 Core12.c3).b3 = false := rfl
    have h_v3b2 : v3b2 = false := nomono_unit3_false h13.m0 hc_1_0 hc_1_2
    have h_v3b3 : v3b3 = true := nomono_unit3_true h13.m1 hc_1_1 hc_1_3
    have h_v3b1 : v3b1 = true := nomono_unit2_true h23.p1 hc_2_1 h_v3b2
    have h_v4b2 : v4b2 = false := nomono_unit3_false h24.m0 hc_2_0 hc_2_2
    have h_v4b3 : v4b3 = true := nomono_unit3_true h24.m1 hc_2_1 hc_2_3
    have h_v5b3 : v5b3 = false := nomono_unit3_false h35.m1 h_v3b1 h_v3b3
    have h_v5b2 : v5b2 = true := nomono_unit2_true h45.p2 h_v4b2 h_v5b3
    have h_v4b0 : v4b0 = false := nomono_unit2_false h14.p0 hc_1_0 h_v4b3
    have h_v3b0 : v3b0 = false := nomono_unit2_false h23.p0 hc_2_0 h_v3b1
    have h_v4b1 : v4b1 = true := nomono_unit3_true h34.p0 h_v3b0 h_v4b0
    have h_v5b1 : v5b1 = false := nomono_unit2_false h45.p1 h_v4b1 h_v5b2
    have h_v5b0 : v5b0 = true := nomono_unit2_true h45.p0 h_v4b0 h_v5b1
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c4).b0 = false := rfl
    have hc_0_1 : (coreCol0 Core12.c4).b1 = true := rfl
    have hc_0_2 : (coreCol0 Core12.c4).b2 = true := rfl
    have hc_0_3 : (coreCol0 Core12.c4).b3 = false := rfl
    have hc_1_0 : (coreCol1 Core12.c4).b0 = true := rfl
    have hc_1_1 : (coreCol1 Core12.c4).b1 = false := rfl
    have hc_1_2 : (coreCol1 Core12.c4).b2 = false := rfl
    have hc_1_3 : (coreCol1 Core12.c4).b3 = true := rfl
    have hc_2_0 : (coreCol2 Core12.c4).b0 = false := rfl
    have hc_2_1 : (coreCol2 Core12.c4).b1 = true := rfl
    have hc_2_2 : (coreCol2 Core12.c4).b2 = true := rfl
    have hc_2_3 : (coreCol2 Core12.c4).b3 = false := rfl
    have h_v3b3 : v3b3 = true := nomono_unit3_true h03.m0 hc_0_0 hc_0_3
    have h_v4b3 : v4b3 = false := nomono_unit3_false h14.m0 hc_1_0 hc_1_3
    have h_v3b2 : v3b2 = false := nomono_unit3_false h23.m1 hc_2_1 hc_2_2
    have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 hc_2_0 hc_2_3
    have h_v4b2 : v4b2 = true := nomono_unit2_true h34.p2 h_v3b2 h_v4b3
    have h_v3b1 : v3b1 = false := nomono_unit1_false h35.m1 h_v3b3 h_v5b3
    have h_v5b2 : v5b2 = false := nomono_unit2_false h45.p2 h_v4b2 h_v5b3
    have h_v3b0 : v3b0 = true := nomono_unit2_true h23.p0 hc_2_0 h_v3b1
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c5).b0 = false := rfl
    have hc_0_1 : (coreCol0 Core12.c5).b1 = true := rfl
    have hc_0_2 : (coreCol0 Core12.c5).b2 = true := rfl
    have hc_0_3 : (coreCol0 Core12.c5).b3 = false := rfl
    have hc_1_0 : (coreCol1 Core12.c5).b0 = true := rfl
    have hc_1_1 : (coreCol1 Core12.c5).b1 = true := rfl
    have hc_1_2 : (coreCol1 Core12.c5).b2 = false := rfl
    have hc_1_3 : (coreCol1 Core12.c5).b3 = false := rfl
    have hc_2_0 : (coreCol2 Core12.c5).b0 = true := rfl
    have hc_2_1 : (coreCol2 Core12.c5).b1 = false := rfl
    have hc_2_2 : (coreCol2 Core12.c5).b2 = false := rfl
    have hc_2_3 : (coreCol2 Core12.c5).b3 = true := rfl
    have h_v3b3 : v3b3 = true := nomono_unit3_true h03.m0 hc_0_0 hc_0_3
    have h_v3b1 : v3b1 = false := nomono_unit2_false h13.p1 hc_1_1 h_v3b3
    have h_v3b2 : v3b2 = true := nomono_unit3_true h23.p1 hc_2_1 h_v3b1
    have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 hc_2_0 hc_2_3
    have h_v4b3 : v4b3 = false := nomono_unit3_false h34.m2 h_v3b2 h_v3b3
    have h_v5b1 : v5b1 = true := nomono_unit2_true h35.p1 h_v3b1 h_v5b3
    have h_v4b2 : v4b2 = true := nomono_unit1_true h45.m2 h_v4b3 h_v5b3
    have h_v3b0 : v3b0 = false := nomono_unit2_false h13.p0 hc_1_0 h_v3b2
    have h_v4b0 : v4b0 = false := nomono_unit2_false h24.p0 hc_2_0 h_v4b2
    have h_v4b1 : v4b1 = true := nomono_unit2_true h24.p1 hc_2_1 h_v4b3
    have h_v5b2 : v5b2 = false := nomono_unit3_false h45.p1 h_v4b1 h_v5b1
    have h_v5b0 : v5b0 = true := nomono_unit2_true h35.p0 h_v3b0 h_v5b2
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c6).b0 = true := rfl
    have hc_0_1 : (coreCol0 Core12.c6).b1 = false := rfl
    have hc_0_2 : (coreCol0 Core12.c6).b2 = false := rfl
    have hc_0_3 : (coreCol0 Core12.c6).b3 = true := rfl
    have hc_1_0 : (coreCol1 Core12.c6).b0 = false := rfl
    have hc_1_1 : (coreCol1 Core12.c6).b1 = false := rfl
    have hc_1_2 : (coreCol1 Core12.c6).b2 = true := rfl
    have hc_1_3 : (coreCol1 Core12.c6).b3 = true := rfl
    have hc_2_0 : (coreCol2 Core12.c6).b0 = false := rfl
    have hc_2_1 : (coreCol2 Core12.c6).b1 = true := rfl
    have hc_2_2 : (coreCol2 Core12.c6).b2 = true := rfl
    have hc_2_3 : (coreCol2 Core12.c6).b3 = false := rfl
    have h_v3b3 : v3b3 = false := nomono_unit3_false h03.m0 hc_0_0 hc_0_3
    have h_v3b1 : v3b1 = true := nomono_unit2_true h13.p1 hc_1_1 h_v3b3
    have h_v3b2 : v3b2 = false := nomono_unit3_false h23.p1 hc_2_1 h_v3b1
    have h_v5b3 : v5b3 = true := nomono_unit3_true h25.m0 hc_2_0 hc_2_3
    have h_v4b3 : v4b3 = true := nomono_unit3_true h34.m2 h_v3b2 h_v3b3
    have h_v5b1 : v5b1 = false := nomono_unit2_false h35.p1 h_v3b1 h_v5b3
    have h_v4b2 : v4b2 = false := nomono_unit1_false h45.m2 h_v4b3 h_v5b3
    have h_v3b0 : v3b0 = true := nomono_unit2_true h13.p0 hc_1_0 h_v3b2
    have h_v4b0 : v4b0 = true := nomono_unit2_true h24.p0 hc_2_0 h_v4b2
    have h_v4b1 : v4b1 = false := nomono_unit2_false h24.p1 hc_2_1 h_v4b3
    have h_v5b2 : v5b2 = true := nomono_unit3_true h45.p1 h_v4b1 h_v5b1
    have h_v5b0 : v5b0 = false := nomono_unit2_false h35.p0 h_v3b0 h_v5b2
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c7).b0 = true := rfl
    have hc_0_1 : (coreCol0 Core12.c7).b1 = false := rfl
    have hc_0_2 : (coreCol0 Core12.c7).b2 = false := rfl
    have hc_0_3 : (coreCol0 Core12.c7).b3 = true := rfl
    have hc_1_0 : (coreCol1 Core12.c7).b0 = false := rfl
    have hc_1_1 : (coreCol1 Core12.c7).b1 = true := rfl
    have hc_1_2 : (coreCol1 Core12.c7).b2 = true := rfl
    have hc_1_3 : (coreCol1 Core12.c7).b3 = false := rfl
    have hc_2_0 : (coreCol2 Core12.c7).b0 = true := rfl
    have hc_2_1 : (coreCol2 Core12.c7).b1 = false := rfl
    have hc_2_2 : (coreCol2 Core12.c7).b2 = false := rfl
    have hc_2_3 : (coreCol2 Core12.c7).b3 = true := rfl
    have h_v3b3 : v3b3 = false := nomono_unit3_false h03.m0 hc_0_0 hc_0_3
    have h_v4b3 : v4b3 = true := nomono_unit3_true h14.m0 hc_1_0 hc_1_3
    have h_v3b2 : v3b2 = true := nomono_unit3_true h23.m1 hc_2_1 hc_2_2
    have h_v5b3 : v5b3 = false := nomono_unit3_false h25.m0 hc_2_0 hc_2_3
    have h_v4b2 : v4b2 = false := nomono_unit2_false h34.p2 h_v3b2 h_v4b3
    have h_v3b1 : v3b1 = true := nomono_unit1_true h35.m1 h_v3b3 h_v5b3
    have h_v5b2 : v5b2 = true := nomono_unit2_true h45.p2 h_v4b2 h_v5b3
    have h_v3b0 : v3b0 = false := nomono_unit2_false h23.p0 hc_2_0 h_v3b1
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c8).b0 = true := rfl
    have hc_0_1 : (coreCol0 Core12.c8).b1 = false := rfl
    have hc_0_2 : (coreCol0 Core12.c8).b2 = true := rfl
    have hc_0_3 : (coreCol0 Core12.c8).b3 = false := rfl
    have hc_1_0 : (coreCol1 Core12.c8).b0 = false := rfl
    have hc_1_1 : (coreCol1 Core12.c8).b1 = true := rfl
    have hc_1_2 : (coreCol1 Core12.c8).b2 = false := rfl
    have hc_1_3 : (coreCol1 Core12.c8).b3 = true := rfl
    have hc_2_0 : (coreCol2 Core12.c8).b0 = false := rfl
    have hc_2_1 : (coreCol2 Core12.c8).b1 = true := rfl
    have hc_2_2 : (coreCol2 Core12.c8).b2 = false := rfl
    have hc_2_3 : (coreCol2 Core12.c8).b3 = true := rfl
    have h_v3b2 : v3b2 = true := nomono_unit3_true h13.m0 hc_1_0 hc_1_2
    have h_v3b3 : v3b3 = false := nomono_unit3_false h13.m1 hc_1_1 hc_1_3
    have h_v3b1 : v3b1 = false := nomono_unit2_false h23.p1 hc_2_1 h_v3b2
    have h_v4b2 : v4b2 = true := nomono_unit3_true h24.m0 hc_2_0 hc_2_2
    have h_v4b3 : v4b3 = false := nomono_unit3_false h24.m1 hc_2_1 hc_2_3
    have h_v5b3 : v5b3 = true := nomono_unit3_true h35.m1 h_v3b1 h_v3b3
    have h_v5b2 : v5b2 = false := nomono_unit2_false h45.p2 h_v4b2 h_v5b3
    have h_v4b0 : v4b0 = true := nomono_unit2_true h14.p0 hc_1_0 h_v4b3
    have h_v3b0 : v3b0 = true := nomono_unit2_true h23.p0 hc_2_0 h_v3b1
    have h_v4b1 : v4b1 = false := nomono_unit3_false h34.p0 h_v3b0 h_v4b0
    have h_v5b1 : v5b1 = true := nomono_unit2_true h45.p1 h_v4b1 h_v5b2
    have h_v5b0 : v5b0 = false := nomono_unit2_false h45.p0 h_v4b0 h_v5b1
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c9).b0 = true := rfl
    have hc_0_1 : (coreCol0 Core12.c9).b1 = false := rfl
    have hc_0_2 : (coreCol0 Core12.c9).b2 = true := rfl
    have hc_0_3 : (coreCol0 Core12.c9).b3 = false := rfl
    have hc_1_0 : (coreCol1 Core12.c9).b0 = true := rfl
    have hc_1_1 : (coreCol1 Core12.c9).b1 = false := rfl
    have hc_1_2 : (coreCol1 Core12.c9).b2 = true := rfl
    have hc_1_3 : (coreCol1 Core12.c9).b3 = false := rfl
    have hc_2_0 : (coreCol2 Core12.c9).b0 = false := rfl
    have hc_2_1 : (coreCol2 Core12.c9).b1 = true := rfl
    have hc_2_2 : (coreCol2 Core12.c9).b2 = false := rfl
    have hc_2_3 : (coreCol2 Core12.c9).b3 = true := rfl
    have h_v3b2 : v3b2 = false := nomono_unit3_false h13.m0 hc_1_0 hc_1_2
    have h_v3b3 : v3b3 = true := nomono_unit3_true h13.m1 hc_1_1 hc_1_3
    have h_v4b2 : v4b2 = true := nomono_unit3_true h24.m0 hc_2_0 hc_2_2
    have h_v4b3 : v4b3 = false := nomono_unit3_false h24.m1 hc_2_1 hc_2_3
    have h_v3b0 : v3b0 = false := nomono_unit2_false h03.p0 hc_0_0 h_v3b3
    have h_v3b1 : v3b1 = true := nomono_unit3_true h23.p0 hc_2_0 h_v3b0
    have h_v4b1 : v4b1 = false := nomono_unit2_false h34.p1 h_v3b1 h_v4b2
    have h_v5b2 : v5b2 = true := nomono_unit3_true h35.m0 h_v3b0 h_v3b2
    have h_v5b3 : v5b3 = false := nomono_unit3_false h35.m1 h_v3b1 h_v3b3
    have h_v5b0 : v5b0 = true := nomono_unit2_true h25.p0 hc_2_0 h_v5b3
    have h_v4b0 : v4b0 = true := nomono_unit2_true h34.p0 h_v3b0 h_v4b1
    have h_v5b1 : v5b1 = false := nomono_unit3_false h45.p0 h_v4b0 h_v5b0
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c10).b0 = true := rfl
    have hc_0_1 : (coreCol0 Core12.c10).b1 = true := rfl
    have hc_0_2 : (coreCol0 Core12.c10).b2 = false := rfl
    have hc_0_3 : (coreCol0 Core12.c10).b3 = false := rfl
    have hc_1_0 : (coreCol1 Core12.c10).b0 = false := rfl
    have hc_1_1 : (coreCol1 Core12.c10).b1 = false := rfl
    have hc_1_2 : (coreCol1 Core12.c10).b2 = true := rfl
    have hc_1_3 : (coreCol1 Core12.c10).b3 = true := rfl
    have hc_2_0 : (coreCol2 Core12.c10).b0 = true := rfl
    have hc_2_1 : (coreCol2 Core12.c10).b1 = true := rfl
    have hc_2_2 : (coreCol2 Core12.c10).b2 = false := rfl
    have hc_2_3 : (coreCol2 Core12.c10).b3 = false := rfl
    have h_v3b1 : v3b1 = false := nomono_unit3_false h23.m0 hc_2_0 hc_2_1
    have h_v3b3 : v3b3 = true := nomono_unit3_true h23.m2 hc_2_2 hc_2_3
    have h_v3b0 : v3b0 = false := nomono_unit2_false h03.p0 hc_0_0 h_v3b3
    have h_v3b2 : v3b2 = true := nomono_unit3_true h13.p0 hc_1_0 h_v3b0
    have h_v4b1 : v4b1 = true := nomono_unit3_true h34.m0 h_v3b0 h_v3b1
    have h_v4b3 : v4b3 = false := nomono_unit3_false h34.m2 h_v3b2 h_v3b3
    have h_v4b0 : v4b0 = true := nomono_unit2_true h14.p0 hc_1_0 h_v4b3
    have h_v4b2 : v4b2 = false := nomono_unit3_false h24.p0 hc_2_0 h_v4b0
    have h_v5b1 : v5b1 = false := nomono_unit3_false h45.m0 h_v4b0 h_v4b1
    have h_v5b3 : v5b3 = true := nomono_unit3_true h45.m2 h_v4b2 h_v4b3
    have h_v5b0 : v5b0 = false := nomono_unit2_false h25.p0 hc_2_0 h_v5b3
    have h_v5b2 : v5b2 = true := nomono_unit3_true h35.p0 h_v3b0 h_v5b0
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]
  ·
    have hc_0_0 : (coreCol0 Core12.c11).b0 = true := rfl
    have hc_0_1 : (coreCol0 Core12.c11).b1 = true := rfl
    have hc_0_2 : (coreCol0 Core12.c11).b2 = false := rfl
    have hc_0_3 : (coreCol0 Core12.c11).b3 = false := rfl
    have hc_1_0 : (coreCol1 Core12.c11).b0 = true := rfl
    have hc_1_1 : (coreCol1 Core12.c11).b1 = false := rfl
    have hc_1_2 : (coreCol1 Core12.c11).b2 = false := rfl
    have hc_1_3 : (coreCol1 Core12.c11).b3 = true := rfl
    have hc_2_0 : (coreCol2 Core12.c11).b0 = false := rfl
    have hc_2_1 : (coreCol2 Core12.c11).b1 = false := rfl
    have hc_2_2 : (coreCol2 Core12.c11).b2 = true := rfl
    have hc_2_3 : (coreCol2 Core12.c11).b3 = true := rfl
    have h_v4b3 : v4b3 = false := nomono_unit3_false h14.m0 hc_1_0 hc_1_3
    have h_v3b1 : v3b1 = true := nomono_unit3_true h23.m0 hc_2_0 hc_2_1
    have h_v3b3 : v3b3 = false := nomono_unit3_false h23.m2 hc_2_2 hc_2_3
    have h_v4b1 : v4b1 = true := nomono_unit2_true h24.p1 hc_2_1 h_v4b3
    have h_v3b0 : v3b0 = false := nomono_unit1_false h34.m0 h_v3b1 h_v4b1
    have h_v4b2 : v4b2 = false := nomono_unit3_false h34.p1 h_v3b1 h_v4b1
    have h_v3b2 : v3b2 = true := nomono_unit1_true h34.p2 h_v4b2 h_v4b3
    have h_v5b3 : v5b3 = true := nomono_unit3_true h45.m2 h_v4b2 h_v4b3
    have h_v4b0 : v4b0 = true := nomono_unit2_true h24.p0 hc_2_0 h_v4b2
    have h_v5b1 : v5b1 = false := nomono_unit2_false h35.p1 h_v3b1 h_v5b3
    refine ⟨rfl, rfl, ?_⟩; simp [coreCol2, nextCore, h_v3b0, h_v3b1, h_v3b2, h_v3b3]

theorem lemma3_boundary_unsat (v1 v2 v3 v4 : Col4) (e1 e2 e3 : Bool)
    (h01 : OkPair1 v1 v2) (h12 : OkPair1 v2 v3) (h23 : OkPair1 v3 v4)
    (h34 : OkPair1 v4 (shiftUpCol v1 e1))
    (h45 : OkPair1 (shiftUpCol v1 e1) (shiftUpCol v2 e2))
    (h56 : OkPair1 (shiftUpCol v2 e2) (shiftUpCol v3 e3))
    (h02 : OkPair2 v1 v3) (h13 : OkPair2 v2 v4)
    (h24 : OkPair2 v3 (shiftUpCol v1 e1))
    (h35 : OkPair2 v4 (shiftUpCol v2 e2))
    (h46 : OkPair2 (shiftUpCol v1 e1) (shiftUpCol v3 e3))
    (h03 : OkPair3 v1 v4)
    (h14 : OkPair3 v2 (shiftUpCol v1 e1))
    (h25 : OkPair3 v3 (shiftUpCol v2 e2))
    (h36 : OkPair3 v4 (shiftUpCol v3 e3))
    (hex : OkLeftExtra v1 v2 v3 e1 e2 e3) :
    False := by
  cases v1 with | mk v1b0 v1b1 v1b2 v1b3 =>
  cases v2 with | mk v2b0 v2b1 v2b2 v2b3 =>
  cases v3 with | mk v3b0 v3b1 v3b2 v3b3 =>
  cases v4 with | mk v4b0 v4b1 v4b2 v4b3 =>
  unfold shiftUpCol at h34 h45 h56 h24 h35 h46 h14 h25 h36
  cases h_v2b3 : v2b3
  ·
    cases h_v1b2 : v1b2
    ·
      have h_v2b2 : v2b2 = true := nomono_unit2_true h01.p2 h_v1b2 h_v2b3
      have h_v1b3 : v1b3 = true := nomono_unit2_true h01.m2 h_v1b2 h_v2b3
      cases h_v3b2 : v3b2
      ·
        have h_v1b0 : v1b0 = true := nomono_unit1_true h02.m0 h_v1b2 h_v3b2
        have h_v4b3 : v4b3 = false := nomono_unit3_false h03.m0 h_v1b0 h_v1b3
        have h_v2b1 : v2b1 = true := nomono_unit1_true h13.m1 h_v2b3 h_v4b3
        have h_v4b2 : v4b2 = true := nomono_unit2_true h23.p2 h_v3b2 h_v4b3
        have h_v3b3 : v3b3 = true := nomono_unit2_true h23.m2 h_v3b2 h_v4b3
        have h_v4b1 : v4b1 = false := nomono_unit1_false h34.m1 h_v4b2 h_v1b3
        have h_e1 : e1 = false := nomono_unit3_false h34.p2 h_v4b2 h_v1b3
        have h_e2 : e2 = true := nomono_unit3_true h35.m1 h_v4b1 h_v4b3
        have h_v1b1 : v1b1 = false := nomono_unit1_false h45.p0 h_v2b1 h_v2b2
        have h_e3 : e3 = true := nomono_unit3_true h46.p1 h_v1b2 h_v3b2
        have h_v2b0 : v2b0 = false := nomono_unit2_false h01.p0 h_v1b0 h_v2b1
        exact False.elim (nomono_conflict_false h14.p0 h_v2b0 h_v1b1 h_e1)
      ·
        have h_v2b1 : v2b1 = false := nomono_unit1_false h12.m1 h_v2b2 h_v3b2
        have h_v3b3 : v3b3 = false := nomono_unit3_false h12.p2 h_v2b2 h_v3b2
        have h_v4b3 : v4b3 = true := nomono_unit3_true h13.m1 h_v2b1 h_v2b3
        have h_v4b2 : v4b2 = false := nomono_unit2_false h23.p2 h_v3b2 h_v4b3
        have h_v3b0 : v3b0 = false := nomono_unit1_false h24.m0 h_v3b2 h_v1b3
        have h_e2 : e2 = true := nomono_unit3_true h25.p0 h_v3b0 h_v2b1
        have h_v4b0 : v4b0 = true := nomono_unit1_true h35.p0 h_v2b1 h_v2b3
        have h_v4b1 : v4b1 = false := nomono_unit1_false h35.p1 h_v2b2 h_e2
        have h_e3 : e3 = false := nomono_unit3_false h36.m0 h_v4b0 h_v4b3
        have h_e1 : e1 = false := nomono_unit2_false h45.m2 h_v1b3 h_e2
        exact False.elim (nomono_conflict_false h46.m1 h_v1b2 h_e1 h_e3)
    ·
      cases h_e3 : e3
      ·
        have h_v3b3 : v3b3 = true := nomono_unit2_true h56.p2 h_v2b3 h_e3
        have h_e2 : e2 = true := nomono_unit2_true h56.m2 h_v2b3 h_e3
        have h_v3b0 : v3b0 = false := nomono_unit1_false h25.m0 h_v3b3 h_e2
        cases h_v1b1 : v1b1
        ·
          have h_v1b3 : v1b3 = true := nomono_unit3_true h24.p0 h_v3b0 h_v1b1
          have h_v4b1 : v4b1 = false := nomono_unit1_false h34.p1 h_v1b2 h_v1b3
          have h_e1 : e1 = false := nomono_unit2_false h45.m2 h_v1b3 h_e2
          have h_v2b0 : v2b0 = true := nomono_unit1_true h14.p0 h_v1b1 h_e1
          have h_v4b0 : v4b0 = true := nomono_unit2_true h23.p0 h_v3b0 h_v4b1
          have h_v3b1 : v3b1 = true := nomono_unit2_true h23.m0 h_v3b0 h_v4b1
          have h_v2b1 : v2b1 = false := nomono_unit2_false h12.m0 h_v2b0 h_v3b1
          have h_v4b2 : v4b2 = false := nomono_unit3_false h13.p0 h_v2b0 h_v4b0
          have h_v4b3 : v4b3 = true := nomono_unit3_true h13.p1 h_v2b1 h_v4b1
          have h_v3b2 : v3b2 = false := nomono_unit1_false h23.m2 h_v3b3 h_v4b3
          have h_v2b2 : v2b2 = true := nomono_unit3_true h45.p0 h_v1b1 h_v2b1
          have h_v1b0 : v1b0 = true := nomono_unit1_true h01.m0 h_v1b1 h_v2b1
          exact False.elim (nomono_conflict_true h03.p0 h_v1b0 h_v4b0 h_v4b3)
        ·
          have h_v2b2 : v2b2 = false := nomono_unit3_false h01.m1 h_v1b1 h_v1b2
          have h_v3b1 : v3b1 = false := nomono_unit2_false h02.p1 h_v1b1 h_v3b3
          have h_v1b3 : v1b3 = false := nomono_unit2_false h02.m1 h_v1b1 h_v3b3
          have h_v2b0 : v2b0 = true := nomono_unit1_true h12.p0 h_v3b0 h_v3b1
          have h_e1 : e1 = false := nomono_unit3_false h14.p0 h_v2b0 h_v1b1
          have h_v4b1 : v4b1 = true := nomono_unit3_true h23.m0 h_v3b0 h_v3b1
          have h_v3b2 : v3b2 = true := nomono_unit2_true h24.m0 h_v3b0 h_v1b3
          have h_v4b0 : v4b0 = false := nomono_unit1_false h34.p0 h_v1b1 h_v1b2
          have h_v4b2 : v4b2 = true := nomono_unit1_true h34.p2 h_v1b3 h_e1
          have h_v2b1 : v2b1 = true := nomono_unit2_true h35.p0 h_v4b0 h_v2b3
          have h_v4b3 : v4b3 = false := nomono_unit2_false h35.m1 h_v4b1 h_e2
          exact False.elim (nomono_conflict_false h36.p0 h_v4b0 h_v3b1 h_e3)
      ·
        have h_v3b2 : v3b2 = false := nomono_unit2_false h46.p1 h_v1b2 h_e3
        have h_e1 : e1 = false := nomono_unit2_false h46.m1 h_v1b2 h_e3
        have h_v2b0 : v2b0 = true := nomono_unit1_true h14.m0 h_v2b3 h_e1
        cases h_v2b2 : v2b2
        ·
          have h_v2b1 : v2b1 = true := nomono_unit1_true h12.m1 h_v2b2 h_v3b2
          have h_v3b3 : v3b3 = true := nomono_unit3_true h12.p2 h_v2b2 h_v3b2
          have h_v1b0 : v1b0 = false := nomono_unit1_false h01.p0 h_v2b0 h_v2b1
          have h_v3b0 : v3b0 = true := nomono_unit2_true h02.p0 h_v1b0 h_v3b2
          have h_v3b1 : v3b1 = false := nomono_unit3_false h12.p0 h_v2b0 h_v3b0
          have h_v4b2 : v4b2 = true := nomono_unit3_true h23.m1 h_v3b1 h_v3b2
          have h_e2 : e2 = false := nomono_unit3_false h25.p0 h_v3b0 h_v2b1
          have h_v4b1 : v4b1 = true := nomono_unit1_true h35.p1 h_v2b2 h_e2
          have h_v1b3 : v1b3 = true := nomono_unit1_true h45.p2 h_v2b3 h_e2
          have h_v1b1 : v1b1 = false := nomono_unit1_false h46.m0 h_v1b3 h_v3b3
          have h_v4b0 : v4b0 = false := nomono_unit2_false h13.p0 h_v2b0 h_v4b2
          have h_v4b3 : v4b3 = false := nomono_unit3_false h13.p1 h_v2b1 h_v4b1
          exact False.elim (nomono_conflict_true h34.p1 h_v4b1 h_v1b2 h_v1b3)
        ·
          have h_v1b1 : v1b1 = false := nomono_unit1_false h01.m1 h_v1b2 h_v2b2
          have h_v4b2 : v4b2 = false := nomono_unit3_false h13.m0 h_v2b0 h_v2b2
          have h_v3b1 : v3b1 = true := nomono_unit1_true h23.m1 h_v3b2 h_v4b2
          have h_v4b3 : v4b3 = true := nomono_unit3_true h23.p2 h_v3b2 h_v4b2
          have h_v1b3 : v1b3 = true := nomono_unit2_true h34.p2 h_v4b2 h_e1
          have h_v4b0 : v4b0 = true := nomono_unit1_true h35.m0 h_v4b2 h_v2b3
          exact False.elim (nomono_conflict_true h36.p0 h_v4b0 h_v3b1 h_e3)
  ·
    cases h_v1b2 : v1b2
    ·
      cases h_e3 : e3
      ·
        have h_v3b2 : v3b2 = true := nomono_unit2_true h46.p1 h_v1b2 h_e3
        have h_e1 : e1 = true := nomono_unit2_true h46.m1 h_v1b2 h_e3
        have h_v2b0 : v2b0 = false := nomono_unit1_false h14.m0 h_v2b3 h_e1
        cases h_v2b2 : v2b2
        ·
          have h_v1b1 : v1b1 = true := nomono_unit1_true h01.m1 h_v1b2 h_v2b2
          have h_v4b2 : v4b2 = true := nomono_unit3_true h13.m0 h_v2b0 h_v2b2
          have h_v3b1 : v3b1 = false := nomono_unit1_false h23.m1 h_v3b2 h_v4b2
          have h_v4b3 : v4b3 = false := nomono_unit3_false h23.p2 h_v3b2 h_v4b2
          have h_v1b3 : v1b3 = false := nomono_unit2_false h34.p2 h_v4b2 h_e1
          have h_v4b0 : v4b0 = false := nomono_unit1_false h35.m0 h_v4b2 h_v2b3
          exact False.elim (nomono_conflict_false h36.p0 h_v4b0 h_v3b1 h_e3)
        ·
          have h_v2b1 : v2b1 = false := nomono_unit1_false h12.m1 h_v2b2 h_v3b2
          have h_v3b3 : v3b3 = false := nomono_unit3_false h12.p2 h_v2b2 h_v3b2
          have h_v1b0 : v1b0 = true := nomono_unit1_true h01.p0 h_v2b0 h_v2b1
          have h_v3b0 : v3b0 = false := nomono_unit2_false h02.p0 h_v1b0 h_v3b2
          have h_v3b1 : v3b1 = true := nomono_unit3_true h12.p0 h_v2b0 h_v3b0
          have h_v4b2 : v4b2 = false := nomono_unit3_false h23.m1 h_v3b1 h_v3b2
          have h_e2 : e2 = true := nomono_unit3_true h25.p0 h_v3b0 h_v2b1
          have h_v4b1 : v4b1 = false := nomono_unit1_false h35.p1 h_v2b2 h_e2
          have h_v1b3 : v1b3 = false := nomono_unit1_false h45.p2 h_v2b3 h_e2
          have h_v1b1 : v1b1 = true := nomono_unit1_true h46.m0 h_v1b3 h_v3b3
          have h_v4b0 : v4b0 = true := nomono_unit2_true h13.p0 h_v2b0 h_v4b2
          have h_v4b3 : v4b3 = true := nomono_unit3_true h13.p1 h_v2b1 h_v4b1
          exact False.elim (nomono_conflict_false h34.p1 h_v4b1 h_v1b2 h_v1b3)
      ·
        have h_v3b3 : v3b3 = false := nomono_unit2_false h56.p2 h_v2b3 h_e3
        have h_e2 : e2 = false := nomono_unit2_false h56.m2 h_v2b3 h_e3
        have h_v3b0 : v3b0 = true := nomono_unit1_true h25.m0 h_v3b3 h_e2
        cases h_v1b1 : v1b1
        ·
          have h_v2b2 : v2b2 = true := nomono_unit3_true h01.m1 h_v1b1 h_v1b2
          have h_v3b1 : v3b1 = true := nomono_unit2_true h02.p1 h_v1b1 h_v3b3
          have h_v1b3 : v1b3 = true := nomono_unit2_true h02.m1 h_v1b1 h_v3b3
          have h_v2b0 : v2b0 = false := nomono_unit1_false h12.p0 h_v3b0 h_v3b1
          have h_e1 : e1 = true := nomono_unit3_true h14.p0 h_v2b0 h_v1b1
          have h_v4b1 : v4b1 = false := nomono_unit3_false h23.m0 h_v3b0 h_v3b1
          have h_v3b2 : v3b2 = false := nomono_unit2_false h24.m0 h_v3b0 h_v1b3
          have h_v4b0 : v4b0 = true := nomono_unit1_true h34.p0 h_v1b1 h_v1b2
          have h_v4b2 : v4b2 = false := nomono_unit1_false h34.p2 h_v1b3 h_e1
          have h_v2b1 : v2b1 = false := nomono_unit2_false h35.p0 h_v4b0 h_v2b3
          have h_v4b3 : v4b3 = true := nomono_unit2_true h35.m1 h_v4b1 h_e2
          exact False.elim (nomono_conflict_true h36.p0 h_v4b0 h_v3b1 h_e3)
        ·
          have h_v1b3 : v1b3 = false := nomono_unit3_false h24.p0 h_v3b0 h_v1b1
          have h_v4b1 : v4b1 = true := nomono_unit1_true h34.p1 h_v1b2 h_v1b3
          have h_e1 : e1 = true := nomono_unit2_true h45.m2 h_v1b3 h_e2
          have h_v2b0 : v2b0 = false := nomono_unit1_false h14.p0 h_v1b1 h_e1
          have h_v4b0 : v4b0 = false := nomono_unit2_false h23.p0 h_v3b0 h_v4b1
          have h_v3b1 : v3b1 = false := nomono_unit2_false h23.m0 h_v3b0 h_v4b1
          have h_v2b1 : v2b1 = true := nomono_unit2_true h12.m0 h_v2b0 h_v3b1
          have h_v4b2 : v4b2 = true := nomono_unit3_true h13.p0 h_v2b0 h_v4b0
          have h_v4b3 : v4b3 = false := nomono_unit3_false h13.p1 h_v2b1 h_v4b1
          have h_v3b2 : v3b2 = true := nomono_unit1_true h23.m2 h_v3b3 h_v4b3
          have h_v2b2 : v2b2 = false := nomono_unit3_false h45.p0 h_v1b1 h_v2b1
          have h_v1b0 : v1b0 = false := nomono_unit1_false h01.m0 h_v1b1 h_v2b1
          exact False.elim (nomono_conflict_false h03.p0 h_v1b0 h_v4b0 h_v4b3)
    ·
      have h_v2b2 : v2b2 = false := nomono_unit2_false h01.p2 h_v1b2 h_v2b3
      have h_v1b3 : v1b3 = false := nomono_unit2_false h01.m2 h_v1b2 h_v2b3
      cases h_v3b2 : v3b2
      ·
        have h_v2b1 : v2b1 = true := nomono_unit1_true h12.m1 h_v2b2 h_v3b2
        have h_v3b3 : v3b3 = true := nomono_unit3_true h12.p2 h_v2b2 h_v3b2
        have h_v4b3 : v4b3 = false := nomono_unit3_false h13.m1 h_v2b1 h_v2b3
        have h_v4b2 : v4b2 = true := nomono_unit2_true h23.p2 h_v3b2 h_v4b3
        have h_v3b0 : v3b0 = true := nomono_unit1_true h24.m0 h_v3b2 h_v1b3
        have h_e2 : e2 = false := nomono_unit3_false h25.p0 h_v3b0 h_v2b1
        have h_v4b0 : v4b0 = false := nomono_unit1_false h35.p0 h_v2b1 h_v2b3
        have h_v4b1 : v4b1 = true := nomono_unit1_true h35.p1 h_v2b2 h_e2
        have h_e3 : e3 = true := nomono_unit3_true h36.m0 h_v4b0 h_v4b3
        have h_e1 : e1 = true := nomono_unit2_true h45.m2 h_v1b3 h_e2
        exact False.elim (nomono_conflict_true h46.m1 h_v1b2 h_e1 h_e3)
      ·
        have h_v1b0 : v1b0 = false := nomono_unit1_false h02.m0 h_v1b2 h_v3b2
        have h_v4b3 : v4b3 = true := nomono_unit3_true h03.m0 h_v1b0 h_v1b3
        have h_v2b1 : v2b1 = false := nomono_unit1_false h13.m1 h_v2b3 h_v4b3
        have h_v4b2 : v4b2 = false := nomono_unit2_false h23.p2 h_v3b2 h_v4b3
        have h_v3b3 : v3b3 = false := nomono_unit2_false h23.m2 h_v3b2 h_v4b3
        have h_v4b1 : v4b1 = true := nomono_unit1_true h34.m1 h_v4b2 h_v1b3
        have h_e1 : e1 = true := nomono_unit3_true h34.p2 h_v4b2 h_v1b3
        have h_e2 : e2 = false := nomono_unit3_false h35.m1 h_v4b1 h_v4b3
        have h_v1b1 : v1b1 = true := nomono_unit1_true h45.p0 h_v2b1 h_v2b2
        have h_e3 : e3 = false := nomono_unit3_false h46.p1 h_v1b2 h_v3b2
        have h_v2b0 : v2b0 = true := nomono_unit2_true h01.p0 h_v1b0 h_v2b1
        exact False.elim (nomono_conflict_true h14.p0 h_v2b0 h_v1b1 h_e1)

def colVec (a : Nat) (col : Nat -> Bool) (t : Nat) : Col4 :=
  ⟨col t, col (a + t), col (2 * a + t), col (3 * a + t)⟩

theorem colVec_shift_up (a : Nat) (col : Nat -> Bool) (r : Nat) :
    colVec a col (a + r) = shiftUpCol (colVec a col r) (col (4 * a + r)) := by
  unfold colVec shiftUpCol
  have h1 : a + (a + r) = 2 * a + r := by omega
  have h2 : 2 * a + (a + r) = 3 * a + r := by omega
  have h3 : 3 * a + (a + r) = 4 * a + r := by omega
  rw [h1, h2, h3]

theorem okPair1_of_no_mono (a t : Nat) (col : Nat -> Bool)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col)
    (ht1 : 1 <= t) (htb : t + 1 <= a + 3) :
    OkPair1 (colVec a col t) (colVec a col (t + 1)) := by
  unfold colVec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      not_mono_of_no_triple_tplus a (4 * a + 3) t 1 col hno ht1 (by omega) (by omega)
  · simpa [Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      not_mono_of_no_triple_tminus a (4 * a + 3) t 1 col hno ht1 (by omega) (by omega)
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) (a + t) 1 col hno (by omega) (by omega) (by omega)
    have e1 : a + t + 1 = a + (t + 1) := by omega
    have e2 : a + t + 1 + 1 * a = 2 * a + (t + 1) := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) (a + t) 1 col hno (by omega) (by omega) (by omega)
    have e1 : a + t + 1 * a = 2 * a + t := by omega
    have e2 : a + t + 1 + 1 * a = 2 * a + (t + 1) := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) (2 * a + t) 1 col hno (by omega) (by omega) (by omega)
    have e1 : 2 * a + t + 1 = 2 * a + (t + 1) := by omega
    have e2 : 2 * a + t + 1 + 1 * a = 3 * a + (t + 1) := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) (2 * a + t) 1 col hno (by omega) (by omega) (by omega)
    have e1 : 2 * a + t + 1 * a = 3 * a + t := by omega
    have e2 : 2 * a + t + 1 + 1 * a = 3 * a + (t + 1) := by omega
    rw [e2, e1] at h; exact h

theorem okPair2_of_no_mono (a t : Nat) (col : Nat -> Bool)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col)
    (ht1 : 1 <= t) (htb : t + 2 <= a + 3) :
    OkPair2 (colVec a col t) (colVec a col (t + 2)) := by
  unfold colVec
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) t 2 col hno ht1 (by omega) (by omega)
    have e1 : t + 2 + 2 * a = 2 * a + (t + 2) := by omega
    rw [e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) t 2 col hno ht1 (by omega) (by omega)
    have e1 : t + 2 * a = 2 * a + t := by omega
    have e2 : t + 2 + 2 * a = 2 * a + (t + 2) := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) (a + t) 2 col hno (by omega) (by omega) (by omega)
    have e1 : a + t + 2 = a + (t + 2) := by omega
    have e2 : a + t + 2 + 2 * a = 3 * a + (t + 2) := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) (a + t) 2 col hno (by omega) (by omega) (by omega)
    have e1 : a + t + 2 * a = 3 * a + t := by omega
    have e2 : a + t + 2 + 2 * a = 3 * a + (t + 2) := by omega
    rw [e2, e1] at h; exact h

theorem okPair3_of_no_mono (a t : Nat) (col : Nat -> Bool)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col)
    (ht1 : 1 <= t) (htb : t + 3 <= a + 3) :
    OkPair3 (colVec a col t) (colVec a col (t + 3)) := by
  unfold colVec
  refine ⟨?_, ?_⟩
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) t 3 col hno ht1 (by omega) (by omega)
    have e1 : t + 3 + 3 * a = 3 * a + (t + 3) := by omega
    rw [e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) t 3 col hno ht1 (by omega) (by omega)
    have e1 : t + 3 * a = 3 * a + t := by omega
    have e2 : t + 3 + 3 * a = 3 * a + (t + 3) := by omega
    rw [e2, e1] at h; exact h

theorem okLeftExtra_of_no_mono (a : Nat) (col : Nat -> Bool)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col) :
    OkLeftExtra (colVec a col 1) (colVec a col 2) (colVec a col 3)
      (col (4 * a + 1)) (col (4 * a + 2)) (col (4 * a + 3)) := by
  unfold colVec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) (3 * a + 1) 1 col hno (by omega) (by omega) (by omega)
    have e1 : 3 * a + 1 + 1 = 3 * a + 2 := by omega
    have e2 : 3 * a + 1 + 1 + 1 * a = 4 * a + 2 := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) (3 * a + 1) 1 col hno (by omega) (by omega) (by omega)
    have e1 : 3 * a + 1 + 1 * a = 4 * a + 1 := by omega
    have e2 : 3 * a + 1 + 1 + 1 * a = 4 * a + 2 := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) (3 * a + 2) 1 col hno (by omega) (by omega) (by omega)
    have e1 : 3 * a + 2 + 1 = 3 * a + 3 := by omega
    have e2 : 3 * a + 2 + 1 + 1 * a = 4 * a + 3 := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) (3 * a + 2) 1 col hno (by omega) (by omega) (by omega)
    have e1 : 3 * a + 2 + 1 * a = 4 * a + 2 := by omega
    have e2 : 3 * a + 2 + 1 + 1 * a = 4 * a + 3 := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tplus a (4 * a + 3) (2 * a + 1) 2 col hno (by omega) (by omega) (by omega)
    have e1 : 2 * a + 1 + 2 = 2 * a + 3 := by omega
    have e2 : 2 * a + 1 + 2 + 2 * a = 4 * a + 3 := by omega
    rw [e2, e1] at h; exact h
  · have h := not_mono_of_no_triple_tminus a (4 * a + 3) (2 * a + 1) 2 col hno (by omega) (by omega) (by omega)
    have e1 : 2 * a + 1 + 2 * a = 4 * a + 1 := by omega
    have e2 : 2 * a + 1 + 2 + 2 * a = 4 * a + 3 := by omega
    rw [e2, e1] at h; exact h

theorem core_step_one (a r : Nat) (col : Nat -> Bool) (c : Core12)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col)
    (hr1 : 1 <= r) (hrb : r + 5 <= a + 3)
    (h0 : colVec a col r = coreCol0 c)
    (h1 : colVec a col (r + 1) = coreCol1 c)
    (h2 : colVec a col (r + 2) = coreCol2 c) :
    colVec a col (r + 1) = coreCol0 (nextCore c) ∧
    colVec a col (r + 2) = coreCol1 (nextCore c) ∧
    colVec a col (r + 3) = coreCol2 (nextCore c) := by
  have h23 : OkPair1 (coreCol2 c) (colVec a col (r + 3)) := by
    rw [← h2]; exact okPair1_of_no_mono a (r + 2) col hno (by omega) (by omega)
  have h34 : OkPair1 (colVec a col (r + 3)) (colVec a col (r + 4)) :=
    okPair1_of_no_mono a (r + 3) col hno (by omega) (by omega)
  have h45 : OkPair1 (colVec a col (r + 4)) (colVec a col (r + 5)) :=
    okPair1_of_no_mono a (r + 4) col hno (by omega) (by omega)
  have h13 : OkPair2 (coreCol1 c) (colVec a col (r + 3)) := by
    rw [← h1]; exact okPair2_of_no_mono a (r + 1) col hno (by omega) (by omega)
  have h24 : OkPair2 (coreCol2 c) (colVec a col (r + 4)) := by
    rw [← h2]; exact okPair2_of_no_mono a (r + 2) col hno (by omega) (by omega)
  have h35 : OkPair2 (colVec a col (r + 3)) (colVec a col (r + 5)) :=
    okPair2_of_no_mono a (r + 3) col hno (by omega) (by omega)
  have h03 : OkPair3 (coreCol0 c) (colVec a col (r + 3)) := by
    rw [← h0]; exact okPair3_of_no_mono a r col hno (by omega) (by omega)
  have h14 : OkPair3 (coreCol1 c) (colVec a col (r + 4)) := by
    rw [← h1]; exact okPair3_of_no_mono a (r + 1) col hno (by omega) (by omega)
  have h25 : OkPair3 (coreCol2 c) (colVec a col (r + 5)) := by
    rw [← h2]; exact okPair3_of_no_mono a (r + 2) col hno (by omega) (by omega)
  have hstep := lemma2_core_step c (colVec a col (r + 3)) (colVec a col (r + 4)) (colVec a col (r + 5))
    h23 h34 h45 h13 h24 h35 h03 h14 h25
  exact ⟨h1.trans hstep.1, h2.trans hstep.2.1, hstep.2.2⟩

theorem core_step_four (a r : Nat) (col : Nat -> Bool) (c : Core12)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col)
    (hr1 : 1 <= r) (hrb : r + 8 <= a + 3)
    (h0 : colVec a col r = coreCol0 c)
    (h1 : colVec a col (r + 1) = coreCol1 c)
    (h2 : colVec a col (r + 2) = coreCol2 c) :
    colVec a col (r + 4) = coreCol0 c ∧
    colVec a col (r + 5) = coreCol1 c ∧
    colVec a col (r + 6) = coreCol2 c := by
  have s1 := core_step_one a r col c hno hr1 (by omega) h0 h1 h2
  have s2 := core_step_one a (r + 1) col (nextCore c) hno (by omega) (by omega) s1.1 s1.2.1 s1.2.2
  have s3 := core_step_one a (r + 2) col (nextCore (nextCore c)) hno (by omega) (by omega) s2.1 s2.2.1 s2.2.2
  have s4 := core_step_one a (r + 3) col (nextCore (nextCore (nextCore c))) hno (by omega) (by omega) s3.1 s3.2.1 s3.2.2
  rw [nextCore_four c] at s4
  exact s4

theorem core_shift_4j (a : Nat) (col : Nat -> Bool) (c : Core12)
    (hno : ¬ HasMonoTripleWithin a (4 * a + 3) col)
    (h0 : colVec a col 3 = coreCol0 c)
    (h1 : colVec a col 4 = coreCol1 c)
    (h2 : colVec a col 5 = coreCol2 c) :
    ∀ j : Nat, 4 * j + 7 <= a + 3 ->
      colVec a col (3 + 4 * j) = coreCol0 c ∧
      colVec a col (4 + 4 * j) = coreCol1 c ∧
      colVec a col (5 + 4 * j) = coreCol2 c := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨h0, h1, h2⟩
  | succ j ih =>
    intro hle
    have hprev := ih (by omega)
    have j1 : 4 + 4 * j = 3 + 4 * j + 1 := by omega
    have j2 : 5 + 4 * j = 3 + 4 * j + 2 := by omega
    have hstep := core_step_four a (3 + 4 * j) col c hno (by omega) (by omega)
      hprev.1 (j1 ▸ hprev.2.1) (j2 ▸ hprev.2.2)
    have e0 : 3 + 4 * j + 4 = 3 + 4 * (j + 1) := by omega
    have e1 : 3 + 4 * j + 5 = 4 + 4 * (j + 1) := by omega
    have e2 : 3 + 4 * j + 6 = 5 + 4 * (j + 1) := by omega
    rw [e0, e1, e2] at hstep
    exact hstep

theorem w2_upper_bound_16k_plus_3_div4 (k : Nat) (hk : 1 <= k) (col : Nat -> Bool) :
    HasMonoTripleWithin (4 * k) (16 * k + 3) col := by
  by_cases hmono : HasMonoTripleWithin (4 * k) (16 * k + 3) col
  · exact hmono
  · exfalso
    have hno : ¬ HasMonoTripleWithin (4 * k) (16 * k + 3) col := hmono
    have hN : 4 * (4 * k) + 3 = 16 * k + 3 := by omega
    rw [← hN] at hno
    have hcore := lemma1_core_entry
      (colVec (4 * k) col 1) (colVec (4 * k) col 2) (colVec (4 * k) col 3)
      (colVec (4 * k) col 4) (colVec (4 * k) col 5) (colVec (4 * k) col 6) (colVec (4 * k) col 7)
      (okPair1_of_no_mono (4 * k) 1 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 2 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 3 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 4 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 5 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 6 col hno (by omega) (by omega))
      (okPair2_of_no_mono (4 * k) 1 col hno (by omega) (by omega))
      (okPair2_of_no_mono (4 * k) 2 col hno (by omega) (by omega))
      (okPair2_of_no_mono (4 * k) 3 col hno (by omega) (by omega))
      (okPair2_of_no_mono (4 * k) 4 col hno (by omega) (by omega))
      (okPair2_of_no_mono (4 * k) 5 col hno (by omega) (by omega))
      (okPair3_of_no_mono (4 * k) 1 col hno (by omega) (by omega))
      (okPair3_of_no_mono (4 * k) 2 col hno (by omega) (by omega))
      (okPair3_of_no_mono (4 * k) 3 col hno (by omega) (by omega))
      (okPair3_of_no_mono (4 * k) 4 col hno (by omega) (by omega))
    rcases hcore with ⟨c, hc0, hc1, hc2⟩
    have hper := core_shift_4j (4 * k) col c hno hc0 hc1 hc2 (k - 1) (by omega)
    have e3 : 3 + 4 * (k - 1) = 4 * k - 1 := by omega
    have e4 : 4 + 4 * (k - 1) = 4 * k := by omega
    have e5 : 5 + 4 * (k - 1) = 4 * k + 1 := by omega
    rw [e3, e4, e5] at hper
    have hv3_eq : colVec (4 * k) col (4 * k - 1) = colVec (4 * k) col 3 := hper.1.trans hc0.symm
    have hv4_eq : colVec (4 * k) col (4 * k) = colVec (4 * k) col 4 := hper.2.1.trans hc1.symm
    have hv5_eq : colVec (4 * k) col (4 * k + 1) = colVec (4 * k) col 5 := hper.2.2.trans hc2.symm
    have hsh1 : colVec (4 * k) col (4 * k + 1) = shiftUpCol (colVec (4 * k) col 1) (col (4 * (4 * k) + 1)) :=
      colVec_shift_up (4 * k) col 1
    have hsh2 : colVec (4 * k) col (4 * k + 2) = shiftUpCol (colVec (4 * k) col 2) (col (4 * (4 * k) + 2)) :=
      colVec_shift_up (4 * k) col 2
    have hsh3 : colVec (4 * k) col (4 * k + 3) = shiftUpCol (colVec (4 * k) col 3) (col (4 * (4 * k) + 3)) :=
      colVec_shift_up (4 * k) col 3
    have h34_raw := okPair1_of_no_mono (4 * k) (4 * k) col hno (by omega) (by omega)
    rw [hv4_eq, hsh1] at h34_raw
    have h45_raw := okPair1_of_no_mono (4 * k) (4 * k + 1) col hno (by omega) (by omega)
    rw [hsh1, hsh2] at h45_raw
    have h56_raw := okPair1_of_no_mono (4 * k) (4 * k + 2) col hno (by omega) (by omega)
    rw [hsh2, hsh3] at h56_raw
    have h24_raw := okPair2_of_no_mono (4 * k) (4 * k - 1) col hno (by omega) (by omega)
    have h24_idx : 4 * k - 1 + 2 = 4 * k + 1 := by omega
    rw [h24_idx, hv3_eq, hsh1] at h24_raw
    have h35_raw := okPair2_of_no_mono (4 * k) (4 * k) col hno (by omega) (by omega)
    rw [hv4_eq, hsh2] at h35_raw
    have h46_raw := okPair2_of_no_mono (4 * k) (4 * k + 1) col hno (by omega) (by omega)
    have h46_idx : 4 * k + 1 + 2 = 4 * k + 3 := by omega
    rw [h46_idx, hsh1, hsh3] at h46_raw
    have h14_raw := okPair3_of_no_mono (4 * k) 2 col hno (by omega) (by omega)
    have h14_eq : colVec (4 * k) col 5 = shiftUpCol (colVec (4 * k) col 1) (col (4 * (4 * k) + 1)) :=
      hv5_eq.symm.trans hsh1
    rw [h14_eq] at h14_raw
    have h25_raw := okPair3_of_no_mono (4 * k) (4 * k - 1) col hno (by omega) (by omega)
    have h25_idx : 4 * k - 1 + 3 = 4 * k + 2 := by omega
    rw [h25_idx, hv3_eq, hsh2] at h25_raw
    have h36_raw := okPair3_of_no_mono (4 * k) (4 * k) col hno (by omega) (by omega)
    rw [hv4_eq, hsh3] at h36_raw
    exact lemma3_boundary_unsat
      (colVec (4 * k) col 1) (colVec (4 * k) col 2) (colVec (4 * k) col 3) (colVec (4 * k) col 4)
      (col (4 * (4 * k) + 1)) (col (4 * (4 * k) + 2)) (col (4 * (4 * k) + 3))
      (okPair1_of_no_mono (4 * k) 1 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 2 col hno (by omega) (by omega))
      (okPair1_of_no_mono (4 * k) 3 col hno (by omega) (by omega))
      h34_raw h45_raw h56_raw
      (okPair2_of_no_mono (4 * k) 1 col hno (by omega) (by omega))
      (okPair2_of_no_mono (4 * k) 2 col hno (by omega) (by omega))
      h24_raw h35_raw h46_raw
      (okPair3_of_no_mono (4 * k) 1 col hno (by omega) (by omega))
      h14_raw h25_raw h36_raw
      (okLeftExtra_of_no_mono (4 * k) col hno)

def exactW2Threshold (a : Nat) : Nat :=
  if a % 4 == 0 then 4 * a + 3 else 4 * a + 5

theorem w2_exact_closed_form_all_a (a : Nat) (ha_pos : 1 <= a) :
    (∃ col_lb : Nat -> Bool,
      ∀ x y z : Nat,
        1 <= x -> x <= exactW2Threshold a - 1 ->
        1 <= y -> y <= exactW2Threshold a - 1 ->
        x ≠ y -> x + a * y = (a + 1) * z ->
        ¬ (col_lb x = col_lb y ∧ col_lb y = col_lb z)) ∧
    (∀ col_ub : Nat -> Bool, HasMonoTripleWithin a (exactW2Threshold a) col_ub) := by
  by_cases h0 : a % 4 = 0
  · have hb0 : (a % 4 == 0) = true := beq_iff_eq.mpr h0
    have hthr : exactW2Threshold a = 4 * a + 3 := by unfold exactW2Threshold; simp [hb0]
    rw [hthr]
    constructor
    · refine ⟨fun t => fiveBlockDiv4Color a t == 1, ?_⟩
      intro x y z hx1 hxn hy1 hyn hne heq hmono
      have hnot := w2_div4_fiveblock_lower_bound_universal a x y z ha_pos h0 hx1 (by omega) hy1 (by omega) hne heq
      have hbound : ∀ t : Nat, fiveBlockDiv4Color a t = 0 ∨ fiveBlockDiv4Color a t = 1 := by
        intro t; rcases fiveblock_char a t with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
      apply hnot
      rcases hbound x with hcx | hcx <;>
      rcases hbound y with hcy | hcy <;>
      rcases hbound z with hcz | hcz <;>
      simp [hcx, hcy, hcz] at hmono ⊢
    · intro col_ub
      have hdiv : a = 4 * (a / 4) := by omega
      have hk : 1 <= a / 4 := by omega
      generalize a / 4 = k at hdiv hk
      subst hdiv
      have hN_eq : 4 * (4 * k) + 3 = 16 * k + 3 := by omega
      rw [hN_eq]
      exact w2_upper_bound_16k_plus_3_div4 k hk col_ub
  · have hb0 : (a % 4 == 0) = false := by
      cases h : (a % 4 == 0)
      · rfl
      · exact False.elim (h0 (beq_iff_eq.mp h))
    have hthr : exactW2Threshold a = 4 * a + 5 := by unfold exactW2Threshold; simp [hb0]
    rw [hthr]
    have hnd := w2_exact_closed_form_non_div4 a ha_pos h0
    exact ⟨hnd.1, hnd.2⟩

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
#print axioms w2_upper_bound_16k_plus_3_div4
#print axioms w2_exact_closed_form_all_a
#print axioms k8_three_bipartite_c3_c5_free

end AlpLab.Weighted3ApAndOddCycleRamsey
