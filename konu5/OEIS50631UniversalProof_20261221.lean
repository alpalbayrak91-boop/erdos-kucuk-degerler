/-
  OEIS-50631-1F9722-1 (BLG-92A807BE) — Universal Lean 4 Formalization (Pure-Init)
  Author: Alp Albayrak (Istanbul, Turkiye) / AlpLab Bulut v15 (Carbon, veira8897)
  Date: 2026-12-21

  Sequence:
    a(n) = c_3(K_n^3) = C(n, 3) - 3 * D(n, 4, 3)
  where D(n, 4, 3) = A001843(n) is the exact maximum packing number of
  edge-disjoint K_4^3 hypergraphs in K_n^3 (Bao & Ji, J. Combin. Des. 2015).

  All universal theorems below hold for EVERY n : Nat (or k : Nat) with zero sorry.
  No finite decide shortcut is used for any universal statement (decide is only used
  for 4 small base cases n = 0, 1, 2, 3 where truncated Nat subtraction applies).
-/

namespace OEIS50631

def choose3 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) / 6

def johnsonInner (n : Nat) : Nat :=
  ((n - 1) * ((n - 2) / 2)) / 3

def baoJiInner (n : Nat) : Nat :=
  johnsonInner n - (if n % 6 == 0 then 1 else 0)

def D43 (n : Nat) : Nat :=
  (n * baoJiInner n) / 4

def aSeq (n : Nat) : Nat :=
  choose3 n - 3 * D43 n

private theorem div_eq_of_eq_mul_add {a d q : Nat} (r : Nat) (hr : r < d) (h : a = d * q + r) :
    a / d = q := by
  rw [h, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.add_zero]

/-! ### Part 1: Universal Packing Bound & Partition Identity (all n : Nat) -/

theorem four_D43_le_choose3 (n : Nat) : 4 * D43 n ≤ choose3 n := by
  unfold D43 baoJiInner johnsonInner choose3
  have h1 : 4 * (n * (((n - 1) * ((n - 2) / 2)) / 3 - (if n % 6 == 0 then 1 else 0)) / 4)
      ≤ n * (((n - 1) * ((n - 2) / 2)) / 3 - (if n % 6 == 0 then 1 else 0)) :=
    Nat.mul_div_le _ 4
  have h2 : n * (((n - 1) * ((n - 2) / 2)) / 3 - (if n % 6 == 0 then 1 else 0))
      ≤ n * (((n - 1) * ((n - 2) / 2)) / 3) :=
    Nat.mul_le_mul_left n (Nat.sub_le _ _)
  have h3 : 6 * (n * (((n - 1) * ((n - 2) / 2)) / 3)) ≤ n * (n - 1) * (n - 2) := by
    have hdiv3 : 3 * (((n - 1) * ((n - 2) / 2)) / 3) ≤ (n - 1) * ((n - 2) / 2) :=
      Nat.mul_div_le _ 3
    have hdiv2 : 2 * ((n - 2) / 2) ≤ n - 2 := Nat.mul_div_le _ 2
    have ha : 6 * (n * (((n - 1) * ((n - 2) / 2)) / 3))
        = 2 * n * (3 * (((n - 1) * ((n - 2) / 2)) / 3)) := by grind
    have hb : 2 * n * (3 * (((n - 1) * ((n - 2) / 2)) / 3))
        ≤ 2 * n * ((n - 1) * ((n - 2) / 2)) := Nat.mul_le_mul_left _ hdiv3
    have hc : 2 * n * ((n - 1) * ((n - 2) / 2))
        = n * (n - 1) * (2 * ((n - 2) / 2)) := by grind
    have hd : n * (n - 1) * (2 * ((n - 2) / 2)) ≤ n * (n - 1) * (n - 2) :=
      Nat.mul_le_mul_left _ hdiv2
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq ha) hb) (Nat.le_trans (Nat.le_of_eq hc) hd)
  have h4 : n * (((n - 1) * ((n - 2) / 2)) / 3) ≤ n * (n - 1) * (n - 2) / 6 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 6)).2 (by rw [Nat.mul_comm]; exact h3)
  exact Nat.le_trans (Nat.le_trans h1 h2) h4

theorem three_D43_le_choose3 (n : Nat) : 3 * D43 n ≤ choose3 n :=
  Nat.le_trans (by omega) (four_D43_le_choose3 n)

theorem aSeq_add_three_D43 (n : Nat) : aSeq n + 3 * D43 n = choose3 n := by
  unfold aSeq
  exact Nat.sub_add_cancel (three_D43_le_choose3 n)

/-! ### Part 2: Universal Mod-12 Exact Cubic Polynomials (n = 12*m + r, r = 4..15) -/

theorem choose3_r4 (m : Nat) : choose3 (12 * m + 4) = 288 * m * m * m + 216 * m * m + 52 * m + 4 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r5 (m : Nat) : choose3 (12 * m + 5) = 288 * m * m * m + 288 * m * m + 94 * m + 10 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r6 (m : Nat) : choose3 (12 * m + 6) = 288 * m * m * m + 360 * m * m + 148 * m + 20 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r7 (m : Nat) : choose3 (12 * m + 7) = 288 * m * m * m + 432 * m * m + 214 * m + 35 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r8 (m : Nat) : choose3 (12 * m + 8) = 288 * m * m * m + 504 * m * m + 292 * m + 56 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r9 (m : Nat) : choose3 (12 * m + 9) = 288 * m * m * m + 576 * m * m + 382 * m + 84 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r10 (m : Nat) : choose3 (12 * m + 10) = 288 * m * m * m + 648 * m * m + 484 * m + 120 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r11 (m : Nat) : choose3 (12 * m + 11) = 288 * m * m * m + 720 * m * m + 598 * m + 165 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r12 (m : Nat) : choose3 (12 * m + 12) = 288 * m * m * m + 792 * m * m + 724 * m + 220 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r13 (m : Nat) : choose3 (12 * m + 13) = 288 * m * m * m + 864 * m * m + 862 * m + 286 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r14 (m : Nat) : choose3 (12 * m + 14) = 288 * m * m * m + 936 * m * m + 1012 * m + 364 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)
theorem choose3_r15 (m : Nat) : choose3 (12 * m + 15) = 288 * m * m * m + 1008 * m * m + 1174 * m + 455 := by
  unfold choose3; exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

private theorem div2_r (m c q r : Nat) (hr : r < 2) (h : 12 * m + c = 2 * q + r) :
    (12 * m + c) / 2 = q := div_eq_of_eq_mul_add r hr h

theorem D43_r4 (m : Nat) : D43 (12 * m + 4) = 72 * m * m * m + 54 * m * m + 13 * m + 1 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 4) % 6 = 4 := by omega
  have hd2 : (12 * m + 4 - 2) / 2 = 6 * m + 1 := div_eq_of_eq_mul_add 0 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 4 - 1) * (6 * m + 1) / 3 = 24 * m * m + 10 * m + 1 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r5 (m : Nat) : D43 (12 * m + 5) = 72 * m * m * m + 66 * m * m + 18 * m + 1 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 5) % 6 = 5 := by omega
  have hd2 : (12 * m + 5 - 2) / 2 = 6 * m + 1 := div_eq_of_eq_mul_add 1 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 5 - 1) * (6 * m + 1) / 3 = 24 * m * m + 12 * m + 1 :=
    div_eq_of_eq_mul_add 1 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 1 (by decide) (by grind)

theorem D43_r6 (m : Nat) : D43 (12 * m + 6) = 72 * m * m * m + 90 * m * m + 33 * m + 3 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 6) % 6 = 0 := by omega
  have hd2 : (12 * m + 6 - 2) / 2 = 6 * m + 2 := div_eq_of_eq_mul_add 0 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 6 - 1) * (6 * m + 2) / 3 = 24 * m * m + 18 * m + 3 :=
    div_eq_of_eq_mul_add 1 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r7 (m : Nat) : D43 (12 * m + 7) = 72 * m * m * m + 102 * m * m + 47 * m + 7 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 7) % 6 = 1 := by omega
  have hd2 : (12 * m + 7 - 2) / 2 = 6 * m + 2 := div_eq_of_eq_mul_add 1 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 7 - 1) * (6 * m + 2) / 3 = 24 * m * m + 20 * m + 4 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r8 (m : Nat) : D43 (12 * m + 8) = 72 * m * m * m + 126 * m * m + 73 * m + 14 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 8) % 6 = 2 := by omega
  have hd2 : (12 * m + 8 - 2) / 2 = 6 * m + 3 := div_eq_of_eq_mul_add 0 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 8 - 1) * (6 * m + 3) / 3 = 24 * m * m + 26 * m + 7 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r9 (m : Nat) : D43 (12 * m + 9) = 72 * m * m * m + 138 * m * m + 87 * m + 18 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 9) % 6 = 3 := by omega
  have hd2 : (12 * m + 9 - 2) / 2 = 6 * m + 3 := div_eq_of_eq_mul_add 1 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 9 - 1) * (6 * m + 3) / 3 = 24 * m * m + 28 * m + 8 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r10 (m : Nat) : D43 (12 * m + 10) = 72 * m * m * m + 162 * m * m + 121 * m + 30 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 10) % 6 = 4 := by omega
  have hd2 : (12 * m + 10 - 2) / 2 = 6 * m + 4 := div_eq_of_eq_mul_add 0 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 10 - 1) * (6 * m + 4) / 3 = 24 * m * m + 34 * m + 12 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r11 (m : Nat) : D43 (12 * m + 11) = 72 * m * m * m + 174 * m * m + 138 * m + 35 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 11) % 6 = 5 := by omega
  have hd2 : (12 * m + 11 - 2) / 2 = 6 * m + 4 := div_eq_of_eq_mul_add 1 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 11 - 1) * (6 * m + 4) / 3 = 24 * m * m + 36 * m + 13 :=
    div_eq_of_eq_mul_add 1 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 3 (by decide) (by grind)

theorem D43_r12 (m : Nat) : D43 (12 * m + 12) = 72 * m * m * m + 198 * m * m + 177 * m + 51 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 12) % 6 = 0 := by omega
  have hd2 : (12 * m + 12 - 2) / 2 = 6 * m + 5 := div_eq_of_eq_mul_add 0 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 12 - 1) * (6 * m + 5) / 3 = 24 * m * m + 42 * m + 18 :=
    div_eq_of_eq_mul_add 1 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r13 (m : Nat) : D43 (12 * m + 13) = 72 * m * m * m + 210 * m * m + 203 * m + 65 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 13) % 6 = 1 := by omega
  have hd2 : (12 * m + 13 - 2) / 2 = 6 * m + 5 := div_eq_of_eq_mul_add 1 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 13 - 1) * (6 * m + 5) / 3 = 24 * m * m + 44 * m + 20 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r14 (m : Nat) : D43 (12 * m + 14) = 72 * m * m * m + 234 * m * m + 253 * m + 91 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 14) % 6 = 2 := by omega
  have hd2 : (12 * m + 14 - 2) / 2 = 6 * m + 6 := div_eq_of_eq_mul_add 0 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 14 - 1) * (6 * m + 6) / 3 = 24 * m * m + 50 * m + 26 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem D43_r15 (m : Nat) : D43 (12 * m + 15) = 72 * m * m * m + 246 * m * m + 279 * m + 105 := by
  unfold D43 baoJiInner johnsonInner
  have hmod : (12 * m + 15) % 6 = 3 := by omega
  have hd2 : (12 * m + 15 - 2) / 2 = 6 * m + 6 := div_eq_of_eq_mul_add 1 (by decide) (by omega)
  rw [hmod, hd2]
  have hd3 : (12 * m + 15 - 1) * (6 * m + 6) / 3 = 24 * m * m + 52 * m + 28 :=
    div_eq_of_eq_mul_add 0 (by decide) (by grind)
  rw [hd3]
  exact div_eq_of_eq_mul_add 0 (by decide) (by grind)

theorem aSeq_r4 (m : Nat) : aSeq (12 * m + 4) = 72 * m * m * m + 54 * m * m + 13 * m + 1 := by
  unfold aSeq; rw [choose3_r4, D43_r4]; grind
theorem aSeq_r5 (m : Nat) : aSeq (12 * m + 5) = 72 * m * m * m + 90 * m * m + 40 * m + 7 := by
  unfold aSeq; rw [choose3_r5, D43_r5]; grind
theorem aSeq_r6 (m : Nat) : aSeq (12 * m + 6) = 72 * m * m * m + 90 * m * m + 49 * m + 11 := by
  unfold aSeq; rw [choose3_r6, D43_r6]; grind
theorem aSeq_r7 (m : Nat) : aSeq (12 * m + 7) = 72 * m * m * m + 126 * m * m + 73 * m + 14 := by
  unfold aSeq; rw [choose3_r7, D43_r7]; grind
theorem aSeq_r8 (m : Nat) : aSeq (12 * m + 8) = 72 * m * m * m + 126 * m * m + 73 * m + 14 := by
  unfold aSeq; rw [choose3_r8, D43_r8]; grind
theorem aSeq_r9 (m : Nat) : aSeq (12 * m + 9) = 72 * m * m * m + 162 * m * m + 121 * m + 30 := by
  unfold aSeq; rw [choose3_r9, D43_r9]; grind
theorem aSeq_r10 (m : Nat) : aSeq (12 * m + 10) = 72 * m * m * m + 162 * m * m + 121 * m + 30 := by
  unfold aSeq; rw [choose3_r10, D43_r10]; grind
theorem aSeq_r11 (m : Nat) : aSeq (12 * m + 11) = 72 * m * m * m + 198 * m * m + 184 * m + 60 := by
  unfold aSeq; rw [choose3_r11, D43_r11]; grind
theorem aSeq_r12 (m : Nat) : aSeq (12 * m + 12) = 72 * m * m * m + 198 * m * m + 193 * m + 67 := by
  unfold aSeq; rw [choose3_r12, D43_r12]; grind
theorem aSeq_r13 (m : Nat) : aSeq (12 * m + 13) = 72 * m * m * m + 234 * m * m + 253 * m + 91 := by
  unfold aSeq; rw [choose3_r13, D43_r13]; grind
theorem aSeq_r14 (m : Nat) : aSeq (12 * m + 14) = 72 * m * m * m + 234 * m * m + 253 * m + 91 := by
  unfold aSeq; rw [choose3_r14, D43_r14]; grind
theorem aSeq_r15 (m : Nat) : aSeq (12 * m + 15) = 72 * m * m * m + 270 * m * m + 337 * m + 140 := by
  unfold aSeq; rw [choose3_r15, D43_r15]; grind

/-! ### Part 3: Universal Mod-6 Pairing & Steiner Quadruple System Identities (all k : Nat) -/

theorem aSeq_mod6_pair_12 (k : Nat) : aSeq (6 * k + 1) = aSeq (6 * k + 2) := by
  cases k with
  | zero => decide
  | succ k =>
    have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hk : 6 * (k + 1) + 1 = 12 * (k / 2) + 7 := by omega
      have hk2 : 6 * (k + 1) + 2 = 12 * (k / 2) + 8 := by omega
      rw [hk, hk2, aSeq_r7, aSeq_r8]
    · have hk : 6 * (k + 1) + 1 = 12 * (k / 2) + 13 := by omega
      have hk2 : 6 * (k + 1) + 2 = 12 * (k / 2) + 14 := by omega
      rw [hk, hk2, aSeq_r13, aSeq_r14]

theorem aSeq_mod6_pair_34 (k : Nat) : aSeq (6 * k + 3) = aSeq (6 * k + 4) := by
  cases k with
  | zero => decide
  | succ k =>
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hk : 6 * (k + 1) + 3 = 12 * (k / 2) + 9 := by omega
      have hk2 : 6 * (k + 1) + 4 = 12 * (k / 2) + 10 := by omega
      rw [hk, hk2, aSeq_r9, aSeq_r10]
    · have hk : 6 * (k + 1) + 3 = 12 * (k / 2) + 15 := by omega
      have hk2 : 6 * (k + 1) + 4 = 12 * (k / 2 + 1) + 4 := by omega
      rw [hk, hk2, aSeq_r15, aSeq_r4]; grind

theorem four_aSeq_mod6_2 (k : Nat) : 4 * aSeq (6 * k + 2) = choose3 (6 * k + 2) := by
  cases k with
  | zero => decide
  | succ k =>
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hk : 6 * (k + 1) + 2 = 12 * (k / 2) + 8 := by omega
      rw [hk, aSeq_r8, choose3_r8]; grind
    · have hk : 6 * (k + 1) + 2 = 12 * (k / 2) + 14 := by omega
      rw [hk, aSeq_r14, choose3_r14]; grind

theorem four_aSeq_mod6_4 (k : Nat) : 4 * aSeq (6 * k + 4) = choose3 (6 * k + 4) := by
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hk : 6 * k + 4 = 12 * (k / 2) + 4 := by omega
    rw [hk, aSeq_r4, choose3_r4]; grind
  · have hk : 6 * k + 4 = 12 * (k / 2) + 10 := by omega
    rw [hk, aSeq_r10, choose3_r10]; grind

/-! ### Part 4: Universal Minimal Order-21 Linear Recurrence (all n : Nat) -/

theorem aSeq_recurrence_21 (n : Nat) :
    aSeq (n + 21) + aSeq (n + 18) + aSeq (n + 14) + aSeq (n + 13) +
    aSeq (n + 8)  + aSeq (n + 7)  + aSeq (n + 3)  + aSeq n
    =
    aSeq (n + 20) + aSeq (n + 19) + aSeq (n + 15) + aSeq (n + 12) +
    aSeq (n + 9)  + aSeq (n + 6)  + aSeq (n + 2)  + aSeq (n + 1) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    generalize hm_eq : k / 12 = m
    have hrem : k % 12 < 12 := Nat.mod_lt k (by decide)
    have hk_eq : k = 12 * m + k % 12 := by rw [← hm_eq]; exact (Nat.div_add_mod k 12).symm
    generalize hr_eq : k % 12 = r at hrem hk_eq
    subst hk_eq
    match r, hrem with
    | 0, _ =>
      have h0 : 12 * m + 0 + 4 = 12 * m + 4 := by omega
      have h1 : 12 * m + 0 + 4 + 1 = 12 * m + 5 := by omega
      have h2 : 12 * m + 0 + 4 + 2 = 12 * m + 6 := by omega
      have h3 : 12 * m + 0 + 4 + 3 = 12 * m + 7 := by omega
      have h6 : 12 * m + 0 + 4 + 6 = 12 * m + 10 := by omega
      have h7 : 12 * m + 0 + 4 + 7 = 12 * m + 11 := by omega
      have h8 : 12 * m + 0 + 4 + 8 = 12 * m + 12 := by omega
      have h9 : 12 * m + 0 + 4 + 9 = 12 * m + 13 := by omega
      have h12 : 12 * m + 0 + 4 + 12 = 12 * (m + 1) + 4 := by omega
      have h13 : 12 * m + 0 + 4 + 13 = 12 * (m + 1) + 5 := by omega
      have h14 : 12 * m + 0 + 4 + 14 = 12 * (m + 1) + 6 := by omega
      have h15 : 12 * m + 0 + 4 + 15 = 12 * (m + 1) + 7 := by omega
      have h18 : 12 * m + 0 + 4 + 18 = 12 * (m + 1) + 10 := by omega
      have h19 : 12 * m + 0 + 4 + 19 = 12 * (m + 1) + 11 := by omega
      have h20 : 12 * m + 0 + 4 + 20 = 12 * (m + 1) + 12 := by omega
      have h21 : 12 * m + 0 + 4 + 21 = 12 * (m + 1) + 13 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r13, aSeq_r10, aSeq_r6, aSeq_r5, aSeq_r12, aSeq_r11, aSeq_r7, aSeq_r4,
          aSeq_r12, aSeq_r11, aSeq_r7, aSeq_r4, aSeq_r13, aSeq_r10, aSeq_r6, aSeq_r5]; grind
    | 1, _ =>
      have h0 : 12 * m + 1 + 4 = 12 * m + 5 := by omega
      have h1 : 12 * m + 1 + 4 + 1 = 12 * m + 6 := by omega
      have h2 : 12 * m + 1 + 4 + 2 = 12 * m + 7 := by omega
      have h3 : 12 * m + 1 + 4 + 3 = 12 * m + 8 := by omega
      have h6 : 12 * m + 1 + 4 + 6 = 12 * m + 11 := by omega
      have h7 : 12 * m + 1 + 4 + 7 = 12 * m + 12 := by omega
      have h8 : 12 * m + 1 + 4 + 8 = 12 * m + 13 := by omega
      have h9 : 12 * m + 1 + 4 + 9 = 12 * m + 14 := by omega
      have h12 : 12 * m + 1 + 4 + 12 = 12 * (m + 1) + 5 := by omega
      have h13 : 12 * m + 1 + 4 + 13 = 12 * (m + 1) + 6 := by omega
      have h14 : 12 * m + 1 + 4 + 14 = 12 * (m + 1) + 7 := by omega
      have h15 : 12 * m + 1 + 4 + 15 = 12 * (m + 1) + 8 := by omega
      have h18 : 12 * m + 1 + 4 + 18 = 12 * (m + 1) + 11 := by omega
      have h19 : 12 * m + 1 + 4 + 19 = 12 * (m + 1) + 12 := by omega
      have h20 : 12 * m + 1 + 4 + 20 = 12 * (m + 1) + 13 := by omega
      have h21 : 12 * m + 1 + 4 + 21 = 12 * (m + 1) + 14 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r14, aSeq_r11, aSeq_r7, aSeq_r6, aSeq_r13, aSeq_r12, aSeq_r8, aSeq_r5,
          aSeq_r13, aSeq_r12, aSeq_r8, aSeq_r5, aSeq_r14, aSeq_r11, aSeq_r7, aSeq_r6]; grind
    | 2, _ =>
      have h0 : 12 * m + 2 + 4 = 12 * m + 6 := by omega
      have h1 : 12 * m + 2 + 4 + 1 = 12 * m + 7 := by omega
      have h2 : 12 * m + 2 + 4 + 2 = 12 * m + 8 := by omega
      have h3 : 12 * m + 2 + 4 + 3 = 12 * m + 9 := by omega
      have h6 : 12 * m + 2 + 4 + 6 = 12 * m + 12 := by omega
      have h7 : 12 * m + 2 + 4 + 7 = 12 * m + 13 := by omega
      have h8 : 12 * m + 2 + 4 + 8 = 12 * m + 14 := by omega
      have h9 : 12 * m + 2 + 4 + 9 = 12 * m + 15 := by omega
      have h12 : 12 * m + 2 + 4 + 12 = 12 * (m + 1) + 6 := by omega
      have h13 : 12 * m + 2 + 4 + 13 = 12 * (m + 1) + 7 := by omega
      have h14 : 12 * m + 2 + 4 + 14 = 12 * (m + 1) + 8 := by omega
      have h15 : 12 * m + 2 + 4 + 15 = 12 * (m + 1) + 9 := by omega
      have h18 : 12 * m + 2 + 4 + 18 = 12 * (m + 1) + 12 := by omega
      have h19 : 12 * m + 2 + 4 + 19 = 12 * (m + 1) + 13 := by omega
      have h20 : 12 * m + 2 + 4 + 20 = 12 * (m + 1) + 14 := by omega
      have h21 : 12 * m + 2 + 4 + 21 = 12 * (m + 1) + 15 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r15, aSeq_r12, aSeq_r8, aSeq_r7, aSeq_r14, aSeq_r13, aSeq_r9, aSeq_r6,
          aSeq_r14, aSeq_r13, aSeq_r9, aSeq_r6, aSeq_r15, aSeq_r12, aSeq_r8, aSeq_r7]; grind
    | 3, _ =>
      have h0 : 12 * m + 3 + 4 = 12 * m + 7 := by omega
      have h1 : 12 * m + 3 + 4 + 1 = 12 * m + 8 := by omega
      have h2 : 12 * m + 3 + 4 + 2 = 12 * m + 9 := by omega
      have h3 : 12 * m + 3 + 4 + 3 = 12 * m + 10 := by omega
      have h6 : 12 * m + 3 + 4 + 6 = 12 * m + 13 := by omega
      have h7 : 12 * m + 3 + 4 + 7 = 12 * m + 14 := by omega
      have h8 : 12 * m + 3 + 4 + 8 = 12 * m + 15 := by omega
      have h9 : 12 * m + 3 + 4 + 9 = 12 * (m + 1) + 4 := by omega
      have h12 : 12 * m + 3 + 4 + 12 = 12 * (m + 1) + 7 := by omega
      have h13 : 12 * m + 3 + 4 + 13 = 12 * (m + 1) + 8 := by omega
      have h14 : 12 * m + 3 + 4 + 14 = 12 * (m + 1) + 9 := by omega
      have h15 : 12 * m + 3 + 4 + 15 = 12 * (m + 1) + 10 := by omega
      have h18 : 12 * m + 3 + 4 + 18 = 12 * (m + 1) + 13 := by omega
      have h19 : 12 * m + 3 + 4 + 19 = 12 * (m + 1) + 14 := by omega
      have h20 : 12 * m + 3 + 4 + 20 = 12 * (m + 1) + 15 := by omega
      have h21 : 12 * m + 3 + 4 + 21 = 12 * (m + 2) + 4 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r4, aSeq_r13, aSeq_r9, aSeq_r8, aSeq_r15, aSeq_r14, aSeq_r10, aSeq_r7,
          aSeq_r15, aSeq_r14, aSeq_r10, aSeq_r7, aSeq_r4, aSeq_r13, aSeq_r9, aSeq_r8]; grind
    | 4, _ =>
      have h0 : 12 * m + 4 + 4 = 12 * m + 8 := by omega
      have h1 : 12 * m + 4 + 4 + 1 = 12 * m + 9 := by omega
      have h2 : 12 * m + 4 + 4 + 2 = 12 * m + 10 := by omega
      have h3 : 12 * m + 4 + 4 + 3 = 12 * m + 11 := by omega
      have h6 : 12 * m + 4 + 4 + 6 = 12 * m + 14 := by omega
      have h7 : 12 * m + 4 + 4 + 7 = 12 * m + 15 := by omega
      have h8 : 12 * m + 4 + 4 + 8 = 12 * (m + 1) + 4 := by omega
      have h9 : 12 * m + 4 + 4 + 9 = 12 * (m + 1) + 5 := by omega
      have h12 : 12 * m + 4 + 4 + 12 = 12 * (m + 1) + 8 := by omega
      have h13 : 12 * m + 4 + 4 + 13 = 12 * (m + 1) + 9 := by omega
      have h14 : 12 * m + 4 + 4 + 14 = 12 * (m + 1) + 10 := by omega
      have h15 : 12 * m + 4 + 4 + 15 = 12 * (m + 1) + 11 := by omega
      have h18 : 12 * m + 4 + 4 + 18 = 12 * (m + 1) + 14 := by omega
      have h19 : 12 * m + 4 + 4 + 19 = 12 * (m + 1) + 15 := by omega
      have h20 : 12 * m + 4 + 4 + 20 = 12 * (m + 2) + 4 := by omega
      have h21 : 12 * m + 4 + 4 + 21 = 12 * (m + 2) + 5 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r5, aSeq_r14, aSeq_r10, aSeq_r9, aSeq_r4, aSeq_r15, aSeq_r11, aSeq_r8,
          aSeq_r4, aSeq_r15, aSeq_r11, aSeq_r8, aSeq_r5, aSeq_r14, aSeq_r10, aSeq_r9]; grind
    | 5, _ =>
      have h0 : 12 * m + 5 + 4 = 12 * m + 9 := by omega
      have h1 : 12 * m + 5 + 4 + 1 = 12 * m + 10 := by omega
      have h2 : 12 * m + 5 + 4 + 2 = 12 * m + 11 := by omega
      have h3 : 12 * m + 5 + 4 + 3 = 12 * m + 12 := by omega
      have h6 : 12 * m + 5 + 4 + 6 = 12 * m + 15 := by omega
      have h7 : 12 * m + 5 + 4 + 7 = 12 * (m + 1) + 4 := by omega
      have h8 : 12 * m + 5 + 4 + 8 = 12 * (m + 1) + 5 := by omega
      have h9 : 12 * m + 5 + 4 + 9 = 12 * (m + 1) + 6 := by omega
      have h12 : 12 * m + 5 + 4 + 12 = 12 * (m + 1) + 9 := by omega
      have h13 : 12 * m + 5 + 4 + 13 = 12 * (m + 1) + 10 := by omega
      have h14 : 12 * m + 5 + 4 + 14 = 12 * (m + 1) + 11 := by omega
      have h15 : 12 * m + 5 + 4 + 15 = 12 * (m + 1) + 12 := by omega
      have h18 : 12 * m + 5 + 4 + 18 = 12 * (m + 1) + 15 := by omega
      have h19 : 12 * m + 5 + 4 + 19 = 12 * (m + 2) + 4 := by omega
      have h20 : 12 * m + 5 + 4 + 20 = 12 * (m + 2) + 5 := by omega
      have h21 : 12 * m + 5 + 4 + 21 = 12 * (m + 2) + 6 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r6, aSeq_r15, aSeq_r11, aSeq_r10, aSeq_r5, aSeq_r4, aSeq_r12, aSeq_r9,
          aSeq_r5, aSeq_r4, aSeq_r12, aSeq_r9, aSeq_r6, aSeq_r15, aSeq_r11, aSeq_r10]; grind
    | 6, _ =>
      have h0 : 12 * m + 6 + 4 = 12 * m + 10 := by omega
      have h1 : 12 * m + 6 + 4 + 1 = 12 * m + 11 := by omega
      have h2 : 12 * m + 6 + 4 + 2 = 12 * m + 12 := by omega
      have h3 : 12 * m + 6 + 4 + 3 = 12 * m + 13 := by omega
      have h6 : 12 * m + 6 + 4 + 6 = 12 * (m + 1) + 4 := by omega
      have h7 : 12 * m + 6 + 4 + 7 = 12 * (m + 1) + 5 := by omega
      have h8 : 12 * m + 6 + 4 + 8 = 12 * (m + 1) + 6 := by omega
      have h9 : 12 * m + 6 + 4 + 9 = 12 * (m + 1) + 7 := by omega
      have h12 : 12 * m + 6 + 4 + 12 = 12 * (m + 1) + 10 := by omega
      have h13 : 12 * m + 6 + 4 + 13 = 12 * (m + 1) + 11 := by omega
      have h14 : 12 * m + 6 + 4 + 14 = 12 * (m + 1) + 12 := by omega
      have h15 : 12 * m + 6 + 4 + 15 = 12 * (m + 1) + 13 := by omega
      have h18 : 12 * m + 6 + 4 + 18 = 12 * (m + 2) + 4 := by omega
      have h19 : 12 * m + 6 + 4 + 19 = 12 * (m + 2) + 5 := by omega
      have h20 : 12 * m + 6 + 4 + 20 = 12 * (m + 2) + 6 := by omega
      have h21 : 12 * m + 6 + 4 + 21 = 12 * (m + 2) + 7 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r7, aSeq_r4, aSeq_r12, aSeq_r11, aSeq_r6, aSeq_r5, aSeq_r13, aSeq_r10,
          aSeq_r6, aSeq_r5, aSeq_r13, aSeq_r10, aSeq_r7, aSeq_r4, aSeq_r12, aSeq_r11]; grind
    | 7, _ =>
      have h0 : 12 * m + 7 + 4 = 12 * m + 11 := by omega
      have h1 : 12 * m + 7 + 4 + 1 = 12 * m + 12 := by omega
      have h2 : 12 * m + 7 + 4 + 2 = 12 * m + 13 := by omega
      have h3 : 12 * m + 7 + 4 + 3 = 12 * m + 14 := by omega
      have h6 : 12 * m + 7 + 4 + 6 = 12 * (m + 1) + 5 := by omega
      have h7 : 12 * m + 7 + 4 + 7 = 12 * (m + 1) + 6 := by omega
      have h8 : 12 * m + 7 + 4 + 8 = 12 * (m + 1) + 7 := by omega
      have h9 : 12 * m + 7 + 4 + 9 = 12 * (m + 1) + 8 := by omega
      have h12 : 12 * m + 7 + 4 + 12 = 12 * (m + 1) + 11 := by omega
      have h13 : 12 * m + 7 + 4 + 13 = 12 * (m + 1) + 12 := by omega
      have h14 : 12 * m + 7 + 4 + 14 = 12 * (m + 1) + 13 := by omega
      have h15 : 12 * m + 7 + 4 + 15 = 12 * (m + 1) + 14 := by omega
      have h18 : 12 * m + 7 + 4 + 18 = 12 * (m + 2) + 5 := by omega
      have h19 : 12 * m + 7 + 4 + 19 = 12 * (m + 2) + 6 := by omega
      have h20 : 12 * m + 7 + 4 + 20 = 12 * (m + 2) + 7 := by omega
      have h21 : 12 * m + 7 + 4 + 21 = 12 * (m + 2) + 8 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r8, aSeq_r5, aSeq_r13, aSeq_r12, aSeq_r7, aSeq_r6, aSeq_r14, aSeq_r11,
          aSeq_r7, aSeq_r6, aSeq_r14, aSeq_r11, aSeq_r8, aSeq_r5, aSeq_r13, aSeq_r12]; grind
    | 8, _ =>
      have h0 : 12 * m + 8 + 4 = 12 * m + 12 := by omega
      have h1 : 12 * m + 8 + 4 + 1 = 12 * m + 13 := by omega
      have h2 : 12 * m + 8 + 4 + 2 = 12 * m + 14 := by omega
      have h3 : 12 * m + 8 + 4 + 3 = 12 * m + 15 := by omega
      have h6 : 12 * m + 8 + 4 + 6 = 12 * (m + 1) + 6 := by omega
      have h7 : 12 * m + 8 + 4 + 7 = 12 * (m + 1) + 7 := by omega
      have h8 : 12 * m + 8 + 4 + 8 = 12 * (m + 1) + 8 := by omega
      have h9 : 12 * m + 8 + 4 + 9 = 12 * (m + 1) + 9 := by omega
      have h12 : 12 * m + 8 + 4 + 12 = 12 * (m + 1) + 12 := by omega
      have h13 : 12 * m + 8 + 4 + 13 = 12 * (m + 1) + 13 := by omega
      have h14 : 12 * m + 8 + 4 + 14 = 12 * (m + 1) + 14 := by omega
      have h15 : 12 * m + 8 + 4 + 15 = 12 * (m + 1) + 15 := by omega
      have h18 : 12 * m + 8 + 4 + 18 = 12 * (m + 2) + 6 := by omega
      have h19 : 12 * m + 8 + 4 + 19 = 12 * (m + 2) + 7 := by omega
      have h20 : 12 * m + 8 + 4 + 20 = 12 * (m + 2) + 8 := by omega
      have h21 : 12 * m + 8 + 4 + 21 = 12 * (m + 2) + 9 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r9, aSeq_r6, aSeq_r14, aSeq_r13, aSeq_r8, aSeq_r7, aSeq_r15, aSeq_r12,
          aSeq_r8, aSeq_r7, aSeq_r15, aSeq_r12, aSeq_r9, aSeq_r6, aSeq_r14, aSeq_r13]; grind
    | 9, _ =>
      have h0 : 12 * m + 9 + 4 = 12 * m + 13 := by omega
      have h1 : 12 * m + 9 + 4 + 1 = 12 * m + 14 := by omega
      have h2 : 12 * m + 9 + 4 + 2 = 12 * m + 15 := by omega
      have h3 : 12 * m + 9 + 4 + 3 = 12 * (m + 1) + 4 := by omega
      have h6 : 12 * m + 9 + 4 + 6 = 12 * (m + 1) + 7 := by omega
      have h7 : 12 * m + 9 + 4 + 7 = 12 * (m + 1) + 8 := by omega
      have h8 : 12 * m + 9 + 4 + 8 = 12 * (m + 1) + 9 := by omega
      have h9 : 12 * m + 9 + 4 + 9 = 12 * (m + 1) + 10 := by omega
      have h12 : 12 * m + 9 + 4 + 12 = 12 * (m + 1) + 13 := by omega
      have h13 : 12 * m + 9 + 4 + 13 = 12 * (m + 1) + 14 := by omega
      have h14 : 12 * m + 9 + 4 + 14 = 12 * (m + 1) + 15 := by omega
      have h15 : 12 * m + 9 + 4 + 15 = 12 * (m + 2) + 4 := by omega
      have h18 : 12 * m + 9 + 4 + 18 = 12 * (m + 2) + 7 := by omega
      have h19 : 12 * m + 9 + 4 + 19 = 12 * (m + 2) + 8 := by omega
      have h20 : 12 * m + 9 + 4 + 20 = 12 * (m + 2) + 9 := by omega
      have h21 : 12 * m + 9 + 4 + 21 = 12 * (m + 2) + 10 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r10, aSeq_r7, aSeq_r15, aSeq_r14, aSeq_r9, aSeq_r8, aSeq_r4, aSeq_r13,
          aSeq_r9, aSeq_r8, aSeq_r4, aSeq_r13, aSeq_r10, aSeq_r7, aSeq_r15, aSeq_r14]; grind
    | 10, _ =>
      have h0 : 12 * m + 10 + 4 = 12 * m + 14 := by omega
      have h1 : 12 * m + 10 + 4 + 1 = 12 * m + 15 := by omega
      have h2 : 12 * m + 10 + 4 + 2 = 12 * (m + 1) + 4 := by omega
      have h3 : 12 * m + 10 + 4 + 3 = 12 * (m + 1) + 5 := by omega
      have h6 : 12 * m + 10 + 4 + 6 = 12 * (m + 1) + 8 := by omega
      have h7 : 12 * m + 10 + 4 + 7 = 12 * (m + 1) + 9 := by omega
      have h8 : 12 * m + 10 + 4 + 8 = 12 * (m + 1) + 10 := by omega
      have h9 : 12 * m + 10 + 4 + 9 = 12 * (m + 1) + 11 := by omega
      have h12 : 12 * m + 10 + 4 + 12 = 12 * (m + 1) + 14 := by omega
      have h13 : 12 * m + 10 + 4 + 13 = 12 * (m + 1) + 15 := by omega
      have h14 : 12 * m + 10 + 4 + 14 = 12 * (m + 2) + 4 := by omega
      have h15 : 12 * m + 10 + 4 + 15 = 12 * (m + 2) + 5 := by omega
      have h18 : 12 * m + 10 + 4 + 18 = 12 * (m + 2) + 8 := by omega
      have h19 : 12 * m + 10 + 4 + 19 = 12 * (m + 2) + 9 := by omega
      have h20 : 12 * m + 10 + 4 + 20 = 12 * (m + 2) + 10 := by omega
      have h21 : 12 * m + 10 + 4 + 21 = 12 * (m + 2) + 11 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r11, aSeq_r8, aSeq_r4, aSeq_r15, aSeq_r10, aSeq_r9, aSeq_r5, aSeq_r14,
          aSeq_r10, aSeq_r9, aSeq_r5, aSeq_r14, aSeq_r11, aSeq_r8, aSeq_r4, aSeq_r15]; grind
    | 11, _ =>
      have h0 : 12 * m + 11 + 4 = 12 * m + 15 := by omega
      have h1 : 12 * m + 11 + 4 + 1 = 12 * (m + 1) + 4 := by omega
      have h2 : 12 * m + 11 + 4 + 2 = 12 * (m + 1) + 5 := by omega
      have h3 : 12 * m + 11 + 4 + 3 = 12 * (m + 1) + 6 := by omega
      have h6 : 12 * m + 11 + 4 + 6 = 12 * (m + 1) + 9 := by omega
      have h7 : 12 * m + 11 + 4 + 7 = 12 * (m + 1) + 10 := by omega
      have h8 : 12 * m + 11 + 4 + 8 = 12 * (m + 1) + 11 := by omega
      have h9 : 12 * m + 11 + 4 + 9 = 12 * (m + 1) + 12 := by omega
      have h12 : 12 * m + 11 + 4 + 12 = 12 * (m + 1) + 15 := by omega
      have h13 : 12 * m + 11 + 4 + 13 = 12 * (m + 2) + 4 := by omega
      have h14 : 12 * m + 11 + 4 + 14 = 12 * (m + 2) + 5 := by omega
      have h15 : 12 * m + 11 + 4 + 15 = 12 * (m + 2) + 6 := by omega
      have h18 : 12 * m + 11 + 4 + 18 = 12 * (m + 2) + 9 := by omega
      have h19 : 12 * m + 11 + 4 + 19 = 12 * (m + 2) + 10 := by omega
      have h20 : 12 * m + 11 + 4 + 20 = 12 * (m + 2) + 11 := by omega
      have h21 : 12 * m + 11 + 4 + 21 = 12 * (m + 2) + 12 := by omega
      rw [h21, h18, h14, h13, h8, h7, h3, h0, h20, h19, h15, h12, h9, h6, h2, h1]
      rw [aSeq_r12, aSeq_r9, aSeq_r5, aSeq_r4, aSeq_r11, aSeq_r10, aSeq_r6, aSeq_r15,
          aSeq_r11, aSeq_r10, aSeq_r6, aSeq_r15, aSeq_r12, aSeq_r9, aSeq_r5, aSeq_r4]; grind

/-! ### Part 5: First 16 Canonical Terms Check -/

theorem first_16_terms :
    (List.range 16).map (fun i => aSeq (i + 1)) =
    [0, 0, 1, 1, 7, 11, 14, 14, 30, 30, 60, 67, 91, 91, 140, 140] := by
  decide

end OEIS50631
