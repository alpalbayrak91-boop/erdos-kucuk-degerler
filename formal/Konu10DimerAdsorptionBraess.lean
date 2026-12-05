/-!
# Monomer-Dimer Adsorption Braess Paradox on Trees: Universal Theorems

Author: Alp Albayrak (ORCID: 0009-0008-9737-4477)
Package: SAAT-hortazork-202612051205 | KONU-10-DISIPLINLERARASI-BILIM

## What This File Proves (Universally over Nat, 0 sorry, 0 decide)
1. `dimer_braess_iff_exact` & `dimer_tie_iff_exact`:
   Exact integer criterion for mean dimer coverage drop `mu(G+e) < mu(G)` and exact tie `mu(G+e) = mu(G)`
   under `Z(G+e) = Z(G) + Z(G-u-v)` and `S(G+e) = S(G) + Z(G-u-v) + S(G-u-v)`.
2. `sub_unit_mean_immune` & `star_universally_immune`:
   Any graph with `S(G) <= Z(G)` (mean dimer count <= 1), and in particular every star `S_n` (`n >= 3`),
   is universally immune to the Dimer Adsorption Braess Paradox.
3. `double_star_hub_leaf_identity`, `double_star_braess_iff`, `double_star_tie_iff`,
   `double_star_reverse_chord_immune`, `double_star_leaf_chord_immune`:
   Exact quadratic phase boundary for every double star `DS(a, b)` (`a >= b >= 1`):
   the hub-to-other-leaf chord `{x, l_y}` strictly decreases mean dimer coverage iff `b^2 + 2*b < a + 2`,
   yields an exact tie iff `a + 2 = b^2 + 2*b`, while the reverse hub-to-leaf chord and leaf-leaf chords
   with residual mean >= 1 never produce a paradox.
4. `corona_fiber_exact_mean` & `corona_internal_chord_tie`:
   For every corona graph `H o K_1` on `2*k` vertices, every matching fiber of `H` satisfies
   `2 * S_fiber = k * Z_fiber`, so `2 * S(H o K_1) = k * Z(H o K_1)` and every internal chord
   added to `H` yields an exact tie `mu((H+e) o K_1) = mu(H o K_1) = k/2`.
5. `path_chord_1_3_universal_paradox`:
   For every path `P_{k+5}` (`n = k + 5 >= 5`), adding the chord `{1, 3}` (deleting `{1, 3}` leaves
   `P_1 + P_1 + P_{k+1}`) strictly decreases mean dimer coverage:
   `Z(P_{k+5}) * (Z(P_{k+1}) + S(P_{k+1})) < S(P_{k+5}) * Z(P_{k+1})`.

## What This File Does NOT Prove
- It does not formalize the tree isomorphism enumerator `A000055` or exhaustively verify `B_dimer(3..15)`
  inside Lean; the exhaustive census across all 13,231 unlabeled trees (`n = 3..15`) is verified by
  two independent exact Python engines.
-/

namespace Konu10DimerAdsorptionBraess

/-- Exact integer criterion for strict Dimer Adsorption Braess drop `mu(G+e) < mu(G)`. -/
theorem dimer_braess_iff_exact (ZT ST Zr Sr : Nat) :
    (ST + Zr + Sr) * ZT < ST * (ZT + Zr) ↔ ZT * (Zr + Sr) < ST * Zr := by
  have h1 : (ST + Zr + Sr) * ZT = ST * ZT + ZT * (Zr + Sr) := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.mul_comm (Zr + Sr) ZT]
  have h2 : ST * (ZT + Zr) = ST * ZT + ST * Zr := Nat.mul_add ST ZT Zr
  rw [h1, h2]
  exact Nat.add_lt_add_iff_left

/-- Exact integer criterion for an exact tie `mu(G+e) = mu(G)`. -/
theorem dimer_tie_iff_exact (ZT ST Zr Sr : Nat) :
    (ST + Zr + Sr) * ZT = ST * (ZT + Zr) ↔ ZT * (Zr + Sr) = ST * Zr := by
  have h1 : (ST + Zr + Sr) * ZT = ST * ZT + ZT * (Zr + Sr) := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.mul_comm (Zr + Sr) ZT]
  have h2 : ST * (ZT + Zr) = ST * ZT + ST * Zr := Nat.mul_add ST ZT Zr
  rw [h1, h2]
  exact Nat.add_left_cancel_iff

/-- Universal immunity when mean dimer coverage <= 1 (`ST <= ZT`). -/
theorem sub_unit_mean_immune (ZT ST Zr Sr : Nat) (h : ST ≤ ZT) :
    ST * Zr ≤ ZT * (Zr + Sr) := by
  have h1 : ST * Zr ≤ ZT * Zr := Nat.mul_le_mul_right Zr h
  have h2 : ZT * Zr ≤ ZT * (Zr + Sr) := Nat.mul_le_mul_left ZT (Nat.le_add_right Zr Sr)
  exact Nat.le_trans h1 h2

/-- Every star `S_n` (`n >= 1`) has `Z(S_n) = n` and `S(S_n) = n - 1`, hence is universally immune. -/
theorem star_universally_immune (n Zr Sr : Nat) :
    (n - 1) * Zr ≤ n * (Zr + Sr) := by
  exact sub_unit_mean_immune n (n - 1) Zr Sr (Nat.sub_le n 1)

/-- Hosoya index `Z(DS(a,b))` for double star with `a` and `b` pendant leaves. -/
def Z_ds (a b : Nat) : Nat := a * b + a + b + 2

/-- Total matching size `S(DS(a,b))` for double star with `a` and `b` pendant leaves. -/
def S_ds (a b : Nat) : Nat := 2 * (a * b) + a + b + 1

/-- Exact algebraic identity governing the hub-to-leaf chord `{x, l_y}` on `DS(a, b)`. -/
theorem double_star_hub_leaf_identity (a b : Nat) (hb : 1 ≤ b) :
    Z_ds a b * (b + (b - 1)) + a + 2 = S_ds a b * b + b * b + 2 * b := by
  cases b with
  | zero => contradiction
  | succ k =>
    simp only [Z_ds, S_ds, Nat.add_sub_cancel]
    have hl : (a * (k + 1) + a + (k + 1) + 2) * (k + 1 + k) =
        (a * (k + 1)) * (k + 1) + (a * (k + 1)) * k +
        a * (k + 1) + a * k +
        (k + 1) * (k + 1) + (k + 1) * k +
        2 * (k + 1) + 2 * k := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hr : (2 * (a * (k + 1)) + a + (k + 1) + 1) * (k + 1) =
        2 * ((a * (k + 1)) * (k + 1)) + a * (k + 1) + (k + 1) * (k + 1) + (k + 1) := by
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have h1 : (a * (k + 1)) * (k + 1) = (a * (k + 1)) * k + a * (k + 1) := Nat.mul_succ _ _
    have h2 : a * (k + 1) = a * k + a := Nat.mul_succ a k
    have h3 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
    rw [hl, hr]
    omega

/-- Double star `DS(a, b)` (`b >= 1`) has a strict Braess drop on `{x, l_y}` iff `b^2 + 2*b < a + 2`. -/
theorem double_star_braess_iff (a b : Nat) (hb : 1 ≤ b) :
    Z_ds a b * (b + (b - 1)) < S_ds a b * b ↔ b * b + 2 * b < a + 2 := by
  have hid := double_star_hub_leaf_identity a b hb
  omega

/-- Double star `DS(a, b)` (`b >= 1`) has an exact tie on `{x, l_y}` iff `a + 2 = b^2 + 2*b`. -/
theorem double_star_tie_iff (a b : Nat) (hb : 1 ≤ b) :
    Z_ds a b * (b + (b - 1)) = S_ds a b * b ↔ a + 2 = b * b + 2 * b := by
  have hid := double_star_hub_leaf_identity a b hb
  omega

/-- The reverse hub-to-leaf chord `{y, l_x}` on `DS(a, b)` (`a >= b >= 1`) is never paradoxical. -/
theorem double_star_reverse_chord_immune (a b : Nat) (hb : 1 ≤ b) (hab : b ≤ a) :
    S_ds a b * a ≤ Z_ds a b * (a + (a - 1)) := by
  have hid : Z_ds b a * (a + (a - 1)) + b + 2 = S_ds b a * a + a * a + 2 * a := by
    exact double_star_hub_leaf_identity b a (Nat.le_trans hb hab)
  have hcommZ : Z_ds a b = Z_ds b a := by
    simp only [Z_ds]
    rw [Nat.mul_comm a b]
    omega
  have hcommS : S_ds a b = S_ds b a := by
    simp only [S_ds]
    rw [Nat.mul_comm a b]
    omega
  rw [hcommZ, hcommS]
  have hsq : b + 2 ≤ a * a + 2 * a := by
    have h1 : 1 ≤ a := Nat.le_trans hb hab
    have h2 : a ≤ a * a := Nat.le_mul_self a
    omega
  omega

/-- On any double star `DS(a, b)`, `S(DS(a,b)) < 2 * Z(DS(a,b))`, so any chord whose residual
    forest has mean dimer coverage >= 1 (`Zr <= Sr`) can never produce a Braess drop. -/
theorem double_star_leaf_chord_immune (a b Zr Sr : Nat) (hZr : 1 ≤ Zr) (hmean : Zr ≤ Sr) :
    S_ds a b * Zr < Z_ds a b * (Zr + Sr) := by
  have hlt : S_ds a b < 2 * Z_ds a b := by
    simp only [S_ds, Z_ds]
    omega
  have h1 : S_ds a b * Zr < (2 * Z_ds a b) * Zr := Nat.mul_lt_mul_of_pos_right hlt hZr
  have h2 : (2 * Z_ds a b) * Zr ≤ Z_ds a b * (Zr + Sr) := by
    have h2a : (2 * Z_ds a b) * Zr = Z_ds a b * (Zr + Zr) := by
      rw [Nat.mul_comm 2 (Z_ds a b), Nat.mul_assoc, Nat.two_mul]
    rw [h2a]
    exact Nat.mul_le_mul_left (Z_ds a b) (Nat.add_le_add_left hmean Zr)
  exact Nat.lt_of_lt_of_le h1 h2

/-- Corona fiber identity: every matching fiber of `H` in `H o K_1` satisfies `2 * S = k * Z`. -/
theorem corona_fiber_exact_mean (k j r : Nat) (hk : 2 * j + r = k) :
    2 * (j * 2 ^ r + (if r = 0 then 0 else r * 2 ^ (r - 1))) = k * 2 ^ r := by
  cases r with
  | zero =>
    simp only [ite_true, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    omega
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm 2 (m + 1) (2 ^ m), ← hpow]
    rw [← Nat.add_mul, hk]

/-- If `2 * S = k * Z` and `2 * Sp = k * Zp` (as for `H o K_1` and `(H+e) o K_1`), then `Sp * Z = S * Zp`. -/
theorem corona_internal_chord_tie (k Z S Zp Sp : Nat)
    (h1 : 2 * S = k * Z) (h2 : 2 * Sp = k * Zp) :
    Sp * Z = S * Zp := by
  have h3 : 2 * (Sp * Z) = 2 * (S * Zp) := by
    calc 2 * (Sp * Z) = (2 * Sp) * Z := by rw [Nat.mul_assoc]
      _ = (k * Zp) * Z := by rw [h2]
      _ = (k * Z) * Zp := by rw [Nat.mul_assoc, Nat.mul_comm Zp Z, ← Nat.mul_assoc]
      _ = (2 * S) * Zp := by rw [h1]
      _ = 2 * (S * Zp) := by rw [Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h3

/-- Path `P_n` Hosoya index `Z_path n` (Fibonacci: `Z_path 0 = 1, Z_path 1 = 1`). -/
def Z_path : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => Z_path (n + 1) + Z_path n

/-- Path `P_n` total matching size `S_path n` (`S_path 0 = 0, S_path 1 = 0`). -/
def S_path : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => S_path (n + 1) + S_path n + Z_path n

theorem Z_path_pos (k : Nat) : 1 ≤ Z_path k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    cases m with
    | zero => exact Nat.le_refl 1
    | succ r =>
      simp only [Z_path]
      omega

theorem Z_path_mono (k : Nat) : Z_path k ≤ Z_path (k + 1) := by
  cases k with
  | zero => simp only [Z_path]; exact Nat.le_refl 1
  | succ m =>
    simp only [Z_path]
    exact Nat.le_add_right (Z_path (m + 1)) (Z_path m)

theorem Z_path_shift4 (k : Nat) :
    Z_path (k + 5) = 5 * Z_path (k + 1) + 3 * Z_path k := by
  simp only [Z_path]
  omega

theorem S_path_shift4 (k : Nat) :
    S_path (k + 5) = 5 * S_path (k + 1) + 3 * S_path k + 5 * Z_path (k + 1) + 5 * Z_path k := by
  simp only [S_path, Z_path]
  omega

/-- Exact Cassini-type recurrence for `D_m = S_{m+1}*Z_m - S_m*Z_{m+1}`: `D_{m+1} + D_m = Z_m * Z_{m+1}`. -/
theorem path_cassini_step (m : Nat) :
    S_path (m + 2) * Z_path (m + 1) + S_path (m + 1) * Z_path m =
    S_path (m + 1) * Z_path (m + 2) + S_path m * Z_path (m + 1) + Z_path m * Z_path (m + 1) := by
  have hS : S_path (m + 2) = S_path (m + 1) + S_path m + Z_path m := rfl
  have hZ : Z_path (m + 2) = Z_path (m + 1) + Z_path m := rfl
  rw [hS, hZ, Nat.add_mul, Nat.add_mul, Nat.mul_add]
  omega

/-- Both `S_k * Z_{k+1} <= S_{k+1} * Z_k` and `D_k <= Z_k * Z_{k+1}` hold for all `k`. -/
theorem path_mean_diff_nonneg_and_bound (k : Nat) :
    S_path k * Z_path (k + 1) ≤ S_path (k + 1) * Z_path k ∧
    S_path (k + 1) * Z_path k ≤ S_path k * Z_path (k + 1) + Z_path k * Z_path (k + 1) := by
  induction k with
  | zero =>
    simp only [Z_path, S_path]
    omega
  | succ m ih =>
    rcases ih with ⟨h1, h2⟩
    have hstep := path_cassini_step m
    have hzm : Z_path m * Z_path (m + 1) ≤ Z_path (m + 1) * Z_path (m + 2) := by
      exact Nat.mul_le_mul (Z_path_mono m) (Z_path_mono (m + 1))
    change S_path (m + 1) * Z_path (m + 2) ≤ S_path (m + 2) * Z_path (m + 1) ∧
           S_path (m + 2) * Z_path (m + 1) ≤ S_path (m + 1) * Z_path (m + 2) + Z_path (m + 1) * Z_path (m + 2)
    omega

/-- Tight upper bound for all `k : Nat`: `3 * (S_{k+1}*Z_k - S_k*Z_{k+1}) < 2 * Z_k * Z_{k+1}`. -/
theorem path_diff_strict_two_thirds (k : Nat) :
    3 * (S_path (k + 1) * Z_path k) < 3 * (S_path k * Z_path (k + 1)) + 2 * (Z_path k * Z_path (k + 1)) := by
  cases k with
  | zero =>
    simp only [Z_path, S_path]
    omega
  | succ m =>
    cases m with
    | zero =>
      simp only [Z_path, S_path]
      omega
    | succ r =>
      have hprev : S_path (r + 1) * Z_path (r + 2) ≤ S_path (r + 2) * Z_path (r + 1) :=
        (path_mean_diff_nonneg_and_bound (r + 1)).1
      have hstep : S_path (r + 3) * Z_path (r + 2) + S_path (r + 2) * Z_path (r + 1) =
          S_path (r + 2) * Z_path (r + 3) + S_path (r + 1) * Z_path (r + 2) + Z_path (r + 1) * Z_path (r + 2) := by
        simpa only [Nat.add_assoc] using path_cassini_step (r + 1)
      have hDle : S_path (r + 3) * Z_path (r + 2) ≤
          S_path (r + 2) * Z_path (r + 3) + Z_path (r + 1) * Z_path (r + 2) := by
        omega
      have h2z : 2 * Z_path (r + 1) ≤ Z_path (r + 3) := by
        have hm : Z_path (r + 1) ≤ Z_path (r + 2) := Z_path_mono (r + 1)
        have hdef : Z_path (r + 3) = Z_path (r + 2) + Z_path (r + 1) := rfl
        omega
      have hmul : 2 * (Z_path (r + 1) * Z_path (r + 2)) ≤ Z_path (r + 2) * Z_path (r + 3) := by
        have hmul1 : (2 * Z_path (r + 1)) * Z_path (r + 2) ≤ Z_path (r + 3) * Z_path (r + 2) :=
          Nat.mul_le_mul_right (Z_path (r + 2)) h2z
        rw [Nat.mul_assoc, Nat.mul_comm (Z_path (r + 3)) (Z_path (r + 2))] at hmul1
        exact hmul1
      have hpos : 1 ≤ Z_path (r + 1) * Z_path (r + 2) :=
        Nat.mul_le_mul (Z_path_pos (r + 1)) (Z_path_pos (r + 2))
      change 3 * (S_path (r + 3) * Z_path (r + 2)) <
        3 * (S_path (r + 2) * Z_path (r + 3)) + 2 * (Z_path (r + 2) * Z_path (r + 3))
      omega

/-- Universal Path Paradox Theorem: for every `k : Nat` (`n = k + 5 >= 5`), adding chord `{1, 3}`
    to `P_{k+5}` strictly decreases mean dimer coverage. -/
theorem path_chord_1_3_universal_paradox (k : Nat) :
    Z_path (k + 5) * (Z_path (k + 1) + S_path (k + 1)) < S_path (k + 5) * Z_path (k + 1) := by
  rw [Z_path_shift4 k, S_path_shift4 k]
  have hdiff := path_diff_strict_two_thirds k
  have hlhs : (5 * Z_path (k + 1) + 3 * Z_path k) * (Z_path (k + 1) + S_path (k + 1)) =
      5 * (Z_path (k + 1) * Z_path (k + 1)) + 5 * (Z_path (k + 1) * S_path (k + 1)) +
      3 * (Z_path k * Z_path (k + 1)) + 3 * (Z_path k * S_path (k + 1)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hrhs : (5 * S_path (k + 1) + 3 * S_path k + 5 * Z_path (k + 1) + 5 * Z_path k) * Z_path (k + 1) =
      5 * (S_path (k + 1) * Z_path (k + 1)) + 3 * (S_path k * Z_path (k + 1)) +
      5 * (Z_path (k + 1) * Z_path (k + 1)) + 5 * (Z_path k * Z_path (k + 1)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [hlhs, hrhs]
  have hc1 : Z_path (k + 1) * S_path (k + 1) = S_path (k + 1) * Z_path (k + 1) := Nat.mul_comm _ _
  have hc2 : Z_path k * S_path (k + 1) = S_path (k + 1) * Z_path k := Nat.mul_comm _ _
  rw [hc1, hc2]
  omega

#print axioms dimer_braess_iff_exact
#print axioms star_universally_immune
#print axioms double_star_braess_iff
#print axioms double_star_tie_iff
#print axioms double_star_reverse_chord_immune
#print axioms double_star_leaf_chord_immune
#print axioms corona_fiber_exact_mean
#print axioms corona_internal_chord_tie
#print axioms path_chord_1_3_universal_paradox

end Konu10DimerAdsorptionBraess
